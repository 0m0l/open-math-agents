import OMAReductions.R_mo_120211_R1

open Set
open scoped BigOperators Classical

namespace MO120211

open OMA.S_mo_120211 (Point Edge Planar IsFlow)

noncomputable instance edgeFintype {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (Edge G) :=
  Fintype.ofFinite (Edge G)

def mkEdge {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : G.Adj u v) : Edge G :=
  if hlt : u < v then ⟨(u, v), hlt, h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (G.ne_of_adj h).symm, h.symm⟩

noncomputable def boundaryMap {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Edge G → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x v := ∑ e : Edge G, if v = e.val.1 ∨ v = e.val.2 then x e else 0
  map_add' x y := by
    ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp
  map_smul' c x := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp

noncomputable def cycleSpace {n : ℕ} (G : SimpleGraph (Fin n)) :
    Submodule (ZMod 2) (Edge G → ZMod 2) :=
  LinearMap.ker (boundaryMap G)

lemma mem_cycleSpace_iff {n : ℕ} {G : SimpleGraph (Fin n)} {x : Edge G → ZMod 2} :
    x ∈ cycleSpace G ↔ IsFlow x := by
  simp only [cycleSpace, LinearMap.mem_ker, boundaryMap, LinearMap.coe_mk, AddHom.coe_mk,
    IsFlow, funext_iff, Pi.zero_apply]

def K5 : SimpleGraph (Fin 5) := ⊤

def K33 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

def IsSubdiv {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
    (∀ e : Edge H, (P e).IsChain G.Adj ∧ (P e).Nodup ∧
      (P e).head? = some (φ e.val.1) ∧ (P e).getLast? = some (φ e.val.2)) ∧
    (∀ e : Edge H, ∀ v ∈ (P e).tail.dropLast, v ∉ Set.range φ) ∧
    (∀ e₁ e₂ : Edge H, e₁ ≠ e₂ →
      Disjoint ((P e₁).tail.dropLast.toFinset) ((P e₂).tail.dropLast.toFinset))

def HasKuratowski {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IsSubdiv K5 G ∨ IsSubdiv K33 G

lemma mem_list_eq_head_or_last_or_mid {α : Type*} {l : List α} {a b x : α}
    (hh : l.head? = some a) (hl : l.getLast? = some b) (hx : x ∈ l) :
    x = a ∨ x = b ∨ x ∈ l.tail.dropLast := by
  cases l with
  | nil => simp at hh
  | cons u t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Or.inl rfl
    · cases ht : t with
      | nil => simp [ht] at hxt
      | cons w r =>
        rw [ht] at hxt hl
        simp only [List.tail_cons]
        have hsplit := List.dropLast_append_getLast (List.cons_ne_nil w r)
        have hlast_eq : (w :: r).getLast (List.cons_ne_nil w r) = b := by
          have : (u :: w :: r).getLast? = some ((w :: r).getLast (List.cons_ne_nil w r)) := by
            simp [List.getLast?_eq_some_getLast]
          rw [hl] at this; exact Option.some.inj this.symm
        rw [← hsplit, List.mem_append, List.mem_singleton, hlast_eq] at hxt
        rcases hxt with hmid | rfl
        · exact Or.inr (Or.inr hmid)
        · exact Or.inr (Or.inl rfl)

lemma mem_of_isChain_adj_pair {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {u v : α}, l.IsChain R → (u, v) ∈ l.zip l.tail → R u v ∧ u ∈ l ∧ v ∈ l
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: t, u, v, hc, hmem => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
    rw [List.isChain_cons_cons] at hc
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · exact ⟨hc.1, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨hr, hu, hv⟩ := mem_of_isChain_adj_pair hc.2 hrest
      exact ⟨hr, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
-- END_PART0_MIRROR


/-! ### Part 3A: 3-Connectivity, Contractible Edges, Kuratowski Lifting, Circular Split, and Facial Mac Lane Basis -/

/-! #### 3A.1: 2-Connectivity, 3-Connectivity, and Separating Sets -/

/-- `G` is 2-connected (`|V| ≥ 3`, deleting any single vertex leaves a connected graph). -/
def IsTwoConn {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ ∀ a u v : Fin n, u ≠ a → v ≠ a →
    ∃ P : List (Fin n), P.IsChain G.Adj ∧ P.Nodup ∧
      P.head? = some u ∧ P.getLast? = some v ∧ a ∉ P

/-- `G` is 3-connected (`|V| ≥ 4`, deleting any ≤ 2 vertices leaves a connected graph). -/
def IsThreeConn {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ ∀ a b u v : Fin n, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
    ∃ P : List (Fin n), P.IsChain G.Adj ∧ P.Nodup ∧
      P.head? = some u ∧ P.getLast? = some v ∧ a ∉ P ∧ b ∉ P

/-- `S` is a nonempty proper union of connected components of `G - A`. -/
def IsSepSet {n : ℕ} (G : SimpleGraph (Fin n)) (A S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ Disjoint S A ∧ (Finset.univ \ (S ∪ A)).Nonempty ∧
    ∀ u ∈ S, ∀ v : Fin n, G.Adj u v → v ∈ S ∨ v ∈ A

lemma isSepSet_compl {n : ℕ} {G : SimpleGraph (Fin n)} {A S : Finset (Fin n)}
    (h : IsSepSet G A S) : IsSepSet G A (Finset.univ \ (S ∪ A)) := by
  rcases h with ⟨hS_ne, hdisj, hD_ne, hbd⟩
  refine ⟨hD_ne, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxA
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hxA)
  · rcases hS_ne with ⟨u, hu⟩
    refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
    rcases Finset.mem_union.mp hmem with huD | huA
    · exact (Finset.mem_sdiff.mp huD).2 (Finset.mem_union_left _ hu)
    · exact Finset.disjoint_left.mp hdisj hu huA
  · intro u hu v huv
    by_cases hvA : v ∈ A
    · exact Or.inr hvA
    · left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_union.mp hmem with hvS | hvA'
      · rcases hbd v hvS u huv.symm with huS | huA
        · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ huS)
        · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ huA)
      · exact hvA hvA'

/-- A walk avoiding `A` starting inside a separated set `S` stays inside `S`. -/
lemma path_stays_in_sepSet {n : ℕ} {G : SimpleGraph (Fin n)} {A S : Finset (Fin n)}
    (hbd : ∀ u ∈ S, ∀ v : Fin n, G.Adj u v → v ∈ S ∨ v ∈ A) :
    ∀ {P : List (Fin n)} {u v : Fin n},
      P.IsChain G.Adj → P.head? = some u → P.getLast? = some v →
      (∀ w ∈ P, w ∉ A) → u ∈ S → v ∈ S
  | [], _, _, _, hh, _, _, _ => by simp at hh
  | [x], u, v, _, hh, hl, _, hu => by
    simp at hh hl; subst hh; subst hl; exact hu
  | x :: y :: t, u, v, hch, hh, hl, havoid, hu => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.isChain_cons_cons] at hch
    have hyA : y ∉ A := havoid y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hyS : y ∈ S := (hbd x hu y hch.1).resolve_right hyA
    have hl' : (y :: t).getLast? = some v := by simpa [List.getLast?_cons_cons] using hl
    exact path_stays_in_sepSet hbd hch.2 rfl hl'
      (fun w hw => havoid w (List.mem_cons_of_mem _ hw)) hyS

/-- Remove loops from any `G`-chain to obtain a `Nodup` simple path with the same endpoints,
using only vertices from the original chain. -/
lemma simple_path_of_chain {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (P : List (Fin n)) (u v : Fin n),
      P.IsChain G.Adj → P.head? = some u → P.getLast? = some v →
      ∃ Q : List (Fin n), Q.IsChain G.Adj ∧ Q.Nodup ∧
        Q.head? = some u ∧ Q.getLast? = some v ∧ ∀ w ∈ Q, w ∈ P := by
  intro P
  induction hlen : P.length using Nat.strong_induction_on generalizing P with
  | h k ih =>
    intro u v hch hh hl
    by_cases hnd : P.Nodup
    · exact ⟨P, hch, hnd, hh, hl, fun _ hw => hw⟩
    · -- Split P at first repeated vertex
      cases P with
      | nil => simp at hh
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        by_cases ha : a ∈ t
        · -- Take suffix starting from a in t
          obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
          have hch_suf : (a :: l₂).IsChain G.Adj := by
            have h1 : (a :: l₁ ++ a :: l₂).IsChain G.Adj := by simpa [List.cons_append] using hch
            have h2 := h1.tail
            have hsplit : ((l₁ ++ a :: l₂).drop l₁.length).IsChain G.Adj := h2.drop l₁.length
            simpa [List.drop_left] using hsplit
          have hl_suf : (a :: l₂).getLast? = some v := by
            have hne : a :: l₂ ≠ [] := List.cons_ne_nil _ _
            have : (a :: (l₁ ++ a :: l₂)).getLast? = (a :: l₂).getLast? := by
              rw [← List.cons_append, List.getLast?_append_of_ne_nil _ hne]
            rw [← this]; exact hl
          have hlt : (a :: l₂).length < k := by
            simp only [List.length_cons, List.length_append] at hlen ⊢; omega
          obtain ⟨Q, hQc, hQnd, hQh, hQl, hQsub⟩ := ih (a :: l₂).length hlt (a :: l₂) rfl a v hch_suf rfl hl_suf
          refine ⟨Q, hQc, hQnd, hQh, hQl, fun w hw => ?_⟩
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (hQsub w hw))
        · -- a ∉ t, so t is not Nodup; apply ih to t
          cases t with
          | nil => exfalso; exact hnd (List.nodup_singleton a)
          | cons b r =>
            rw [List.isChain_cons_cons] at hch
            have hl' : (b :: r).getLast? = some v := by simpa [List.getLast?_cons_cons] using hl
            have hlt : (b :: r).length < k := by simp only [List.length_cons] at hlen ⊢; omega
            obtain ⟨Q, hQc, hQnd, hQh, hQl, hQsub⟩ := ih (b :: r).length hlt (b :: r) rfl b v hch.2 rfl hl'
            refine ⟨a :: Q, ?_, ?_, rfl, ?_, ?_⟩
            · cases hQ : Q with
              | nil => simp [hQ] at hQh
              | cons q₀ qt =>
                rw [hQ] at hQh hQc
                simp only [List.head?_cons, Option.some.injEq] at hQh
                subst hQh
                exact List.isChain_cons_cons.mpr ⟨hch.1, hQc⟩
            · exact List.nodup_cons.mpr ⟨fun hmem => ha (hQsub a hmem), hQnd⟩
            · cases hQ : Q with
              | nil => simp [hQ] at hQh
              | cons q₀ qt => rw [hQ] at hQl; simpa [List.getLast?_cons_cons] using hQl
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hwQ
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hQsub w hwQ)

/-- Characterization of `IsThreeConn` via nonexistence of separating sets of size ≤ 2. -/
lemma isThreeConn_iff_no_sepSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsThreeConn G ↔ 4 ≤ n ∧ ∀ a b : Fin n, ∀ S : Finset (Fin n), ¬ IsSepSet G {a, b} S := by
  constructor
  · rintro ⟨h4, hpath⟩
    refine ⟨h4, fun a b S hsep => ?_⟩
    rcases hsep with ⟨⟨u, huS⟩, hdisj, ⟨v, hvD⟩, hbd⟩
    have hua : u ≠ a := fun h => Finset.disjoint_left.mp hdisj huS (by simp [h])
    have hub : u ≠ b := fun h => Finset.disjoint_left.mp hdisj huS (by simp [h])
    have hvnot := (Finset.mem_sdiff.mp hvD).2
    have hvS : v ∉ S := fun h => hvnot (Finset.mem_union_left _ h)
    have hva : v ≠ a := fun h => hvnot (Finset.mem_union_right _ (by simp [h]))
    have hvb : v ≠ b := fun h => hvnot (Finset.mem_union_right _ (by simp [h]))
    obtain ⟨P, hPch, _, hPh, hPl, haP, hbP⟩ := hpath a b u v hua hub hva hvb
    have havoid : ∀ w ∈ P, w ∉ ({a, b} : Finset (Fin n)) := fun w hw hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact haP hw
      · exact hbP hw
    exact hvS (path_stays_in_sepSet hbd hPch hPh hPl havoid huS)
  · rintro ⟨h4, hnosep⟩
    refine ⟨h4, fun a b u v hua hub hva hvb => ?_⟩
    -- Let S be the set of vertices reachable from u via chains avoiding {a, b}
    let reach : Fin n → Prop := fun w =>
      ∃ P : List (Fin n), P.IsChain G.Adj ∧ P.head? = some u ∧ P.getLast? = some w ∧ a ∉ P ∧ b ∉ P
    let S : Finset (Fin n) := Finset.univ.filter reach
    have huS : u ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, [u], by simp, rfl, rfl, ?_, ?_⟩
      · simp [hua.symm]
      · simp [hub.symm]
    have hdisj : Disjoint S {a, b} := by
      rw [Finset.disjoint_left]
      intro w hwS hwAB
      rcases (Finset.mem_filter.mp hwS).2 with ⟨P, _, _, hPl, haP, hbP⟩
      have hwP : w ∈ P := List.mem_of_getLast? hPl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwAB
      rcases hwAB with rfl | rfl
      · exact haP hwP
      · exact hbP hwP
    have hbd : ∀ x ∈ S, ∀ y : Fin n, G.Adj x y → y ∈ S ∨ y ∈ ({a, b} : Finset (Fin n)) := by
      intro x hxS y hxy
      by_cases hyAB : y ∈ ({a, b} : Finset (Fin n))
      · exact Or.inr hyAB
      · left
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyAB
        rcases (Finset.mem_filter.mp hxS).2 with ⟨P, hPch, hPh, hPl, haP, hbP⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P ++ [y], ?_, ?_, ?_, ?_, ?_⟩
        · -- Append y to chain ending at x
          have hch_app : ∀ (l : List (Fin n)), l.IsChain G.Adj → l.getLast? = some x → (l ++ [y]).IsChain G.Adj := by
            intro l
            induction l with
            | nil => intro _ h; simp at h
            | cons c t ihl =>
              cases t with
              | nil =>
                intro _ hl; simp at hl; subst hl; simp [hxy]
              | cons d r =>
                intro hc hl
                rw [List.isChain_cons_cons] at hc
                have hl' : (d :: r).getLast? = some x := by simpa [List.getLast?_cons_cons] using hl
                simpa [List.cons_append, List.isChain_cons_cons] using ⟨hc.1, ihl hc.2 hl'⟩
          exact hch_app P hPch hPl
        · cases hP : P with
          | nil => simp [hP] at hPh
          | cons c t => rw [hP] at hPh; simpa using hPh
        · simp
        · simp [haP, Ne.symm hyAB.1]
        · simp [hbP, Ne.symm hyAB.2]
    have hvS : v ∈ S := by
      by_contra hvnot
      have hvD : v ∈ Finset.univ \ (S ∪ {a, b}) := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
        rcases Finset.mem_union.mp hm with hv1 | hv2
        · exact hvnot hv1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          rcases hv2 with rfl | rfl
          · exact hva rfl
          · exact hvb rfl
      exact hnosep a b S ⟨⟨u, huS⟩, hdisj, ⟨v, hvD⟩, hbd⟩
    rcases (Finset.mem_filter.mp hvS).2 with ⟨P, hPch, hPh, hPl, haP, hbP⟩
    obtain ⟨Q, hQc, hQnd, hQh, hQl, hQsub⟩ := simple_path_of_chain P u v hPch hPh hPl
    exact ⟨Q, hQc, hQnd, hQh, hQl, fun ha => haP (hQsub a ha), fun hb => hbP (hQsub b hb)⟩

/-- In a 3-connected graph, every vertex has degree ≥ 3 (in particular, `G` is connected and has
at least 3 neighbors for every vertex). -/
lemma three_le_deg_of_isThreeConn {n : ℕ} {G : SimpleGraph (Fin n)} (h3 : IsThreeConn G) (v : Fin n) :
    3 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
  by_contra hlt
  push Not at hlt
  set N := Finset.univ.filter fun w : Fin n => G.Adj v w
  have hle2 : N.card ≤ 2 := by omega
  -- Cover the neighborhood by {a, b}
  have hcov : ∃ a b : Fin n, a ≠ v ∧ b ≠ v ∧
      ∀ w : Fin n, G.Adj v w → w = a ∨ w = b := by
    have h4 := h3.1
    have hex_ne : ∃ d : Fin n, d ≠ v := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = v
      · exact ⟨⟨1, by omega⟩, fun h => by rw [← h0] at h; exact absurd (congr_arg Fin.val h) (by norm_num)⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hex_ne with ⟨d, hd⟩
    rcases Nat.le_iff_lt_or_eq.mp hle2 with hlt2 | heq2
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with h0 | heq1
      · have hN0 : N.card = 0 := by omega
        refine ⟨d, d, hd, hd, fun w hw => ?_⟩
        have : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        rw [Finset.card_eq_zero.mp hN0] at this; simp at this
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp heq1
        have haN : a ∈ N := by rw [ha]; exact Finset.mem_singleton_self a
        have hav : a ≠ v := (G.ne_of_adj (Finset.mem_filter.mp haN).2).symm
        refine ⟨a, a, hav, hav, fun w hw => ?_⟩
        have : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        rw [ha, Finset.mem_singleton] at this; exact Or.inl this
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp heq2
      have haN : a ∈ N := by rw [hab]; exact Finset.mem_insert_self a {b}
      have hbN : b ∈ N := by rw [hab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      refine ⟨a, b, (G.ne_of_adj (Finset.mem_filter.mp haN).2).symm,
        (G.ne_of_adj (Finset.mem_filter.mp hbN).2).symm, fun w hw => ?_⟩
      have : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [hab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
  obtain ⟨a, b, hav, hbv, hnbr⟩ := hcov
  have hsep : IsSepSet G {a, b} {v} := by
    refine ⟨Finset.singleton_nonempty v, ?_, ?_, ?_⟩
    · simp [hav.symm, hbv.symm]
    · have h4 := h3.1
      have hcard : ({v, a, b} : Finset (Fin n)).card ≤ 3 := by
        calc ({v, a, b} : Finset (Fin n)).card
            ≤ ({a, b} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
          _ = 3 := rfl
      have hne : (Finset.univ \ ({v} ∪ {a, b}) : Finset (Fin n)).card > 0 := by
        have hsub : ({v} ∪ {a, b} : Finset (Fin n)) = {v, a, b} := by ext x; simp; tauto
        rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      exact Finset.card_pos.mp hne
    · intro u hu w huw
      rw [Finset.mem_singleton] at hu; subst hu
      right
      rcases hnbr w huw with rfl | rfl <;> simp
  exact ((isThreeConn_iff_no_sepSet G).mp h3).2 a b {v} hsep

lemma connected_of_isThreeConn {n : ℕ} {G : SimpleGraph (Fin n)} (h3 : IsThreeConn G) :
    G.Connected := by
  have h4 := h3.1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · -- Pick a third vertex a ∉ {u, v}
    have hex_a : ∃ a : Fin n, a ≠ u ∧ a ≠ v := by
      have hcard : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have hpos : 0 < (Finset.univ \ ({u, v} : Finset (Fin n))).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have := (Finset.mem_sdiff.mp ha).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact ⟨a, this.1, this.2⟩
    rcases hex_a with ⟨a, hau, hav⟩
    obtain ⟨P, hPch, _, hPh, hPl, _, _⟩ := h3.2 a a u v hau.symm hau.symm hav.symm hav.symm
    have hreach : ∀ (l : List (Fin n)) (x y : Fin n),
        l.IsChain G.Adj → l.head? = some x → l.getLast? = some y → G.Reachable x y := by
      intro l
      induction l with
      | nil => intro _ _ _ hh; simp at hh
      | cons c t ih =>
        intro x y hc hh hl
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        cases t with
        | nil => simp at hl; subst hl; exact SimpleGraph.Reachable.refl _
        | cons d r =>
          rw [List.isChain_cons_cons] at hc
          have hl' : (d :: r).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
          exact hc.1.reachable.trans (ih d y hc.2 rfl hl')
    exact hreach P u v hPch hPh hPl

/-! #### 3A.2: Edge Contraction and Thomassen's Contractible Edge Lemma -/

/-- Index of `x` in `Fin n` after removing `y` via `y.succAbove`. -/
noncomputable def predOfNe {n : ℕ} {y x : Fin (n + 1)} (h : x ≠ y) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq h)

lemma succAbove_predOfNe {n : ℕ} {y x : Fin (n + 1)} (h : x ≠ y) :
    y.succAbove (predOfNe h) = x :=
  Classical.choose_spec (Fin.exists_succAbove_eq h)

/-- Edge contraction `G / xy` on `Fin n`, merging `y` into `x` (represented by `predOfNe hxy.ne`). -/
noncomputable def contractGraph {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    {x y : Fin (n + 1)} (hxy : G.Adj x y) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧
    (G.Adj (y.succAbove a) (y.succAbove b) ∨
     (a = predOfNe (G.ne_of_adj hxy) ∧ G.Adj y (y.succAbove b)) ∨
     (b = predOfNe (G.ne_of_adj hxy) ∧ G.Adj (y.succAbove a) y))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h1 | ⟨ha, h2⟩ | ⟨hb, h3⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨ha, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨hb, h3.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Thomassen's Contractible Edge Lemma (1981): every 3-connected graph on `n + 1 ≥ 5` vertices
has an edge `x ~ y` whose contraction `G / xy` is again 3-connected. -/
theorem exists_contractible_edge_of_threeConn {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h5 : 5 ≤ n + 1) (h3 : IsThreeConn G) :
    ∃ (x y : Fin (n + 1)) (hxy : G.Adj x y), IsThreeConn (contractGraph G hxy) := by
  by_contra hno
  push Not at hno
  -- For every edge x ~ y, there exists z ∉ {x, y} and a separating set C of G - {x, y, z}
  have hex_sep : ∀ (x y : Fin (n + 1)), G.Adj x y →
      ∃ (z : Fin (n + 1)) (C : Finset (Fin (n + 1))),
        z ≠ x ∧ z ≠ y ∧ IsSepSet G {x, y, z} C := by
    intro x y hxy
    have hnot3 := hno x y hxy
    rw [isThreeConn_iff_no_sepSet] at hnot3
    push Not at hnot3
    obtain ⟨a, b, S, hS⟩ := hnot3 (by omega)
    set x' := predOfNe (G.ne_of_adj hxy)
    have hx' : y.succAbove x' = x := succAbove_predOfNe (G.ne_of_adj hxy)
    by_cases hmem : x' = a ∨ x' = b
    · -- WLOG x' = a (swap a, b if needed)
      have hab_symm : ∃ c : Fin n, IsSepSet (contractGraph G hxy) {x', c} S := by
        rcases hmem with rfl | rfl
        · exact ⟨b, hS⟩
        · refine ⟨a, ?_⟩
          have heq : ({a, x'} : Finset (Fin n)) = {x', a} := by ext w; simp [or_comm]
          rwa [heq] at hS
      obtain ⟨c, hSc⟩ := hab_symm
      by_cases hcx : c = x'
      · -- Then {x, y} separates S.image y.succAbove in G, contradicting IsThreeConn G!
        subst hcx
        exfalso
        let C : Finset (Fin (n + 1)) := S.image y.succAbove
        have hC_sep : IsSepSet G {x, y} C := by
          rcases hSc with ⟨⟨s₀, hs₀⟩, hdisj, ⟨d₀, hd₀⟩, hbd⟩
          refine ⟨⟨y.succAbove s₀, Finset.mem_image_of_mem _ hs₀⟩, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_left]
            intro w hwC hwxy
            rcases Finset.mem_image.mp hwC with ⟨s, hsS, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwxy
            rcases hwxy with h1 | h2
            · have hsx : s = x' := y.succAbove_right_injective (h1.trans hx'.symm)
              exact Finset.disjoint_left.mp hdisj hsS (by simp [hsx])
            · exact y.succAbove_ne s h2
          · refine ⟨y.succAbove d₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
            have hdnot := (Finset.mem_sdiff.mp hd₀).2
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨s, hsS, heq⟩
              exact hdnot (Finset.mem_union_left _ (y.succAbove_right_injective heq ▸ hsS))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h2a | h2b
              · have hdx : d₀ = x' := y.succAbove_right_injective (h2a.trans hx'.symm)
                exact hdnot (Finset.mem_union_right _ (by simp [hdx]))
              · exact y.succAbove_ne d₀ h2b
          · intro u huC v huv
            rcases Finset.mem_image.mp huC with ⟨s, hsS, rfl⟩
            by_cases hvy : v = y
            · exact Or.inr (by simp [hvy])
            · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvy
              have hst_ne : s ≠ t := fun h => G.loopless.irrefl _ (h ▸ huv)
              have hadj : (contractGraph G hxy).Adj s t := ⟨hst_ne, Or.inl huv⟩
              rcases hbd s hsS t hadj with htS | htX
              · exact Or.inl (Finset.mem_image_of_mem _ htS)
              · simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at htX
                exact Or.inr (by simp [htX, hx'])
        exact ((isThreeConn_iff_no_sepSet G).mp h3).2 x y C hC_sep
      · -- c ≠ x': z = y.succAbove c gives IsSepSet G {x, y, z} (S.image y.succAbove)
        let z := y.succAbove c
        have hzx : z ≠ x := fun h => hcx (y.succAbove_right_injective (h.trans hx'.symm))
        have hzy : z ≠ y := y.succAbove_ne c
        let C : Finset (Fin (n + 1)) := S.image y.succAbove
        refine ⟨z, C, hzx, hzy, ?_⟩
        rcases hSc with ⟨⟨s₀, hs₀⟩, hdisj, ⟨d₀, hd₀⟩, hbd⟩
        refine ⟨⟨y.succAbove s₀, Finset.mem_image_of_mem _ hs₀⟩, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro w hwC hwA
          rcases Finset.mem_image.mp hwC with ⟨s, hsS, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
          rcases hwA with h1 | h2 | h3'
          · have hsx : s = x' := y.succAbove_right_injective (h1.trans hx'.symm)
            exact Finset.disjoint_left.mp hdisj hsS (by simp [hsx])
          · exact y.succAbove_ne s h2
          · have hsc : s = c := y.succAbove_right_injective h3'
            exact Finset.disjoint_left.mp hdisj hsS (by simp [hsc])
        · refine ⟨y.succAbove d₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
          have hdnot := (Finset.mem_sdiff.mp hd₀).2
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨s, hsS, heq⟩
            exact hdnot (Finset.mem_union_left _ (y.succAbove_right_injective heq ▸ hsS))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2a | h2b | h2c
            · have hdx : d₀ = x' := y.succAbove_right_injective (h2a.trans hx'.symm)
              exact hdnot (Finset.mem_union_right _ (by simp [hdx]))
            · exact y.succAbove_ne d₀ h2b
            · have hdc : d₀ = c := y.succAbove_right_injective h2c
              exact hdnot (Finset.mem_union_right _ (by simp [hdc]))
        · intro u huC v huv
          rcases Finset.mem_image.mp huC with ⟨s, hsS, rfl⟩
          by_cases hvy : v = y
          · exact Or.inr (by simp [hvy])
          · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvy
            have hst_ne : s ≠ t := fun h => G.loopless.irrefl _ (h ▸ huv)
            have hadj : (contractGraph G hxy).Adj s t := ⟨hst_ne, Or.inl huv⟩
            rcases hbd s hsS t hadj with htS | htA
            · exact Or.inl (Finset.mem_image_of_mem _ htS)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at htA
              rcases htA with rfl | rfl
              · exact Or.inr (by simp [hx'])
              · exact Or.inr (by simp [z])
    · -- x' ∉ {a, b}: lift S to G to contradict IsThreeConn G!
      push Not at hmem
      exfalso
      let C : Finset (Fin (n + 1)) :=
        if x' ∈ S then insert y (S.image y.succAbove) else S.image y.succAbove
      have hC_sep : IsSepSet G {y.succAbove a, y.succAbove b} C := by
        rcases hS with ⟨⟨s₀, hs₀⟩, hdisj, ⟨d₀, hd₀⟩, hbd⟩
        refine ⟨⟨y.succAbove s₀, by dsimp only [C]; split_ifs <;> simp [Finset.mem_image_of_mem _ hs₀]⟩, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro w hwC hwAB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwAB
          have hwy : w ≠ y := by rcases hwAB with rfl | rfl <;> exact y.succAbove_ne _
          have hwimg : w ∈ S.image y.succAbove := by
            dsimp only [C] at hwC; split_ifs at hwC
            · exact (Finset.mem_insert.mp hwC).resolve_left hwy
            · exact hwC
          rcases Finset.mem_image.mp hwimg with ⟨s, hsS, rfl⟩
          rcases hwAB with h1 | h2
          · exact Finset.disjoint_left.mp hdisj hsS (by simp [y.succAbove_right_injective h1])
          · exact Finset.disjoint_left.mp hdisj hsS (by simp [y.succAbove_right_injective h2])
        · refine ⟨y.succAbove d₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
          have hdnot := (Finset.mem_sdiff.mp hd₀).2
          rcases Finset.mem_union.mp hm with h1 | h2
          · have h1img : y.succAbove d₀ ∈ S.image y.succAbove := by
              dsimp only [C] at h1; split_ifs at h1
              · exact (Finset.mem_insert.mp h1).resolve_left (y.succAbove_ne d₀)
              · exact h1
            rcases Finset.mem_image.mp h1img with ⟨s, hsS, heq⟩
            exact hdnot (Finset.mem_union_left _ (y.succAbove_right_injective heq ▸ hsS))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2a | h2b
            · exact hdnot (Finset.mem_union_right _ (by simp [y.succAbove_right_injective h2a]))
            · exact hdnot (Finset.mem_union_right _ (by simp [y.succAbove_right_injective h2b]))
        · intro u huC v huv
          by_cases huy : u = y
          · rw [huy] at huC huv
            have hxS : x' ∈ S := by
              dsimp only [C] at huC; split_ifs at huC with hx'S
              · exact hx'S
              · rcases Finset.mem_image.mp huC with ⟨s, _, hs⟩; exact absurd hs (y.succAbove_ne s)
            have hvy : v ≠ y := (G.ne_of_adj huv).symm
            obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvy
            by_cases htx : t = x'
            · left; dsimp only [C]; rw [if_pos hxS]
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (htx ▸ hxS))
            · have hadj : (contractGraph G hxy).Adj x' t := ⟨Ne.symm htx, Or.inr (Or.inl ⟨rfl, huv⟩)⟩
              rcases hbd x' hxS t hadj with htS | htAB
              · left; dsimp only [C]; rw [if_pos hxS]
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htS)
              · right
                simp only [Finset.mem_insert, Finset.mem_singleton] at htAB ⊢
                rcases htAB with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
          · have huimg : u ∈ S.image y.succAbove := by
              dsimp only [C] at huC; split_ifs at huC
              · exact (Finset.mem_insert.mp huC).resolve_left huy
              · exact huC
            rcases Finset.mem_image.mp huimg with ⟨s, hsS, rfl⟩
            by_cases hvy : v = y
            · subst hvy
              by_cases hsx : s = x'
              · left; dsimp only [C]; rw [if_pos (hsx ▸ hsS)]; exact Finset.mem_insert_self _ _
              · have hadj : (contractGraph G hxy).Adj s x' := ⟨hsx, Or.inr (Or.inr ⟨rfl, huv⟩)⟩
                rcases hbd s hsS x' hadj with hxS | hxAB
                · left; dsimp only [C]; rw [if_pos hxS]; exact Finset.mem_insert_self _ _
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hxAB
                  exact absurd hxAB (not_or.mpr hmem)
            · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvy
              have hst : s ≠ t := fun h => G.loopless.irrefl _ (h ▸ huv)
              have hadj : (contractGraph G hxy).Adj s t := ⟨hst, Or.inl huv⟩
              rcases hbd s hsS t hadj with htS | htAB
              · left; dsimp only [C]; split_ifs <;> simp [Finset.mem_image_of_mem _ htS]
              · right
                simp only [Finset.mem_insert, Finset.mem_singleton] at htAB ⊢
                rcases htAB with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
      exact ((isThreeConn_iff_no_sepSet G).mp h3).2 (y.succAbove a) (y.succAbove b) C hC_sep
  -- Pick at least one edge of G (from deg ≥ 3) to guarantee existence of a separating quadruple
  have hex_quad : ∃ k : ℕ, ∃ (x y z : Fin (n + 1)) (C : Finset (Fin (n + 1))),
      G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧ IsSepSet G {x, y, z} C ∧ C.card = k := by
    have hdeg := three_le_deg_of_isThreeConn h3 ⟨0, by omega⟩
    have hpos : 0 < (Finset.univ.filter fun w : Fin (n + 1) => G.Adj ⟨0, by omega⟩ w).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have h0y : G.Adj ⟨0, by omega⟩ y := (Finset.mem_filter.mp hy).2
    obtain ⟨z, C, hzx, hzy, hC⟩ := hex_sep ⟨0, by omega⟩ y h0y
    exact ⟨C.card, ⟨0, by omega⟩, y, z, C, h0y, hzx, hzy, hC, rfl⟩
  -- Minimize C.card using Nat.find
  set kmin := Nat.find hex_quad
  obtain ⟨x, y, z, C, hxy, hzx, hzy, hC, hCcard⟩ := Nat.find_spec hex_quad
  -- Step 1: z must have a neighbor w ∈ C (otherwise {x, y} separates C)
  have hex_w : ∃ w ∈ C, G.Adj z w := by
    by_contra hnow; push Not at hnow
    have hC2 : IsSepSet G {x, y} C := by
      refine ⟨hC.1, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro u hu hm; exact Finset.disjoint_left.mp hC.2.1 hu (by simp at hm ⊢; tauto)
      · rcases hC.2.2.1 with ⟨d, hd⟩
        refine ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
        have hdnot := (Finset.mem_sdiff.mp hd).2
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hdnot (Finset.mem_union_left _ h1)
        · exact hdnot (Finset.mem_union_right _ (by simp at h2 ⊢; tauto))
      · intro u hu v huv
        rcases hC.2.2.2 u hu v huv with hvC | hv3
        · exact Or.inl hvC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
          rcases hv3 with rfl | rfl | rfl
          · exact Or.inr (by simp)
          · exact Or.inr (by simp)
          · exact absurd huv.symm (hnow u hu)
    exact ((isThreeConn_iff_no_sepSet G).mp h3).2 x y C hC2
  obtain ⟨w, hwC, hzw⟩ := hex_w
  -- Step 2: Apply hex_sep to the edge z ~ w
  obtain ⟨u, C₀, huz, huw, hC₀⟩ := hex_sep z w hzw
  -- Step 3: Since x ~ y, either {x, y} misses C₀ or {x, y} misses D₀ = univ \ (C₀ ∪ {z, w, u})
  have hchoice : ∃ C' : Finset (Fin (n + 1)), IsSepSet G {z, w, u} C' ∧ x ∉ C' ∧ y ∉ C' := by
    by_cases hx0 : x ∈ C₀
    · refine ⟨Finset.univ \ (C₀ ∪ {z, w, u}), isSepSet_compl hC₀, ?_, ?_⟩
      · intro hxD; exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_union_left _ hx0)
      · intro hyD
        rcases hC₀.2.2.2 x hx0 y hxy with hyC₀ | hyA
        · exact (Finset.mem_sdiff.mp hyD).2 (Finset.mem_union_left _ hyC₀)
        · exact (Finset.mem_sdiff.mp hyD).2 (Finset.mem_union_right _ hyA)
    · by_cases hy0 : y ∈ C₀
      · refine ⟨Finset.univ \ (C₀ ∪ {z, w, u}), isSepSet_compl hC₀, ?_, ?_⟩
        · intro hxD
          rcases hC₀.2.2.2 y hy0 x hxy.symm with hxC₀ | hxA
          · exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_union_left _ hxC₀)
          · exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_union_right _ hxA)
        · intro hyD; exact (Finset.mem_sdiff.mp hyD).2 (Finset.mem_union_left _ hy0)
      · exact ⟨C₀, hC₀, hx0, hy0⟩
  obtain ⟨C', hC', hxC', hyC'⟩ := hchoice
  -- Step 4: w must have a neighbor t ∈ C' (otherwise {z, u} separates C')
  have hex_t : ∃ t ∈ C', G.Adj w t := by
    by_contra hnot; push Not at hnot
    have hC'2 : IsSepSet G {z, u} C' := by
      refine ⟨hC'.1, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro a ha hm; exact Finset.disjoint_left.mp hC'.2.1 ha (by simp at hm ⊢; tauto)
      · rcases hC'.2.2.1 with ⟨d, hd⟩
        refine ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
        have hdnot := (Finset.mem_sdiff.mp hd).2
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hdnot (Finset.mem_union_left _ h1)
        · exact hdnot (Finset.mem_union_right _ (by simp at h2 ⊢; tauto))
      · intro a ha b hab
        rcases hC'.2.2.2 a ha b hab with hbC' | hb3
        · exact Or.inl hbC'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hb3
          rcases hb3 with rfl | rfl | rfl
          · exact Or.inr (by simp)
          · exact absurd hab.symm (hnot a ha)
          · exact Or.inr (by simp)
    exact ((isThreeConn_iff_no_sepSet G).mp h3).2 z u C' hC'2
  obtain ⟨t, htC', hwt⟩ := hex_t
  -- t ∈ C ∩ C', while w ∈ C \ (C ∩ C')
  have htC : t ∈ C := by
    rcases hC.2.2.2 w hwC t hwt with h | h
    · exact h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact absurd htC' hxC'
      · exact absurd htC' hyC'
      · exact absurd htC' (fun hz => Finset.disjoint_left.mp hC'.2.1 hz (by simp))
  have hw_not_C' : w ∉ C' := fun h => Finset.disjoint_left.mp hC'.2.1 h (by simp)
  have hlt_card : (C ∩ C').card < kmin := by
    change (C ∩ C').card < Nat.find hex_quad
    rw [← hCcard]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
    intro heq
    have : w ∈ C ∩ C' := heq.symm ▸ hwC
    exact hw_not_C' (Finset.mem_inter.mp this).2
  -- Show IsSepSet G {z, w, u} (C ∩ C')
  have hnew_sep : IsSepSet G {z, w, u} (C ∩ C') := by
    refine ⟨⟨t, Finset.mem_inter.mpr ⟨htC, htC'⟩⟩, ?_, ?_, ?_⟩
    · exact Finset.disjoint_of_subset_left Finset.inter_subset_right hC'.2.1
    · -- At least one of x, y is ≠ u, hence outside (C ∩ C') ∪ {z, w, u}
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hC.2.1 hwC (by simp [h])
      have hwy : w ≠ y := fun h => Finset.disjoint_left.mp hC.2.1 hwC (by simp [h])
      by_cases hxu : x = u
      · refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hyC' (Finset.mem_inter.mp h1).2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h2a | h2b | h2c
          · exact hzy h2a.symm
          · exact hwy h2b.symm
          · exact hxy_ne (hxu.trans h2c.symm)
      · refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hxC' (Finset.mem_inter.mp h1).2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h2a | h2b | h2c
          · exact hzx h2a.symm
          · exact hwx h2b.symm
          · exact hxu h2c
    · intro p hp q hpq
      obtain ⟨hpC, hpC'⟩ := Finset.mem_inter.mp hp
      rcases hC'.2.2.2 p hpC' q hpq with hqC' | hqA
      · left
        refine Finset.mem_inter.mpr ⟨?_, hqC'⟩
        rcases hC.2.2.2 p hpC q hpq with hqC | hq3
        · exact hqC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hq3
          rcases hq3 with rfl | rfl | rfl
          · exact absurd hqC' hxC'
          · exact absurd hqC' hyC'
          · exact absurd hqC' (fun hz => Finset.disjoint_left.mp hC'.2.1 hz (by simp))
      · exact Or.inr hqA
  exact Nat.find_min hex_quad hlt_card ⟨z, w, u, C ∩ C', hzw, huz, huw, hnew_sep, rfl⟩

/-! #### 3A.3: Lifting Kuratowski Subdivisions Across Edge Contraction -/

/-- Helper: lift a simple path in `contractGraph G hxy` avoiding `x'` into `G - {x, y}`. -/
private lemma lift_path_avoiding {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {x y : Fin (n + 1)} (hxy : G.Adj x y) :
    ∀ {l : List (Fin n)}, l.IsChain (contractGraph G hxy).Adj →
      predOfNe (G.ne_of_adj hxy) ∉ l →
      (l.map y.succAbove).IsChain G.Adj
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: t, hch, hnot => by
    rw [List.isChain_cons_cons] at hch
    rw [List.mem_cons, not_or] at hnot
    simp only [List.map_cons, List.isChain_cons_cons]
    refine ⟨?_, lift_path_avoiding hxy hch.2 hnot.2⟩
    rcases hch.1.2 with h1 | ⟨ha, _⟩ | ⟨hb, _⟩
    · exact h1
    · exact absurd ha.symm hnot.1
    · exact absurd hb.symm (not_or.mp (List.mem_cons.not.mp hnot.2)).1

/-- Helper: lift a simple path in `contractGraph G hxy` whose endpoints are not `x'`,
possibly passing through `x'` as a single internal vertex, into a simple path in `G`. -/
private lemma lift_path_internal {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {x y : Fin (n + 1)} (hxy : G.Adj x y)
    {l : List (Fin n)} {a b : Fin n}
    (hch : l.IsChain (contractGraph G hxy).Adj) (hnd : l.Nodup)
    (hh : l.head? = some a) (hl : l.getLast? = some b)
    (ha : a ≠ predOfNe (G.ne_of_adj hxy)) (hb : b ≠ predOfNe (G.ne_of_adj hxy)) :
    ∃ Q : List (Fin (n + 1)),
      Q.IsChain G.Adj ∧ Q.Nodup ∧
      Q.head? = some (y.succAbove a) ∧ Q.getLast? = some (y.succAbove b) ∧
      ∀ w ∈ Q.tail.dropLast,
        (∃ t ∈ l.tail.dropLast, t ≠ predOfNe (G.ne_of_adj hxy) ∧ y.succAbove t = w) ∨
        (predOfNe (G.ne_of_adj hxy) ∈ l.tail.dropLast ∧ (w = x ∨ w = y)) := by
  set x' := predOfNe (G.ne_of_adj hxy)
  have hx' : y.succAbove x' = x := succAbove_predOfNe (G.ne_of_adj hxy)
  by_cases hxmem : x' ∈ l
  · -- Split l = l₁ ++ x' :: l₂; since x' ≠ a, b, both l₁ and l₂ are nonempty!
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hxmem
    have hl₁_ne : l₁ ≠ [] := by
      intro h0; subst h0; simp at hh; exact ha hh.symm
    have hl₂_ne : l₂ ≠ [] := by
      intro h0; subst h0; simp at hl; exact hb hl.symm
    have hnd_app := List.nodup_append.mp hnd
    have hx_not_l₁ : x' ∉ l₁ := fun hm => (hnd_app.2.2 x' hm x' List.mem_cons_self) rfl
    have hx_not_l₂ : x' ∉ l₂ := (List.nodup_cons.mp hnd_app.2.1).1
    have hx_mid : x' ∈ (l₁ ++ x' :: l₂).tail.dropLast := by
      rcases mem_list_eq_head_or_last_or_mid hh hl (List.mem_append_right l₁ List.mem_cons_self) with h1 | h2 | h3
      · exact absurd h1.symm ha
      · exact absurd h2.symm hb
      · exact h3
    -- Extract last element u₁ of l₁ and first element u₂ of l₂
    set u₁ := l₁.getLast hl₁_ne
    cases hl₂ : l₂ with
    | nil => exact absurd hl₂ hl₂_ne
    | cons u₂ r₂ =>
      rw [hl₂] at hch hnd hh hl hnd_app hx_not_l₂ hx_mid
      have hl₁_split : l₁ = l₁.dropLast ++ [u₁] := (List.dropLast_append_getLast hl₁_ne).symm
      -- Adjacencies u₁ ~ x' and x' ~ u₂ in contractGraph
      have hch_mid : (u₁ :: x' :: u₂ :: r₂).IsChain (contractGraph G hxy).Adj := by
        have h1 : ((l₁.dropLast ++ [u₁]) ++ x' :: u₂ :: r₂).IsChain (contractGraph G hxy).Adj := by
          rwa [← hl₁_split]
        rw [List.append_assoc] at h1
        have h2 := h1.drop l₁.dropLast.length
        simpa [List.drop_left] using h2
      rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch_mid
      have hch_l₁ : l₁.IsChain (contractGraph G hxy).Adj := by
        have := hch.take l₁.length
        simpa [List.take_left] using this
      have hch_l₂ : (u₂ :: r₂).IsChain (contractGraph G hxy).Adj := hch_mid.2.2
      -- u₁ is adjacent to x or y in G; u₂ is adjacent to x or y in G
      have hu₁_xy : G.Adj (y.succAbove u₁) x ∨ G.Adj (y.succAbove u₁) y := by
        rcases hch_mid.1.2 with h1 | ⟨h2, _⟩ | ⟨_, h3⟩
        · exact Or.inl (hx' ▸ h1)
        · exact absurd (by dsimp only [x']; rw [← h2]; exact List.getLast_mem hl₁_ne) hx_not_l₁
        · exact Or.inr h3
      have hu₂_xy : G.Adj x (y.succAbove u₂) ∨ G.Adj y (y.succAbove u₂) := by
        rcases hch_mid.2.1.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
        · exact Or.inl (hx' ▸ h1)
        · exact Or.inr h2
        · exact absurd (by dsimp only [x']; rw [← h3]; exact List.mem_cons_self) hx_not_l₂
      -- Choose middle bridge mid ∈ {[x], [y], [x, y], [y, x]}
      have hbridge : ∃ (mid : List (Fin (n + 1))) (hmid_ne : mid ≠ []),
          mid.Nodup ∧ (∀ z ∈ mid, z = x ∨ z = y) ∧
          mid.IsChain G.Adj ∧
          G.Adj (y.succAbove u₁) (mid.head hmid_ne) ∧
          G.Adj (mid.getLast hmid_ne) (y.succAbove u₂) := by
        rcases hu₁_xy with h1x | h1y <;> rcases hu₂_xy with h2x | h2y
        · exact ⟨[x], by simp, List.nodup_singleton x, by simp, by simp, h1x, h2x⟩
        · exact ⟨[x, y], by simp, by simp [G.ne_of_adj hxy], by simp, by simp [hxy], h1x, h2y⟩
        · exact ⟨[y, x], by simp, by simp [(G.ne_of_adj hxy).symm], by simp, by simp [hxy.symm], h1y, h2x⟩
        · exact ⟨[y], by simp, List.nodup_singleton y, by simp, by simp, h1y, h2y⟩
      obtain ⟨mid, hmid_ne, hmid_nd, hmid_xy, hmid_ch, h1m, hm2⟩ := hbridge
      let Q := l₁.map y.succAbove ++ mid ++ (u₂ :: r₂).map y.succAbove
      have hnot_xy_map : ∀ (s : List (Fin n)), x' ∉ s → ∀ z ∈ mid, z ∉ s.map y.succAbove := by
        intro s hxs z hz hm
        rcases List.mem_map.mp hm with ⟨t, ht, rfl⟩
        rcases hmid_xy _ hz with hzx | hzy
        · exact hxs (y.succAbove_right_injective (hzx.trans hx'.symm) ▸ ht)
        · exact y.succAbove_ne t hzy
      have hch_app : ∀ (A B : List (Fin (n + 1))) (hA : A ≠ []) (hB : B ≠ []),
          A.IsChain G.Adj → B.IsChain G.Adj → G.Adj (A.getLast hA) (B.head hB) →
          (A ++ B).IsChain G.Adj := by
        intro A
        induction A with
        | nil => intro _ hA; exact absurd rfl hA
        | cons p t ihA =>
          intro B _ hB hcA hcB hadj
          cases t with
          | nil =>
            cases B with
            | nil => exact absurd rfl hB
            | cons q r =>
              simp only [List.getLast_singleton, List.head_cons] at hadj
              simpa [List.isChain_cons_cons] using ⟨hadj, hcB⟩
          | cons q r =>
            rw [List.isChain_cons_cons] at hcA
            have hadj' : G.Adj ((q :: r).getLast (List.cons_ne_nil q r)) (B.head hB) := by
              simpa [List.getLast_cons (List.cons_ne_nil q r)] using hadj
            simpa [List.cons_append, List.isChain_cons_cons] using
              ⟨hcA.1, ihA B (List.cons_ne_nil q r) hB hcA.2 hcB hadj'⟩
      have hQ_ch : Q.IsChain G.Adj := by
        have hA_ne : l₁.map y.succAbove ≠ [] := by simp [hl₁_ne]
        have hC_ne : (u₂ :: r₂).map y.succAbove ≠ [] := by simp
        have h12 : (l₁.map y.succAbove ++ mid).IsChain G.Adj := by
          refine hch_app _ _ hA_ne hmid_ne (lift_path_avoiding hxy hch_l₁ hx_not_l₁) hmid_ch ?_
          simpa [List.getLast_map, u₁] using h1m
        refine hch_app _ _ (List.append_ne_nil_of_right_ne_nil _ hmid_ne) hC_ne h12
          (lift_path_avoiding hxy hch_l₂ hx_not_l₂) ?_
        rw [List.getLast_append_of_ne_nil _ hmid_ne]
        simpa using hm2
      have hQ_nd : Q.Nodup := by
        have h1 : (l₁.map y.succAbove).Nodup := hnd_app.1.map y.succAbove_right_injective
        have h2 : ((u₂ :: r₂).map y.succAbove).Nodup := (List.nodup_cons.mp hnd_app.2.1).2.map y.succAbove_right_injective
        rw [List.nodup_append]
        refine ⟨List.nodup_append.mpr ⟨h1, hmid_nd, fun z hz1 w hw2 heq =>
            hnot_xy_map l₁ hx_not_l₁ w hw2 (heq ▸ hz1)⟩,
          h2, fun z hz1 w hw2 heq => ?_⟩
        subst heq
        rcases List.mem_append.mp hz1 with hzA | hzM
        · rcases List.mem_map.mp hzA with ⟨t₁, ht₁, rfl⟩
          rcases List.mem_map.mp hw2 with ⟨t₂, ht₂, heqt⟩
          have := y.succAbove_right_injective heqt
          exact hnd_app.2.2 t₁ ht₁ t₂ (List.mem_cons_of_mem _ ht₂) this.symm
        · exact hnot_xy_map (u₂ :: r₂) hx_not_l₂ z hzM hw2
      have hQ_head : Q.head? = some (y.succAbove a) := by
        have h1 : l₁.head? = some a := by
          cases hl₁ : l₁ with
          | nil => exact absurd hl₁ hl₁_ne
          | cons p t => rw [hl₁] at hh; simpa using hh
        simp only [Q, List.append_assoc, List.head?_append_of_ne_nil _ (by simp [hl₁_ne] : l₁.map y.succAbove ≠ []),
          List.head?_map, h1, Option.map_some]
      have hQ_last : Q.getLast? = some (y.succAbove b) := by
        have h2 : (u₂ :: r₂).getLast? = some b := by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x' (u₂ :: r₂)),
            List.getLast?_cons_cons] at hl
          exact hl
        simp only [Q, List.getLast?_append_of_ne_nil _ (by simp : (u₂ :: r₂).map y.succAbove ≠ []),
          List.getLast?_map, h2, Option.map_some]
      refine ⟨Q, hQ_ch, hQ_nd, hQ_head, hQ_last, fun w hw => ?_⟩
      have hwQ : w ∈ Q := List.mem_of_mem_tail (List.dropLast_subset _ hw)
      have hw_ne_head : w ≠ y.succAbove a := by
        intro heq; subst heq
        cases hQc : Q with
        | nil => simp [hQc] at hQ_head
        | cons p t =>
          rw [hQc] at hQ_head hQ_nd hw
          simp only [List.head?_cons, Option.some.injEq] at hQ_head
          subst hQ_head
          exact (List.nodup_cons.mp hQ_nd).1 (List.dropLast_subset _ hw)
      have hw_ne_last : w ≠ y.succAbove b := by
        intro heq; subst heq
        have hQne : Q ≠ [] := fun h => by simp [h] at hQ_head
        have hlast_eq : Q.getLast hQne = y.succAbove b := by
          have := List.getLast?_eq_some_getLast hQne; rw [hQ_last] at this; exact Option.some.inj this.symm
        have hsplit := List.dropLast_append_getLast hQne
        have hnd' : (Q.dropLast ++ [y.succAbove b]).Nodup := by rw [← hlast_eq, hsplit]; exact hQ_nd
        have hnot_dl : y.succAbove b ∉ Q.dropLast := by
          have := (List.nodup_append.mp hnd').2.2
          exact fun hm => this _ hm _ (List.mem_singleton_self _) rfl
        have hmem_dl : y.succAbove b ∈ Q.dropLast := by
          cases hQc : Q with
          | nil => exact absurd hQc hQne
          | cons p t =>
            rw [hQc] at hw
            cases ht : t with
            | nil => simp [ht] at hw
            | cons q r =>
              rw [ht] at hw
              simp only [List.tail_cons] at hw
              rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil q r)]
              exact List.mem_cons_of_mem _ hw
        exact hnot_dl hmem_dl
      simp only [Q, List.mem_append] at hwQ
      rcases hwQ with (hw1 | hwM) | hw2
      · rcases List.mem_map.mp hw1 with ⟨t, ht, rfl⟩
        have htl : t ∈ l₁ ++ x' :: u₂ :: r₂ := List.mem_append_left _ ht
        rcases mem_list_eq_head_or_last_or_mid hh hl htl with rfl | rfl | hmid
        · exact absurd rfl hw_ne_head
        · exact absurd rfl hw_ne_last
        · exact Or.inl ⟨t, hmid, fun h => hx_not_l₁ (h ▸ ht), rfl⟩
      · exact Or.inr ⟨hx_mid, hmid_xy w hwM⟩
      · rcases List.mem_map.mp hw2 with ⟨t, ht, rfl⟩
        have htl : t ∈ l₁ ++ x' :: u₂ :: r₂ := List.mem_append_right _ (List.mem_cons_of_mem _ ht)
        rcases mem_list_eq_head_or_last_or_mid hh hl htl with rfl | rfl | hmid
        · exact absurd rfl hw_ne_head
        · exact absurd rfl hw_ne_last
        · exact Or.inl ⟨t, hmid, fun h => hx_not_l₂ (h ▸ ht), rfl⟩
  · -- x' ∉ l: direct lift via y.succAbove
    refine ⟨l.map y.succAbove, lift_path_avoiding hxy hch hxmem,
      hnd.map y.succAbove_right_injective, by rw [List.head?_map, hh]; rfl,
      by rw [List.getLast?_map, hl]; rfl, fun w hw => ?_⟩
    have htd : (l.map y.succAbove).tail.dropLast = l.tail.dropLast.map y.succAbove := by
      cases l with
      | nil => rfl
      | cons _ t => exact List.map_dropLast.symm
    rw [htd, List.mem_map] at hw
    rcases hw with ⟨t, ht, rfl⟩
    exact Or.inl ⟨t, ht, fun h => hxmem (h ▸ List.mem_of_mem_tail (List.dropLast_subset _ ht)), rfl⟩

/-- Helper: lift a simple path in `contractGraph G hxy` starting at `x'` (and ending at `b ≠ x'`)
into a path starting at whichever of `{x, y}` is adjacent to the first step `w₁`! -/
private lemma lift_path_from_x' {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {x y : Fin (n + 1)} (hxy : G.Adj x y)
    {l : List (Fin n)} {b : Fin n}
    (hch : l.IsChain (contractGraph G hxy).Adj) (hnd : l.Nodup)
    (hh : l.head? = some (predOfNe (G.ne_of_adj hxy))) (hl : l.getLast? = some b)
    (hb : b ≠ predOfNe (G.ne_of_adj hxy)) :
    ∃ (z : Fin (n + 1)), (z = x ∨ z = y) ∧
      ∃ t : List (Fin n), l = predOfNe (G.ne_of_adj hxy) :: t ∧ t ≠ [] ∧
        (z :: t.map y.succAbove).IsChain G.Adj ∧ (z :: t.map y.succAbove).Nodup ∧
        (z :: t.map y.succAbove).head? = some z ∧
        (z :: t.map y.succAbove).getLast? = some (y.succAbove b) ∧
        (z :: t.map y.succAbove).tail.dropLast = l.tail.dropLast.map y.succAbove ∧
        predOfNe (G.ne_of_adj hxy) ∉ t := by
  set x' := predOfNe (G.ne_of_adj hxy)
  have hx' : y.succAbove x' = x := succAbove_predOfNe (G.ne_of_adj hxy)
  cases l with
  | nil => simp at hh
  | cons u t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil => simp at hl; exact absurd hl.symm hb
    | cons w r =>
      rw [List.isChain_cons_cons] at hch
      have hnd_cons := List.nodup_cons.mp hnd
      have hx_not_t : x' ∉ w :: r := hnd_cons.1
      have hzw : G.Adj x (y.succAbove w) ∨ G.Adj y (y.succAbove w) := by
        rcases hch.1.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
        · exact Or.inl (hx' ▸ h1)
        · exact Or.inr h2
        · exact absurd h3 (fun h => hx_not_t (h ▸ List.mem_cons_self))
      have hch_t : ((w :: r).map y.succAbove).IsChain G.Adj := lift_path_avoiding hxy hch.2 hx_not_t
      have hnd_t : ((w :: r).map y.succAbove).Nodup := hnd_cons.2.map y.succAbove_right_injective
      have hl' : (w :: r).getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
      have htail_eq : ∀ z : Fin (n + 1),
          (z :: (w :: r).map y.succAbove).tail.dropLast = (x' :: w :: r).tail.dropLast.map y.succAbove := by
        intro z; simp [List.map_dropLast]
      have hnot_map : ∀ z : Fin (n + 1), z = x ∨ z = y → z ∉ (w :: r).map y.succAbove := by
        intro z hzy hm
        rcases List.mem_map.mp hm with ⟨s, hs, heq⟩
        rcases hzy with hzx | hzy'
        · rw [hzx] at heq
          exact hx_not_t (by have h := y.succAbove_right_injective (heq.trans hx'.symm); rwa [← h])
        · rw [hzy'] at heq
          exact y.succAbove_ne s heq
      rcases hzw with hxw | hyw
      · refine ⟨x, Or.inl rfl, w :: r, rfl, List.cons_ne_nil _ _, ?_, ?_, rfl, ?_, htail_eq x, hx_not_t⟩
        · simpa [List.map_cons, List.isChain_cons_cons] using ⟨hxw, hch_t⟩
        · exact List.nodup_cons.mpr ⟨hnot_map x (Or.inl rfl), hnd_t⟩
        · rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map, hl']; rfl
      · refine ⟨y, Or.inr rfl, w :: r, rfl, List.cons_ne_nil _ _, ?_, ?_, rfl, ?_, htail_eq y, hx_not_t⟩
        · simpa [List.map_cons, List.isChain_cons_cons] using ⟨hyw, hch_t⟩
        · exact List.nodup_cons.mpr ⟨hnot_map y (Or.inr rfl), hnd_t⟩
        · rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map, hl']; rfl

/-- Helper: reverse a simple chain in a symmetric graph. -/
private lemma isChain_reverse {α : Type*} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.IsChain R → l.reverse.IsChain R
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have hrev := isChain_reverse hsym hc.2
    have hlast : (b :: t).reverse.getLast (by simp) = b := by simp
    have happ : ∀ (A : List α) (hA : A ≠ []), A.IsChain R → R (A.getLast hA) a → (A ++ [a]).IsChain R := by
      intro A
      induction A with
      | nil => intro hA; exact absurd rfl hA
      | cons p s ihA =>
        intro _ hcA hadj
        cases s with
        | nil => simp at hadj; simp [hadj]
        | cons q r =>
          rw [List.isChain_cons_cons] at hcA
          have hadj' : R ((q :: r).getLast (List.cons_ne_nil q r)) a := by
            simpa [List.getLast_cons (List.cons_ne_nil q r)] using hadj
          simpa [List.cons_append, List.isChain_cons_cons] using ⟨hcA.1, ihA (List.cons_ne_nil q r) hcA.2 hadj'⟩
    simpa [List.reverse_cons] using happ (b :: t).reverse (by simp) hrev (by rw [hlast]; exact hsym a b hc.1)

private lemma tail_dropLast_reverse {α : Type*} (l : List α) :
    l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
  cases l with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b r =>
      have h1 : (a :: b :: r).reverse = (b :: r).reverse ++ [a] := List.reverse_cons
      rw [h1]
      have hne : (b :: r).reverse ≠ [] := by simp
      have htail : ((b :: r).reverse ++ [a]).tail = (b :: r).reverse.tail ++ [a] := by
        cases hrev : (b :: r).reverse with
        | nil => exact absurd hrev hne
        | cons _ _ => rfl
      rw [htail, List.dropLast_append_of_ne_nil (List.cons_ne_nil a [])]
      simp only [List.dropLast_singleton, List.append_nil, List.tail_cons]
      have hrev_dl : (b :: r).dropLast.reverse = (b :: r).reverse.tail := by
        have hsplit := List.dropLast_append_getLast (List.cons_ne_nil b r)
        conv_rhs => rw [← hsplit]
        simp
      exact hrev_dl.symm

/-- Explicit edge enumeration for `K₃,₃`. -/
private lemma edge_K33_cases {i j : Fin 6} (hij : i < j) (hadj : K33.Adj i j) :
    (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 0 ∧ j = 5) ∨
    (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨
    (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) := by
  have h1 : i.val < 3 ∧ 3 ≤ j.val := by
    rcases hadj with h | ⟨h1, h2⟩
    · exact h
    · have : i.val < j.val := hij; omega
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    have := h1.1; rcases i with ⟨iv, _⟩
    match iv with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
    | n + 3 => omega
  have hj : j = 3 ∨ j = 4 ∨ j = 5 := by
    have := h1.2; rcases j with ⟨jv, hjlt⟩
    match jv with
    | 0 | 1 | 2 => omega
    | 3 => exact Or.inl rfl
    | 4 => exact Or.inr (Or.inl rfl)
    | 5 => exact Or.inr (Or.inr rfl)
    | n + 6 => omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> tauto

/-- Lifting Kuratowski subdivisions across edge contraction:
`HasKuratowski (G / xy) → HasKuratowski G`.
(`K₃,₃` lifts directly to `K₃,₃`; `K₅` lifts either to `K₅` or, in the balanced 2+2 split, to `K₃,₃`.) -/
theorem hasKuratowski_of_contract {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {x y : Fin (n + 1)} (hxy : G.Adj x y)
    (hK : HasKuratowski (contractGraph G hxy)) : HasKuratowski G := by
  set x' := predOfNe (G.ne_of_adj hxy)
  have hx' : y.succAbove x' = x := succAbove_predOfNe (G.ne_of_adj hxy)
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  -- Helper for lifting any H when x' ∉ range φ (both K5 and K33!)
  have hlift_not_branch : ∀ {m : ℕ} {H : SimpleGraph (Fin m)}
      (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
      (∀ e : Edge H, (P e).IsChain (contractGraph G hxy).Adj ∧ (P e).Nodup ∧
        (P e).head? = some (φ e.val.1) ∧ (P e).getLast? = some (φ e.val.2)) →
      (∀ e : Edge H, ∀ v ∈ (P e).tail.dropLast, v ∉ Set.range φ) →
      (∀ e₁ e₂ : Edge H, e₁ ≠ e₂ →
        Disjoint ((P e₁).tail.dropLast.toFinset) ((P e₂).tail.dropLast.toFinset)) →
      x' ∉ Set.range φ → IsSubdiv H G := by
    intro m H φ P hP hmid_out hmid_disj hx_not_phi
    have hlift_e : ∀ e : Edge H, ∃ Q : List (Fin (n + 1)),
        Q.IsChain G.Adj ∧ Q.Nodup ∧
        Q.head? = some (y.succAbove (φ e.val.1)) ∧ Q.getLast? = some (y.succAbove (φ e.val.2)) ∧
        ∀ w ∈ Q.tail.dropLast,
          (∃ t ∈ (P e).tail.dropLast, t ≠ x' ∧ y.succAbove t = w) ∨
          (x' ∈ (P e).tail.dropLast ∧ (w = x ∨ w = y)) := fun e =>
      lift_path_internal hxy (hP e).1 (hP e).2.1 (hP e).2.2.1 (hP e).2.2.2
        (fun h => hx_not_phi ⟨e.val.1, h⟩) (fun h => hx_not_phi ⟨e.val.2, h⟩)
    choose Q hQ_ch hQ_nd hQ_h hQ_l hQ_mid using hlift_e
    let φG : Fin m ↪ Fin (n + 1) := φ.trans ⟨y.succAbove, y.succAbove_right_injective⟩
    refine ⟨φG, Q, fun e => ⟨hQ_ch e, hQ_nd e, hQ_h e, hQ_l e⟩, ?_, ?_⟩
    · intro e w hw ⟨a, ha⟩
      rcases hQ_mid e w hw with ⟨t, ht, _, htw⟩ | ⟨_, hwx | hwy⟩
      · exact hmid_out e t ht ⟨a, y.succAbove_right_injective (ha.trans htw.symm)⟩
      · exact hx_not_phi ⟨a, y.succAbove_right_injective (ha.trans (hwx.trans hx'.symm))⟩
      · exact y.succAbove_ne (φ a) (ha.trans hwy)
    · intro e₁ e₂ hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases hQ_mid e₁ w (List.mem_toFinset.mp hw1) with ⟨t₁, ht₁, ht₁ne, rfl⟩ | ⟨hx1, hwxy⟩
      · rcases hQ_mid e₂ (y.succAbove t₁) (List.mem_toFinset.mp hw2) with ⟨t₂, ht₂, _, ht2⟩ | ⟨_, h1 | h2⟩
        · have heq := y.succAbove_right_injective ht2
          exact Finset.disjoint_left.mp (hmid_disj e₁ e₂ hne)
            (List.mem_toFinset.mpr ht₁) (List.mem_toFinset.mpr (heq ▸ ht₂))
        · exact ht₁ne (y.succAbove_right_injective (h1.trans hx'.symm))
        · exact y.succAbove_ne t₁ h2
      · rcases hQ_mid e₂ w (List.mem_toFinset.mp hw2) with ⟨t₂, _, ht₂ne, rfl⟩ | ⟨hx2, _⟩
        · rcases hwxy with h1 | h2
          · exact ht₂ne (y.succAbove_right_injective (h1.trans hx'.symm))
          · exact y.succAbove_ne t₂ h2
        · exact Finset.disjoint_left.mp (hmid_disj e₁ e₂ hne)
            (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hx2)
  -- Helper: given a subdivision of H where x' = φ c₀, extract for each neighbor b of c₀ in H
  -- an oriented path from some z_b ∈ {x, y} to y.succAbove (φ b), with internal vertices in P (mkEdge _).tail.dropLast.map y.succAbove!
  have hbranch_lift : ∀ {m : ℕ} {H : SimpleGraph (Fin m)}
      (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
      (∀ e : Edge H, (P e).IsChain (contractGraph G hxy).Adj ∧ (P e).Nodup ∧
        (P e).head? = some (φ e.val.1) ∧ (P e).getLast? = some (φ e.val.2)) →
      (∀ e : Edge H, ∀ v ∈ (P e).tail.dropLast, v ∉ Set.range φ) →
      ∀ (c₀ : Fin m), φ c₀ = x' →
      ∀ (b : Fin m) (hb : H.Adj c₀ b),
        ∃ (z : Fin (n + 1)) (Q : List (Fin (n + 1))),
          (z = x ∨ z = y) ∧ Q.IsChain G.Adj ∧ Q.Nodup ∧
          Q.head? = some z ∧ Q.getLast? = some (y.succAbove (φ b)) ∧
          Q.tail.dropLast.toFinset = ((P (mkEdge hb)).tail.dropLast.map y.succAbove).toFinset ∧
          ∀ w ∈ Q.tail, w ≠ x ∧ w ≠ y := by
    intro m H φ P hP _ c₀ hc₀ b hb
    let e := mkEdge hb
    have hcb : c₀ ≠ b := H.ne_of_adj hb
    have hfb_ne : φ b ≠ x' := fun h => hcb (φ.injective (hc₀.trans h.symm))
    by_cases hlt : c₀ < b
    · have he1 : e.val.1 = c₀ := by simp [e, mkEdge, hlt]
      have he2 : e.val.2 = b := by simp [e, mkEdge, hlt]
      have hh : (P e).head? = some x' := by rw [(hP e).2.2.1, he1, hc₀]
      have hl : (P e).getLast? = some (φ b) := by rw [(hP e).2.2.2, he2]
      obtain ⟨z, hzy, t, hlt_eq, _, hQc, hQnd, hQh, hQl, hQtd, hx_not_t⟩ :=
        lift_path_from_x' hxy (hP e).1 (hP e).2.1 hh hl hfb_ne
      refine ⟨z, z :: t.map y.succAbove, hzy, hQc, hQnd, hQh, hQl, by rw [hQtd], ?_⟩
      intro w hw
      simp only [List.tail_cons, List.mem_map] at hw
      rcases hw with ⟨s, hs, rfl⟩
      exact ⟨fun h => hx_not_t (by have heq : s = x' := y.succAbove_right_injective (h.trans hx'.symm); change x' ∈ t; rwa [← heq]), y.succAbove_ne s⟩
    · have he1 : e.val.1 = b := by simp [e, mkEdge, hlt]
      have he2 : e.val.2 = c₀ := by simp [e, mkEdge, hlt]
      -- Reverse P e so it starts at x' and ends at φ b
      let lrev := (P e).reverse
      have hch_rev : lrev.IsChain (contractGraph G hxy).Adj :=
        isChain_reverse (fun _ _ h => h.symm) (hP e).1
      have hnd_rev : lrev.Nodup := List.nodup_reverse.mpr (hP e).2.1
      have hh_rev : lrev.head? = some x' := by
        rw [List.head?_reverse, (hP e).2.2.2, he2, hc₀]
      have hl_rev : lrev.getLast? = some (φ b) := by
        rw [List.getLast?_reverse, (hP e).2.2.1, he1]
      obtain ⟨z, hzy, t, _, _, hQc, hQnd, hQh, hQl, hQtd, hx_not_t⟩ :=
        lift_path_from_x' hxy hch_rev hnd_rev hh_rev hl_rev hfb_ne
      refine ⟨z, z :: t.map y.succAbove, hzy, hQc, hQnd, hQh, hQl, ?_, ?_⟩
      · rw [hQtd]
        dsimp only [lrev, e]
        rw [tail_dropLast_reverse, List.map_reverse, List.toFinset_reverse]
      · intro w hw
        simp only [List.tail_cons, List.mem_map] at hw
        rcases hw with ⟨s, hs, rfl⟩
        exact ⟨fun h => hx_not_t (by have heq : s = x' := y.succAbove_right_injective (h.trans hx'.symm); change x' ∈ t; rwa [← heq]), y.succAbove_ne s⟩
  -- Helper: prepend the other vertex of {x, y} to a branch path starting at z ∈ {x, y}
  have hprepend_other : ∀ {z w_end : Fin (n + 1)} {Q : List (Fin (n + 1))},
      (z = x ∨ z = y) → Q.IsChain G.Adj → Q.Nodup →
      Q.head? = some z → Q.getLast? = some w_end →
      (∀ w ∈ Q.tail, w ≠ x ∧ w ≠ y) →
      ∀ (base : Fin (n + 1)), (base = x ∨ base = y) →
        ∃ Q' : List (Fin (n + 1)),
          Q'.IsChain G.Adj ∧ Q'.Nodup ∧ Q'.head? = some base ∧ Q'.getLast? = some w_end ∧
          (∀ w ∈ Q'.tail.dropLast, w ∈ Q.tail.dropLast ∨ (z ≠ base ∧ w = z)) := by
    intro z w_end Q hzy hQc hQnd hQh hQl hQtail base hbase
    by_cases hzb : z = base
    · subst hzb
      exact ⟨Q, hQc, hQnd, hQh, hQl, fun w hw => Or.inl hw⟩
    · have hbase_adj : G.Adj base z := by
        rcases hzy with rfl | rfl <;> rcases hbase with rfl | rfl
        · exact absurd rfl hzb
        · exact hxy.symm
        · exact hxy
        · exact absurd rfl hzb
      cases hQeq : Q with
      | nil => simp [hQeq] at hQh
      | cons q₀ qt =>
        rw [hQeq] at hQc hQnd hQh hQl hQtail
        simp only [List.head?_cons, Option.some.injEq] at hQh
        subst q₀
        have hbase_not_Q : base ∉ z :: qt := by
          simp only [List.mem_cons, not_or]
          refine ⟨Ne.symm hzb, fun hm => ?_⟩
          have := hQtail base hm
          rcases hbase with rfl | rfl
          · exact this.1 rfl
          · exact this.2 rfl
        refine ⟨base :: z :: qt, List.isChain_cons_cons.mpr ⟨hbase_adj, hQc⟩,
          List.nodup_cons.mpr ⟨hbase_not_Q, hQnd⟩, rfl, ?_, ?_⟩
        · simpa [List.getLast?_cons_cons] using hQl
        · intro w hw
          simp only [List.tail_cons] at hw ⊢
          cases hqt : qt with
          | nil => simp [hqt] at hw
          | cons q₁ qr =>
            rw [hqt] at hw
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil q₁ qr)] at hw
            rcases List.mem_cons.mp hw with rfl | hrest
            · exact Or.inr ⟨hzb, rfl⟩
            · exact Or.inl hrest
  -- Helper: if for some H ∈ {K5, K33} with x' = φ c₀, AT MOST ONE neighbor b of c₀ has z_b ≠ base
  -- (where base ∈ {x, y}), then IsSubdiv H G directly!
  have hlift_one_side : ∀ {m : ℕ} {H : SimpleGraph (Fin m)}
      (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
      (∀ e : Edge H, (P e).IsChain (contractGraph G hxy).Adj ∧ (P e).Nodup ∧
        (P e).head? = some (φ e.val.1) ∧ (P e).getLast? = some (φ e.val.2)) →
      (∀ e : Edge H, ∀ v ∈ (P e).tail.dropLast, v ∉ Set.range φ) →
      (∀ e₁ e₂ : Edge H, e₁ ≠ e₂ →
        Disjoint ((P e₁).tail.dropLast.toFinset) ((P e₂).tail.dropLast.toFinset)) →
      ∀ (c₀ : Fin m), φ c₀ = x' →
      ∀ (z : (b : Fin m) → H.Adj c₀ b → Fin (n + 1))
        (Qbr : (b : Fin m) → H.Adj c₀ b → List (Fin (n + 1))),
      (∀ b hb, (z b hb = x ∨ z b hb = y) ∧ (Qbr b hb).IsChain G.Adj ∧ (Qbr b hb).Nodup ∧
        (Qbr b hb).head? = some (z b hb) ∧ (Qbr b hb).getLast? = some (y.succAbove (φ b)) ∧
        (Qbr b hb).tail.dropLast.toFinset = ((P (mkEdge hb)).tail.dropLast.map y.succAbove).toFinset ∧
        ∀ w ∈ (Qbr b hb).tail, w ≠ x ∧ w ≠ y) →
      ∀ (base : Fin (n + 1)), (base = x ∨ base = y) →
      (∀ b₁ hb₁ b₂ hb₂, z b₁ hb₁ ≠ base → z b₂ hb₂ ≠ base → b₁ = b₂) →
      IsSubdiv H G := by
    intro m H φ P hP hmid_out hmid_disj c₀ hc₀ z Qbr hQbr base hbase huniq_other
    let φG : Fin m ↪ Fin (n + 1) :=
      ⟨fun a => if a = c₀ then base else y.succAbove (φ a), fun a₁ a₂ heq => by
        by_cases h1 : a₁ = c₀ <;> by_cases h2 : a₂ = c₀
        · exact h1.trans h2.symm
        · simp only [if_pos h1, if_neg h2] at heq
          exfalso
          rcases hbase with hbx | hby
          · rw [hbx] at heq
            exact h2 (φ.injective ((y.succAbove_right_injective (heq.symm.trans hx'.symm)).trans hc₀.symm))
          · rw [hby] at heq
            exact y.succAbove_ne (φ a₂) heq.symm
        · simp only [if_neg h1, if_pos h2] at heq
          exfalso
          rcases hbase with hbx | hby
          · rw [hbx] at heq
            exact h1 (φ.injective ((y.succAbove_right_injective (heq.trans hx'.symm)).trans hc₀.symm))
          · rw [hby] at heq
            exact y.succAbove_ne (φ a₁) heq
        · simp only [if_neg h1, if_neg h2] at heq
          exact φ.injective (y.succAbove_right_injective heq)⟩
    -- Build path PG e for every e : Edge H
    have hφG : ∀ a : Fin m, φG a = if a = c₀ then base else y.succAbove (φ a) := fun _ => rfl
    have hPG : ∀ e : Edge H, ∃ Q : List (Fin (n + 1)),
        Q.IsChain G.Adj ∧ Q.Nodup ∧ Q.head? = some (φG e.val.1) ∧ Q.getLast? = some (φG e.val.2) ∧
        ∀ w ∈ Q.tail.dropLast,
          (∃ t ∈ (P e).tail.dropLast, y.succAbove t = w) ∨
          (∃ (b : Fin m) (hb : H.Adj c₀ b), e = mkEdge hb ∧ z b hb ≠ base ∧ w = z b hb) := by
      intro e
      by_cases h1 : e.val.1 = c₀
      · have hb : H.Adj c₀ e.val.2 := h1 ▸ e.2.2
        have heq_e : e = mkEdge hb := by
          apply Subtype.ext; unfold mkEdge
          have hlt : c₀ < e.val.2 := h1 ▸ e.2.1
          rw [dif_pos hlt]; exact Prod.ext h1 rfl
        have h2ne : e.val.2 ≠ c₀ := (h1 ▸ e.2.1).ne'
        obtain ⟨Q', hQ'c, hQ'nd, hQ'h, hQ'l, hQ'mid⟩ :=
          hprepend_other (hQbr _ hb).1 (hQbr _ hb).2.1 (hQbr _ hb).2.2.1
            (hQbr _ hb).2.2.2.1 (hQbr _ hb).2.2.2.2.1 (hQbr _ hb).2.2.2.2.2.2 base hbase
        refine ⟨Q', hQ'c, hQ'nd, by rw [hφG, if_pos h1, hQ'h],
          by rw [hφG, if_neg h2ne, hQ'l], fun w hw => ?_⟩
        rcases hQ'mid w hw with hw0 | ⟨hne, rfl⟩
        · left
          have hmem : w ∈ ((P (mkEdge hb)).tail.dropLast.map y.succAbove).toFinset := by
            rw [← (hQbr _ hb).2.2.2.2.2.1]; exact List.mem_toFinset.mpr hw0
          rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨t, ht, rfl⟩
          exact ⟨t, heq_e ▸ ht, rfl⟩
        · exact Or.inr ⟨e.val.2, hb, heq_e, hne, rfl⟩
      · by_cases h2 : e.val.2 = c₀
        · have hb : H.Adj c₀ e.val.1 := (h2 ▸ e.2.2).symm
          have heq_e : e = mkEdge hb := by
            apply Subtype.ext; unfold mkEdge
            have hgt : ¬ c₀ < e.val.1 := not_lt_of_gt (h2 ▸ e.2.1)
            rw [dif_neg hgt]; exact Prod.ext rfl h2
          obtain ⟨Q', hQ'c, hQ'nd, hQ'h, hQ'l, hQ'mid⟩ :=
            hprepend_other (hQbr _ hb).1 (hQbr _ hb).2.1 (hQbr _ hb).2.2.1
              (hQbr _ hb).2.2.2.1 (hQbr _ hb).2.2.2.2.1 (hQbr _ hb).2.2.2.2.2.2 base hbase
          refine ⟨Q'.reverse, isChain_reverse (fun _ _ h => h.symm) hQ'c,
            List.nodup_reverse.mpr hQ'nd,
            by rw [List.head?_reverse, hQ'l, hφG, if_neg h1],
            by rw [List.getLast?_reverse, hQ'h, hφG, if_pos h2], fun w hw => ?_⟩
          rw [tail_dropLast_reverse, List.mem_reverse] at hw
          rcases hQ'mid w hw with hw0 | ⟨hne, rfl⟩
          · left
            have hmem : w ∈ ((P (mkEdge hb)).tail.dropLast.map y.succAbove).toFinset := by
              rw [← (hQbr _ hb).2.2.2.2.2.1]; exact List.mem_toFinset.mpr hw0
            rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨t, ht, rfl⟩
            exact ⟨t, heq_e ▸ ht, rfl⟩
          · exact Or.inr ⟨e.val.1, hb, heq_e, hne, rfl⟩
        · -- Neither endpoint is c₀, so x' ∉ P e!
          have hx_not_Pe : x' ∉ P e := by
            intro hm
            rcases mem_list_eq_head_or_last_or_mid (hP e).2.2.1 (hP e).2.2.2 hm with ha | hb | hmid
            · exact h1 (φ.injective (ha.symm.trans hc₀.symm))
            · exact h2 (φ.injective (hb.symm.trans hc₀.symm))
            · exact hmid_out e x' hmid ⟨c₀, hc₀⟩
          refine ⟨(P e).map y.succAbove, lift_path_avoiding hxy (hP e).1 hx_not_Pe,
            (hP e).2.1.map y.succAbove_right_injective,
            by rw [List.head?_map, (hP e).2.2.1, hφG, if_neg h1]; rfl,
            by rw [List.getLast?_map, (hP e).2.2.2, hφG, if_neg h2]; rfl, fun w hw => ?_⟩
          have htd : ((P e).map y.succAbove).tail.dropLast = (P e).tail.dropLast.map y.succAbove := by
            cases P e with | nil => rfl | cons _ t => exact List.map_dropLast.symm
          rw [htd, List.mem_map] at hw
          rcases hw with ⟨t, ht, rfl⟩
          exact Or.inl ⟨t, ht, rfl⟩
    choose PG hPG_ch hPG_nd hPG_h hPG_l hPG_mid using hPG
    refine ⟨φG, PG, fun e => ⟨hPG_ch e, hPG_nd e, hPG_h e, hPG_l e⟩, ?_, ?_⟩
    · intro e w hw ⟨a, ha⟩
      rcases hPG_mid e w hw with ⟨t, ht, rfl⟩ | ⟨b, hb, _, hne, rfl⟩
      · by_cases hac : a = c₀
        · rw [hφG, if_pos hac] at ha
          rcases hbase with hbx | hby
          · rw [hbx] at ha
            exact hmid_out e t ht ⟨c₀, hc₀.trans (y.succAbove_right_injective (ha.symm.trans hx'.symm)).symm⟩
          · rw [hby] at ha
            exact y.succAbove_ne t ha.symm
        · rw [hφG, if_neg hac] at ha
          exact hmid_out e t ht ⟨a, y.succAbove_right_injective ha⟩
      · by_cases hac : a = c₀
        · rw [hφG, if_pos hac] at ha
          exact hne ha.symm
        · rw [hφG, if_neg hac] at ha
          rcases (hQbr b hb).1 with hzx | hzy
          · exact hac (φ.injective ((y.succAbove_right_injective (ha.trans (hzx.trans hx'.symm))).trans hc₀.symm))
          · exact y.succAbove_ne (φ a) (ha.trans hzy)
    · intro e₁ e₂ hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases hPG_mid e₁ w (List.mem_toFinset.mp hw1) with ⟨t₁, ht₁, rfl⟩ | ⟨b₁, hb₁, he₁, hne1, rfl⟩
      · rcases hPG_mid e₂ (y.succAbove t₁) (List.mem_toFinset.mp hw2) with ⟨t₂, ht₂, ht2⟩ | ⟨b₂, hb₂, _, _, hEq⟩
        · exact Finset.disjoint_left.mp (hmid_disj e₁ e₂ hne)
            (List.mem_toFinset.mpr ht₁) (List.mem_toFinset.mpr (y.succAbove_right_injective ht2 ▸ ht₂))
        · rcases (hQbr b₂ hb₂).1 with hzx | hzy
          · exact hmid_out e₁ t₁ ht₁ ⟨c₀, hc₀.trans (y.succAbove_right_injective (hEq.trans (hzx.trans hx'.symm))).symm⟩
          · exact y.succAbove_ne t₁ (hEq.trans hzy)
      · rcases hPG_mid e₂ (z b₁ hb₁) (List.mem_toFinset.mp hw2) with ⟨t₂, ht₂, ht2⟩ | ⟨b₂, hb₂, he₂, hne2, _⟩
        · rcases (hQbr b₁ hb₁).1 with hzx | hzy
          · exact hmid_out e₂ t₂ ht₂ ⟨c₀, hc₀.trans (y.succAbove_right_injective (ht2.trans (hzx.trans hx'.symm))).symm⟩
          · exact y.succAbove_ne t₂ (ht2.trans hzy)
        · have hb_eq : b₁ = b₂ := huniq_other b₁ hb₁ b₂ hb₂ hne1 hne2
          subst hb_eq
          exact hne (he₁.trans he₂.symm)
  -- Now split on K5 vs K33!
  rcases hK with ⟨φ, P, hP, hmid_out, hmid_disj⟩ | ⟨φ, P, hP, hmid_out, hmid_disj⟩
  · -- Case A: IsSubdiv K5 (contractGraph G hxy)
    by_cases hxphi : x' ∈ Set.range φ
    · rcases hxphi with ⟨c₀, hc₀⟩
      have hbr := hbranch_lift φ P hP hmid_out c₀ hc₀
      choose z Qbr hQbr using hbr
      -- Count how many of the 4 neighbors of c₀ in K5 attach to x vs y
      let N4 : Finset (Fin 5) := Finset.univ.erase c₀
      let Sx : Finset (Fin 5) := N4.filter fun b => if hb : K5.Adj c₀ b then z b hb = x else False
      let Sy : Finset (Fin 5) := N4.filter fun b => if hb : K5.Adj c₀ b then z b hb ≠ x else False
      have hN4_card : N4.card = 4 := by simp [N4]
      have hdisj_xy : Disjoint Sx Sy := by
        rw [Finset.disjoint_left]
        intro b h1 h2
        have hb : K5.Adj c₀ b := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        simp only [dif_pos hb] at h1' h2'
        exact h2' h1'
      have hunion_xy : Sx ∪ Sy = N4 := by
        ext b; simp only [Finset.mem_union, Sx, Sy, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hb : K5.Adj c₀ b := Ne.symm (Finset.mem_erase.mp h).1
          by_cases hzx : z b hb = x
          · exact Or.inl ⟨h, by simp [hb, hzx]⟩
          · exact Or.inr ⟨h, by simp [hb, hzx]⟩
      have hsum4 : Sx.card + Sy.card = 4 := by
        rw [← Finset.card_union_of_disjoint hdisj_xy, hunion_xy, hN4_card]
      by_cases hSy_le1 : Sy.card ≤ 1
      · -- At most 1 neighbor attaches to y → lift to K5 with base := x!
        left
        refine hlift_one_side φ P hP hmid_out hmid_disj c₀ hc₀ z Qbr hQbr x (Or.inl rfl) ?_
        intro b₁ hb₁ b₂ hb₂ h1 h2
        have hm1 : b₁ ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb₁.symm, Finset.mem_univ _⟩, by simp [hb₁, h1]⟩
        have hm2 : b₂ ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb₂.symm, Finset.mem_univ _⟩, by simp [hb₂, h2]⟩
        exact Finset.card_le_one.mp hSy_le1 b₁ hm1 b₂ hm2
      · by_cases hSx_le1 : Sx.card ≤ 1
        · -- At most 1 neighbor attaches to x → lift to K5 with base := y!
          left
          refine hlift_one_side φ P hP hmid_out hmid_disj c₀ hc₀ z Qbr hQbr y (Or.inr rfl) ?_
          intro b₁ hb₁ b₂ hb₂ h1 h2
          have h1x : z b₁ hb₁ = x := (hQbr b₁ hb₁).1.resolve_right h1
          have h2x : z b₂ hb₂ = x := (hQbr b₂ hb₂).1.resolve_right h2
          have hm1 : b₁ ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb₁.symm, Finset.mem_univ _⟩, by simp [hb₁, h1x]⟩
          have hm2 : b₂ ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb₂.symm, Finset.mem_univ _⟩, by simp [hb₂, h2x]⟩
          exact Finset.card_le_one.mp hSx_le1 b₁ hm1 b₂ hm2
        · -- Balanced 2+2 split: Sx = {a₁, a₂}, Sy = {b₁, b₂} → IsSubdiv K33 G!
          right
          have hSx2 : Sx.card = 2 := by omega
          have hSy2 : Sy.card = 2 := by omega
          obtain ⟨a₁, a₂, ha₁₂, hSx_eq⟩ := Finset.card_eq_two.mp hSx2
          obtain ⟨b₁, b₂, hb₁₂, hSy_eq⟩ := Finset.card_eq_two.mp hSy2
          have ha₁S : a₁ ∈ Sx := by rw [hSx_eq]; simp
          have ha₂S : a₂ ∈ Sx := by rw [hSx_eq]; simp
          have hb₁S : b₁ ∈ Sy := by rw [hSy_eq]; simp
          have hb₂S : b₂ ∈ Sy := by rw [hSy_eq]; simp
          have ha₁_ne : K5.Adj c₀ a₁ := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp ha₁S).1).1
          have ha₂_ne : K5.Adj c₀ a₂ := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp ha₂S).1).1
          have hb₁_ne : K5.Adj c₀ b₁ := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp hb₁S).1).1
          have hb₂_ne : K5.Adj c₀ b₂ := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp hb₂S).1).1
          have ha₁_x : z a₁ ha₁_ne = x := by have h := (Finset.mem_filter.mp ha₁S).2; rwa [dif_pos ha₁_ne] at h
          have ha₂_x : z a₂ ha₂_ne = x := by have h := (Finset.mem_filter.mp ha₂S).2; rwa [dif_pos ha₂_ne] at h
          have hb₁_y : z b₁ hb₁_ne = y := (hQbr b₁ hb₁_ne).1.resolve_left (by have h := (Finset.mem_filter.mp hb₁S).2; rwa [dif_pos hb₁_ne] at h)
          have hb₂_y : z b₂ hb₂_ne = y := (hQbr b₂ hb₂_ne).1.resolve_left (by have h := (Finset.mem_filter.mp hb₂S).2; rwa [dif_pos hb₂_ne] at h)
          have hab_ne : ∀ u ∈ ({a₁, a₂} : Finset (Fin 5)), ∀ v ∈ ({b₁, b₂} : Finset (Fin 5)), u ≠ v := by
            intro u hu v hv h
            rw [← hSx_eq] at hu; rw [← hSy_eq] at hv
            exact Finset.disjoint_left.mp hdisj_xy hu (h ▸ hv)
          -- Branch vertices of K33:
          -- Left {0, 1, 2} = {x, y.succAbove (φ b₁), y.succAbove (φ b₂)}
          -- Right {3, 4, 5} = {y, y.succAbove (φ a₁), y.succAbove (φ a₂)}
          let vMap : Fin 6 → Fin (n + 1)
            | 0 => x
            | 1 => y.succAbove (φ b₁)
            | 2 => y.succAbove (φ b₂)
            | 3 => y
            | 4 => y.succAbove (φ a₁)
            | 5 => y.succAbove (φ a₂)
          have hvMap_inj : Function.Injective vMap := by
            have hne_xy_img : ∀ u : Fin 5, u ≠ c₀ → y.succAbove (φ u) ≠ x ∧ y.succAbove (φ u) ≠ y := by
              intro u hu
              exact ⟨fun h => hu (φ.injective ((y.succAbove_right_injective (h.trans hx'.symm)).trans hc₀.symm)),
                y.succAbove_ne (φ u)⟩
            have h1 := hne_xy_img b₁ hb₁_ne.symm
            have h2 := hne_xy_img b₂ hb₂_ne.symm
            have h3 := hne_xy_img a₁ ha₁_ne.symm
            have h4 := hne_xy_img a₂ ha₂_ne.symm
            have ha₁b₁ : a₁ ≠ b₁ := hab_ne a₁ (by simp) b₁ (by simp)
            have ha₁b₂ : a₁ ≠ b₂ := hab_ne a₁ (by simp) b₂ (by simp)
            have ha₂b₁ : a₂ ≠ b₁ := hab_ne a₂ (by simp) b₁ (by simp)
            have ha₂b₂ : a₂ ≠ b₂ := hab_ne a₂ (by simp) b₂ (by simp)
            intro i j hij
            fin_cases i <;> fin_cases j <;> dsimp only [vMap] at hij ⊢
            all_goals (first
              | rfl
              | exact absurd hij hxy_ne
              | exact absurd hij.symm hxy_ne
              | exact absurd hij.symm h1.1 | exact absurd hij h1.1
              | exact absurd hij.symm h1.2 | exact absurd hij h1.2
              | exact absurd hij.symm h2.1 | exact absurd hij h2.1
              | exact absurd hij.symm h2.2 | exact absurd hij h2.2
              | exact absurd hij.symm h3.1 | exact absurd hij h3.1
              | exact absurd hij.symm h3.2 | exact absurd hij h3.2
              | exact absurd hij.symm h4.1 | exact absurd hij h4.1
              | exact absurd hij.symm h4.2 | exact absurd hij h4.2
              | exact absurd (φ.injective (y.succAbove_right_injective hij)) ha₁₂
              | exact absurd (φ.injective (y.succAbove_right_injective hij)).symm ha₁₂
              | exact absurd (φ.injective (y.succAbove_right_injective hij)) hb₁₂
              | exact absurd (φ.injective (y.succAbove_right_injective hij)).symm hb₁₂
              | exact absurd (φ.injective (y.succAbove_right_injective hij)) ha₁b₁
              | exact absurd (φ.injective (y.succAbove_right_injective hij)).symm ha₁b₁
              | exact absurd (φ.injective (y.succAbove_right_injective hij)) ha₁b₂
              | exact absurd (φ.injective (y.succAbove_right_injective hij)).symm ha₁b₂
              | exact absurd (φ.injective (y.succAbove_right_injective hij)) ha₂b₁
              | exact absurd (φ.injective (y.succAbove_right_injective hij)).symm ha₂b₁
              | exact absurd (φ.injective (y.succAbove_right_injective hij)) ha₂b₂
              | exact absurd (φ.injective (y.succAbove_right_injective hij)).symm ha₂b₂)
          -- Helper: orient an edge path P (mkEdge h) from u to w (both ≠ c₀) lifted to G
          have hlift_edge_dir : ∀ (u w : Fin 5) (huw : K5.Adj u w), u ≠ c₀ → w ≠ c₀ →
              ∃ Q : List (Fin (n + 1)), Q.IsChain G.Adj ∧ Q.Nodup ∧
                Q.head? = some (y.succAbove (φ u)) ∧ Q.getLast? = some (y.succAbove (φ w)) ∧
                Q.tail.dropLast.toFinset = ((P (mkEdge huw)).tail.dropLast.map y.succAbove).toFinset := by
            intro u w huw hu hw
            let e := mkEdge huw
            have hx_not : x' ∉ P e := by
              intro hm
              rcases mem_list_eq_head_or_last_or_mid (hP e).2.2.1 (hP e).2.2.2 hm with h1 | h2 | hmid
              · have he1 : e.val.1 = u ∨ e.val.1 = w := by unfold e mkEdge; split_ifs <;> simp
                rcases he1 with h | h
                · exact hu (φ.injective ((h ▸ h1.symm).trans hc₀.symm))
                · exact hw (φ.injective ((h ▸ h1.symm).trans hc₀.symm))
              · have he2 : e.val.2 = u ∨ e.val.2 = w := by unfold e mkEdge; split_ifs <;> simp
                rcases he2 with h | h
                · exact hu (φ.injective ((h ▸ h2.symm).trans hc₀.symm))
                · exact hw (φ.injective ((h ▸ h2.symm).trans hc₀.symm))
              · exact hmid_out e x' hmid ⟨c₀, hc₀⟩
            have htd : ∀ l : List (Fin n), (l.map y.succAbove).tail.dropLast = l.tail.dropLast.map y.succAbove :=
              fun l => by cases l with | nil => rfl | cons _ t => exact List.map_dropLast.symm
            by_cases hlt : u < w
            · have he1 : e.val.1 = u := by simp [e, mkEdge, hlt]
              have he2 : e.val.2 = w := by simp [e, mkEdge, hlt]
              refine ⟨(P e).map y.succAbove, lift_path_avoiding hxy (hP e).1 hx_not,
                (hP e).2.1.map y.succAbove_right_injective,
                by rw [List.head?_map, (hP e).2.2.1, he1]; rfl,
                by rw [List.getLast?_map, (hP e).2.2.2, he2]; rfl,
                by rw [htd]⟩
            · have he1 : e.val.1 = w := by simp [e, mkEdge, hlt]
              have he2 : e.val.2 = u := by simp [e, mkEdge, hlt]
              refine ⟨((P e).map y.succAbove).reverse,
                isChain_reverse (fun _ _ h => h.symm) (lift_path_avoiding hxy (hP e).1 hx_not),
                List.nodup_reverse.mpr ((hP e).2.1.map y.succAbove_right_injective),
                by rw [List.head?_reverse, List.getLast?_map, (hP e).2.2.2, he2]; rfl,
                by rw [List.getLast?_reverse, List.head?_map, (hP e).2.2.1, he1]; rfl,
                ?_⟩
              rw [tail_dropLast_reverse, List.toFinset_reverse, htd]
          -- Map each of the 9 edges of K33 to its distinct edge of K5 (except (0, 3) which is [x, y])!
          let k5EdgeOf : Edge K33 → Option (Edge K5) := fun e =>
            match e.val.1.val, e.val.2.val with
            | 0, 3 => none
            | 0, 4 => some (mkEdge ha₁_ne)
            | 0, 5 => some (mkEdge ha₂_ne)
            | 1, 3 => some (mkEdge hb₁_ne)
            | 1, 4 => some (mkEdge (show K5.Adj b₁ a₁ from (hab_ne a₁ (by simp) b₁ (by simp)).symm))
            | 1, 5 => some (mkEdge (show K5.Adj b₁ a₂ from (hab_ne a₂ (by simp) b₁ (by simp)).symm))
            | 2, 3 => some (mkEdge hb₂_ne)
            | 2, 4 => some (mkEdge (show K5.Adj b₂ a₁ from (hab_ne a₁ (by simp) b₂ (by simp)).symm))
            | 2, 5 => some (mkEdge (show K5.Adj b₂ a₂ from (hab_ne a₂ (by simp) b₂ (by simp)).symm))
            | _, _ => none
          have h3v : (3 : Fin 6).val = 3 := rfl
          have h4v : (4 : Fin 6).val = 4 := rfl
          have h5v : (5 : Fin 6).val = 5 := rfl
          have hP33 : ∀ e : Edge K33, ∃ Q : List (Fin (n + 1)),
              Q.IsChain G.Adj ∧ Q.Nodup ∧ Q.head? = some (vMap e.val.1) ∧ Q.getLast? = some (vMap e.val.2) ∧
              match k5EdgeOf e with
              | none => Q.tail.dropLast = []
              | some e5 => Q.tail.dropLast.toFinset = ((P e5).tail.dropLast.map y.succAbove).toFinset := by
            intro ⟨⟨i, j⟩, hij, hadj⟩
            rcases edge_K33_cases hij hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨[x, y], by simp [hxy], by simp [hxy_ne], rfl, rfl, rfl⟩
            · exact ⟨Qbr a₁ ha₁_ne, (hQbr a₁ ha₁_ne).2.1, (hQbr a₁ ha₁_ne).2.2.1,
                by rw [(hQbr a₁ ha₁_ne).2.2.2.1, ha₁_x], (hQbr a₁ ha₁_ne).2.2.2.2.1, (hQbr a₁ ha₁_ne).2.2.2.2.2.1⟩
            · exact ⟨Qbr a₂ ha₂_ne, (hQbr a₂ ha₂_ne).2.1, (hQbr a₂ ha₂_ne).2.2.1,
                by rw [(hQbr a₂ ha₂_ne).2.2.2.1, ha₂_x], (hQbr a₂ ha₂_ne).2.2.2.2.1, (hQbr a₂ ha₂_ne).2.2.2.2.2.1⟩
            · refine ⟨(Qbr b₁ hb₁_ne).reverse, isChain_reverse (fun _ _ h => h.symm) (hQbr b₁ hb₁_ne).2.1,
                List.nodup_reverse.mpr (hQbr b₁ hb₁_ne).2.2.1,
                by rw [List.head?_reverse, (hQbr b₁ hb₁_ne).2.2.2.2.1],
                by rw [List.getLast?_reverse, (hQbr b₁ hb₁_ne).2.2.2.1, hb₁_y], ?_⟩
              simp only [k5EdgeOf, Fin.val_one, h3v]
              rw [tail_dropLast_reverse, List.toFinset_reverse, (hQbr b₁ hb₁_ne).2.2.2.2.2.1]
            · exact hlift_edge_dir b₁ a₁ (hab_ne a₁ (by simp) b₁ (by simp)).symm hb₁_ne.symm ha₁_ne.symm
            · exact hlift_edge_dir b₁ a₂ (hab_ne a₂ (by simp) b₁ (by simp)).symm hb₁_ne.symm ha₂_ne.symm
            · refine ⟨(Qbr b₂ hb₂_ne).reverse, isChain_reverse (fun _ _ h => h.symm) (hQbr b₂ hb₂_ne).2.1,
                List.nodup_reverse.mpr (hQbr b₂ hb₂_ne).2.2.1,
                by rw [List.head?_reverse, (hQbr b₂ hb₂_ne).2.2.2.2.1],
                by rw [List.getLast?_reverse, (hQbr b₂ hb₂_ne).2.2.2.1, hb₂_y], ?_⟩
              simp only [k5EdgeOf, Fin.val_two, h3v]
              rw [tail_dropLast_reverse, List.toFinset_reverse, (hQbr b₂ hb₂_ne).2.2.2.2.2.1]
            · exact hlift_edge_dir b₂ a₁ (hab_ne a₁ (by simp) b₂ (by simp)).symm hb₂_ne.symm ha₁_ne.symm
            · exact hlift_edge_dir b₂ a₂ (hab_ne a₂ (by simp) b₂ (by simp)).symm hb₂_ne.symm ha₂_ne.symm
          choose P33 hP33_ch hP33_nd hP33_h hP33_l hP33_td using hP33
          -- Verify k5EdgeOf is injective on edges where it is `some` via nodeMap!
          have hk5_inj : ∀ e₁ e₂ : Edge K33, ∀ f₁ f₂ : Edge K5,
              k5EdgeOf e₁ = some f₁ → k5EdgeOf e₂ = some f₂ → f₁ = f₂ → e₁ = e₂ := by
            let nodeMap : Fin 6 → Fin 5
              | 0 => c₀
              | 1 => b₁
              | 2 => b₂
              | 3 => c₀
              | 4 => a₁
              | 5 => a₂
            have ha₁b₁ := hab_ne a₁ (by simp) b₁ (by simp)
            have ha₁b₂ := hab_ne a₁ (by simp) b₂ (by simp)
            have ha₂b₁ := hab_ne a₂ (by simp) b₁ (by simp)
            have ha₂b₂ := hab_ne a₂ (by simp) b₂ (by simp)
            have hnm_ends : ∀ (e : Edge K33) (f : Edge K5), k5EdgeOf e = some f →
                (f.val.1 = nodeMap e.val.1 ∧ f.val.2 = nodeMap e.val.2) ∨
                (f.val.1 = nodeMap e.val.2 ∧ f.val.2 = nodeMap e.val.1) := by
              intro ⟨⟨i, j⟩, hij, hadj⟩ f hf
              rcases edge_K33_cases hij hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              all_goals simp only [k5EdgeOf, Fin.val_zero, Fin.val_one, Fin.val_two, h3v, h4v, h5v] at hf
              all_goals
                first
                | (cases hf; done)
                | (cases hf; dsimp only; unfold mkEdge; split_ifs <;> simp [nodeMap])
            have hnm_not03 : ∀ (e : Edge K33) (f : Edge K5), k5EdgeOf e = some f →
                ¬ (e.val.1 = 0 ∧ e.val.2 = 3) := by
              intro ⟨⟨i, j⟩, _, _⟩ f hf ⟨h1, h2⟩; subst h1; subst h2; simp [k5EdgeOf] at hf
            have hnm_left_inj : ∀ i₁ i₂ : Fin 6, i₁.val < 3 → i₂.val < 3 → nodeMap i₁ = nodeMap i₂ → i₁ = i₂ := by
              intro i₁ i₂ h1 h2 heq
              fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [nodeMap] at heq h1 h2 <;> try omega
              all_goals
                first
                | rfl
                | exact absurd heq hb₁_ne | exact absurd heq.symm hb₁_ne
                | exact absurd heq hb₂_ne | exact absurd heq.symm hb₂_ne
            have hnm_right_inj : ∀ j₁ j₂ : Fin 6, 3 ≤ j₁.val → 3 ≤ j₂.val → nodeMap j₁ = nodeMap j₂ → j₁ = j₂ := by
              intro j₁ j₂ h1 h2 heq
              fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [nodeMap] at heq h1 h2 <;> try omega
              all_goals
                first
                | rfl
                | exact absurd heq ha₁_ne | exact absurd heq.symm ha₁_ne
                | exact absurd heq ha₂_ne | exact absurd heq.symm ha₂_ne
            have hnm_cross : ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val → nodeMap i = nodeMap j → i = 0 ∧ j = 3 := by
              intro i j hi hj heq
              fin_cases i <;> fin_cases j <;> dsimp only [nodeMap] at heq hi hj <;> try omega
              all_goals
                first
                | exact ⟨rfl, rfl⟩
                | exact absurd heq ha₁_ne | exact absurd heq ha₂_ne
                | exact absurd heq.symm hb₁_ne | exact absurd heq.symm hb₂_ne
            intro e₁ e₂ f₁ f₂ hf1 hf2 hfeq
            subst hfeq
            have h1_lr : e₁.val.1.val < 3 ∧ 3 ≤ e₁.val.2.val := by
              rcases e₁.2.2 with h | ⟨h1, h2⟩; exact h; have : e₁.val.1.val < e₁.val.2.val := e₁.2.1; omega
            have h2_lr : e₂.val.1.val < 3 ∧ 3 ≤ e₂.val.2.val := by
              rcases e₂.2.2 with h | ⟨h1, h2⟩; exact h; have : e₂.val.1.val < e₂.val.2.val := e₂.2.1; omega
            rcases hnm_ends e₁ f₁ hf1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
              rcases hnm_ends e₂ f₁ hf2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
            · exact Subtype.ext (Prod.ext (hnm_left_inj _ _ h1_lr.1 h2_lr.1 (ha1.symm.trans ha2))
                (hnm_right_inj _ _ h1_lr.2 h2_lr.2 (hb1.symm.trans hb2)))
            · have hc1 := hnm_cross _ _ h1_lr.1 h2_lr.2 (ha1.symm.trans ha2)
              have hc2 := hnm_cross _ _ h2_lr.1 h1_lr.2 (hb2.symm.trans hb1)
              exact absurd ⟨hc1.1, hc2.2⟩ (hnm_not03 e₁ f₁ hf1)
            · have hc1 := hnm_cross _ _ h2_lr.1 h1_lr.2 (ha2.symm.trans ha1)
              have hc2 := hnm_cross _ _ h1_lr.1 h2_lr.2 (hb1.symm.trans hb2)
              exact absurd ⟨hc2.1, hc1.2⟩ (hnm_not03 e₁ f₁ hf1)
            · exact Subtype.ext (Prod.ext (hnm_left_inj _ _ h1_lr.1 h2_lr.1 (hb1.symm.trans hb2))
                (hnm_right_inj _ _ h1_lr.2 h2_lr.2 (ha1.symm.trans ha2)))
          refine ⟨⟨vMap, hvMap_inj⟩, P33, fun e => ⟨hP33_ch e, hP33_nd e, hP33_h e, hP33_l e⟩, ?_, ?_⟩
          · intro e w hw ⟨idx, hidx⟩
            have htd := hP33_td e
            cases hk : k5EdgeOf e with
            | none => rw [hk] at htd; rw [htd] at hw; simp at hw
            | some e5 =>
              rw [hk] at htd
              have hmem : w ∈ ((P e5).tail.dropLast.map y.succAbove).toFinset := by
                rw [← htd]; exact List.mem_toFinset.mpr hw
              rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨t, ht, rfl⟩
              fin_cases idx <;> dsimp only [vMap] at hidx
              · exact hmid_out e5 t ht ⟨c₀, hc₀.trans (y.succAbove_right_injective (hidx.symm.trans hx'.symm)).symm⟩
              · exact hmid_out e5 t ht ⟨b₁, y.succAbove_right_injective hidx⟩
              · exact hmid_out e5 t ht ⟨b₂, y.succAbove_right_injective hidx⟩
              · exact y.succAbove_ne t hidx.symm
              · exact hmid_out e5 t ht ⟨a₁, y.succAbove_right_injective hidx⟩
              · exact hmid_out e5 t ht ⟨a₂, y.succAbove_right_injective hidx⟩
          · intro e₁ e₂ hne
            have h1 := hP33_td e₁; have h2 := hP33_td e₂
            cases hk1 : k5EdgeOf e₁ with
            | none => rw [hk1] at h1; rw [h1]; simp
            | some f₁ =>
              cases hk2 : k5EdgeOf e₂ with
              | none => rw [hk2] at h2; rw [h2]; simp
              | some f₂ =>
                rw [hk1] at h1; rw [hk2] at h2; rw [h1, h2]
                have hfne : f₁ ≠ f₂ := fun heq => hne (hk5_inj e₁ e₂ f₁ f₂ hk1 hk2 heq)
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                rcases List.mem_map.mp (List.mem_toFinset.mp hw1) with ⟨t₁, ht₁, rfl⟩
                rcases List.mem_map.mp (List.mem_toFinset.mp hw2) with ⟨t₂, ht₂, heq⟩
                exact Finset.disjoint_left.mp (hmid_disj f₁ f₂ hfne)
                  (List.mem_toFinset.mpr ht₁) (List.mem_toFinset.mpr (y.succAbove_right_injective heq ▸ ht₂))
    · exact Or.inl (hlift_not_branch φ P hP hmid_out hmid_disj hxphi)
  · -- Case B: IsSubdiv K33 (contractGraph G hxy) — every vertex has deg 3, so Pigeonhole ALWAYS gives ≤ 1 on one side!
    right
    by_cases hxphi : x' ∈ Set.range φ
    · rcases hxphi with ⟨c₀, hc₀⟩
      have hbr := hbranch_lift φ P hP hmid_out c₀ hc₀
      choose z Qbr hQbr using hbr
      let N3 : Finset (Fin 6) := Finset.univ.filter fun b => K33.Adj c₀ b
      let Sx : Finset (Fin 6) := N3.filter fun b => if hb : K33.Adj c₀ b then z b hb = x else False
      let Sy : Finset (Fin 6) := N3.filter fun b => if hb : K33.Adj c₀ b then z b hb ≠ x else False
      have hN3_card : N3.card = 3 := by
        have h : ∀ u : Fin 6, (Finset.univ.filter fun b : Fin 6 =>
            ((decide (u.val < 3) && decide (3 ≤ b.val)) || (decide (3 ≤ u.val) && decide (b.val < 3))) = true).card = 3 := by
          decide
        have heq : N3 = Finset.univ.filter fun b : Fin 6 =>
            ((decide (c₀.val < 3) && decide (3 ≤ b.val)) || (decide (3 ≤ c₀.val) && decide (b.val < 3))) = true := by
          ext b; dsimp only [N3]; rw [Finset.mem_filter, Finset.mem_filter]; simp [K33]
        rw [heq]; exact h c₀
      have hdisj_xy : Disjoint Sx Sy := by
        rw [Finset.disjoint_left]
        intro b h1 h2
        have hb : K33.Adj c₀ b := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        simp only [dif_pos hb] at h1' h2'
        exact h2' h1'
      have hunion_xy : Sx ∪ Sy = N3 := by
        ext b; simp only [Finset.mem_union, Sx, Sy, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hb : K33.Adj c₀ b := (Finset.mem_filter.mp h).2
          by_cases hzx : z b hb = x
          · exact Or.inl ⟨h, by simp [hb, hzx]⟩
          · exact Or.inr ⟨h, by simp [hb, hzx]⟩
      have hsum3 : Sx.card + Sy.card = 3 := by
        rw [← Finset.card_union_of_disjoint hdisj_xy, hunion_xy, hN3_card]
      by_cases hSy_le1 : Sy.card ≤ 1
      · refine hlift_one_side φ P hP hmid_out hmid_disj c₀ hc₀ z Qbr hQbr x (Or.inl rfl) ?_
        intro b₁ hb₁ b₂ hb₂ h1 h2
        have hm1 : b₁ ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩, by simp [hb₁, h1]⟩
        have hm2 : b₂ ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂⟩, by simp [hb₂, h2]⟩
        exact Finset.card_le_one.mp hSy_le1 b₁ hm1 b₂ hm2
      · have hSx_le1 : Sx.card ≤ 1 := by omega
        refine hlift_one_side φ P hP hmid_out hmid_disj c₀ hc₀ z Qbr hQbr y (Or.inr rfl) ?_
        intro b₁ hb₁ b₂ hb₂ h1 h2
        have h1x : z b₁ hb₁ = x := (hQbr b₁ hb₁).1.resolve_right h1
        have h2x : z b₂ hb₂ = x := (hQbr b₂ hb₂).1.resolve_right h2
        have hm1 : b₁ ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩, by simp [hb₁, h1x]⟩
        have hm2 : b₂ ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂⟩, by simp [hb₂, h2x]⟩
        exact Finset.card_le_one.mp hSx_le1 b₁ hm1 b₂ hm2
    · exact hlift_not_branch φ P hP hmid_out hmid_disj hxphi

/-! #### 3A.4: Cycles, Circular Non-Interleaving Trichotomy, and Kuratowski Obstructions on a Cycle -/

private lemma cycDist_eq {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (b + m - a) % m = if a ≤ b then b - a else b + m - a := by
  split_ifs with h
  · have heq : b + m - a = (b - a) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma add_mod_eq {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a + b = (a + b - m) + m := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycDist_pos_of_ne {m a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    0 < (b + m - a) % m := by
  rw [cycDist_eq ha hb]; split_ifs <;> omega

private lemma cycDist_add_cancel {m r j : ℕ} (hm : 0 < m) (hj : j < m) :
    ((r + j) % m + m - (r + 0) % m) % m = j := by
  have hr : r % m < m := Nat.mod_lt _ hm
  have h1 : (r + j) % m = (r % m + j) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [add_zero, h1, add_mod_eq hr hj]
  split_ifs with h
  · rw [cycDist_eq hr h]; split_ifs <;> omega
  · rw [cycDist_eq hr (by omega)]; split_ifs <;> omega

private lemma add_cycDist_mod {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  rw [cycDist_eq ha hb]
  split_ifs with h
  · have : a + (b - a) = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have : a + (b + m - a) = b + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma cycDist_ne_of_ne {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) (hbc : b ≠ c) :
    (b + m - a) % m ≠ (c + m - a) % m := by
  rw [cycDist_eq ha hb, cycDist_eq ha hc]; split_ifs <;> omega

private lemma add_mod_inj_of_lt {m a t₁ t₂ : ℕ} (ha : a < m) (ht₁ : t₁ < m) (ht₂ : t₂ < m)
    (heq : (a + t₁) % m = (a + t₂) % m) : t₁ = t₂ := by
  rw [add_mod_eq ha ht₁, add_mod_eq ha ht₂] at heq
  split_ifs at heq <;> omega

private lemma cycDist_shift {m p q t : ℕ} (hp : p < m) (hq : q < m) (ht : t < m) :
    ((q + t) % m + m - p) % m = ((q + m - p) % m + t) % m := by
  rw [add_mod_eq hq ht, cycDist_eq hp hq]
  split_ifs with h1 h2
  · rw [cycDist_eq hp h1, add_mod_eq (by omega) ht]; split_ifs <;> omega
  · rw [cycDist_eq hp h1, add_mod_eq (by omega) ht]; split_ifs <;> omega
  · rw [cycDist_eq hp (by omega), add_mod_eq (by omega) ht]; split_ifs <;> omega
  · rw [cycDist_eq hp (by omega), add_mod_eq (by omega) ht]; split_ifs <;> omega

private lemma cycDist_sub_eq {m p q r : ℕ} (hp : p < m) (hq : q < m) (hr : r < m)
    (hle : (q + m - p) % m ≤ (r + m - p) % m) :
    (r + m - q) % m = (r + m - p) % m - (q + m - p) % m := by
  rw [cycDist_eq hp hq, cycDist_eq hp hr] at hle ⊢
  rw [cycDist_eq hq hr]
  split_ifs at hle ⊢ <;> omega

private lemma cycDist_wrap_eq {m p r : ℕ} (hp : p < m) (hr : r < m) (hne : p ≠ r) :
    (p + m - r) % m = m - (r + m - p) % m := by
  rw [cycDist_eq hr hp, cycDist_eq hp hr]; split_ifs <;> omega

/-- Cyclic directed edges `(v_0, v_1), ..., (v_{m-1}, v_0)` of a list. -/
def cycEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | [a] => [(a, a)]
  | a :: b :: t => (a :: b :: t).zip ((b :: t) ++ [a])

/-- A simple cycle of length ≥ 3 in `G`. -/
def IsCycle {n : ℕ} (G : SimpleGraph (Fin n)) (C : List (Fin n)) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ ∀ p ∈ cycEdges C, G.Adj p.1 p.2

/-- Strict cyclic order `a < b < c < d` around `Fin m`. -/
def CycOrd {m : ℕ} (a b c d : Fin m) : Prop :=
  0 < (b.val + m - a.val) % m ∧
  (b.val + m - a.val) % m < (c.val + m - a.val) % m ∧
  (c.val + m - a.val) % m < (d.val + m - a.val) % m

/-- Rotate an index `i : Fin m` by `r : ℕ`. -/
def rotFin {m : ℕ} (hm : 0 < m) (r : ℕ) (i : Fin m) : Fin m :=
  ⟨(r + i.val) % m, Nat.mod_lt _ hm⟩

/-- Pure circular combinatorics trichotomy for two subsets `inX, inY ⊆ Fin m` covering `Fin m`,
each of size ≥ 2 (`m ≥ 3`): either 3 common elements (`K₅`), or an alternating 4-tuple (`K₃,₃`),
or a cyclic rotation making `inX = [0..a]` and `inY = [a+1..m-1]` plus a subset of `{0, a}`! -/
theorem cyclic_partition_or_obstruction {m : ℕ} (hm : 3 ≤ m)
    (inX inY : Fin m → Prop)
    (hcov : ∀ i : Fin m, inX i ∨ inY i)
    (hX2 : 2 ≤ (Finset.univ.filter inX).card)
    (hY2 : 2 ≤ (Finset.univ.filter inY).card) :
    (∃ a b c : Fin m, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ inX a ∧ inY a ∧ inX b ∧ inY b ∧ inX c ∧ inY c) ∨
    (∃ a b c d : Fin m, CycOrd a b c d ∧ inX a ∧ inY b ∧ inX c ∧ inY d) ∨
    (∃ (r : ℕ) (a : Fin m), 1 ≤ a.val ∧
      (∀ i : Fin m, inX (rotFin (by omega) r i) ↔ i.val ≤ a.val) ∧
      (∀ i : Fin m, inY (rotFin (by omega) r i) ↔
        a.val < i.val ∨ (i = a ∧ inY (rotFin (by omega) r a)) ∨
        (i.val = 0 ∧ inY (rotFin (by omega) r ⟨0, by omega⟩)))) := by
  have hm_pos : 0 < m := by omega
  by_cases hXall : ∀ i : Fin m, inX i
  · -- X = univ! Check |Y| ≥ 3 vs |Y| = 2
    by_cases hY3 : 3 ≤ (Finset.univ.filter inY).card
    · left
      obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :
          ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            a ∈ Finset.univ.filter inY ∧ b ∈ Finset.univ.filter inY ∧ c ∈ Finset.univ.filter inY := by
        obtain ⟨s, hs_sub, hs3⟩ := Finset.exists_subset_card_eq hY3
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs3
        exact ⟨a, b, c, hab, hac, hbc, hs_sub (by simp), hs_sub (by simp), hs_sub (by simp)⟩
      exact ⟨a, b, c, hab, hbc, hac, hXall a, (Finset.mem_filter.mp ha).2,
        hXall b, (Finset.mem_filter.mp hb).2, hXall c, (Finset.mem_filter.mp hc).2⟩
    · have hYeq2 : (Finset.univ.filter inY).card = 2 := by omega
      obtain ⟨p, q, hpq, hY_eq⟩ := Finset.card_eq_two.mp hYeq2
      have hpY : inY p := (Finset.mem_filter.mp (hY_eq ▸ Finset.mem_insert_self p {q})).2
      have hqY : inY q := (Finset.mem_filter.mp (hY_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
      let dpq := (q.val + m - p.val) % m
      have hdpq_pos : 0 < dpq := cycDist_pos_of_ne p.isLt q.isLt (fun h => hpq (Fin.ext h))
      have hdpq_lt : dpq < m := Nat.mod_lt _ hm_pos
      by_cases hadj1 : dpq = 1
      · -- q = p + 1 mod m: rotate by r = q.val so q ↦ 0 and p ↦ m - 1!
        right; right
        refine ⟨q.val, ⟨m - 1, by omega⟩, by simp; omega, fun i => by simp [hXall, show i.val ≤ m - 1 by omega], fun i => ?_⟩
        have hmemY : ∀ z : Fin m, inY z ↔ z = p ∨ z = q := fun z => by
          have := Finset.ext_iff.mp hY_eq z
          simpa using this
        have h0_eq : rotFin hm_pos q.val ⟨0, hm_pos⟩ = q := by
          ext; simp [rotFin, Nat.mod_eq_of_lt q.isLt]
        have hm1_eq : rotFin hm_pos q.val ⟨m - 1, by omega⟩ = p := by
          ext; simp only [rotFin]
          rw [add_mod_eq q.isLt (by omega)]
          have hd : (q.val + m - p.val) % m = 1 := hadj1
          rw [cycDist_eq p.isLt q.isLt] at hd
          split_ifs at hd ⊢ <;> omega
        rw [h0_eq, hm1_eq, hmemY]
        have hlt_false : ¬ (m - 1 < i.val) := by omega
        simp only [hlt_false, false_or, hpY, hqY, and_true]
        constructor
        · rintro (h | h)
          · left
            have hi := congr_arg Fin.val h; simp only [rotFin] at hi
            have hm1v := congr_arg Fin.val hm1_eq; simp only [rotFin] at hm1v
            exact Fin.ext (add_mod_inj_of_lt q.isLt i.isLt (by omega) (hi.trans hm1v.symm))
          · right
            have hi := congr_arg Fin.val h; simp only [rotFin] at hi
            have h0v := congr_arg Fin.val h0_eq; simp only [rotFin] at h0v
            exact add_mod_inj_of_lt q.isLt i.isLt hm_pos (hi.trans h0v.symm)
        · rintro (hi | hi)
          · left; rw [hi, hm1_eq]
          · right; exact (by have : i = ⟨0, hm_pos⟩ := Fin.ext hi; rw [this, h0_eq])
      · by_cases hadj2 : dpq = m - 1
        · -- p = q + 1 mod m: rotate by r = p.val so p ↦ 0 and q ↦ m - 1!
          right; right
          refine ⟨p.val, ⟨m - 1, by omega⟩, by simp; omega, fun i => by simp [hXall, show i.val ≤ m - 1 by omega], fun i => ?_⟩
          have hmemY : ∀ z : Fin m, inY z ↔ z = p ∨ z = q := fun z => by
            have := Finset.ext_iff.mp hY_eq z
            simpa using this
          have h0_eq : rotFin hm_pos p.val ⟨0, hm_pos⟩ = p := by
            ext; simp [rotFin, Nat.mod_eq_of_lt p.isLt]
          have hm1_eq : rotFin hm_pos p.val ⟨m - 1, by omega⟩ = q := by
            ext; simp only [rotFin]
            rw [add_mod_eq p.isLt (by omega)]
            have hd : (q.val + m - p.val) % m = m - 1 := hadj2
            rw [cycDist_eq p.isLt q.isLt] at hd
            split_ifs at hd ⊢ <;> omega
          rw [h0_eq, hm1_eq, hmemY]
          have hlt_false : ¬ (m - 1 < i.val) := by omega
          simp only [hlt_false, false_or, hpY, hqY, and_true]
          constructor
          · rintro (h | h)
            · right
              have hi := congr_arg Fin.val h; simp only [rotFin] at hi
              have h0v := congr_arg Fin.val h0_eq; simp only [rotFin] at h0v
              exact add_mod_inj_of_lt p.isLt i.isLt hm_pos (hi.trans h0v.symm)
            · left
              have hi := congr_arg Fin.val h; simp only [rotFin] at hi
              have hm1v := congr_arg Fin.val hm1_eq; simp only [rotFin] at hm1v
              exact Fin.ext (add_mod_inj_of_lt p.isLt i.isLt (by omega) (hi.trans hm1v.symm))
          · rintro (hi | hi)
            · right; rw [hi, hm1_eq]
            · left; exact (by have : i = ⟨0, hm_pos⟩ := Fin.ext hi; rw [this, h0_eq])
        · -- 2 ≤ dpq ≤ m - 2: pick u₁ = p + 1, u₂ = q + 1 (both in X = univ!) → alternating 4-tuple (u₁, q, u₂, p)!
          right; left
          let u₁ : Fin m := ⟨(p.val + 1) % m, Nat.mod_lt _ hm_pos⟩
          let u₂ : Fin m := ⟨(q.val + 1) % m, Nat.mod_lt _ hm_pos⟩
          refine ⟨u₁, q, u₂, p, ?_, hXall u₁, hqY, hXall u₂, hpY⟩
          unfold CycOrd
          have h1 : (q.val + m - u₁.val) % m = dpq - 1 := by
            have hle : (u₁.val + m - p.val) % m ≤ (q.val + m - p.val) % m := by
              have hu1 : (u₁.val + m - p.val) % m = 1 := by
                dsimp only [u₁]
                have := cycDist_add_cancel hm_pos (show 1 < m by omega) (r := p.val)
                simpa [Nat.mod_eq_of_lt p.isLt] using this
              rw [hu1]; change 1 ≤ dpq; omega
            rw [cycDist_sub_eq p.isLt u₁.isLt q.isLt hle]
            have hu1 : (u₁.val + m - p.val) % m = 1 := by
              dsimp only [u₁]
              have := cycDist_add_cancel hm_pos (show 1 < m by omega) (r := p.val)
              simpa [Nat.mod_eq_of_lt p.isLt] using this
            rw [hu1]
          have h2 : (u₂.val + m - u₁.val) % m = dpq := by
            dsimp only [u₂]
            rw [cycDist_shift u₁.isLt q.isLt (by omega), h1, Nat.mod_eq_of_lt (by omega)]
            omega
          have h3 : (p.val + m - u₁.val) % m = m - 1 := by
            have hu1 : (u₁.val + m - p.val) % m = 1 := by
              dsimp only [u₁]
              have := cycDist_add_cancel hm_pos (show 1 < m by omega) (r := p.val)
              simpa [Nat.mod_eq_of_lt p.isLt] using this
            have hne : p.val ≠ u₁.val := by
              intro h; rw [← h, cycDist_eq p.isLt p.isLt] at hu1; simp at hu1
            rw [cycDist_wrap_eq p.isLt u₁.isLt hne, hu1]
          rw [h1, h2, h3]; omega
  · -- X ≠ univ: find a transition r where ¬ inX (r - 1) and inX r!
    push Not at hXall
    obtain ⟨s₀, hs₀⟩ := hXall
    have hex_X : ∃ t₀ : Fin m, inX t₀ := by
      have hpos : 0 < (Finset.univ.filter inX).card := by omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      exact ⟨t, (Finset.mem_filter.mp ht).2⟩
    obtain ⟨t₀, ht₀⟩ := hex_X
    -- Walk forward from s₀ until first vertex in X
    have hex_k : ∃ k : ℕ, inX (rotFin hm_pos s₀.val ⟨k % m, Nat.mod_lt _ hm_pos⟩) := by
      refine ⟨(t₀.val + m - s₀.val) % m, ?_⟩
      have heq : rotFin hm_pos s₀.val ⟨((t₀.val + m - s₀.val) % m) % m, Nat.mod_lt _ hm_pos⟩ = t₀ := by
        ext; simp only [rotFin, Nat.mod_mod]
        exact add_cycDist_mod s₀.isLt t₀.isLt
      rwa [heq]
    let k := Nat.find hex_k
    have hk_in : inX (rotFin hm_pos s₀.val ⟨k % m, Nat.mod_lt _ hm_pos⟩) := Nat.find_spec hex_k
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_in
      have heq : rotFin hm_pos s₀.val ⟨0 % m, Nat.mod_lt _ hm_pos⟩ = s₀ := by
        ext; simp [rotFin, Nat.mod_eq_of_lt s₀.isLt]
      rw [heq] at hk_in
      exact hs₀ hk_in
    have hk_prev : ¬ inX (rotFin hm_pos s₀.val ⟨(k - 1) % m, Nat.mod_lt _ hm_pos⟩) :=
      Nat.find_min hex_k (by omega)
    let r : ℕ := (s₀.val + k) % m
    have hr_lt : r < m := Nat.mod_lt _ hm_pos
    have hr0 : inX (rotFin hm_pos r ⟨0, hm_pos⟩) := by
      have heq : rotFin hm_pos r ⟨0, hm_pos⟩ = rotFin hm_pos s₀.val ⟨k % m, Nat.mod_lt _ hm_pos⟩ := by
        ext; simp only [rotFin, r, add_zero, Nat.mod_mod, Nat.add_mod_mod]
      rwa [heq]
    have hrm1 : ¬ inX (rotFin hm_pos r ⟨m - 1, by omega⟩) := by
      have heq : rotFin hm_pos r ⟨m - 1, by omega⟩ = rotFin hm_pos s₀.val ⟨(k - 1) % m, Nat.mod_lt _ hm_pos⟩ := by
        ext; simp only [rotFin, r, Nat.mod_add_mod, Nat.add_mod_mod]
        have h1 : s₀.val + k + (m - 1) = (s₀.val + (k - 1)) + m := by omega
        rw [h1, Nat.add_mod_right]
      rwa [heq]
    have hrm1_Y : inY (rotFin hm_pos r ⟨m - 1, by omega⟩) := (hcov _).resolve_left hrm1
    -- Let a = max {i.val | inX (rotFin r i)}
    let SX : Finset (Fin m) := Finset.univ.filter fun i => inX (rotFin hm_pos r i)
    have hSX_card : SX.card = (Finset.univ.filter inX).card := by
      refine Finset.card_nbij (rotFin hm_pos r) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h
        have hv := congr_arg Fin.val h; simp only [rotFin] at hv
        exact Fin.ext (add_mod_inj_of_lt hr_lt i₁.isLt i₂.isLt hv)
      · intro j hj
        refine ⟨⟨(j.val + m - r) % m, Nat.mod_lt _ hm_pos⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq : rotFin hm_pos r ⟨(j.val + m - r) % m, Nat.mod_lt _ hm_pos⟩ = j := by
            ext; simp only [rotFin]; exact add_cycDist_mod hr_lt j.isLt
          rw [heq]; exact (Finset.mem_filter.mp hj).2
        · ext; simp only [rotFin]; exact add_cycDist_mod hr_lt j.isLt
    have hSX_ne : SX.Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
    let aFin : Fin m := SX.max' hSX_ne
    let a : ℕ := aFin.val
    have ha_inX : inX (rotFin hm_pos r aFin) := (Finset.mem_filter.mp (Finset.max'_mem SX hSX_ne)).2
    have ha_lt : a < m - 1 := by
      have hne : aFin ≠ ⟨m - 1, by omega⟩ := fun h => hrm1 (h ▸ ha_inX)
      have := aFin.isLt
      have : aFin.val ≠ m - 1 := fun hv => hne (Fin.ext hv)
      omega
    have ha_ge1 : 1 ≤ a := by
      by_contra h0
      have ha0 : aFin = ⟨0, hm_pos⟩ := Fin.ext (show aFin.val = 0 by change ¬ 1 ≤ aFin.val at h0; omega)
      have hsub : SX ⊆ {⟨0, hm_pos⟩} := fun i hi => by
        rw [Finset.mem_singleton]
        have hle := Finset.le_max' SX i hi
        exact Fin.ext (by change i.val ≤ aFin.val at hle; rw [ha0] at hle; exact Nat.le_zero.mp hle)
      have hle1 : SX.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    -- Check if there is any gap j < a with ¬ inX (rotFin r j)
    by_cases hgap : ∃ j : Fin m, j.val < a ∧ ¬ inX (rotFin hm_pos r j)
    · -- Alternating 4-tuple (rot r 0, rot r j, rot r a, rot r (m - 1))!
      obtain ⟨j, hja, hjnot⟩ := hgap
      have hjpos : 0 < j.val := by
        by_contra h0; exact hjnot (by have : j = ⟨0, hm_pos⟩ := Fin.ext (show j.val = 0 by omega); rwa [this])
      have hjY : inY (rotFin hm_pos r j) := (hcov _).resolve_left hjnot
      right; left
      refine ⟨rotFin hm_pos r ⟨0, hm_pos⟩, rotFin hm_pos r j, rotFin hm_pos r aFin,
        rotFin hm_pos r ⟨m - 1, by omega⟩, ?_, hr0, hjY, ha_inX, hrm1_Y⟩
      unfold CycOrd
      simp only [rotFin]
      rw [cycDist_add_cancel hm_pos j.isLt, cycDist_add_cancel hm_pos aFin.isLt,
        cycDist_add_cancel hm_pos (by omega)]
      exact ⟨hjpos, hja, ha_lt⟩
    · push Not at hgap
      -- So inX (rot r i) ↔ i.val ≤ a!
      have hX_iff : ∀ i : Fin m, inX (rotFin hm_pos r i) ↔ i.val ≤ a := by
        intro i; constructor
        · intro hi
          have := Finset.le_max' SX i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          exact this
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact (Fin.ext heq : i = aFin) ▸ ha_inX
          · exact hgap i hlt
      -- Check if any interior 0 < j < a lies in Y
      by_cases hintY : ∃ j : Fin m, 0 < j.val ∧ j.val < a ∧ inY (rotFin hm_pos r j)
      · obtain ⟨j, hjpos, hja, hjY⟩ := hintY
        right; left
        refine ⟨rotFin hm_pos r ⟨0, hm_pos⟩, rotFin hm_pos r j, rotFin hm_pos r aFin,
          rotFin hm_pos r ⟨m - 1, by omega⟩, ?_, hr0, hjY, ha_inX, hrm1_Y⟩
        unfold CycOrd
        simp only [rotFin]
        rw [cycDist_add_cancel hm_pos j.isLt, cycDist_add_cancel hm_pos aFin.isLt,
          cycDist_add_cancel hm_pos (by omega)]
        exact ⟨hjpos, hja, ha_lt⟩
      · push Not at hintY
        right; right
        refine ⟨r, aFin, ha_ge1, hX_iff, fun i => ?_⟩
        constructor
        · intro hiY
          by_cases hgt : aFin.val < i.val
          · exact Or.inl hgt
          · by_cases heqa : i = aFin
            · exact Or.inr (Or.inl ⟨heqa, by rwa [← heqa]⟩)
            · by_cases heq0 : i.val = 0
              · exact Or.inr (Or.inr ⟨heq0, by have : (⟨0, hm_pos⟩ : Fin m) = i := Fin.ext heq0.symm; rwa [this]⟩)
              · have hne_val : i.val ≠ aFin.val := fun h => heqa (Fin.ext h)
                exact absurd hiY (hintY i (by omega) (by change i.val < aFin.val; omega))
        · rintro (hgt | ⟨heqa, hYa⟩ | ⟨heq0, hY0⟩)
          · exact (hcov _).resolve_left (fun hX => by have := (hX_iff i).mp hX; change i.val ≤ aFin.val at this; omega)
          · rwa [heqa]
          · have : i = ⟨0, hm_pos⟩ := Fin.ext heq0; rwa [this]

/-! #### 3A.5: Building `K₅` / `K₃,₃` Subdivisions from a Cycle `C` + Edge `x ~ y` -/

lemma mem_cycEdges_iff {α : Type*} {C : List α} (hm : 2 ≤ C.length) (u w : α) :
    (u, w) ∈ cycEdges C ↔
      ∃ k : Fin C.length, C.get k = u ∧
        C.get ⟨(k.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = w := by
  cases C with
  | nil => simp at hm
  | cons a t =>
    cases t with
    | nil => simp at hm
    | cons b r =>
      have hlen_zip : ((a :: b :: r).zip ((b :: r) ++ [a])).length = (a :: b :: r).length := by simp
      simp only [cycEdges, List.mem_iff_getElem, hlen_zip]
      constructor
      · rintro ⟨idx, hidx, hget⟩
        simp only [List.getElem_zip, Prod.mk.injEq] at hget
        refine ⟨⟨idx, hidx⟩, hget.1, ?_⟩
        rw [List.get_eq_getElem]
        by_cases hlast : idx = (b :: r).length
        · have h1 : (idx + 1) % (a :: b :: r).length = 0 := by
            rw [List.length_cons, hlast, Nat.mod_self]
          simp only [h1, List.getElem_cons_zero]
          simpa [hlast] using hget.2
        · have hlt : idx < (b :: r).length := by
            have : (a :: b :: r).length = (b :: r).length + 1 := rfl; omega
          have h1 : (idx + 1) % (a :: b :: r).length = idx + 1 :=
            Nat.mod_eq_of_lt (by have : (a :: b :: r).length = (b :: r).length + 1 := rfl; omega)
          simp only [h1, List.getElem_cons_succ]
          rw [List.getElem_append_left hlt] at hget
          exact hget.2
      · rintro ⟨⟨idx, hidx⟩, h1, h2⟩
        refine ⟨idx, hidx, ?_⟩
        simp only [List.getElem_zip, Prod.mk.injEq]
        refine ⟨h1, ?_⟩
        rw [List.get_eq_getElem] at h2
        by_cases hlast : idx = (b :: r).length
        · have h1' : (idx + 1) % (a :: b :: r).length = 0 := by
            rw [List.length_cons, hlast, Nat.mod_self]
          simp only [h1', List.getElem_cons_zero] at h2
          simpa [hlast] using h2
        · have hlt : idx < (b :: r).length := by
            have : (a :: b :: r).length = (b :: r).length + 1 := rfl; omega
          have h1' : (idx + 1) % (a :: b :: r).length = idx + 1 :=
            Nat.mod_eq_of_lt (by have : (a :: b :: r).length = (b :: r).length + 1 := rfl; omega)
          simp only [h1', List.getElem_cons_succ] at h2
          rw [List.getElem_append_left hlt]
          exact h2

lemma cycArc_props {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)} (hC : IsCycle G C)
    {i j : Fin C.length} (hij : i ≠ j) :
    let A := (List.range ((j.val + C.length - i.val) % C.length + 1)).map
      fun t => C.get ⟨(i.val + t) % C.length, Nat.mod_lt _ (by have := hC.1; omega)⟩
    A.IsChain G.Adj ∧ A.Nodup ∧ A.head? = some (C.get i) ∧ A.getLast? = some (C.get j) ∧
    ∀ w ∈ A.tail.dropLast, ∃ t : ℕ, 0 < t ∧ t < (j.val + C.length - i.val) % C.length ∧
      w = C.get ⟨(i.val + t) % C.length, Nat.mod_lt _ (by have := hC.1; omega)⟩ := by
  have hm : 0 < C.length := by have := hC.1; omega
  have hm2 : 2 ≤ C.length := by have := hC.1; omega
  let d := (j.val + C.length - i.val) % C.length
  have hd_pos : 0 < d := cycDist_pos_of_ne i.isLt j.isLt (fun h => hij (Fin.ext h))
  have hd_lt : d < C.length := Nat.mod_lt _ hm
  let f : ℕ → Fin n := fun t => C.get ⟨(i.val + t) % C.length, Nat.mod_lt _ hm⟩
  have hstep : ∀ k : ℕ,
      G.Adj (C.get ⟨k % C.length, Nat.mod_lt _ hm⟩) (C.get ⟨(k + 1) % C.length, Nat.mod_lt _ hm⟩) := by
    intro k
    refine hC.2.2 _ ((mem_cycEdges_iff hm2 _ _).mpr ⟨⟨k % C.length, Nat.mod_lt _ hm⟩, rfl, ?_⟩)
    congr 1; ext; dsimp only; exact Nat.mod_add_mod k C.length 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- IsChain G.Adj
    have hch_gen : ∀ len : ℕ, ((List.range (len + 1)).map f).IsChain G.Adj := by
      intro len
      induction len with
      | zero => simp
      | succ l ih =>
        rw [List.range_succ, List.map_append, List.map_singleton]
        have happ : ∀ (A : List (Fin n)) (hA : A ≠ []) (z : Fin n),
            A.IsChain G.Adj → G.Adj (A.getLast hA) z → (A ++ [z]).IsChain G.Adj := by
          intro A
          induction A with
          | nil => intro hA; exact absurd rfl hA
          | cons p s ihA =>
            intro _ z hcA hadj
            cases s with
            | nil => simp at hadj; simp [hadj]
            | cons q r =>
              rw [List.isChain_cons_cons] at hcA
              have hadj' : G.Adj ((q :: r).getLast (List.cons_ne_nil q r)) z := by
                simpa [List.getLast_cons (List.cons_ne_nil q r)] using hadj
              simpa [List.cons_append, List.isChain_cons_cons] using ⟨hcA.1, ihA (List.cons_ne_nil q r) z hcA.2 hadj'⟩
        refine happ _ (by simp) _ ih ?_
        have hlast_opt : ((List.range (l + 1)).map f).getLast? = some (f l) := by
          rw [List.getLast?_map, List.range_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil l [])]
          simp
        have hlast : ((List.range (l + 1)).map f).getLast (by simp) = f l := by
          have h1 := List.getLast?_eq_some_getLast (l := (List.range (l + 1)).map f) (by simp)
          exact Option.some.inj (h1.symm.trans hlast_opt)
        rw [hlast]
        have h1 : f l = C.get ⟨(i.val + l) % C.length, Nat.mod_lt _ hm⟩ := rfl
        have h2 : f (l + 1) = C.get ⟨((i.val + l) + 1) % C.length, Nat.mod_lt _ hm⟩ := by
          simp only [f, add_assoc]
        rw [h1, h2]
        exact hstep (i.val + l)
    exact hch_gen d
  · -- Nodup
    refine List.nodup_range.map_on fun t₁ ht₁ t₂ ht₂ heq => ?_
    rw [List.mem_range] at ht₁ ht₂
    have hinj := List.nodup_iff_injective_get.mp hC.2.1 heq
    have hmod := congr_arg Fin.val hinj
    dsimp only at hmod
    exact add_mod_inj_of_lt i.isLt (by omega) (by omega) hmod
  · -- head?
    rw [List.range_succ_eq_map, List.map_cons, List.head?_cons]
    congr 1; congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
  · -- getLast?
    change ((List.range (d + 1)).map f).getLast? = some (C.get j)
    rw [List.getLast?_map, List.range_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d [])]
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq]
    dsimp only [f]; congr 1; apply Fin.ext; dsimp only [d]; exact add_cycDist_mod i.isLt j.isLt
  · -- tail.dropLast
    intro w hw
    change w ∈ ((List.range (d + 1)).map f).tail.dropLast at hw
    have htd : ((List.range (d + 1)).map f).tail.dropLast = (List.range (d + 1)).tail.dropLast.map f := by
      cases h : List.range (d + 1) with
      | nil => simp at h
      | cons _ t => exact List.map_dropLast.symm
    rw [htd, List.mem_map] at hw
    rcases hw with ⟨t, ht, rfl⟩
    have ht_lt : t < d + 1 := List.mem_range.mp (List.mem_of_mem_tail (List.dropLast_subset _ ht))
    have ht_ne0 : t ≠ 0 := by
      intro h0; subst h0
      have hnd := List.nodup_range (n := d + 1)
      rw [List.range_succ_eq_map] at ht hnd
      exact (List.nodup_cons.mp hnd).1 (List.dropLast_subset _ ht)
    have ht_ned : t ≠ d := by
      intro hd'; subst hd'
      rw [List.range_succ] at ht
      cases hd_eq : d with
      | zero => omega
      | succ d' =>
        rw [hd_eq] at ht
        have hr : List.range (d' + 1) = 0 :: (List.range d').map (· + 1) := List.range_succ_eq_map
        rw [hr, List.cons_append, List.tail_cons,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil (d' + 1) []),
          List.dropLast_singleton, List.append_nil, List.mem_map] at ht
        rcases ht with ⟨s, hs, hse⟩
        have := List.mem_range.mp hs
        omega
    exact ⟨t, by omega, by omega, rfl⟩

/-- Given a simple cycle `C` in `G - {x, y}`, an edge `G.Adj x y`, and 3 distinct vertices
`C[a], C[b], C[c]` on `C` all adjacent to both `x` and `y`, `G` contains a `K₅` subdivision! -/
lemma isSubdiv_K5_of_cycle_three_common {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y)
    {C : List (Fin n)} (hC : IsCycle G C) (hxC : x ∉ C) (hyC : y ∉ C)
    {a b c : Fin C.length} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : G.Adj x (C.get a)) (hxb : G.Adj x (C.get b)) (hxc : G.Adj x (C.get c))
    (hya : G.Adj y (C.get a)) (hyb : G.Adj y (C.get b)) (hyc : G.Adj y (C.get c)) :
    IsSubdiv K5 G := by
  -- Sort {a, b, c} in strict cyclic order around C (so 0 < d_ab < d_ac < m)
  have hm : 0 < C.length := by have := hC.1; omega
  have hord : ∃ p q r : Fin C.length,
      0 < (q.val + C.length - p.val) % C.length ∧
      (q.val + C.length - p.val) % C.length < (r.val + C.length - p.val) % C.length ∧
      G.Adj x (C.get p) ∧ G.Adj x (C.get q) ∧ G.Adj x (C.get r) ∧
      G.Adj y (C.get p) ∧ G.Adj y (C.get q) ∧ G.Adj y (C.get r) := by
    have hdb : 0 < (b.val + C.length - a.val) % C.length :=
      cycDist_pos_of_ne a.isLt b.isLt (fun h => hab (Fin.ext h))
    have hdc : 0 < (c.val + C.length - a.val) % C.length :=
      cycDist_pos_of_ne a.isLt c.isLt (fun h => hac (Fin.ext h))
    have hne : (b.val + C.length - a.val) % C.length ≠ (c.val + C.length - a.val) % C.length :=
      cycDist_ne_of_ne a.isLt b.isLt c.isLt (fun h => hbc (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, c, hdb, hlt, hxa, hxb, hxc, hya, hyb, hyc⟩
    · exact ⟨a, c, b, hdc, hgt, hxa, hxc, hxb, hya, hyc, hyb⟩
  obtain ⟨p, q, r, hpq, hqr, hxp, hxq, hxr, hyp, hyq, hyr⟩ := hord
  have hpq_ne : p ≠ q := fun h => by rw [h, cycDist_eq q.isLt q.isLt] at hpq; simp at hpq
  have hqr_ne : q ≠ r := fun h => by subst h; omega
  have hrp_ne : r ≠ p := fun h => by rw [h, cycDist_eq p.isLt p.isLt] at hqr; simp at hqr
  have hdpq_lt : (q.val + C.length - p.val) % C.length < C.length := Nat.mod_lt _ hm
  have hdpr_lt : (r.val + C.length - p.val) % C.length < C.length := Nat.mod_lt _ hm
  have hdqr_eq : (r.val + C.length - q.val) % C.length =
      (r.val + C.length - p.val) % C.length - (q.val + C.length - p.val) % C.length :=
    cycDist_sub_eq p.isLt q.isLt r.isLt hqr.le
  have hdrp_eq : (p.val + C.length - r.val) % C.length = C.length - (r.val + C.length - p.val) % C.length :=
    cycDist_wrap_eq p.isLt r.isLt (fun h => hrp_ne (Fin.ext h.symm))
  -- Helper: compute cycDist from p for points on Apq, Aqr, Arp!
  have hdist_p : ∀ {s : Fin C.length} {t : ℕ}, t < C.length →
      (((s.val + t) % C.length + C.length - p.val) % C.length) =
        ((s.val + C.length - p.val) % C.length + t) % C.length := by
    intro s t ht; exact cycDist_shift p.isLt s.isLt ht
  have hCinj := List.nodup_iff_injective_get.mp hC.2.1
  let φv : Fin 5 → Fin n
    | 0 => x
    | 1 => y
    | 2 => C.get p
    | 3 => C.get q
    | 4 => C.get r
  have hφ_inj : Function.Injective φv := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [φv] at hij ⊢
    all_goals
      first
      | rfl
      | exact absurd hij (G.ne_of_adj hxy)
      | exact absurd hij.symm (G.ne_of_adj hxy)
      | exact absurd (by rw [hij]; exact List.get_mem C _) hxC
      | exact absurd (by rw [← hij]; exact List.get_mem C _) hxC
      | exact absurd (by rw [hij]; exact List.get_mem C _) hyC
      | exact absurd (by rw [← hij]; exact List.get_mem C _) hyC
      | exact absurd (hCinj hij) hpq_ne | exact absurd (hCinj hij).symm hpq_ne
      | exact absurd (hCinj hij) hqr_ne | exact absurd (hCinj hij).symm hqr_ne
      | exact absurd (hCinj hij) hrp_ne | exact absurd (hCinj hij).symm hrp_ne
  obtain ⟨Apq_c, Apq_nd, Apq_h, Apq_l, Apq_m⟩ := cycArc_props hC hpq_ne
  obtain ⟨Aqr_c, Aqr_nd, Aqr_h, Aqr_l, Aqr_m⟩ := cycArc_props hC hqr_ne
  obtain ⟨Arp_c, Arp_nd, Arp_h, Arp_l, Arp_m⟩ := cycArc_props hC hrp_ne
  set Apq := (List.range ((q.val + C.length - p.val) % C.length + 1)).map
    fun t => C.get ⟨(p.val + t) % C.length, Nat.mod_lt _ hm⟩
  set Aqr := (List.range ((r.val + C.length - q.val) % C.length + 1)).map
    fun t => C.get ⟨(q.val + t) % C.length, Nat.mod_lt _ hm⟩
  set Arp := (List.range ((p.val + C.length - r.val) % C.length + 1)).map
    fun t => C.get ⟨(r.val + t) % C.length, Nat.mod_lt _ hm⟩
  -- Position of internal vertices measured from p lies in disjoint open intervals (0, dpq), (dpq, dpr), (dpr, m)!
  have hpos_pq : ∀ w ∈ Apq.tail.dropLast, ∃ i : Fin C.length, w = C.get i ∧
      0 < (i.val + C.length - p.val) % C.length ∧ (i.val + C.length - p.val) % C.length < (q.val + C.length - p.val) % C.length := by
    intro w hw; obtain ⟨t, ht0, htlt, rfl⟩ := Apq_m w hw
    refine ⟨⟨(p.val + t) % C.length, Nat.mod_lt _ hm⟩, rfl, ?_⟩
    have h1 := cycDist_add_cancel hm (show t < C.length by omega) (r := p.val)
    simp only [add_zero, Nat.mod_eq_of_lt p.isLt] at h1
    rw [h1]; exact ⟨ht0, htlt⟩
  have hpos_qr : ∀ w ∈ Aqr.tail.dropLast, ∃ i : Fin C.length, w = C.get i ∧
      (q.val + C.length - p.val) % C.length < (i.val + C.length - p.val) % C.length ∧
      (i.val + C.length - p.val) % C.length < (r.val + C.length - p.val) % C.length := by
    intro w hw; obtain ⟨t, ht0, htlt, rfl⟩ := Aqr_m w hw
    refine ⟨⟨(q.val + t) % C.length, Nat.mod_lt _ hm⟩, rfl, ?_⟩
    have htlt' : t < (r.val + C.length - p.val) % C.length - (q.val + C.length - p.val) % C.length := hdqr_eq ▸ htlt
    have hval : (((q.val + t) % C.length + C.length - p.val) % C.length) = (q.val + C.length - p.val) % C.length + t := by
      rw [hdist_p (show t < C.length by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [hval]; omega
  have hpos_rp : ∀ w ∈ Arp.reverse.tail.dropLast, ∃ i : Fin C.length, w = C.get i ∧
      (r.val + C.length - p.val) % C.length < (i.val + C.length - p.val) % C.length ∧
      (i.val + C.length - p.val) % C.length < C.length := by
    intro w hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw
    obtain ⟨t, ht0, htlt, rfl⟩ := Arp_m w hw
    refine ⟨⟨(r.val + t) % C.length, Nat.mod_lt _ hm⟩, rfl, ?_⟩
    have htlt' : t < C.length - (r.val + C.length - p.val) % C.length := hdrp_eq ▸ htlt
    have hval : (((r.val + t) % C.length + C.length - p.val) % C.length) = (r.val + C.length - p.val) % C.length + t := by
      rw [hdist_p (show t < C.length by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [hval]; omega
  have hp0 : (p.val + C.length - p.val) % C.length = 0 := by rw [cycDist_eq p.isLt p.isLt]; simp
  -- Build paths for all 10 edges of K5
  let P5 : Edge K5 → List (Fin n) := fun e =>
    match e.val.1.val, e.val.2.val with
    | 0, 1 => [x, y]
    | 0, 2 => [x, C.get p]
    | 0, 3 => [x, C.get q]
    | 0, 4 => [x, C.get r]
    | 1, 2 => [y, C.get p]
    | 1, 3 => [y, C.get q]
    | 1, 4 => [y, C.get r]
    | 2, 3 => Apq
    | 3, 4 => Aqr
    | 2, 4 => Arp.reverse
    | _, _ => []
  refine ⟨⟨φv, hφ_inj⟩, P5, ?_, ?_, ?_⟩
  · intro ⟨⟨i, j⟩, hij, hadj⟩
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
    all_goals simp only [P5, φv, Function.Embedding.coeFn_mk]
    · exact ⟨by simpa using hxy, by simpa using G.ne_of_adj hxy, rfl, rfl⟩
    · exact ⟨by simpa using hxp, by simpa using G.ne_of_adj hxp, rfl, rfl⟩
    · exact ⟨by simpa using hxq, by simpa using G.ne_of_adj hxq, rfl, rfl⟩
    · exact ⟨by simpa using hxr, by simpa using G.ne_of_adj hxr, rfl, rfl⟩
    · exact ⟨by simpa using hyp, by simpa using G.ne_of_adj hyp, rfl, rfl⟩
    · exact ⟨by simpa using hyq, by simpa using G.ne_of_adj hyq, rfl, rfl⟩
    · exact ⟨by simpa using hyr, by simpa using G.ne_of_adj hyr, rfl, rfl⟩
    · exact ⟨Apq_c, Apq_nd, Apq_h, Apq_l⟩
    · exact ⟨isChain_reverse (fun _ _ h => h.symm) Arp_c, List.nodup_reverse.mpr Arp_nd,
        by rw [List.head?_reverse, Arp_l], by rw [List.getLast?_reverse, Arp_h]⟩
    · exact ⟨Aqr_c, Aqr_nd, Aqr_h, Aqr_l⟩
  · -- Internal vertices of every path avoid range φv
    have hnot_phi : ∀ (idx : Fin C.length), (idx.val + C.length - p.val) % C.length ≠ 0 →
        (idx.val + C.length - p.val) % C.length ≠ (q.val + C.length - p.val) % C.length →
        (idx.val + C.length - p.val) % C.length ≠ (r.val + C.length - p.val) % C.length →
        C.get idx ∉ Set.range φv := by
      intro idx h0 hq' hr' ⟨k, hk⟩
      fin_cases k <;> dsimp only [φv] at hk
      · exact hxC (by rw [hk]; exact List.get_mem C _)
      · exact hyC (by rw [hk]; exact List.get_mem C _)
      · have := hCinj hk; subst this; exact h0 hp0
      · have := hCinj hk; subst this; exact hq' rfl
      · have := hCinj hk; subst this; exact hr' rfl
    intro ⟨⟨i, j⟩, hij, _⟩ w hw
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
    all_goals simp only [P5] at hw
    · simp at hw
    · simp at hw
    · simp at hw
    · simp at hw
    · simp at hw
    · simp at hw
    · simp at hw
    · obtain ⟨idx, rfl, h1, h2⟩ := hpos_pq w hw; exact hnot_phi idx (by omega) (by omega) (by omega)
    · obtain ⟨idx, rfl, h1, h2⟩ := hpos_rp w hw; exact hnot_phi idx (by omega) (by omega) (by omega)
    · obtain ⟨idx, rfl, h1, h2⟩ := hpos_qr w hw; exact hnot_phi idx (by omega) (by omega) (by omega)
  · -- Pairwise disjoint internal vertices
    have hdisj_pq_qr : Disjoint Apq.tail.dropLast.toFinset Aqr.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, ha⟩ := hpos_pq w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hb, _⟩ := hpos_qr _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hdisj_pq_rp : Disjoint Apq.tail.dropLast.toFinset Arp.reverse.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, ha⟩ := hpos_pq w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hb, _⟩ := hpos_rp _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hdisj_qr_rp : Disjoint Aqr.tail.dropLast.toFinset Arp.reverse.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, ha⟩ := hpos_qr w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hb, _⟩ := hpos_rp _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hP5_class : ∀ e : Edge K5,
        (P5 e).tail.dropLast = [] ∨
        (e.val = (2, 3) ∧ P5 e = Apq) ∨
        (e.val = (3, 4) ∧ P5 e = Aqr) ∨
        (e.val = (2, 4) ∧ P5 e = Arp.reverse) := by
      intro ⟨⟨i, j⟩, hij, _⟩
      fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
      all_goals
        (simp only [P5]; simp)
    intro e₁ e₂ hne
    rcases hP5_class e₁ with h1 | ⟨he1, hp1⟩ | ⟨he1, hp1⟩ | ⟨he1, hp1⟩
    · rw [h1]; simp
    · rcases hP5_class e₂ with h2 | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩
      · rw [h2]; simp
      · exact absurd (Subtype.ext (he1.trans he2.symm)) hne
      · rw [hp1, hp2]; exact hdisj_pq_qr
      · rw [hp1, hp2]; exact hdisj_pq_rp
    · rcases hP5_class e₂ with h2 | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩
      · rw [h2]; simp
      · rw [hp1, hp2]; exact hdisj_pq_qr.symm
      · exact absurd (Subtype.ext (he1.trans he2.symm)) hne
      · rw [hp1, hp2]; exact hdisj_qr_rp
    · rcases hP5_class e₂ with h2 | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩
      · rw [h2]; simp
      · rw [hp1, hp2]; exact hdisj_pq_rp.symm
      · rw [hp1, hp2]; exact hdisj_qr_rp.symm
      · exact absurd (Subtype.ext (he1.trans he2.symm)) hne

/-- Given a simple cycle `C` in `G - {x, y}`, an edge `G.Adj x y`, and an alternating 4-tuple
`CycOrd a b c d` on `C` with `x ~ C[a], C[c]` and `y ~ C[b], C[d]`, `G` contains a `K₃,₃` subdivision! -/
lemma isSubdiv_K33_of_cycle_alternating {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin n} (hxy : G.Adj x y)
    {C : List (Fin n)} (hC : IsCycle G C) (hxC : x ∉ C) (hyC : y ∉ C)
    {a b c d : Fin C.length} (hord : CycOrd a b c d)
    (hxa : G.Adj x (C.get a)) (hxc : G.Adj x (C.get c))
    (hyb : G.Adj y (C.get b)) (hyd : G.Adj y (C.get d)) :
    IsSubdiv K33 G := by
  have hm : 0 < C.length := by have := hC.1; omega
  rcases hord with ⟨h0b, hbc, hcd⟩
  have ha0 : (a.val + C.length - a.val) % C.length = 0 := by rw [cycDist_eq a.isLt a.isLt]; simp
  have hab_ne : a ≠ b := fun h => by subst h; omega
  have hbc_ne : b ≠ c := fun h => by subst h; omega
  have hcd_ne : c ≠ d := fun h => by subst h; omega
  have hda_ne : d ≠ a := fun h => by subst h; omega
  have hac_ne : a ≠ c := fun h => by subst h; omega
  have hbd_ne : b ≠ d := fun h => by subst h; omega
  have hdad_lt : (d.val + C.length - a.val) % C.length < C.length := Nat.mod_lt _ hm
  have hdbc_eq : (c.val + C.length - b.val) % C.length =
      (c.val + C.length - a.val) % C.length - (b.val + C.length - a.val) % C.length :=
    cycDist_sub_eq a.isLt b.isLt c.isLt hbc.le
  have hdcd_eq : (d.val + C.length - c.val) % C.length =
      (d.val + C.length - a.val) % C.length - (c.val + C.length - a.val) % C.length :=
    cycDist_sub_eq a.isLt c.isLt d.isLt hcd.le
  have hdda_eq : (a.val + C.length - d.val) % C.length = C.length - (d.val + C.length - a.val) % C.length :=
    cycDist_wrap_eq a.isLt d.isLt (fun h => hda_ne (Fin.ext h.symm))
  have hdist_a : ∀ {s : Fin C.length} {t : ℕ}, t < C.length →
      (((s.val + t) % C.length + C.length - a.val) % C.length) =
        ((s.val + C.length - a.val) % C.length + t) % C.length := by
    intro s t ht; exact cycDist_shift a.isLt s.isLt ht
  have hCinj := List.nodup_iff_injective_get.mp hC.2.1
  -- Left {0, 1, 2} = {x, C[b], C[d]}; Right {3, 4, 5} = {y, C[a], C[c]}
  let φv : Fin 6 → Fin n
    | 0 => x
    | 1 => C.get b
    | 2 => C.get d
    | 3 => y
    | 4 => C.get a
    | 5 => C.get c
  have hφ_inj : Function.Injective φv := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [φv] at hij ⊢
    all_goals
      first
      | rfl
      | exact absurd hij (G.ne_of_adj hxy) | exact absurd hij.symm (G.ne_of_adj hxy)
      | exact absurd (by rw [hij]; exact List.get_mem C _) hxC
      | exact absurd (by rw [← hij]; exact List.get_mem C _) hxC
      | exact absurd (by rw [hij]; exact List.get_mem C _) hyC
      | exact absurd (by rw [← hij]; exact List.get_mem C _) hyC
      | exact absurd (hCinj hij) hab_ne | exact absurd (hCinj hij).symm hab_ne
      | exact absurd (hCinj hij) hbc_ne | exact absurd (hCinj hij).symm hbc_ne
      | exact absurd (hCinj hij) hcd_ne | exact absurd (hCinj hij).symm hcd_ne
      | exact absurd (hCinj hij) hda_ne | exact absurd (hCinj hij).symm hda_ne
      | exact absurd (hCinj hij) hac_ne | exact absurd (hCinj hij).symm hac_ne
      | exact absurd (hCinj hij) hbd_ne | exact absurd (hCinj hij).symm hbd_ne
  obtain ⟨Aab_c, Aab_nd, Aab_h, Aab_l, Aab_m⟩ := cycArc_props hC hab_ne
  obtain ⟨Abc_c, Abc_nd, Abc_h, Abc_l, Abc_m⟩ := cycArc_props hC hbc_ne
  obtain ⟨Acd_c, Acd_nd, Acd_h, Acd_l, Acd_m⟩ := cycArc_props hC hcd_ne
  obtain ⟨Ada_c, Ada_nd, Ada_h, Ada_l, Ada_m⟩ := cycArc_props hC hda_ne
  set Aab := (List.range ((b.val + C.length - a.val) % C.length + 1)).map
    fun t => C.get ⟨(a.val + t) % C.length, Nat.mod_lt _ hm⟩
  set Abc := (List.range ((c.val + C.length - b.val) % C.length + 1)).map
    fun t => C.get ⟨(b.val + t) % C.length, Nat.mod_lt _ hm⟩
  set Acd := (List.range ((d.val + C.length - c.val) % C.length + 1)).map
    fun t => C.get ⟨(c.val + t) % C.length, Nat.mod_lt _ hm⟩
  set Ada := (List.range ((a.val + C.length - d.val) % C.length + 1)).map
    fun t => C.get ⟨(d.val + t) % C.length, Nat.mod_lt _ hm⟩
  -- Position of internal vertices measured from a lies in 4 disjoint open intervals!
  have hpos_ab : ∀ w ∈ Aab.reverse.tail.dropLast, ∃ i : Fin C.length, w = C.get i ∧
      0 < (i.val + C.length - a.val) % C.length ∧ (i.val + C.length - a.val) % C.length < (b.val + C.length - a.val) % C.length := by
    intro w hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw
    obtain ⟨t, ht0, htlt, rfl⟩ := Aab_m w hw
    refine ⟨⟨(a.val + t) % C.length, Nat.mod_lt _ hm⟩, rfl, ?_⟩
    have h1 := cycDist_add_cancel hm (show t < C.length by omega) (r := a.val)
    simp only [add_zero, Nat.mod_eq_of_lt a.isLt] at h1
    rw [h1]; exact ⟨ht0, htlt⟩
  have hpos_bc : ∀ w ∈ Abc.tail.dropLast, ∃ i : Fin C.length, w = C.get i ∧
      (b.val + C.length - a.val) % C.length < (i.val + C.length - a.val) % C.length ∧
      (i.val + C.length - a.val) % C.length < (c.val + C.length - a.val) % C.length := by
    intro w hw; obtain ⟨t, ht0, htlt, rfl⟩ := Abc_m w hw
    refine ⟨⟨(b.val + t) % C.length, Nat.mod_lt _ hm⟩, rfl, ?_⟩
    have htlt' : t < (c.val + C.length - a.val) % C.length - (b.val + C.length - a.val) % C.length := hdbc_eq ▸ htlt
    have hval : (((b.val + t) % C.length + C.length - a.val) % C.length) = (b.val + C.length - a.val) % C.length + t := by
      rw [hdist_a (show t < C.length by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [hval]; omega
  have hpos_cd : ∀ w ∈ Acd.reverse.tail.dropLast, ∃ i : Fin C.length, w = C.get i ∧
      (c.val + C.length - a.val) % C.length < (i.val + C.length - a.val) % C.length ∧
      (i.val + C.length - a.val) % C.length < (d.val + C.length - a.val) % C.length := by
    intro w hw; rw [tail_dropLast_reverse, List.mem_reverse] at hw
    obtain ⟨t, ht0, htlt, rfl⟩ := Acd_m w hw
    refine ⟨⟨(c.val + t) % C.length, Nat.mod_lt _ hm⟩, rfl, ?_⟩
    have htlt' : t < (d.val + C.length - a.val) % C.length - (c.val + C.length - a.val) % C.length := hdcd_eq ▸ htlt
    have hval : (((c.val + t) % C.length + C.length - a.val) % C.length) = (c.val + C.length - a.val) % C.length + t := by
      rw [hdist_a (show t < C.length by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [hval]; omega
  have hpos_da : ∀ w ∈ Ada.tail.dropLast, ∃ i : Fin C.length, w = C.get i ∧
      (d.val + C.length - a.val) % C.length < (i.val + C.length - a.val) % C.length ∧
      (i.val + C.length - a.val) % C.length < C.length := by
    intro w hw; obtain ⟨t, ht0, htlt, rfl⟩ := Ada_m w hw
    refine ⟨⟨(d.val + t) % C.length, Nat.mod_lt _ hm⟩, rfl, ?_⟩
    have htlt' : t < C.length - (d.val + C.length - a.val) % C.length := hdda_eq ▸ htlt
    have hval : (((d.val + t) % C.length + C.length - a.val) % C.length) = (d.val + C.length - a.val) % C.length + t := by
      rw [hdist_a (show t < C.length by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [hval]; omega
  let P33 : Edge K33 → List (Fin n) := fun e =>
    match e.val.1.val, e.val.2.val with
    | 0, 3 => [x, y]
    | 0, 4 => [x, C.get a]
    | 0, 5 => [x, C.get c]
    | 1, 3 => [C.get b, y]
    | 1, 4 => Aab.reverse
    | 1, 5 => Abc
    | 2, 3 => [C.get d, y]
    | 2, 4 => Ada
    | 2, 5 => Acd.reverse
    | _, _ => []
  have h3v : (3 : Fin 6).val = 3 := rfl
  have h4v : (4 : Fin 6).val = 4 := rfl
  have h5v : (5 : Fin 6).val = 5 := rfl
  refine ⟨⟨φv, hφ_inj⟩, P33, ?_, ?_, ?_⟩
  · intro ⟨⟨i, j⟩, hij, hadj⟩
    rcases edge_K33_cases hij hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp only [P33, φv, Function.Embedding.coeFn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, h3v, h4v, h5v]
    · exact ⟨by simpa using hxy, by simpa using G.ne_of_adj hxy, rfl, rfl⟩
    · exact ⟨by simpa using hxa, by simpa using G.ne_of_adj hxa, rfl, rfl⟩
    · exact ⟨by simpa using hxc, by simpa using G.ne_of_adj hxc, rfl, rfl⟩
    · exact ⟨by simpa using hyb.symm, by simpa using (G.ne_of_adj hyb).symm, rfl, rfl⟩
    · exact ⟨isChain_reverse (fun _ _ h => h.symm) Aab_c, List.nodup_reverse.mpr Aab_nd,
        by rw [List.head?_reverse, Aab_l], by rw [List.getLast?_reverse, Aab_h]⟩
    · exact ⟨Abc_c, Abc_nd, Abc_h, Abc_l⟩
    · exact ⟨by simpa using hyd.symm, by simpa using (G.ne_of_adj hyd).symm, rfl, rfl⟩
    · exact ⟨Ada_c, Ada_nd, Ada_h, Ada_l⟩
    · exact ⟨isChain_reverse (fun _ _ h => h.symm) Acd_c, List.nodup_reverse.mpr Acd_nd,
        by rw [List.head?_reverse, Acd_l], by rw [List.getLast?_reverse, Acd_h]⟩
  · have hnot_phi : ∀ (idx : Fin C.length), (idx.val + C.length - a.val) % C.length ≠ 0 →
        (idx.val + C.length - a.val) % C.length ≠ (b.val + C.length - a.val) % C.length →
        (idx.val + C.length - a.val) % C.length ≠ (c.val + C.length - a.val) % C.length →
        (idx.val + C.length - a.val) % C.length ≠ (d.val + C.length - a.val) % C.length →
        C.get idx ∉ Set.range φv := by
      intro idx h0 hb' hc' hd' ⟨k, hk⟩
      fin_cases k <;> dsimp only [φv] at hk
      · exact hxC (by rw [hk]; exact List.get_mem C _)
      · have := hCinj hk; subst this; exact hb' rfl
      · have := hCinj hk; subst this; exact hd' rfl
      · exact hyC (by rw [hk]; exact List.get_mem C _)
      · have := hCinj hk; subst this; exact h0 ha0
      · have := hCinj hk; subst this; exact hc' rfl
    intro ⟨⟨i, j⟩, hij, hadj⟩ w hw
    rcases edge_K33_cases hij hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp only [P33, Fin.val_zero, Fin.val_one, Fin.val_two, h3v, h4v, h5v] at hw
    · simp at hw
    · simp at hw
    · simp at hw
    · simp at hw
    · obtain ⟨idx, rfl, h1, h2⟩ := hpos_ab w hw; exact hnot_phi idx (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨idx, rfl, h1, h2⟩ := hpos_bc w hw; exact hnot_phi idx (by omega) (by omega) (by omega) (by omega)
    · simp at hw
    · obtain ⟨idx, rfl, h1, h2⟩ := hpos_da w hw; exact hnot_phi idx (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨idx, rfl, h1, h2⟩ := hpos_cd w hw; exact hnot_phi idx (by omega) (by omega) (by omega) (by omega)
  · have hd_ab_bc : Disjoint Aab.reverse.tail.dropLast.toFinset Abc.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, hA⟩ := hpos_ab w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hB, _⟩ := hpos_bc _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hd_ab_cd : Disjoint Aab.reverse.tail.dropLast.toFinset Acd.reverse.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, hA⟩ := hpos_ab w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hB, _⟩ := hpos_cd _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hd_ab_da : Disjoint Aab.reverse.tail.dropLast.toFinset Ada.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, hA⟩ := hpos_ab w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hB, _⟩ := hpos_da _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hd_bc_cd : Disjoint Abc.tail.dropLast.toFinset Acd.reverse.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, hA⟩ := hpos_bc w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hB, _⟩ := hpos_cd _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hd_bc_da : Disjoint Abc.tail.dropLast.toFinset Ada.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, hA⟩ := hpos_bc w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hB, _⟩ := hpos_da _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hd_cd_da : Disjoint Acd.reverse.tail.dropLast.toFinset Ada.tail.dropLast.toFinset := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i₁, rfl, _, hA⟩ := hpos_cd w (List.mem_toFinset.mp h1)
      obtain ⟨i₂, heq, hB, _⟩ := hpos_da _ (List.mem_toFinset.mp h2)
      have := hCinj heq; subst this; omega
    have hP33_class : ∀ e : Edge K33,
        (P33 e).tail.dropLast = [] ∨
        (e.val = (1, 4) ∧ P33 e = Aab.reverse) ∨
        (e.val = (1, 5) ∧ P33 e = Abc) ∨
        (e.val = (2, 4) ∧ P33 e = Ada) ∨
        (e.val = (2, 5) ∧ P33 e = Acd.reverse) := by
      intro ⟨⟨i, j⟩, hij, hadj⟩
      rcases edge_K33_cases hij hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        (simp only [P33, Fin.val_zero, Fin.val_one, Fin.val_two, h3v, h4v, h5v]; simp)
    intro e₁ e₂ hne
    rcases hP33_class e₁ with h1 | ⟨he1, hp1⟩ | ⟨he1, hp1⟩ | ⟨he1, hp1⟩ | ⟨he1, hp1⟩
    · rw [h1]; simp
    · rcases hP33_class e₂ with h2 | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩
      · rw [h2]; simp
      · exact absurd (Subtype.ext (he1.trans he2.symm)) hne
      · rw [hp1, hp2]; exact hd_ab_bc
      · rw [hp1, hp2]; exact hd_ab_da
      · rw [hp1, hp2]; exact hd_ab_cd
    · rcases hP33_class e₂ with h2 | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩
      · rw [h2]; simp
      · rw [hp1, hp2]; exact hd_ab_bc.symm
      · exact absurd (Subtype.ext (he1.trans he2.symm)) hne
      · rw [hp1, hp2]; exact hd_bc_da
      · rw [hp1, hp2]; exact hd_bc_cd
    · rcases hP33_class e₂ with h2 | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩
      · rw [h2]; simp
      · rw [hp1, hp2]; exact hd_ab_da.symm
      · rw [hp1, hp2]; exact hd_bc_da.symm
      · exact absurd (Subtype.ext (he1.trans he2.symm)) hne
      · rw [hp1, hp2]; exact hd_cd_da.symm
    · rcases hP33_class e₂ with h2 | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩ | ⟨he2, hp2⟩
      · rw [h2]; simp
      · rw [hp1, hp2]; exact hd_ab_cd.symm
      · rw [hp1, hp2]; exact hd_bc_cd.symm
      · rw [hp1, hp2]; exact hd_cd_da
      · exact absurd (Subtype.ext (he1.trans he2.symm)) hne


/-! #### H2 Adapter: Transitivity of `IsSubdiv`, Contraction Lifting, and Cycle Obstructions -/

private lemma isChain_append_of_dropLast {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} {x : α}
    (h1 : (l₁ ++ [x]).IsChain R) (h2 : l₂.IsChain R) (hh : l₂.head? = some x) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp at hh
      | cons b r =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h1 ⊢
        exact ⟨h1.1, h2⟩
    | cons b r =>
      simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

private lemma list_mem_of_dropLast {α : Type*} {l : List α} {w : α} (h : w ∈ l.dropLast) : w ∈ l :=
  (List.dropLast_sublist l).subset h

private lemma ne_getLast_of_mem_dropLast {α : Type*} {l : List α} (hnd : l.Nodup) (hne : l ≠ [])
    {w : α} (hw : w ∈ l.dropLast) : w ≠ l.getLast hne := by
  have hsplit := List.dropLast_append_getLast hne
  rw [← hsplit, List.nodup_append] at hnd
  intro heq; subst heq
  exact hnd.2.2 _ hw _ (List.mem_singleton_self _) rfl

private lemma isSubdiv_trans {k m n : ℕ} {A : SimpleGraph (Fin k)} {B : SimpleGraph (Fin m)}
    {C : SimpleGraph (Fin n)} (hAB : IsSubdiv A B) (hBC : IsSubdiv B C) : IsSubdiv A C := by
  obtain ⟨φ, P, hP, hmid_out_AB, hmid_disj_AB⟩ := hAB
  obtain ⟨ψ, Q, hQ, hmid_out_BC, hmid_disj_BC⟩ := hBC
  let dirQ : ∀ {u v : Fin m}, B.Adj u v → List (Fin n) := fun {u v} h =>
    if hlt : u < v then Q ⟨(u, v), hlt, h⟩
    else (Q ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (B.ne_of_adj h).symm, h.symm⟩).reverse
  have hdirQ_eq : ∀ {u v : Fin m} (h : B.Adj u v),
      dirQ h = Q (mkEdge h) ∨ dirQ h = (Q (mkEdge h)).reverse := by
    intro u v h; simp only [dirQ, mkEdge]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hdirQ_chain : ∀ {u v : Fin m} (h : B.Adj u v), (dirQ h).IsChain C.Adj := by
    intro u v h; simp only [dirQ]; split_ifs with hlt
    · exact (hQ ⟨(u, v), hlt, h⟩).1
    · exact List.isChain_reverse.mpr ((hQ _).1.imp fun _ _ hab => hab.symm)
  have hdirQ_nodup : ∀ {u v : Fin m} (h : B.Adj u v), (dirQ h).Nodup := by
    intro u v h; simp only [dirQ]; split_ifs with hlt
    · exact (hQ _).2.1
    · exact List.nodup_reverse.mpr (hQ _).2.1
  have hdirQ_head : ∀ {u v : Fin m} (h : B.Adj u v), (dirQ h).head? = some (ψ u) := by
    intro u v h; simp only [dirQ]; split_ifs with hlt
    · exact (hQ _).2.2.1
    · rw [List.head?_reverse]; exact (hQ _).2.2.2
  have hdirQ_last : ∀ {u v : Fin m} (h : B.Adj u v), (dirQ h).getLast? = some (ψ v) := by
    intro u v h; simp only [dirQ]; split_ifs with hlt
    · exact (hQ _).2.2.2
    · rw [List.getLast?_reverse]; exact (hQ _).2.2.1
  have hdirQ_ne : ∀ {u v : Fin m} (h : B.Adj u v), dirQ h ≠ [] := by
    intro u v h hnil; have := hdirQ_head h; rw [hnil] at this; simp at this
  have hdirQ_dropLast_ne : ∀ {u v : Fin m} (h : B.Adj u v), (dirQ h).dropLast ≠ [] := by
    intro u v h hnil
    have hsp := List.dropLast_append_getLast (hdirQ_ne h)
    rw [hnil, List.nil_append] at hsp
    have hh := hdirQ_head h; have hl := hdirQ_last h
    rw [← hsp] at hh hl; simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
    exact B.ne_of_adj h (ψ.injective (hh.symm.trans hl))
  have hdirQ_dropLast_head : ∀ {u v : Fin m} (h : B.Adj u v), (dirQ h).dropLast.head? = some (ψ u) := by
    intro u v h
    have hsp := List.dropLast_append_getLast (hdirQ_ne h)
    have hh := hdirQ_head h; rw [← hsp, List.head?_append_of_ne_nil _ (hdirQ_dropLast_ne h)] at hh
    exact hh
  have hdirQ_mid_mem : ∀ {u v : Fin m} (h : B.Adj u v) {w : Fin n},
      w ∈ (dirQ h).dropLast → w = ψ u ∨ w ∈ (Q (mkEdge h)).tail.dropLast := by
    intro u v h w hw
    have hw_in : w ∈ dirQ h := list_mem_of_dropLast hw
    have hw_ne_v : w ≠ ψ v := by
      have := ne_getLast_of_mem_dropLast (hdirQ_nodup h) (hdirQ_ne h) hw
      have hlast : (dirQ h).getLast (hdirQ_ne h) = ψ v := by
        have := hdirQ_last h; rw [List.getLast?_eq_some_getLast (hdirQ_ne h)] at this; exact Option.some.inj this
      rwa [hlast] at this
    by_cases hwu : w = ψ u
    · exact Or.inl hwu
    · right
      have hw_Q : w ∈ Q (mkEdge h) := by
        rcases hdirQ_eq h with heq | heq
        · rwa [← heq]
        · rw [heq, List.mem_reverse] at hw_in; exact hw_in
      have h12 := mem_list_eq_head_or_last_or_mid (hQ (mkEdge h)).2.2.1 (hQ (mkEdge h)).2.2.2 hw_Q
      have hmk_ends : ((mkEdge h).1.1 = u ∧ (mkEdge h).1.2 = v) ∨ ((mkEdge h).1.1 = v ∧ (mkEdge h).1.2 = u) := by
        simp only [mkEdge]; split_ifs; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
      rcases hmk_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at h12 <;>
        rcases h12 with rfl | rfl | hm <;> first | exact absurd rfl hwu | exact absurd rfl hw_ne_v | exact hm
  let expandChain : ∀ (L : List (Fin m)), L.IsChain B.Adj → List (Fin n) :=
    fun L => List.recOn L (fun _ => []) fun u rest ih hch =>
      match rest, ih, hch with
      | [], _, _ => [ψ u]
      | v :: r, ih, hch =>
        (dirQ (List.isChain_cons_cons.mp hch).1).dropLast ++ ih (List.isChain_cons_cons.mp hch).2
  have hexp_head : ∀ (L : List (Fin m)) (hch : L.IsChain B.Adj) (u : Fin m),
      L.head? = some u → (expandChain L hch).head? = some (ψ u) := by
    intro L hch u hh
    cases L with
    | nil => simp at hh
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases rest with
      | nil => rfl
      | cons b r =>
        change ((dirQ (List.isChain_cons_cons.mp hch).1).dropLast ++ expandChain (b :: r) (List.isChain_cons_cons.mp hch).2).head? = some (ψ a)
        rw [List.head?_append_of_ne_nil _ (hdirQ_dropLast_ne (List.isChain_cons_cons.mp hch).1)]
        exact hdirQ_dropLast_head (List.isChain_cons_cons.mp hch).1
  have hexp_last : ∀ (L : List (Fin m)) (hch : L.IsChain B.Adj) (v : Fin m),
      L.getLast? = some v → (expandChain L hch).getLast? = some (ψ v) := by
    intro L
    induction L with
    | nil => intro _ _ hl; simp at hl
    | cons a rest ih =>
      intro hch v hl
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; rfl
      | cons b r =>
        have hl' : (b :: r).getLast? = some v := by simpa [List.getLast?_cons_cons] using hl
        have hih := ih (List.isChain_cons_cons.mp hch).2 v hl'
        have hne_rhs : expandChain (b :: r) (List.isChain_cons_cons.mp hch).2 ≠ [] := by
          intro hnil; rw [hnil] at hih; simp at hih
        change ((dirQ (List.isChain_cons_cons.mp hch).1).dropLast ++ expandChain (b :: r) (List.isChain_cons_cons.mp hch).2).getLast? = some (ψ v)
        rw [List.getLast?_append_of_ne_nil _ hne_rhs]
        exact hih
  have hexp_chain : ∀ (L : List (Fin m)) (hch : L.IsChain B.Adj), (expandChain L hch).IsChain C.Adj := by
    intro L
    induction L with
    | nil => intro _; exact List.isChain_nil
    | cons a rest ih =>
      intro hch
      cases rest with
      | nil => exact List.isChain_singleton _
      | cons b r =>
        have hab := (List.isChain_cons_cons.mp hch).1
        have hch2 := (List.isChain_cons_cons.mp hch).2
        have h1 : ((dirQ hab).dropLast ++ [ψ b]).IsChain C.Adj := by
          have hsp := List.dropLast_append_getLast (hdirQ_ne hab)
          have hlast : (dirQ hab).getLast (hdirQ_ne hab) = ψ b := by
            have := hdirQ_last hab; rw [List.getLast?_eq_some_getLast (hdirQ_ne hab)] at this; exact Option.some.inj this
          rw [← hlast, hsp]; exact hdirQ_chain hab
        exact isChain_append_of_dropLast h1 (ih hch2) (hexp_head (b :: r) hch2 b rfl)
  have hexp_mem : ∀ (L : List (Fin m)) (hch : L.IsChain B.Adj) {w : Fin n},
      w ∈ expandChain L hch →
        (∃ u ∈ L, w = ψ u) ∨
        (∃ (u v : Fin m) (h : B.Adj u v), (u, v) ∈ L.zip L.tail ∧ w ∈ (Q (mkEdge h)).tail.dropLast) := by
    intro L
    induction L with
    | nil => intro _ _ hw; simp [expandChain] at hw
    | cons a rest ih =>
      intro hch w hw
      cases rest with
      | nil =>
        simp only [expandChain, List.mem_singleton] at hw
        exact Or.inl ⟨a, List.mem_cons_self, hw⟩
      | cons b r =>
        change w ∈ (dirQ (List.isChain_cons_cons.mp hch).1).dropLast ++ expandChain (b :: r) (List.isChain_cons_cons.mp hch).2 at hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · rcases hdirQ_mid_mem (List.isChain_cons_cons.mp hch).1 hw1 with rfl | hmid
          · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
          · exact Or.inr ⟨a, b, (List.isChain_cons_cons.mp hch).1, List.mem_cons_self, hmid⟩
        · rcases ih (List.isChain_cons_cons.mp hch).2 hw2 with ⟨u, hu, rfl⟩ | ⟨u, v, huv, hpair, hmid⟩
          · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, rfl⟩
          · exact Or.inr ⟨u, v, huv, List.mem_cons_of_mem _ hpair, hmid⟩
  have hexp_nodup : ∀ (L : List (Fin m)) (hch : L.IsChain B.Adj), L.Nodup → (expandChain L hch).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hch hnd
      cases rest with
      | nil => exact List.nodup_singleton _
      | cons b r =>
        have hab := (List.isChain_cons_cons.mp hch).1
        have hch2 := (List.isChain_cons_cons.mp hch).2
        have hnd2 := (List.nodup_cons.mp hnd).2
        have ha_notin := (List.nodup_cons.mp hnd).1
        change ((dirQ hab).dropLast ++ expandChain (b :: r) hch2).Nodup
        rw [List.nodup_append]
        refine ⟨(List.dropLast_sublist _).nodup (hdirQ_nodup hab), ih hch2 hnd2, ?_⟩
        intro w₁ hw₁ w₂ hw₂ heq; subst heq
        rcases hdirQ_mid_mem hab hw₁ with rfl | hmid1
        · rcases hexp_mem (b :: r) hch2 hw₂ with ⟨u, hu, heq⟩ | ⟨u, v, huv, _, hmid2⟩
          · exact ha_notin (ψ.injective heq ▸ hu)
          · exact hmid_out_BC (mkEdge huv) (ψ a) hmid2 ⟨a, rfl⟩
        · rcases hexp_mem (b :: r) hch2 hw₂ with ⟨u, _, rfl⟩ | ⟨u, v, huv, hpair, hmid2⟩
          · exact hmid_out_BC (mkEdge hab) (ψ u) hmid1 ⟨u, rfl⟩
          · have ⟨_, hu_in, hv_in⟩ := mem_of_isChain_adj_pair hch2 hpair
            have hne_e : mkEdge hab ≠ mkEdge huv := by
              intro heq_e
              have hval := congr_arg Subtype.val heq_e
              simp only [mkEdge] at hval
              split_ifs at hval <;> simp only [Prod.mk.injEq] at hval
              · exact ha_notin (hval.1 ▸ hu_in)
              · exact ha_notin (hval.1 ▸ hv_in)
              · exact ha_notin (hval.2 ▸ hv_in)
              · exact ha_notin (hval.2 ▸ hu_in)
            exact Finset.disjoint_left.mp (hmid_disj_BC _ _ hne_e)
              (List.mem_toFinset.mpr hmid1) (List.mem_toFinset.mpr hmid2)
  refine ⟨φ.trans ψ, fun e => expandChain (P e) (hP e).1, ?_, ?_, ?_⟩
  · intro e
    exact ⟨hexp_chain (P e) (hP e).1, hexp_nodup (P e) (hP e).1 (hP e).2.1,
      hexp_head (P e) (hP e).1 (φ e.1.1) (hP e).2.2.1,
      hexp_last (P e) (hP e).1 (φ e.1.2) (hP e).2.2.2⟩
  · intro e w hw; dsimp only at hw
    have hw_in : w ∈ expandChain (P e) (hP e).1 :=
      List.mem_of_mem_tail ((List.dropLast_sublist _).subset hw)
    have hne_exp : expandChain (P e) (hP e).1 ≠ [] := by
      intro hnil; have := hexp_head (P e) (hP e).1 (φ e.1.1) (hP e).2.2.1; rw [hnil] at this; simp at this
    have hw_ne1 : w ≠ ψ (φ e.1.1) := by
      have hh := hexp_head (P e) (hP e).1 (φ e.1.1) (hP e).2.2.1
      have hnd := hexp_nodup (P e) (hP e).1 (hP e).2.1
      cases hL : expandChain (P e) (hP e).1 with
      | nil => exact absurd hL hne_exp
      | cons hd tl =>
        rw [hL] at hh hnd hw
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        intro heq; subst heq
        exact (List.nodup_cons.mp hnd).1 ((List.dropLast_sublist _).subset hw)
    have hw_ne2 : w ≠ ψ (φ e.1.2) := by
      have hl := hexp_last (P e) (hP e).1 (φ e.1.2) (hP e).2.2.2
      have hnd := hexp_nodup (P e) (hP e).1 (hP e).2.1
      have hw_dl : w ∈ (expandChain (P e) (hP e).1).dropLast := by
        cases hL : expandChain (P e) (hP e).1 with
        | nil => exact absurd hL hne_exp
        | cons hd tl =>
          rw [hL] at hw
          cases tl with
          | nil => simp at hw
          | cons hd2 tl2 => simp only [List.tail_cons] at hw; exact List.mem_cons_of_mem _ hw
      have hne_gl := ne_getLast_of_mem_dropLast hnd hne_exp hw_dl
      have hlast : (expandChain (P e) (hP e).1).getLast hne_exp = ψ (φ e.1.2) := by
        rw [List.getLast?_eq_some_getLast hne_exp] at hl; exact Option.some.inj hl
      rwa [hlast] at hne_gl
    rintro ⟨a, ha⟩
    rcases hexp_mem (P e) (hP e).1 hw_in with ⟨u, hu, rfl⟩ | ⟨u, v, huv, _, hmid⟩
    · have hu_eq : u = φ a := ψ.injective ha.symm
      subst hu_eq
      rcases mem_list_eq_head_or_last_or_mid (hP e).2.2.1 (hP e).2.2.2 hu with h1 | h2 | hm
      · exact hw_ne1 (congr_arg ψ h1)
      · exact hw_ne2 (congr_arg ψ h2)
      · exact hmid_out_AB e (φ a) hm ⟨a, rfl⟩
    · exact hmid_out_BC (mkEdge huv) w hmid ⟨φ a, ha⟩
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [List.mem_toFinset] at hw₁ hw₂
    have hmid_desc : ∀ (e : Edge A) {w : Fin n}, w ∈ (expandChain (P e) (hP e).1).tail.dropLast →
        (∃ u ∈ (P e).tail.dropLast, w = ψ u) ∨
        (∃ (u v : Fin m) (h : B.Adj u v), (u, v) ∈ (P e).zip (P e).tail ∧ w ∈ (Q (mkEdge h)).tail.dropLast) := by
      intro e w hw
      have hne_exp : expandChain (P e) (hP e).1 ≠ [] := by
        intro hnil; have := hexp_head (P e) (hP e).1 (φ e.1.1) (hP e).2.2.1; rw [hnil] at this; simp at this
      have hw_in : w ∈ expandChain (P e) (hP e).1 :=
        List.mem_of_mem_tail ((List.dropLast_sublist _).subset hw)
      have hw_ne1 : w ≠ ψ (φ e.1.1) := by
        have hh := hexp_head (P e) (hP e).1 (φ e.1.1) (hP e).2.2.1
        have hnd := hexp_nodup (P e) (hP e).1 (hP e).2.1
        cases hL : expandChain (P e) (hP e).1 with
        | nil => exact absurd hL hne_exp
        | cons hd tl =>
          rw [hL] at hh hnd hw; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          intro heq; subst heq; exact (List.nodup_cons.mp hnd).1 ((List.dropLast_sublist _).subset hw)
      have hw_ne2 : w ≠ ψ (φ e.1.2) := by
        have hl := hexp_last (P e) (hP e).1 (φ e.1.2) (hP e).2.2.2
        have hnd := hexp_nodup (P e) (hP e).1 (hP e).2.1
        have hw_dl : w ∈ (expandChain (P e) (hP e).1).dropLast := by
          cases hL : expandChain (P e) (hP e).1 with
          | nil => exact absurd hL hne_exp
          | cons hd tl =>
            rw [hL] at hw; cases tl with | nil => simp at hw | cons _ _ => exact List.mem_cons_of_mem _ hw
        have hne_gl := ne_getLast_of_mem_dropLast hnd hne_exp hw_dl
        have hlast : (expandChain (P e) (hP e).1).getLast hne_exp = ψ (φ e.1.2) := by
          rw [List.getLast?_eq_some_getLast hne_exp] at hl; exact Option.some.inj hl
        rwa [hlast] at hne_gl
      rcases hexp_mem (P e) (hP e).1 hw_in with ⟨u, hu, rfl⟩ | hpair
      · rcases mem_list_eq_head_or_last_or_mid (hP e).2.2.1 (hP e).2.2.2 hu with rfl | rfl | hm
        · exact absurd rfl hw_ne1
        · exact absurd rfl hw_ne2
        · exact Or.inl ⟨u, hm, rfl⟩
      · exact Or.inr hpair
    rcases hmid_desc e₁ hw₁ with ⟨u₁, hu₁, rfl⟩ | ⟨u₁, v₁, h₁, hp₁, hm₁⟩
    · rcases hmid_desc e₂ hw₂ with ⟨u₂, hu₂, heq⟩ | ⟨u₂, v₂, h₂, _, hm₂⟩
      · exact Finset.disjoint_left.mp (hmid_disj_AB e₁ e₂ hne)
          (List.mem_toFinset.mpr hu₁) (List.mem_toFinset.mpr (ψ.injective heq ▸ hu₂))
      · exact hmid_out_BC (mkEdge h₂) (ψ u₁) hm₂ ⟨u₁, rfl⟩
    · rcases hmid_desc e₂ hw₂ with ⟨u₂, _, rfl⟩ | ⟨u₂, v₂, h₂, hp₂, hm₂⟩
      · exact hmid_out_BC (mkEdge h₁) (ψ u₂) hm₁ ⟨u₂, rfl⟩
      · have heq_mk : mkEdge h₁ = mkEdge h₂ := by
          by_contra hne_mk
          exact Finset.disjoint_left.mp (hmid_disj_BC _ _ hne_mk)
            (List.mem_toFinset.mpr hm₁) (List.mem_toFinset.mpr hm₂)
        have ⟨_, hu1_in, hv1_in⟩ := mem_of_isChain_adj_pair (hP e₁).1 hp₁
        have ⟨_, hu2_in, hv2_in⟩ := mem_of_isChain_adj_pair (hP e₂).1 hp₂
        have hpair_eq : (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
          have hval := congr_arg Subtype.val heq_mk
          simp only [mkEdge] at hval
          split_ifs at hval <;> simp only [Prod.mk.injEq] at hval
          · exact Or.inl hval
          · exact Or.inr ⟨hval.1, hval.2⟩
          · exact Or.inr ⟨hval.2, hval.1⟩
          · exact Or.inl ⟨hval.2, hval.1⟩
        have h_in_e2 : ∀ z, z ∈ P e₁ → z ∈ P e₂ → (z = φ e₁.1.1 ∨ z = φ e₁.1.2) ∧ (z = φ e₂.1.1 ∨ z = φ e₂.1.2) := by
          intro z hz1 hz2
          rcases mem_list_eq_head_or_last_or_mid (hP e₁).2.2.1 (hP e₁).2.2.2 hz1 with h1 | h1 | hm1
          · rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hz2 with h2 | h2 | hm2
            · exact ⟨Or.inl h1, Or.inl h2⟩
            · exact ⟨Or.inl h1, Or.inr h2⟩
            · exact absurd ⟨e₁.1.1, h1.symm⟩ (hmid_out_AB e₂ z hm2)
          · rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hz2 with h2 | h2 | hm2
            · exact ⟨Or.inr h1, Or.inl h2⟩
            · exact ⟨Or.inr h1, Or.inr h2⟩
            · exact absurd ⟨e₁.1.2, h1.symm⟩ (hmid_out_AB e₂ z hm2)
          · rcases mem_list_eq_head_or_last_or_mid (hP e₂).2.2.1 (hP e₂).2.2.2 hz2 with h2 | h2 | hm2
            · exact absurd ⟨e₂.1.1, h2.symm⟩ (hmid_out_AB e₁ z hm1)
            · exact absurd ⟨e₂.1.2, h2.symm⟩ (hmid_out_AB e₁ z hm1)
            · exact absurd (List.mem_toFinset.mpr hm2)
                (Finset.disjoint_left.mp (hmid_disj_AB e₁ e₂ hne) (List.mem_toFinset.mpr hm1))
        have hu1_in2 : u₁ ∈ P e₂ := by rcases hpair_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hu2_in; exact hv2_in
        have hv1_in2 : v₁ ∈ P e₂ := by rcases hpair_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hv2_in; exact hu2_in
        have ⟨hu1_e1, hu1_e2⟩ := h_in_e2 u₁ hu1_in hu1_in2
        have ⟨hv1_e1, hv1_e2⟩ := h_in_e2 v₁ hv1_in hv1_in2
        have huv_ne : u₁ ≠ v₁ := B.ne_of_adj h₁
        have he1_lt := e₁.2.1; have he2_lt := e₂.2.1
        rcases hu1_e1 with h1 | h1 <;> rcases hv1_e1 with h2 | h2
        · exact huv_ne (h1.trans h2.symm)
        · rcases hu1_e2 with h3 | h3 <;> rcases hv1_e2 with h4 | h4
          · exact huv_ne (h3.trans h4.symm)
          · exact hne (Subtype.ext (Prod.ext (φ.injective (h1.symm.trans h3)) (φ.injective (h2.symm.trans h4))))
          · have ha := φ.injective (h1.symm.trans h3); have hb := φ.injective (h2.symm.trans h4); omega
          · exact huv_ne (h3.trans h4.symm)
        · rcases hu1_e2 with h3 | h3 <;> rcases hv1_e2 with h4 | h4
          · exact huv_ne (h3.trans h4.symm)
          · have ha := φ.injective (h1.symm.trans h3); have hb := φ.injective (h2.symm.trans h4); omega
          · exact hne (Subtype.ext (Prod.ext (φ.injective (h2.symm.trans h4)) (φ.injective (h1.symm.trans h3))))
          · exact huv_ne (h3.trans h4.symm)
        · exact huv_ne (h1.trans h2.symm)

private lemma K33_eq_fromRel : K33 = SimpleGraph.fromRel (fun u v : Fin 6 => u.1 < 3 ∧ 3 ≤ v.1) := by
  ext u v
  simp only [K33, SimpleGraph.fromRel_adj]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by intro heq; subst heq; omega, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨by intro heq; subst heq; omega, Or.inr ⟨h2, h1⟩⟩
  · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩

theorem h2_proof : OMA.R_mo_120211_R1.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n H G hsub hnoK hKH
    apply hnoK
    rcases hKH with h5 | h33
    · exact Or.inl (isSubdiv_trans h5 hsub)
    · exact Or.inr (isSubdiv_trans h33 hsub)
  · intro n G H x y x'; dsimp only; intro hxy hx' hAdj hnoK hKH
    have hxp : x' = predOfNe (G.ne_of_adj hxy) :=
      Fin.succAbove_right_injective (hx'.trans (succAbove_predOfNe (G.ne_of_adj hxy)).symm)
    have hHeq : H = contractGraph G hxy := by
      ext a b; rw [hAdj]; simp only [contractGraph, hxp]
    subst hHeq
    have hKH' : HasKuratowski (contractGraph G hxy) := by
      rw [HasKuratowski, K5, K33_eq_fromRel]; exact hKH
    have hKG := hasKuratowski_of_contract hxy hKH'
    rw [HasKuratowski, K5, K33_eq_fromRel] at hKG
    exact hnoK hKG
  · intro n G x y C hnoK hxy hlen hnd hcadj hxC hyC; dsimp only
    have hC : IsCycle G C := by
      refine ⟨hlen, hnd, fun p hp => ?_⟩
      obtain ⟨i, hi1, hi2⟩ := (mem_cycEdges_iff (by omega) p.1 p.2).mp hp
      rw [← hi1, ← hi2]
      exact hcadj i (Nat.mod_lt _ (by omega))
    have hnoK' : ¬ HasKuratowski G := by
      rw [HasKuratowski, K5, K33_eq_fromRel]; exact hnoK
    refine ⟨?_, ?_⟩
    · intro a b c hab hbc hac hxa hxb hxc hya hyb hyc
      exact hnoK' (Or.inl (isSubdiv_K5_of_cycle_three_common hxy hC hxC hyC hab hbc hac hxa hxb hxc hya hyb hyc))
    · intro a b c d h0b hbc hcd hxa hxc hyb hyd
      exact hnoK' (Or.inr (isSubdiv_K33_of_cycle_alternating hxy hC hxC hyC ⟨h0b, hbc, hcd⟩ hxa hxc hyb hyd))

end MO120211

theorem OMA.solution : OMA.R_mo_120211_R1.H2 := MO120211.h2_proof

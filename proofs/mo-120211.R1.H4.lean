import OMAReductions.R_mo_120211_R1

open Set
open scoped BigOperators Classical

namespace MO120211

open OMA.S_mo_120211 (Point Edge Planar IsFlow)

def MacLane {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2),
    (∀ i, IsFlow (b i)) ∧
    (∀ x : Edge G → ZMod 2, IsFlow x →
      ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
    ∀ e, Nat.card {i : Fin k // b i e ≠ 0} ≤ 2

def MacLaneRooted {n : ℕ} (G : SimpleGraph (Fin n)) (e₀ : Edge G) : Prop :=
  ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2),
    (∀ i, IsFlow (b i)) ∧
    (∀ x : Edge G → ZMod 2, IsFlow x →
      ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
    (∀ e, Nat.card {i : Fin k // b i e ≠ 0} ≤ 2) ∧
    Nat.card {i : Fin k // b i e₀ ≠ 0} ≤ 1

def mkEdge {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : G.Adj u v) : Edge G :=
  if hlt : u < v then ⟨(u, v), hlt, h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (G.ne_of_adj h).symm, h.symm⟩

def IsSubdiv {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
    (∀ e : Edge H, (P e).IsChain G.Adj ∧ (P e).Nodup ∧
      (P e).head? = some (φ e.val.1) ∧ (P e).getLast? = some (φ e.val.2)) ∧
    (∀ e : Edge H, ∀ v ∈ (P e).tail.dropLast, v ∉ Set.range φ) ∧
    (∀ e₁ e₂ : Edge H, e₁ ≠ e₂ →
      Disjoint ((P e₁).tail.dropLast.toFinset) ((P e₂).tail.dropLast.toFinset))

def IsTwoConn {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ ∀ a : Fin n, ∀ u v : Fin n, u ≠ a → v ≠ a →
    ∃ P : List (Fin n), P.IsChain G.Adj ∧ P.head? = some u ∧ P.getLast? = some v ∧
      ∀ w ∈ P, w ≠ a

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

def cycEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | [a] => [(a, a)]
  | a :: b :: t => (a :: b :: t).zip ((b :: t) ++ [a])

def IsCycle {n : ℕ} (G : SimpleGraph (Fin n)) (C : List (Fin n)) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ ∀ p ∈ cycEdges C, G.Adj p.1 p.2

noncomputable def cycleFlow {n : ℕ} (G : SimpleGraph (Fin n)) (C : List (Fin n)) : Edge G → ZMod 2 :=
  fun e => if (e.val.1, e.val.2) ∈ cycEdges C ∨ (e.val.2, e.val.1) ∈ cycEdges C then 1 else 0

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

def orient (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def segPt (a b : Point) (t : ℝ) : Point :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

lemma segPt_continuous (a b : Point) : Continuous (segPt a b) := by
  unfold segPt
  fun_prop

lemma segPt_injOn {a b : Point} (hab : a ≠ b) : Function.Injective (segPt a b) := by
  intro t₁ t₂ h
  have h1 := congr_arg Prod.fst h
  have h2 := congr_arg Prod.snd h
  simp only [segPt] at h1 h2
  by_contra hne
  have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
  have hx : a.1 = b.1 := by
    have : (t₁ - t₂) * (b.1 - a.1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsub
    linarith
  have hy : a.2 = b.2 := by
    have : (t₁ - t₂) * (b.2 - a.2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsub
    linarith
  exact hab (Prod.ext hx hy)

lemma segPt_zero (a b : Point) : segPt a b 0 = a := by
  ext <;> simp [segPt]

lemma segPt_one (a b : Point) : segPt a b 1 = b := by
  ext <;> simp [segPt]

/-! ### Part 4.1: Standard Triangle `Δ`, `Ψ_bot`, `Ψ_top`, Minkowski Inversion `Φ`, and `BoxedFramedPlanar` -/

/-- Closed standard triangle `Δ` with vertices `(-1, 0), (1, 0), (0, 1)`. -/
def stdTriClosed : Set Point :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 - |p.1|}

/-- Open standard triangle `int(Δ)`. -/
def stdTriOpen : Set Point :=
  {p | 0 < p.2 ∧ p.2 < 1 - |p.1|}

/-- Upper body `Δ \ {y = 0}`: all points of `Δ` strictly above the bottom edge. -/
def stdTriUp : Set Point :=
  {p | 0 < p.2 ∧ p.2 ≤ 1 - |p.1|}

lemma stdTriOpen_subset_up : stdTriOpen ⊆ stdTriUp := fun _ ⟨h1, h2⟩ => ⟨h1, h2.le⟩
lemma stdTriUp_subset_closed : stdTriUp ⊆ stdTriClosed := fun _ ⟨h1, h2⟩ => ⟨h1.le, h2⟩

/-- Horizontal reflection of `Δ` swapping `(-1, 0)` and `(1, 0)`. -/
def triFlip (p : Point) : Point := (-p.1, p.2)

lemma triFlip_continuous : Continuous triFlip := by unfold triFlip; fun_prop
lemma triFlip_invol (p : Point) : triFlip (triFlip p) = p := by ext <;> simp [triFlip]
lemma triFlip_inj : Function.Injective triFlip := Function.LeftInverse.injective triFlip_invol
lemma triFlip_maps_closed {p : Point} (hp : p ∈ stdTriClosed) : triFlip p ∈ stdTriClosed := by
  simpa [triFlip, stdTriClosed] using hp
lemma triFlip_maps_open {p : Point} (hp : p ∈ stdTriOpen) : triFlip p ∈ stdTriOpen := by
  simpa [triFlip, stdTriOpen] using hp
lemma triFlip_maps_up {p : Point} (hp : p ∈ stdTriUp) : triFlip p ∈ stdTriUp := by
  simpa [triFlip, stdTriUp] using hp

/-- Bottom half map `Ψ_bot (x, y) = (x, y / 2)` mapping `Δ` onto `{0 ≤ y ≤ (1 - |x|) / 2}`. -/
noncomputable def psiBot (p : Point) : Point := (p.1, p.2 / 2)

/-- Top half map `Ψ_top (x, y) = (x, (1 - |x|) / 2 + y / 2)` mapping `Δ` onto `{(1 - |x|) / 2 ≤ y ≤ 1 - |x|}`. -/
noncomputable def psiTop (p : Point) : Point := (p.1, (1 - |p.1|) / 2 + p.2 / 2)

lemma psiBot_continuous : Continuous psiBot := by unfold psiBot; fun_prop
lemma psiTop_continuous : Continuous psiTop := by unfold psiTop; fun_prop

lemma psiBot_inj : Function.Injective psiBot := fun p q h => by
  have h1 := congr_arg Prod.fst h
  have h2 := congr_arg Prod.snd h
  dsimp only [psiBot] at h1 h2
  exact Prod.ext h1 (by linarith)

lemma psiTop_inj : Function.Injective psiTop := fun p q h => by
  have hx := congr_arg Prod.fst h
  have hy := congr_arg Prod.snd h
  dsimp only [psiTop] at hx hy
  rw [hx] at hy
  exact Prod.ext hx (by linarith)

lemma psiBot_bottom (t : ℝ) : psiBot (2 * t - 1, 0) = (2 * t - 1, 0) := by ext <;> simp [psiBot]
lemma psiTop_left : psiTop (-1, 0) = (-1, 0) := by ext <;> simp [psiTop]
lemma psiTop_right : psiTop (1, 0) = (1, 0) := by ext <;> simp [psiTop]

lemma psiBot_maps_closed {p : Point} (hp : p ∈ stdTriClosed) : psiBot p ∈ stdTriClosed := by
  rcases hp with ⟨h1, h2⟩; exact ⟨by simp [psiBot]; linarith, by simp [psiBot]; linarith⟩

lemma psiBot_maps_up_to_open {p : Point} (hp : p ∈ stdTriUp) : psiBot p ∈ stdTriOpen := by
  rcases hp with ⟨h1, h2⟩; exact ⟨by simp [psiBot]; linarith, by simp [psiBot]; linarith⟩

lemma psiTop_maps_closed {p : Point} (hp : p ∈ stdTriClosed) : psiTop p ∈ stdTriClosed := by
  rcases hp with ⟨h1, h2⟩; exact ⟨by simp [psiTop]; linarith, by simp [psiTop]; linarith⟩

lemma psiTop_maps_open {p : Point} (hp : p ∈ stdTriOpen) : psiTop p ∈ stdTriOpen := by
  rcases hp with ⟨h1, h2⟩; exact ⟨by simp [psiTop]; linarith, by simp [psiTop]; linarith⟩

lemma psiTop_maps_up {p : Point} (hp : p ∈ stdTriUp) : psiTop p ∈ stdTriUp := by
  rcases hp with ⟨h1, h2⟩; exact ⟨by simp [psiTop]; linarith, by simp [psiTop]; linarith⟩

lemma disjoint_psiBot_up_psiTop_up : Disjoint (psiBot '' stdTriUp) (psiTop '' stdTriUp) := by
  rw [Set.disjoint_left]
  rintro q ⟨p₁, ⟨hp1a, hp1b⟩, rfl⟩ ⟨p₂, ⟨hp2a, hp2b⟩, h2⟩
  have hx := congr_arg Prod.fst h2
  have hy := congr_arg Prod.snd h2
  simp only [psiBot, psiTop] at hx hy
  rw [hx] at hy
  linarith

/-- Minkowski gauge of `stdTriClosed` centered at `O = (0, 1/3)`. -/
noncomputable def triGauge (u : Point) : ℝ :=
  max (-3 * u.2) (max ((3 / 2) * (u.1 + u.2)) ((3 / 2) * (-u.1 + u.2)))

lemma triGauge_continuous : Continuous triGauge := by unfold triGauge; fun_prop

lemma triGauge_pos {u : Point} (hu : u ≠ (0, 0)) : 0 < triGauge u := by
  by_contra hle; push Not at hle
  have h1 : -3 * u.2 ≤ 0 := le_trans (le_max_left _ _) hle
  have h2 : (3 / 2) * (u.1 + u.2) ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
  have h3 : (3 / 2) * (-u.1 + u.2) ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
  exact hu (Prod.ext (by linarith) (by linarith))

lemma triGauge_smul {c : ℝ} (hc : 0 ≤ c) (u : Point) :
    triGauge (c * u.1, c * u.2) = c * triGauge u := by
  unfold triGauge
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
  congr 1
  · ring
  · congr 1 <;> ring

lemma mem_stdTriClosed_iff_triGauge (p : Point) :
    p ∈ stdTriClosed ↔ triGauge (p.1, p.2 - 1 / 3) ≤ 1 := by
  simp only [stdTriClosed, Set.mem_ofPred_eq, triGauge, max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have ha := (abs_le.mp (show |p.1| ≤ 1 - p.2 by linarith))
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by have : |p.1| ≤ 1 - p.2 := abs_le.mpr ⟨by linarith, by linarith⟩; linarith⟩

lemma mem_stdTriOpen_iff_triGauge (p : Point) :
    p ∈ stdTriOpen ↔ triGauge (p.1, p.2 - 1 / 3) < 1 := by
  simp only [stdTriOpen, Set.mem_ofPred_eq, triGauge, max_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have ha := (abs_lt.mp (show |p.1| < 1 - p.2 by linarith))
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by have : |p.1| < 1 - p.2 := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith⟩

/-- Minkowski-gauge inversion involution `Φ(p) = O + (1 / g(p - O)²) • (p - O)` fixing `∂Δ` pointwise
and mapping `ℝ² \ Δ` homeomorphically onto `int(Δ) \ {O}`! -/
noncomputable def triInv (p : Point) : Point :=
  let u : Point := (p.1, p.2 - 1 / 3)
  let g := triGauge u
  (u.1 / g ^ 2, 1 / 3 + u.2 / g ^ 2)

lemma triInv_gauge {p : Point} (hp : p ≠ (0, 1 / 3)) :
    triGauge ((triInv p).1, (triInv p).2 - 1 / 3) = 1 / triGauge (p.1, p.2 - 1 / 3) := by
  have hu : (p.1, p.2 - 1 / 3) ≠ (0, 0) := fun h => hp (by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2
    exact Prod.ext h1 (by linarith))
  set g := triGauge (p.1, p.2 - 1 / 3)
  have hg : 0 < g := triGauge_pos hu
  have h1 : ((triInv p).1, (triInv p).2 - 1 / 3) =
      ((1 / g ^ 2) * (p.1, p.2 - 1 / 3).1, (1 / g ^ 2) * (p.1, p.2 - 1 / 3).2) := by
    ext <;> simp only [triInv, g] <;> ring
  rw [h1, triGauge_smul (by positivity) (p.1, p.2 - 1 / 3)]
  change 1 / g ^ 2 * g = 1 / g
  field_simp [hg.ne']

lemma triInv_invol {p : Point} (hp : p ≠ (0, 1 / 3)) : triInv (triInv p) = p := by
  have hu : (p.1, p.2 - 1 / 3) ≠ (0, 0) := fun h => hp (by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2
    exact Prod.ext h1 (by linarith))
  set g := triGauge (p.1, p.2 - 1 / 3)
  have hg : 0 < g := triGauge_pos hu
  have hg2 : triGauge ((triInv p).1, (triInv p).2 - 1 / 3) = 1 / g := triInv_gauge hp
  simp only [triInv]
  change (p.1 / g ^ 2 / triGauge ((triInv p).1, (triInv p).2 - 1 / 3) ^ 2,
    1 / 3 + ((1 / 3 + (p.2 - 1 / 3) / g ^ 2) - 1 / 3) / triGauge ((triInv p).1, (triInv p).2 - 1 / 3) ^ 2) = p
  rw [hg2]
  ext
  · dsimp only; field_simp [hg.ne']
  · dsimp only; field_simp [hg.ne']; ring

lemma triInv_injOn : InjOn triInv {p : Point | p ≠ (0, 1 / 3)} := fun p hp q hq h => by
  have := congr_arg triInv h
  rwa [triInv_invol hp, triInv_invol hq] at this

lemma triInv_continuousOn : ContinuousOn triInv {p : Point | p ≠ (0, 1 / 3)} := by
  intro p hp
  have hu : (p.1, p.2 - 1 / 3) ≠ (0, 0) := fun h => hp (by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2
    exact Prod.ext h1 (by linarith))
  have hg_ne : triGauge (p.1, p.2 - 1 / 3) ^ 2 ≠ 0 := (sq_pos_of_pos (triGauge_pos hu)).ne'
  have hgu : Continuous (fun q : Point => triGauge (q.1, q.2 - 1 / 3)) :=
    triGauge_continuous.comp (by fun_prop)
  have hc1 : ContinuousAt (fun q : Point => q.1 / triGauge (q.1, q.2 - 1 / 3) ^ 2) p :=
    (continuous_fst.continuousAt).div ((hgu.pow 2).continuousAt) hg_ne
  have hc2 : ContinuousAt (fun q : Point => 1 / 3 + (q.2 - 1 / 3) / triGauge (q.1, q.2 - 1 / 3) ^ 2) p :=
    continuousAt_const.add (((continuous_snd.sub continuous_const).continuousAt).div ((hgu.pow 2).continuousAt) hg_ne)
  exact (hc1.prodMk hc2).continuousWithinAt

lemma triInv_fix_bottom {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    triInv (2 * t - 1, 0) = (2 * t - 1, 0) := by
  have hg : triGauge (2 * t - 1, (0 : ℝ) - 1 / 3) = 1 := by
    unfold triGauge
    have h1 : -3 * ((0 : ℝ) - 1 / 3) = 1 := by ring
    have h2 : (3 / 2) * (2 * t - 1 + ((0 : ℝ) - 1 / 3)) ≤ 1 := by linarith [ht.2]
    have h3 : (3 / 2) * (-(2 * t - 1) + ((0 : ℝ) - 1 / 3)) ≤ 1 := by linarith [ht.1]
    rw [h1, max_eq_left (max_le h2 h3)]
  simp only [triInv, hg]
  ext <;> norm_num

lemma triInv_maps_outside_to_open {p : Point} (hp : p ∉ stdTriClosed) :
    triInv p ∈ stdTriOpen := by
  have hg1 : 1 < triGauge (p.1, p.2 - 1 / 3) := by
    by_contra hle; push Not at hle; exact hp ((mem_stdTriClosed_iff_triGauge p).mpr hle)
  have hne : p ≠ (0, 1 / 3) := fun h => by
    rw [h] at hg1; simp [triGauge] at hg1; linarith
  rw [mem_stdTriOpen_iff_triGauge, triInv_gauge hne]
  exact (div_lt_one (by linarith)).mpr hg1

/-- Framed planar drawing of `G` inside the standard triangle `Δ` with root edge `e₀` on the bottom edge `[-1, 1] × {0}`
and pairwise disjoint upper frames `frame e : Δ → Δ` for all `e ≠ e₀`. -/
def BoxedFramedPlanar {n : ℕ} (G : SimpleGraph (Fin n)) (e₀ : Edge G) : Prop :=
  ∃ (v : Fin n → Point) (p : Edge G → ℝ → Point) (frame : (e : Edge G) → e ≠ e₀ → Point → Point),
    Function.Injective v ∧
    v e₀.val.1 = (-1, 0) ∧ v e₀.val.2 = (1, 0) ∧
    (∀ w : Fin n, w ≠ e₀.val.1 → w ≠ e₀.val.2 → v w ∈ stdTriOpen) ∧
    p e₀ = (fun t => (2 * t - 1, 0)) ∧
    (∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧ Disjoint (p e '' Ioo 0 1) (range v)) ∧
    (∀ e, e ≠ e₀ → p e '' Ioo 0 1 ⊆ stdTriOpen) ∧
    (∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)) ∧
    (∀ (e : Edge G) (hne : e ≠ e₀),
      ContinuousOn (frame e hne) stdTriClosed ∧
      InjOn (frame e hne) stdTriClosed ∧
      (∀ t ∈ Icc (0 : ℝ) 1, frame e hne (2 * t - 1, 0) = p e t) ∧
      frame e hne '' stdTriUp ⊆ stdTriOpen ∧
      Disjoint (frame e hne '' stdTriUp) (range v) ∧
      (∀ f : Edge G, Disjoint (frame e hne '' stdTriUp) (p f '' Ioo 0 1))) ∧
    (∀ (e : Edge G) (hne : e ≠ e₀) (f : Edge G) (hnf : f ≠ e₀), e ≠ f →
      Disjoint (frame e hne '' stdTriUp) (frame f hnf '' stdTriUp))

/-- Standard affine map sending `Δ = {(-1,0), (1,0), (0,1)}` onto any triangle `(A, B, C)`. -/
noncomputable def triAff (A B C : Point) (p : Point) : Point :=
  (((1 - p.1 - p.2) / 2) * A.1 + ((1 + p.1 - p.2) / 2) * B.1 + p.2 * C.1,
   ((1 - p.1 - p.2) / 2) * A.2 + ((1 + p.1 - p.2) / 2) * B.2 + p.2 * C.2)

lemma triAff_continuous (A B C : Point) : Continuous (triAff A B C) := by unfold triAff; fun_prop

lemma triAff_bottom (A B C : Point) (t : ℝ) : triAff A B C (2 * t - 1, 0) = segPt A B t := by
  ext <;> simp only [triAff, segPt] <;> ring

lemma triAff_orient_AB (A B C p : Point) :
    orient A B (triAff A B C p) = p.2 * orient A B C := by
  simp only [orient, triAff]; ring

lemma triAff_orient_BC (A B C p : Point) :
    orient B C (triAff A B C p) = ((1 - p.1 - p.2) / 2) * orient A B C := by
  simp only [orient, triAff]; ring

lemma triAff_orient_CA (A B C p : Point) :
    orient C A (triAff A B C p) = ((1 + p.1 - p.2) / 2) * orient A B C := by
  simp only [orient, triAff]; ring

lemma triAff_inj {A B C : Point} (h : orient A B C ≠ 0) : Function.Injective (triAff A B C) := by
  intro p q heq
  have h1 := congr_arg (orient A B) heq
  have h2 := congr_arg (orient B C) heq
  rw [triAff_orient_AB, triAff_orient_AB] at h1
  rw [triAff_orient_BC, triAff_orient_BC] at h2
  have hy : p.2 = q.2 := mul_right_cancel₀ h h1
  have hx' : (1 - p.1 - p.2) / 2 = (1 - q.1 - q.2) / 2 := mul_right_cancel₀ h h2
  exact Prod.ext (by linarith) hy

/-- Inverse affine map sending any nondegenerate triangle `(A, B, C)` back onto `Δ`! -/

def ThreeConnGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), IsSubdiv H G → IsThreeConn H →
    ∀ e₀ : Edge H, BoxedFramedPlanar H e₀ ∧ MacLaneRooted H e₀

lemma isSubdiv_refl {n : ℕ} (G : SimpleGraph (Fin n)) : IsSubdiv G G := by
  refine ⟨Function.Embedding.refl (Fin n), fun e => [e.1.1, e.1.2], ?_, ?_, ?_⟩
  · intro e
    refine ⟨List.isChain_cons_cons.mpr ⟨e.2.2, List.isChain_singleton _⟩, ?_, rfl, rfl⟩
    simp [G.ne_of_adj e.2.2]
  · intro e v hv; simp at hv
  · intro e₁ e₂ _; simp

/-! ### Part 4.3: 2-Cut Decomposition, Geometric (`BoxedFramedPlanar`) & Algebraic (`MacLaneRooted`) Gluing -/

/-- Helper: `K_3` (`n = 3` and `IsTwoConn G`) satisfies `BoxedFramedPlanar G e₀ ∧ MacLaneRooted G e₀`! -/
lemma twoConn_three_boxed_and_macLane {G : SimpleGraph (Fin 3)} (h2 : IsTwoConn G) (e₀ : Edge G) :
    BoxedFramedPlanar G e₀ ∧ MacLaneRooted G e₀ := by
  -- Every pair of distinct vertices in a 2-connected graph on Fin 3 is adjacent!
  have hcomplete : ∀ u v : Fin 3, u ≠ v → G.Adj u v := by
    intro u v huv
    -- Third vertex c ≠ u, v
    have hc_ex : ∃ c : Fin 3, c ≠ u ∧ c ≠ v := by fin_cases u <;> fin_cases v <;> decide
    obtain ⟨c, hcu, hcv⟩ := hc_ex
    obtain ⟨P, hch, hh, hl, hno⟩ := h2.2 c u v hcu.symm hcv.symm
    obtain ⟨Q, hQch, hQnd, hQh, hQl, hQsub⟩ := simple_path_of_chain P u v hch hh hl
    cases Q with
    | nil => simp at hQh
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hQh; subst x
      cases t with
      | nil => simp at hQl; exact absurd hQl huv
      | cons y s =>
        cases s with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hQl; subst y
          exact (List.isChain_cons_cons.mp hQch).1
        | cons z r =>
          exfalso
          have hmem : y ∈ u :: y :: z :: r := by simp
          have hyc : y ≠ c := hno y (hQsub y hmem)
          have hyu : y ≠ u := fun h => (List.nodup_cons.mp hQnd).1 (by simp [h])
          have hyv : y ≠ v := by
            have hvl : v ∈ z :: r := List.mem_of_getLast? (by simpa using hQl)
            intro h; exact (List.nodup_cons.mp (List.nodup_cons.mp hQnd).2).1 (h ▸ hvl)
          fin_cases u <;> fin_cases v <;> fin_cases c <;> fin_cases y <;> simp_all
  -- Third vertex w₃ ≠ e₀.1, e₀.2
  have hw3_ex : ∃ w₃ : Fin 3, w₃ ≠ e₀.val.1 ∧ w₃ ≠ e₀.val.2 := by
    have haux : ∀ u v : Fin 3, u < v → ∃ w₃ : Fin 3, w₃ ≠ u ∧ w₃ ≠ v := by decide
    exact haux e₀.val.1 e₀.val.2 e₀.2.1
  obtain ⟨w₃, hw31, hw32⟩ := hw3_ex
  have hw3_all : ∀ w : Fin 3, w = e₀.val.1 ∨ w = e₀.val.2 ∨ w = w₃ := by
    have haux : ∀ u v w₃ w : Fin 3, u < v → w₃ ≠ u → w₃ ≠ v → w = u ∨ w = v ∨ w = w₃ := by decide
    exact fun w => haux e₀.val.1 e₀.val.2 w₃ w e₀.2.1 hw31 hw32
  constructor
  · -- BoxedFramedPlanar G e₀: put e₀.1 at (-1,0), e₀.2 at (1,0), w₃ at (0, 1/2)!
    let A : Point := (-1, 0)
    let B : Point := (1, 0)
    let C : Point := (0, 1 / 2)
    let vMap : Fin 3 → Point := fun w => if w = e₀.val.1 then A else if w = e₀.val.2 then B else C
    let pMap : Edge G → ℝ → Point := fun e t =>
      if e = e₀ then (2 * t - 1, 0) else segPt (vMap e.val.1) (vMap e.val.2) t
    -- Apexes for the two non-e₀ edges:
    -- Edge {e₀.1, w₃}: apex (-1/2, 3/8) (lies in x < 0, above seg A C, inside stdTriOpen!)
    -- Edge {e₀.2, w₃}: apex (1/2, 3/8) (lies in x > 0, above seg B C, inside stdTriOpen!)
    let apexOf : Edge G → Point := fun e =>
      if e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 then (-1 / 2, 3 / 8) else (1 / 2, 3 / 8)
    let frameMap : (e : Edge G) → e ≠ e₀ → Point → Point := fun e _ p =>
      triAff (vMap e.val.1) (vMap e.val.2) (apexOf e) p
    have hv1 : vMap e₀.val.1 = A := by simp [vMap]
    have hv2 : vMap e₀.val.2 = B := by simp [vMap, (ne_of_lt e₀.2.1).symm]
    have hv3 : vMap w₃ = C := by simp [vMap, hw31, hw32]
    have hv_inj : Function.Injective vMap := by
      intro x y h
      rcases hw3_all x with rfl | rfl | rfl <;> rcases hw3_all y with rfl | rfl | rfl <;>
        simp [hv1, hv2, hv3, A, B, C] at h ⊢ <;> norm_num at h
    have he_cases : ∀ e : Edge G, e = e₀ ∨
        ((e.val.1 = e₀.val.1 ∧ e.val.2 = w₃) ∨ (e.val.1 = w₃ ∧ e.val.2 = e₀.val.1)) ∨
        ((e.val.1 = e₀.val.2 ∧ e.val.2 = w₃) ∨ (e.val.1 = w₃ ∧ e.val.2 = e₀.val.2)) := by
      intro e
      have hne := ne_of_lt e.2.1
      rcases hw3_all e.val.1 with h1 | h1 | h1 <;> rcases hw3_all e.val.2 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · left; exact Subtype.ext (Prod.ext h1 h2)
      · right; left; exact Or.inl ⟨h1, h2⟩
      · have hlt1 := e.2.1; have hlt2 := e₀.2.1; rw [h1, h2] at hlt1; exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · exact absurd (h1.trans h2.symm) hne
      · right; right; exact Or.inl ⟨h1, h2⟩
      · right; left; exact Or.inr ⟨h1, h2⟩
      · right; right; exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hne
    -- Key geometry: segOpen A C has x ∈ (-1, 0), y = (x + 1)/2; segOpen B C has x ∈ (0, 1), y = (1 - x)/2;
    -- frame of {e₀.1, w₃} on stdTriUp has x ∈ (-1, 0) and (x + 1)/2 < y < 1 + x!
    -- frame of {e₀.2, w₃} on stdTriUp has x ∈ (0, 1) and (1 - x)/2 < y < 1 - x!
    have hframe_L : ∀ (e : Edge G) (hne : e ≠ e₀),
        ((e.val.1 = e₀.val.1 ∧ e.val.2 = w₃) ∨ (e.val.1 = w₃ ∧ e.val.2 = e₀.val.1)) →
        ∀ p ∈ stdTriUp,
          -1 < (frameMap e hne p).1 ∧ (frameMap e hne p).1 < 0 ∧
            ((frameMap e hne p).1 + 1) / 2 < (frameMap e hne p).2 ∧ (frameMap e hne p).2 < 1 + (frameMap e hne p).1 := by
      intro e hne hc p ⟨hp1, hp2⟩
      have ha := abs_le.mp (show |p.1| ≤ 1 - p.2 by linarith)
      have hap : apexOf e = (-1 / 2, 3 / 8) := by
        dsimp only [apexOf]; rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp [h1]
        · simp [h2]
      dsimp only [frameMap]; rw [hap]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hv1, hv3]; dsimp only [triAff, A, C]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [h1, h2, hv1, hv3]; dsimp only [triAff, A, C]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hframe_R : ∀ (e : Edge G) (hne : e ≠ e₀),
        ((e.val.1 = e₀.val.2 ∧ e.val.2 = w₃) ∨ (e.val.1 = w₃ ∧ e.val.2 = e₀.val.2)) →
        ∀ p ∈ stdTriUp,
          0 < (frameMap e hne p).1 ∧ (frameMap e hne p).1 < 1 ∧
            (1 - (frameMap e hne p).1) / 2 < (frameMap e hne p).2 ∧ (frameMap e hne p).2 < 1 - (frameMap e hne p).1 := by
      intro e hne hc p ⟨hp1, hp2⟩
      have ha := abs_le.mp (show |p.1| ≤ 1 - p.2 by linarith)
      have hap : apexOf e = (1 / 2, 3 / 8) := by
        dsimp only [apexOf]
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_neg]; rintro (ha1 | ha2)
          · exact ne_of_lt e₀.2.1 (ha1.symm.trans h1)
          · exact hw31 (h2.symm.trans ha2)
        · rw [if_neg]; rintro (ha1 | ha2)
          · exact hw31 (h1.symm.trans ha1)
          · exact ne_of_lt e₀.2.1 (ha2.symm.trans h2)
      dsimp only [frameMap]; rw [hap]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hv2, hv3]; dsimp only [triAff, B, C]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [h1, h2, hv2, hv3]; dsimp only [triAff, B, C]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hseg_L : ∀ (e : Edge G),
        ((e.val.1 = e₀.val.1 ∧ e.val.2 = w₃) ∨ (e.val.1 = w₃ ∧ e.val.2 = e₀.val.1)) →
        ∀ t ∈ Ioo (0 : ℝ) 1,
          -1 < (segPt (vMap e.val.1) (vMap e.val.2) t).1 ∧ (segPt (vMap e.val.1) (vMap e.val.2) t).1 < 0 ∧
            (segPt (vMap e.val.1) (vMap e.val.2) t).2 = ((segPt (vMap e.val.1) (vMap e.val.2) t).1 + 1) / 2 := by
      intro e hc t ⟨ht0, ht1⟩
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2, hv1, hv3]; dsimp only [segPt, A, C]; exact ⟨by linarith, by linarith, by ring⟩)
    have hseg_R : ∀ (e : Edge G),
        ((e.val.1 = e₀.val.2 ∧ e.val.2 = w₃) ∨ (e.val.1 = w₃ ∧ e.val.2 = e₀.val.2)) →
        ∀ t ∈ Ioo (0 : ℝ) 1,
          0 < (segPt (vMap e.val.1) (vMap e.val.2) t).1 ∧ (segPt (vMap e.val.1) (vMap e.val.2) t).1 < 1 ∧
            (segPt (vMap e.val.1) (vMap e.val.2) t).2 = (1 - (segPt (vMap e.val.1) (vMap e.val.2) t).1) / 2 := by
      intro e hc t ⟨ht0, ht1⟩
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2, hv2, hv3]; dsimp only [segPt, B, C]; exact ⟨by linarith, by linarith, by ring⟩)
    refine ⟨vMap, pMap, frameMap, hv_inj, hv1, hv2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw1 hw2
      rcases hw3_all w with rfl | rfl | rfl
      · exact absurd rfl hw1
      · exact absurd rfl hw2
      · rw [hv3]; simp [C, stdTriOpen]; norm_num
    · funext t; simp [pMap]
    · intro e
      by_cases he : e = e₀
      · subst he
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [pMap, ↓reduceIte]; exact (by fun_prop : Continuous fun t : ℝ => (2 * t - 1, (0 : ℝ))).continuousOn
        · intro t₁ _ t₂ _ h; simp only [pMap, ↓reduceIte, Prod.mk.injEq] at h; linarith
        · simp [pMap, hv1, A]
        · simp [pMap, hv2, B]; norm_num
        · rw [Set.disjoint_left]; rintro q ⟨t, ⟨ht0, ht1⟩, h1⟩ ⟨w, h2⟩
          simp only [pMap, ↓reduceIte] at h1
          rcases hw3_all w with rfl | rfl | rfl <;> rw [← h2] at h1
          · rw [hv1] at h1; simp only [A, Prod.mk.injEq] at h1; linarith
          · rw [hv2] at h1; simp only [B, Prod.mk.injEq] at h1; linarith
          · rw [hv3] at h1; simp only [C, Prod.mk.injEq] at h1; norm_num at h1
      · have hp_eq : pMap e = segPt (vMap e.val.1) (vMap e.val.2) := by funext t; simp [pMap, he]
        rw [hp_eq]
        refine ⟨(segPt_continuous _ _).continuousOn,
          (segPt_injOn fun h => ne_of_lt e.2.1 (hv_inj h)).injOn, segPt_zero _ _, segPt_one _ _, ?_⟩
        rw [Set.disjoint_left]; rintro q ⟨t, ht, rfl⟩ ⟨w, hw⟩
        rcases he_cases e with h0 | hL | hR
        · exact absurd h0 he
        · have hs := hseg_L e hL t ht
          rcases hw3_all w with rfl | rfl | rfl <;> [rw [hv1] at hw; rw [hv2] at hw; rw [hv3] at hw] <;>
            (have h1 := congr_arg Prod.fst hw; have h2 := congr_arg Prod.snd hw; dsimp only [A, B, C] at h1 h2; linarith)
        · have hs := hseg_R e hR t ht
          rcases hw3_all w with rfl | rfl | rfl <;> [rw [hv1] at hw; rw [hv2] at hw; rw [hv3] at hw] <;>
            (have h1 := congr_arg Prod.fst hw; have h2 := congr_arg Prod.snd hw; dsimp only [A, B, C] at h1 h2; linarith)
    · intro e hne
      rintro _ ⟨t, ht, rfl⟩
      simp only [pMap, if_neg hne, stdTriOpen, Set.mem_ofPred_eq]
      rcases he_cases e with h0 | hL | hR
      · exact absurd h0 hne
      · have hs := hseg_L e hL t ht; rw [abs_of_neg hs.2.1]; constructor <;> linarith
      · have hs := hseg_R e hR t ht; rw [abs_of_pos hs.1]; constructor <;> linarith
    · intro e₁ e₂ hne
      rw [Set.disjoint_left]; rintro q ⟨t₁, ht1, h1⟩ ⟨t₂, ht2, h2⟩
      have h1_0 : e₁ = e₀ → q.2 = 0 := fun h => by subst h; simp only [pMap, ↓reduceIte] at h1; rw [← h1]
      have h2_0 : e₂ = e₀ → q.2 = 0 := fun h => by subst h; simp only [pMap, ↓reduceIte] at h2; rw [← h2]
      have hneq_LR : ∀ a b : Edge G, a ≠ b →
          (((a.val.1 = e₀.val.1 ∧ a.val.2 = w₃) ∨ (a.val.1 = w₃ ∧ a.val.2 = e₀.val.1)) →
           ((b.val.1 = e₀.val.1 ∧ b.val.2 = w₃) ∨ (b.val.1 = w₃ ∧ b.val.2 = e₀.val.1)) → False) ∧
          (((a.val.1 = e₀.val.2 ∧ a.val.2 = w₃) ∨ (a.val.1 = w₃ ∧ a.val.2 = e₀.val.2)) →
           ((b.val.1 = e₀.val.2 ∧ b.val.2 = w₃) ∨ (b.val.1 = w₃ ∧ b.val.2 = e₀.val.2)) → False) := by
        intro a b hab; constructor
        · rintro (⟨h1a, h2a⟩ | ⟨h1a, h2a⟩) (⟨h1b, h2b⟩ | ⟨h1b, h2b⟩)
          · exact hab (Subtype.ext (Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)))
          · have ha := a.2.1; have hb := b.2.1; rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; exact lt_asymm ha hb
          · have ha := a.2.1; have hb := b.2.1; rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; exact lt_asymm ha hb
          · exact hab (Subtype.ext (Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)))
        · rintro (⟨h1a, h2a⟩ | ⟨h1a, h2a⟩) (⟨h1b, h2b⟩ | ⟨h1b, h2b⟩)
          · exact hab (Subtype.ext (Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)))
          · have ha := a.2.1; have hb := b.2.1; rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; exact lt_asymm ha hb
          · have ha := a.2.1; have hb := b.2.1; rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; exact lt_asymm ha hb
          · exact hab (Subtype.ext (Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)))
      rcases he_cases e₁ with h10 | h1L | h1R <;> rcases he_cases e₂ with h20 | h2L | h2R
      · exact hne (h10.trans h20.symm)
      · have hq0 := h1_0 h10; have hs := hseg_L e₂ h2L t₂ ht2
        have h2' : segPt (vMap e₂.val.1) (vMap e₂.val.2) t₂ = q := by simpa [pMap, show e₂ ≠ e₀ from fun h => hne (h10.trans h.symm)] using h2
        rw [h2'] at hs; linarith
      · have hq0 := h1_0 h10; have hs := hseg_R e₂ h2R t₂ ht2
        have h2' : segPt (vMap e₂.val.1) (vMap e₂.val.2) t₂ = q := by simpa [pMap, show e₂ ≠ e₀ from fun h => hne (h10.trans h.symm)] using h2
        rw [h2'] at hs; linarith
      · have hq0 := h2_0 h20; have hs := hseg_L e₁ h1L t₁ ht1
        have h1' : segPt (vMap e₁.val.1) (vMap e₁.val.2) t₁ = q := by simpa [pMap, show e₁ ≠ e₀ from fun h => hne (h.trans h20.symm)] using h1
        rw [h1'] at hs; linarith
      · exact (hneq_LR e₁ e₂ hne).1 h1L h2L
      · have hs1 := hseg_L e₁ h1L t₁ ht1; have hs2 := hseg_R e₂ h2R t₂ ht2
        have h1' : segPt (vMap e₁.val.1) (vMap e₁.val.2) t₁ = q := by
          have : e₁ ≠ e₀ := fun h => by rw [h] at h1L; rcases h1L with ⟨_, hb⟩ | ⟨ha, _⟩; exact hw32 hb.symm; exact hw31 ha.symm
          simpa [pMap, this] using h1
        have h2' : segPt (vMap e₂.val.1) (vMap e₂.val.2) t₂ = q := by
          have : e₂ ≠ e₀ := fun h => by rw [h] at h2R; rcases h2R with ⟨ha, _⟩ | ⟨ha, _⟩; exact ne_of_lt e₀.2.1 ha; exact hw31 ha.symm
          simpa [pMap, this] using h2
        rw [h1'] at hs1; rw [h2'] at hs2; linarith
      · have hq0 := h2_0 h20; have hs := hseg_R e₁ h1R t₁ ht1
        have h1' : segPt (vMap e₁.val.1) (vMap e₁.val.2) t₁ = q := by simpa [pMap, show e₁ ≠ e₀ from fun h => hne (h.trans h20.symm)] using h1
        rw [h1'] at hs; linarith
      · have hs1 := hseg_R e₁ h1R t₁ ht1; have hs2 := hseg_L e₂ h2L t₂ ht2
        have h1' : segPt (vMap e₁.val.1) (vMap e₁.val.2) t₁ = q := by
          have : e₁ ≠ e₀ := fun h => by rw [h] at h1R; rcases h1R with ⟨ha, _⟩ | ⟨ha, _⟩; exact ne_of_lt e₀.2.1 ha; exact hw31 ha.symm
          simpa [pMap, this] using h1
        have h2' : segPt (vMap e₂.val.1) (vMap e₂.val.2) t₂ = q := by
          have : e₂ ≠ e₀ := fun h => by rw [h] at h2L; rcases h2L with ⟨_, hb⟩ | ⟨ha, _⟩; exact hw32 hb.symm; exact hw31 ha.symm
          simpa [pMap, this] using h2
        rw [h1'] at hs1; rw [h2'] at hs2; linarith
      · exact (hneq_LR e₁ e₂ hne).2 h1R h2R
    · intro e hne
      have hor_ne : orient (vMap e.val.1) (vMap e.val.2) (apexOf e) ≠ 0 := by
        rcases he_cases e with h0 | hL | hR
        · exact absurd h0 hne
        · have hap : apexOf e = (-1 / 2, 3 / 8) := by
            dsimp only [apexOf]; rcases hL with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp [h1]
            · simp [h2]
          rw [hap]; rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2, hv1, hv3]; simp [orient, A, C]; norm_num)
        · have hap : apexOf e = (1 / 2, 3 / 8) := by
            dsimp only [apexOf]; rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [if_neg]; rintro (ha | hb))
            · exact ne_of_lt e₀.2.1 (ha.symm.trans h1)
            · exact hw31 (h2.symm.trans hb)
            · exact hw31 (h1.symm.trans ha)
            · exact ne_of_lt e₀.2.1 (hb.symm.trans h2)
          rw [hap]; rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2, hv2, hv3]; simp [orient, B, C]; norm_num)
      refine ⟨(triAff_continuous _ _ _).continuousOn, (triAff_inj hor_ne).injOn,
        fun t _ => by simp [frameMap, pMap, if_neg hne, triAff_bottom], ?_, ?_, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        simp only [stdTriOpen, Set.mem_ofPred_eq]
        rcases he_cases e with h0 | hL | hR
        · exact absurd h0 hne
        · have hf := hframe_L e hne hL p hp; rw [abs_of_neg hf.2.1]; constructor <;> linarith
        · have hf := hframe_R e hne hR p hp; rw [abs_of_pos hf.1]; constructor <;> linarith
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨w, hw⟩
        rcases he_cases e with h0 | hL | hR
        · exact absurd h0 hne
        · have hf := hframe_L e hne hL p hp
          rcases hw3_all w with rfl | rfl | rfl <;> [rw [hv1] at hw; rw [hv2] at hw; rw [hv3] at hw] <;>
            (have h1 := congr_arg Prod.fst hw; have h2 := congr_arg Prod.snd hw; dsimp only [A, B, C] at h1 h2; linarith)
        · have hf := hframe_R e hne hR p hp
          rcases hw3_all w with rfl | rfl | rfl <;> [rw [hv1] at hw; rw [hv2] at hw; rw [hv3] at hw] <;>
            (have h1 := congr_arg Prod.fst hw; have h2 := congr_arg Prod.snd hw; dsimp only [A, B, C] at h1 h2; linarith)
      · intro f
        rw [Set.disjoint_left]; rintro q ⟨p, hp, rfl⟩ ⟨t, ht, hft⟩
        rcases he_cases e with h0 | hL | hR
        · exact absurd h0 hne
        · have hf := hframe_L e hne hL p hp
          rcases he_cases f with hf0 | hfL | hfR
          · subst hf0; simp only [pMap, ↓reduceIte] at hft
            have h2 := congr_arg Prod.snd hft; dsimp only at h2; linarith
          · have hs := hseg_L f hfL t ht
            have hfne : f ≠ e₀ := fun h => by rw [h] at hfL; rcases hfL with ⟨_, hb⟩ | ⟨ha, _⟩; exact hw32 hb.symm; exact hw31 ha.symm
            simp only [pMap, if_neg hfne] at hft; rw [hft] at hs; linarith
          · have hs := hseg_R f hfR t ht
            have hfne : f ≠ e₀ := fun h => by rw [h] at hfR; rcases hfR with ⟨ha, _⟩ | ⟨ha, _⟩; exact ne_of_lt e₀.2.1 ha; exact hw31 ha.symm
            simp only [pMap, if_neg hfne] at hft; rw [hft] at hs; linarith
        · have hf := hframe_R e hne hR p hp
          rcases he_cases f with hf0 | hfL | hfR
          · subst hf0; simp only [pMap, ↓reduceIte] at hft
            have h2 := congr_arg Prod.snd hft; dsimp only at h2; linarith
          · have hs := hseg_L f hfL t ht
            have hfne : f ≠ e₀ := fun h => by rw [h] at hfL; rcases hfL with ⟨_, hb⟩ | ⟨ha, _⟩; exact hw32 hb.symm; exact hw31 ha.symm
            simp only [pMap, if_neg hfne] at hft; rw [hft] at hs; linarith
          · have hs := hseg_R f hfR t ht
            have hfne : f ≠ e₀ := fun h => by rw [h] at hfR; rcases hfR with ⟨ha, _⟩ | ⟨ha, _⟩; exact ne_of_lt e₀.2.1 ha; exact hw31 ha.symm
            simp only [pMap, if_neg hfne] at hft; rw [hft] at hs; linarith
    · intro e₁ hne1 e₂ hne2 hne12
      rw [Set.disjoint_left]; rintro q ⟨p₁, hp1, rfl⟩ ⟨p₂, hp2, heq⟩
      rcases he_cases e₁ with h10 | h1L | h1R <;> rcases he_cases e₂ with h20 | h2L | h2R
      · exact absurd h10 hne1
      · exact absurd h10 hne1
      · exact absurd h10 hne1
      · exact absurd h20 hne2
      · rcases h1L with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;> rcases h2L with ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩
        · exact hne12 (Subtype.ext (Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)))
        · have ha := e₁.2.1; have hb := e₂.2.1; rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; exact lt_asymm ha hb
        · have ha := e₁.2.1; have hb := e₂.2.1; rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; exact lt_asymm ha hb
        · exact hne12 (Subtype.ext (Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)))
      · have hf1 := hframe_L e₁ hne1 h1L p₁ hp1; have hf2 := hframe_R e₂ hne2 h2R p₂ hp2
        rw [heq] at hf2; linarith
      · exact absurd h20 hne2
      · have hf1 := hframe_R e₁ hne1 h1R p₁ hp1; have hf2 := hframe_L e₂ hne2 h2L p₂ hp2
        rw [heq] at hf2; linarith
      · rcases h1R with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;> rcases h2R with ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩
        · exact hne12 (Subtype.ext (Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)))
        · have ha := e₁.2.1; have hb := e₂.2.1; rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; exact lt_asymm ha hb
        · have ha := e₁.2.1; have hb := e₂.2.1; rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; exact lt_asymm ha hb
        · exact hne12 (Subtype.ext (Prod.ext (h1a.trans h1b.symm) (h2a.trans h2b.symm)))
  · -- MacLaneRooted G e₀: k = 1, single constant-1 flow on all 3 edges of K_3!
    let _ := Fintype.ofFinite (Edge G)
    let e₁ : Edge G := mkEdge (hcomplete (0 : Fin 3) 1 (by decide))
    let e₂ : Edge G := mkEdge (hcomplete (0 : Fin 3) 2 (by decide))
    let e₃ : Edge G := mkEdge (hcomplete (1 : Fin 3) 2 (by decide))
    have huniv : (Finset.univ : Finset (Edge G)) = {e₁, e₂, e₃} := by
      ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases e with ⟨⟨a, b⟩, hlt', hadj⟩
      fin_cases a <;> fin_cases b <;> dsimp only at hlt' <;>
        first | exact absurd hlt' (by decide) | simp_all [e₁, e₂, e₃, mkEdge]
    have h12 : e₁ ≠ e₂ := fun h => by have := congr_arg Subtype.val h; simp [e₁, e₂, mkEdge] at this
    have h13 : e₁ ≠ e₃ := fun h => by have := congr_arg Subtype.val h; simp [e₁, e₃, mkEdge] at this
    have h23 : e₂ ≠ e₃ := fun h => by have := congr_arg Subtype.val h; simp [e₂, e₃, mkEdge] at this
    refine ⟨1, fun _ _ => 1, ?_, ?_, ?_, ?_⟩
    · intro _ v
      dsimp only [IsFlow]
      rw [show (Finset.univ : Finset (Edge G)) = {e₁, e₂, e₃} from by convert huniv]
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
      fin_cases v <;> simp [e₁, e₂, e₃, mkEdge] <;> decide
    · intro x hx
      refine ⟨fun _ => x e₀, ?_, ?_⟩
      · intro e
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
        have hv0 := hx 0; have hv1 := hx 1
        rw [show (Finset.univ : Finset (Edge G)) = {e₁, e₂, e₃} from by convert huniv] at hv0 hv1
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hv0 hv1
        simp only [e₁, e₂, e₃, mkEdge, show (0 : Fin 3) < 1 by decide, show (0 : Fin 3) < 2 by decide,
          show (1 : Fin 3) < 2 by decide, ↓reduceDIte, show (0 : Fin 3) ≠ 1 by decide,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 0 by decide, or_self, or_true, true_or, ↓reduceIte, add_zero, zero_add] at hv0 hv1
        have heq12 : x e₁ = x e₂ := CharTwo.add_eq_zero.mp hv0
        have heq13 : x e₁ = x e₃ := CharTwo.add_eq_zero.mp hv1
        have hm1 : e ∈ ({e₁, e₂, e₃} : Finset (Edge G)) := by rw [← huniv]; exact Finset.mem_univ _
        have hm0 : e₀ ∈ ({e₁, e₂, e₃} : Finset (Edge G)) := by rw [← huniv]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm0
        rcases hm1 with rfl | rfl | rfl <;> rcases hm0 with rfl | rfl | rfl <;>
          first | rfl | exact heq12 | exact heq12.symm | exact heq13 | exact heq13.symm |
            exact heq12.symm.trans heq13 | exact heq13.symm.trans heq12
      · intro c hc
        funext i; fin_cases i
        have := hc e₀
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one] at this
        exact this.symm
    · intro e
      calc Nat.card {i : Fin 1 // (1 : ZMod 2) ≠ 0} ≤ Nat.card (Fin 1) :=
            Finite.card_subtype_le _
        _ = 1 := by simp
        _ ≤ 2 := by omega
    · calc Nat.card {i : Fin 1 // (1 : ZMod 2) ≠ 0} ≤ Nat.card (Fin 1) :=
            Finite.card_subtype_le _
        _ = 1 := by simp

/-- Helper: if a chain `P` starts in `S` and ends outside `S ∪ A`, and `IsSepSet G A S`,
then some vertex of `P` lies in `A`! -/
lemma chain_hits_sep {n : ℕ} {G : SimpleGraph (Fin n)} {A S : Finset (Fin n)}
    (hsep : IsSepSet G A S) :
    ∀ (P : List (Fin n)) (u v : Fin n), P.IsChain G.Adj → P.head? = some u → P.getLast? = some v →
      u ∈ S → v ∉ S → ∃ w ∈ P, w ∈ A := by
  intro P
  induction P with
  | nil => intro _ _ _ hh; simp at hh
  | cons x t ih =>
    intro u v hch hh hl hu hv
    simp only [List.head?_cons, Option.some.injEq] at hh; subst x
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst v
      exact absurd hu hv
    | cons y r =>
      have hxy : G.Adj u y := (List.isChain_cons_cons.mp hch).1
      have ht_ch : (y :: r).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
      have ht_l : (y :: r).getLast? = some v := by simpa [List.getLast?_cons_cons] using hl
      rcases hsep.2.2.2 u hu y hxy with hyS | hyA
      · obtain ⟨w, hw_mem, hwA⟩ := ih y v ht_ch rfl ht_l hyS hv
        exact ⟨w, List.mem_cons_of_mem _ hw_mem, hwA⟩
      · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, hyA⟩

/-- In a 2-connected graph with separating pair `{a, b}` and side `S` (`IsSepSet G {a, b} S`),
there is a simple path `Q` from `a` to `b` whose internal vertices all lie in `S` (and `Q.length ≥ 3`)! -/
lemma exists_internal_path_through_sep {n : ℕ} {G : SimpleGraph (Fin n)} (h2 : IsTwoConn G)
    {a b : Fin n} (hab : a ≠ b) {S : Finset (Fin n)} (hsep : IsSepSet G {a, b} S) :
    ∃ Q : List (Fin n), Q.IsChain G.Adj ∧ Q.Nodup ∧
      Q.head? = some a ∧ Q.getLast? = some b ∧
      3 ≤ Q.length ∧ ∀ w ∈ Q.tail.dropLast, w ∈ S := by
  obtain ⟨z, hzS⟩ := hsep.1
  have hza : z ≠ a := fun h => Finset.disjoint_left.mp hsep.2.1 hzS (by simp [h])
  have hzb : z ≠ b := fun h => Finset.disjoint_left.mp hsep.2.1 hzS (by simp [h])
  -- Simple path P₁ from z to a avoiding b; truncate at first hit of a -> all earlier vertices lie in S!
  obtain ⟨P₁₀, hP1ch, hP1h, hP1l, hP1nob⟩ := h2.2 b z a hzb hab
  obtain ⟨P₁, h1ch, h1nd, h1h, h1l, h1sub⟩ := simple_path_of_chain P₁₀ z a hP1ch hP1h hP1l
  -- Simple path P₂ from z to b avoiding a; all vertices before b lie in S!
  obtain ⟨P₂₀, hP2ch, hP2h, hP2l, hP2noa⟩ := h2.2 a z b hza hab.symm
  obtain ⟨P₂, h2ch, h2nd, h2h, h2l, h2sub⟩ := simple_path_of_chain P₂₀ z b hP2ch hP2h hP2l
  -- Helper: any simple path starting in S, avoiding y, ending at x (with {x, y} = {a, b}), has all dropLast vertices in S!
  have hall_in_S : ∀ (P : List (Fin n)) (x y : Fin n),
      ({x, y} : Finset (Fin n)) = {a, b} →
      P.IsChain G.Adj → P.Nodup → P.head? = some z → P.getLast? = some x → (∀ w ∈ P, w ≠ y) →
      ∀ w ∈ P.dropLast, w ∈ S := by
    intro P x y hpair hch hnd hh hl hnoy w hw
    have hPne : P ≠ [] := by intro h; rw [h] at hh; simp at hh
    have hwx : w ≠ x := by
      have hlast : P.getLast hPne = x := Option.some.inj ((List.getLast?_eq_some_getLast hPne).symm.trans hl)
      have heq := List.dropLast_append_getLast hPne
      rw [hlast] at heq
      have hnd2 := hnd; rw [← heq, List.nodup_append] at hnd2
      exact fun h => hnd2.2.2 w hw x (by simp) h
    -- Prefix of P up to w avoids {x, y} = {a, b}, so cannot leave S!
    obtain ⟨idx, hidx_lt, hw_eq⟩ := List.mem_iff_getElem.mp hw
    have hidx_P : idx < P.length := lt_of_lt_of_le hidx_lt (by simp)
    let pref := P.take (idx + 1)
    have hpref_ch : pref.IsChain G.Adj := hch.take (idx + 1)
    have hpref_h : pref.head? = some z := by
      cases hP : P with
      | nil => exact absurd hP hPne
      | cons hd tl => rw [hP] at hh; dsimp only [pref]; rw [hP, List.take_succ_cons, List.head?_cons]; exact hh
    have hpref_l : pref.getLast? = some w := by
      have hlen : pref.length = idx + 1 := List.length_take_of_le (by omega)
      have hne : pref ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      congr 1
      have h1 : pref[pref.length - 1]'(by omega) = P[idx]'hidx_P := by
        simp [pref, hlen]
      rw [h1, ← hw_eq, List.getElem_dropLast]
    by_contra hw_not_S
    obtain ⟨u, hu_pref, hu_ab⟩ := chain_hits_sep hsep pref z w hpref_ch hpref_h hpref_l hzS hw_not_S
    have hu_P : u ∈ P := List.mem_of_mem_take hu_pref
    rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hu_ab
    rcases hu_ab with hux | huy
    · -- x ∈ pref = P.take (idx + 1) contradicts x being the LAST element (index P.length - 1 > idx) of Nodup P!
      rw [hux] at hu_pref
      have hidx_x : idx < P.length - 1 := by simp [List.length_dropLast] at hidx_lt; omega
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu_pref
      have hj_le : j ≤ idx := by
        have hlt' : j < pref.length := hj_lt
        have hlen : pref.length = idx + 1 := List.length_take_of_le (show idx + 1 ≤ P.length by omega)
        omega
      have hPj : P[j]'(by omega) = x := by rw [← hj_eq]; dsimp only [pref]; rw [List.getElem_take]
      have hPlast : P[P.length - 1]'(by omega) = x := by
        rw [← List.getLast_eq_getElem hPne]
        exact Option.some.inj ((List.getLast?_eq_some_getLast hPne).symm.trans hl)
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have : (⟨j, by omega⟩ : Fin P.length) = ⟨P.length - 1, by omega⟩ := hinj (hPj.trans hPlast.symm)
      have := congr_arg Fin.val this; dsimp only at this; omega
    · exact hnoy u hu_P huy
  have h1S : ∀ w ∈ P₁.dropLast, w ∈ S :=
    hall_in_S P₁ a b rfl h1ch h1nd h1h h1l (fun w hw => hP1nob w (h1sub w hw))
  have h2S : ∀ w ∈ P₂.dropLast, w ∈ S :=
    hall_in_S P₂ b a (by ext u; simp [or_comm]) h2ch h2nd h2h h2l (fun w hw => hP2noa w (h2sub w hw))
  -- Reverse P₁ to go from a to z; take FIRST vertex of P₁.reverse that appears in P₂!
  let R₁ := P₁.reverse
  have hR1ch : R₁.IsChain G.Adj := List.isChain_reverse.mpr (h1ch.imp fun _ _ h => h.symm)
  have hR1nd : R₁.Nodup := List.nodup_reverse.mpr h1nd
  have hR1h : R₁.head? = some a := by rw [List.head?_reverse, h1l]
  have hR1l : R₁.getLast? = some z := by rw [List.getLast?_reverse, h1h]
  have hz_R1 : z ∈ R₁ := List.mem_of_getLast? hR1l
  have hz_P2 : z ∈ P₂ := List.mem_of_head? h2h
  -- Existence of minimum index i < R₁.length such that R₁[i] ∈ P₂!
  have hex_i : ∃ i : ℕ, i < R₁.length ∧ R₁[i]? ∈ P₂.map some := by
    obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hz_R1
    exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, hzi]; exact List.mem_map_of_mem hz_P2⟩
  let i₀ := Nat.find hex_i
  have hi₀_spec := Nat.find_spec hex_i
  have hi₀_lt : i₀ < R₁.length := hi₀_spec.1
  let w₀ := R₁[i₀]'hi₀_lt
  have hw₀_P2 : w₀ ∈ P₂ := by
    have hm := hi₀_spec.2
    rw [List.getElem?_eq_getElem hi₀_lt, List.mem_map] at hm
    obtain ⟨u, hu, heq⟩ := hm
    have huw : u = w₀ := Option.some.inj heq
    exact huw ▸ hu
  have hi₀_min : ∀ j (hj : j < i₀), R₁[j]'(lt_trans hj hi₀_lt) ∉ P₂ := by
    intro j hj hmem
    exact Nat.find_min hex_i hj ⟨lt_trans hj hi₀_lt, by
      rw [List.getElem?_eq_getElem (lt_trans hj hi₀_lt)]; exact List.mem_map_of_mem hmem⟩
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := List.mem_iff_getElem.mp hw₀_P2
  -- Splice Q := R₁.take i₀ ++ P₂.drop j₀!
  let Q := R₁.take i₀ ++ P₂.drop j₀
  have hR1_0 : R₁[0]'(by omega) = a := by
    have := hR1h; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
  have hi₀_pos : 0 < i₀ := by
    by_contra h0; have hi0 : i₀ = 0 := by omega
    have hwa : w₀ = a := by dsimp only [w₀]; simp only [hi0, hR1_0]
    exact hP2noa a (h2sub a (hwa ▸ hw₀_P2)) rfl
  have hP2_last : P₂[P₂.length - 1]'(by omega) = b := by
    have hne : P₂ ≠ [] := by intro h; rw [h] at hj₀_lt; simp at hj₀_lt
    rw [← List.getLast_eq_getElem hne]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h2l)
  have hj₀_lt_last : j₀ < P₂.length - 1 := by
    by_contra hge
    have hj_eq : j₀ = P₂.length - 1 := by omega
    have hwb : w₀ = b := by rw [← hj₀_eq]; convert hP2_last
    exact hP1nob b (h1sub b (List.mem_reverse.mp (hwb ▸ List.getElem_mem hi₀_lt))) rfl
  have hQ_ch : Q.IsChain G.Adj := by
    have hlen1 : (R₁.take i₀).length = i₀ := List.length_take_of_le (by omega)
    have hlen2 : (P₂.drop j₀).length = P₂.length - j₀ := List.length_drop
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [List.length_append, hlen1, hlen2] at hk
    by_cases h1 : k + 1 < i₀
    · simp only [Q, List.getElem_append_left (by omega : k < (R₁.take i₀).length),
        List.getElem_append_left (by omega : k + 1 < (R₁.take i₀).length), List.getElem_take]
      exact (List.isChain_iff_getElem.mp hR1ch) k (by omega)
    · by_cases h2 : k + 1 = i₀
      · simp only [Q, List.getElem_append_left (by omega : k < (R₁.take i₀).length),
          List.getElem_append_right (by omega : (R₁.take i₀).length ≤ k + 1), List.getElem_take,
          List.getElem_drop, hlen1, show k + 1 - i₀ = 0 by omega, add_zero, hj₀_eq]
        have hstep := (List.isChain_iff_getElem.mp hR1ch) k (by omega)
        simpa [w₀, h2] using hstep
      · simp only [Q, List.getElem_append_right (by omega : (R₁.take i₀).length ≤ k),
          List.getElem_append_right (by omega : (R₁.take i₀).length ≤ k + 1), List.getElem_drop, hlen1]
        have hstep := (List.isChain_iff_getElem.mp h2ch) (j₀ + (k - i₀)) (by omega)
        convert hstep using 2; omega
  have hQ_nd : Q.Nodup := by
    rw [List.nodup_append]
    refine ⟨hR1nd.sublist (List.take_sublist _ _), h2nd.sublist (List.drop_sublist _ _), fun u hu1 v hv2 => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu1
    have hkl : k < i₀ := by have := List.length_take_of_le (show i₀ ≤ R₁.length by omega); omega
    have hget : (R₁.take i₀)[k]'hk = R₁[k]'(lt_trans hkl hi₀_lt) := List.getElem_take
    rw [hget]
    intro heq
    exact hi₀_min k hkl (heq ▸ List.mem_of_mem_drop hv2)
  have hQ_h : Q.head? = some a := by
    have hne : R₁.take i₀ ≠ [] := by intro h; have := List.length_take_of_le (show i₀ ≤ R₁.length by omega); rw [h] at this; simp at this; omega
    rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take_of_le (by omega)]; exact hi₀_pos),
      List.getElem_take, hR1_0]
  have hQ_l : Q.getLast? = some b := by
    have hne : P₂.drop j₀ ≠ [] := by intro h; have := congr_arg List.length h; simp at this; omega
    rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    congr 1; simp only [List.getElem_drop, List.length_drop, show j₀ + (P₂.length - j₀ - 1) = P₂.length - 1 by omega, hP2_last]
  have hQ_len : 3 ≤ Q.length := by
    simp only [Q, List.length_append, List.length_take_of_le (show i₀ ≤ R₁.length by omega), List.length_drop]; omega
  refine ⟨Q, hQ_ch, hQ_nd, hQ_h, hQ_l, hQ_len, fun u hu => ?_⟩
  -- Every vertex u ∈ Q.tail.dropLast is in Q \ {a, b}, hence in P₁.dropLast ∪ P₂.dropLast ⊆ S!
  have huQ : u ∈ Q := List.mem_of_mem_tail (List.dropLast_subset _ hu)
  have hua : u ≠ a := by
    cases hQeq : Q with
    | nil => simp [hQeq] at hQ_h
    | cons hd tl =>
      rw [hQeq] at hQ_h hQ_nd hu
      simp only [List.head?_cons, Option.some.injEq] at hQ_h; subst hd
      simp only [List.tail_cons] at hu
      exact fun h => (List.nodup_cons.mp hQ_nd).1 (h ▸ List.dropLast_subset _ hu)
  have hub : u ≠ b := by
    have hQne : Q ≠ [] := by intro h; rw [h] at hQ_len; simp at hQ_len
    have hlast : Q.getLast hQne = b := Option.some.inj ((List.getLast?_eq_some_getLast hQne).symm.trans hQ_l)
    have htail_ne : Q.tail ≠ [] := by cases hQeq : Q with | nil => exact absurd hQeq hQne | cons _ tl => cases tl <;> simp_all
    have htail_last : Q.tail.getLast htail_ne = b := by
      have haux : ∀ (L : List (Fin n)) (h1 : L ≠ []) (h2 : L.tail ≠ []), L.tail.getLast h2 = L.getLast h1 := by
        intro L; cases L with
        | nil => intro h; exact absurd rfl h
        | cons _ tl => intro _ ht; exact (List.getLast_cons ht).symm
      exact (haux Q hQne htail_ne).trans hlast
    have hsplit := List.dropLast_append_getLast htail_ne
    rw [htail_last] at hsplit
    have hnd_t : Q.tail.Nodup := hQ_nd.sublist (List.tail_sublist Q)
    rw [← hsplit, List.nodup_append] at hnd_t
    exact fun h => hnd_t.2.2 u hu b (by simp) h
  rw [List.mem_append] at huQ
  rcases huQ with hu1 | hu2
  · have huP1 : u ∈ P₁ := List.mem_reverse.mp (List.mem_of_mem_take hu1)
    have hP1ne : P₁ ≠ [] := by intro h; rw [h] at huP1; simp at huP1
    have hlast1 : P₁.getLast hP1ne = a := Option.some.inj ((List.getLast?_eq_some_getLast hP1ne).symm.trans h1l)
    have hsp := List.dropLast_append_getLast hP1ne; rw [hlast1] at hsp
    rw [← hsp, List.mem_append, List.mem_singleton] at huP1
    rcases huP1 with hd | rfl
    · exact h1S u hd
    · exact absurd rfl hua
  · have huP2 : u ∈ P₂ := List.mem_of_mem_drop hu2
    have hP2ne : P₂ ≠ [] := by intro h; rw [h] at huP2; simp at huP2
    have hlast2 : P₂.getLast hP2ne = b := Option.some.inj ((List.getLast?_eq_some_getLast hP2ne).symm.trans h2l)
    have hsp := List.dropLast_append_getLast hP2ne; rw [hlast2] at hsp
    rw [← hsp, List.mem_append, List.mem_singleton] at huP2
    rcases huP2 with hd | rfl
    · exact h2S u hd
    · exact absurd rfl hub

/-- Lifting a `K5`/`K33` subdivision across a 2-cut piece `G₁` (which adds a virtual edge `a ~ b`)
back into `G` by replacing any use of the virtual edge `a ~ b` with a disjoint path `Q` through the other side! -/
lemma isSubdiv_of_virtual_edge {m n k : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    {G₁ : SimpleGraph (Fin k)} (ι : Fin k ↪ Fin n)
    {a b : Fin n} (hab : a ≠ b)
    (hadj : ∀ u v : Fin k, G₁.Adj u v → G.Adj (ι u) (ι v) ∨ (ι u = a ∧ ι v = b) ∨ (ι u = b ∧ ι v = a))
    {Q : List (Fin n)} (hQ_ch : Q.IsChain G.Adj) (hQ_nd : Q.Nodup)
    (hQ_h : Q.head? = some a) (hQ_l : Q.getLast? = some b)
    (hQ_disj : ∀ w ∈ Q.tail.dropLast, w ∉ Set.range ι)
    (hsub : IsSubdiv H G₁) : IsSubdiv H G := by
  obtain ⟨φ, P, hP_ok, hP_int, hP_disj⟩ := hsub
  -- Notice: because all paths P e are internally vertex-disjoint AND have endpoints φ e.1, φ e.2,
  -- at most ONE edge e₀ : Edge H can use the unordered pair {a, b} as an adjacent step in (P e).map ι!
  -- Wait: EVEN BETTER — if {a, b} is used in e₁ AND e₂ (e₁ ≠ e₂), wait: BOTH a and b would lie in P e₁ AND P e₂!
  -- Wait: if G.Adj a b ALREADY holds, we don't need Q at all!
  by_cases hGab : G.Adj a b
  · refine ⟨φ.trans ι, fun e => (P e).map ι, fun e => ?_, fun e v hv => ?_, fun e₁ e₂ hne => ?_⟩
    · refine ⟨?_, (hP_ok e).2.1.map ι.injective,
        by rw [List.head?_map, (hP_ok e).2.2.1]; rfl, by rw [List.getLast?_map, (hP_ok e).2.2.2]; rfl⟩
      rw [List.isChain_iff_getElem]; intro j hj; simp only [List.length_map] at hj
      simp only [List.getElem_map]
      rcases hadj _ _ ((List.isChain_iff_getElem.mp (hP_ok e).1) j hj) with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · rw [h1, h2]; exact hGab
      · rw [h1, h2]; exact hGab.symm
    · have hsub_map : ((P e).map ι).tail.dropLast = ((P e).tail.dropLast).map ι := by
        cases hPe : P e with
        | nil => simp
        | cons _ t =>
          clear hPe
          simp only [List.map_cons, List.tail_cons]
          induction t with
          | nil => simp
          | cons x s ih =>
            cases s with
            | nil => simp
            | cons y r => simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact congrArg _ ih
      rw [hsub_map, List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rintro ⟨x, hx⟩
      exact hP_int e u hu ⟨x, ι.injective hx⟩
    · have hmap : ∀ e : Edge H, ((P e).map ι).tail.dropLast.toFinset = ((P e).tail.dropLast.toFinset).image ι := by
        intro e
        have hsub_map : ((P e).map ι).tail.dropLast = ((P e).tail.dropLast).map ι := by
          cases hPe : P e with
          | nil => simp
          | cons _ t =>
            clear hPe
            simp only [List.map_cons, List.tail_cons]
            induction t with
            | nil => simp
            | cons x s ih =>
              cases s with
              | nil => simp
              | cons y r => simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact congrArg _ ih
        ext z; simp only [List.mem_toFinset, Finset.mem_image, hsub_map, List.mem_map]
      rw [hmap, hmap, Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz1 hz2
      obtain ⟨u₁, hu1, rfl⟩ := hz1
      obtain ⟨u₂, hu2, heq⟩ := hz2
      exact Finset.disjoint_left.mp (hP_disj e₁ e₂ hne) hu1 (ι.injective heq ▸ hu2)
  · -- ¬G.Adj a b: replace any step (a, b) by Q and any step (b, a) by Q.reverse!
    -- First show at most ONE edge e : Edge H has a non-G step (a, b) or (b, a) in (P e).map ι!
    have hstep_in_P : ∀ (e : Edge H) (k : ℕ) (hk : k + 1 < (P e).length),
        ¬ G.Adj (ι (P e)[k]) (ι (P e)[k + 1]) →
        (ι (P e)[k] = a ∧ ι (P e)[k + 1] = b) ∨ (ι (P e)[k] = b ∧ ι (P e)[k + 1] = a) := by
      intro e k hk hna
      have h1 := (List.isChain_iff_getElem.mp (hP_ok e).1) k hk
      rcases hadj _ _ h1 with h | h | h
      · exact absurd h hna
      · exact Or.inl h
      · exact Or.inr h
    -- Helper: if e uses {a, b} as a step, then BOTH a and b lie in (P e).map ι, and if a or b is internal to P e
    -- it cannot lie in any other P e'; if BOTH a and b are endpoints of P e then e is uniquely determined since H is simple!
    have huniq_edge : ∀ e₁ e₂ : Edge H,
        (∃ k₁, ∃ hk₁ : k₁ + 1 < (P e₁).length, ¬ G.Adj (ι (P e₁)[k₁]) (ι (P e₁)[k₁ + 1])) →
        (∃ k₂, ∃ hk₂ : k₂ + 1 < (P e₂).length, ¬ G.Adj (ι (P e₂)[k₂]) (ι (P e₂)[k₂ + 1])) →
        e₁ = e₂ := by
      intro e₁ e₂ ⟨k₁, hk1, hna1⟩ ⟨k₂, hk2, hna2⟩
      by_contra hne
      have hab1 := hstep_in_P e₁ k₁ hk1 hna1
      have hab2 := hstep_in_P e₂ k₂ hk2 hna2
      -- Both a and b belong to (P e₁).map ι AND (P e₂).map ι!
      have ha1 : ∃ u ∈ P e₁, ι u = a := by
        rcases hab1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨(P e₁)[k₁], List.getElem_mem _, h1⟩
        · exact ⟨(P e₁)[k₁ + 1], List.getElem_mem _, h2⟩
      have hb1 : ∃ u ∈ P e₁, ι u = b := by
        rcases hab1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨(P e₁)[k₁ + 1], List.getElem_mem _, h2⟩
        · exact ⟨(P e₁)[k₁], List.getElem_mem _, h1⟩
      have ha2 : ∃ u ∈ P e₂, ι u = a := by
        rcases hab2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨(P e₂)[k₂], List.getElem_mem _, h1⟩
        · exact ⟨(P e₂)[k₂ + 1], List.getElem_mem _, h2⟩
      have hb2 : ∃ u ∈ P e₂, ι u = b := by
        rcases hab2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨(P e₂)[k₂ + 1], List.getElem_mem _, h2⟩
        · exact ⟨(P e₂)[k₂], List.getElem_mem _, h1⟩
      obtain ⟨ua, hua1, hiua⟩ := ha1
      obtain ⟨ub, hub1, hiub⟩ := hb1
      obtain ⟨ua', hua2, hiua'⟩ := ha2
      obtain ⟨ub', hub2, hiub'⟩ := hb2
      have hua_eq : ua' = ua := ι.injective (hiua'.trans hiua.symm)
      have hub_eq : ub' = ub := ι.injective (hiub'.trans hiub.symm)
      rw [hua_eq] at hua2; rw [hub_eq] at hub2
      have huab_ne : ua ≠ ub := fun h => hab (hiua.symm.trans ((congr_arg ι h).trans hiub))
      -- Helper: any vertex in P e₁ ∩ P e₂ (e₁ ≠ e₂) MUST be an endpoint of BOTH P e₁ and P e₂!
      have hshared_end : ∀ u : Fin k, u ∈ P e₁ → u ∈ P e₂ →
          (u = φ e₁.val.1 ∨ u = φ e₁.val.2) ∧ (u = φ e₂.val.1 ∨ u = φ e₂.val.2) := by
        intro u h1 h2
        have hend : ∀ (e : Edge H), u ∈ P e → u ∉ (P e).tail.dropLast → u = φ e.val.1 ∨ u = φ e.val.2 := by
          intro e hu hnot
          have hne_e : P e ≠ [] := by intro h; rw [h] at hu; simp at hu
          cases hPe : P e with
          | nil => exact absurd hPe hne_e
          | cons hd tl =>
            rw [hPe] at hu hnot
            have hh := (hP_ok e).2.2.1; rw [hPe, List.head?_cons, Option.some.injEq] at hh
            rcases List.mem_cons.mp hu with rfl | htl
            · left; exact hh
            · right
              have htl_ne : tl ≠ [] := by intro h; rw [h] at htl; simp at htl
              have hl := (hP_ok e).2.2.2; rw [hPe, List.getLast?_cons_of_ne_nil htl_ne] at hl
              have hlast : tl.getLast htl_ne = φ e.val.2 :=
                Option.some.inj ((List.getLast?_eq_some_getLast htl_ne).symm.trans hl)
              have hsp := List.dropLast_append_getLast htl_ne; rw [hlast] at hsp
              rw [← hsp, List.mem_append, List.mem_singleton] at htl
              rcases htl with hd' | rfl
              · exact absurd hd' (by simpa using hnot)
              · rfl
        have hnot1 : u ∉ (P e₁).tail.dropLast := fun hint1 => by
          by_cases hint2 : u ∈ (P e₂).tail.dropLast
          · exact Finset.disjoint_left.mp (hP_disj e₁ e₂ hne) (List.mem_toFinset.mpr hint1) (List.mem_toFinset.mpr hint2)
          · rcases hend e₂ h2 hint2 with rfl | rfl <;> exact hP_int e₁ _ hint1 ⟨_, rfl⟩
        have hnot2 : u ∉ (P e₂).tail.dropLast := fun hint2 => by
          rcases hend e₁ h1 hnot1 with rfl | rfl <;> exact hP_int e₂ _ hint2 ⟨_, rfl⟩
        exact ⟨hend e₁ h1 hnot1, hend e₂ h2 hnot2⟩
      obtain ⟨h1a, h2a⟩ := hshared_end ua hua1 hua2
      obtain ⟨h1b, h2b⟩ := hshared_end ub hub1 hub2
      have h1lt := e₁.2.1; have h2lt := e₂.2.1
      rcases h1a with h1a | h1a <;> rcases h1b with h1b | h1b <;>
        rcases h2a with h2a | h2a <;> rcases h2b with h2b | h2b
      · exact huab_ne (h1a.trans h1b.symm)
      · exact huab_ne (h1a.trans h1b.symm)
      · exact huab_ne (h1a.trans h1b.symm)
      · exact huab_ne (h1a.trans h1b.symm)
      · exact huab_ne (h2a.trans h2b.symm)
      · exact hne (Subtype.ext (Prod.ext (φ.injective (h1a.symm.trans h2a)) (φ.injective (h1b.symm.trans h2b))))
      · have h1 := φ.injective (h1a.symm.trans h2a); have h2 := φ.injective (h1b.symm.trans h2b)
        rw [h1, h2] at h1lt; exact lt_asymm h1lt h2lt
      · exact huab_ne (h2a.trans h2b.symm)
      · exact huab_ne (h2a.trans h2b.symm)
      · have h1 := φ.injective (h1a.symm.trans h2a); have h2 := φ.injective (h1b.symm.trans h2b)
        rw [h1, h2] at h1lt; exact lt_asymm h1lt h2lt
      · exact hne (Subtype.ext (Prod.ext (φ.injective (h1b.symm.trans h2b)) (φ.injective (h1a.symm.trans h2a))))
      · exact huab_ne (h2a.trans h2b.symm)
      · exact huab_ne (h1a.trans h1b.symm)
      · exact huab_ne (h1a.trans h1b.symm)
      · exact huab_ne (h1a.trans h1b.symm)
      · exact huab_ne (h1a.trans h1b.symm)
    -- Replace the unique bad step (if any!) in P e by Q.tail.dropLast!
    let Qint := Q.tail.dropLast
    -- Helper: splice Qint (or Qint.reverse) at the unique non-G step of (P e).map ι!
    have hsplice_ex : ∀ e : Edge H,
        ∃ L : List (Fin n), L.IsChain G.Adj ∧ L.Nodup ∧
          L.head? = some (ι (φ e.val.1)) ∧ L.getLast? = some (ι (φ e.val.2)) ∧
          (∀ w ∈ L.tail.dropLast, w ∈ ((P e).tail.dropLast).map ι ∨
            ((∃ k, ∃ hk : k + 1 < (P e).length, ¬ G.Adj (ι (P e)[k]) (ι (P e)[k + 1])) ∧ w ∈ Qint)) := by
      intro e
      by_cases hbad : ∃ k, ∃ hk : k + 1 < (P e).length, ¬ G.Adj (ι (P e)[k]) (ι (P e)[k + 1])
      · obtain ⟨k₀, hk₀, hna₀⟩ := hbad
        -- Note k₀ is UNIQUE in P e because P e is Nodup (so a and b each appear at most once in (P e).map ι)!
        have hk₀_uniq : ∀ k, ∀ hk : k + 1 < (P e).length, ¬ G.Adj (ι (P e)[k]) (ι (P e)[k + 1]) → k = k₀ := by
          intro k hk hna
          have h1 := hstep_in_P e k₀ hk₀ hna₀
          have h2 := hstep_in_P e k hk hna
          have hinj := List.nodup_iff_injective_getElem.mp ((hP_ok e).2.1.map ι.injective)
          rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
          · have := congr_arg Fin.val (@hinj ⟨k, by simp; omega⟩ ⟨k₀, by simp; omega⟩ (by simp [ha1, ha2]))
            dsimp only at this; exact this
          · have h1' := congr_arg Fin.val (@hinj ⟨k, by simp; omega⟩ ⟨k₀ + 1, by simp; omega⟩ (by simp [hb1, hb2]))
            have h2' := congr_arg Fin.val (@hinj ⟨k + 1, by simp; omega⟩ ⟨k₀, by simp; omega⟩ (by simp [ha1, ha2]))
            dsimp only at h1' h2'; omega
          · have h1' := congr_arg Fin.val (@hinj ⟨k, by simp; omega⟩ ⟨k₀ + 1, by simp; omega⟩ (by simp [ha1, ha2]))
            have h2' := congr_arg Fin.val (@hinj ⟨k + 1, by simp; omega⟩ ⟨k₀, by simp; omega⟩ (by simp [hb1, hb2]))
            dsimp only at h1' h2'; omega
          · have := congr_arg Fin.val (@hinj ⟨k, by simp; omega⟩ ⟨k₀, by simp; omega⟩ (by simp [hb1, hb2]))
            dsimp only at this; exact this
        -- Let M := (P e).map ι. Splice mid (Qint if a→b else Qint.reverse) between M.take (k₀ + 1) and M.drop (k₀ + 1)!
        let M := (P e).map ι
        have hM_len : M.length = (P e).length := List.length_map _
        have hM_nd : M.Nodup := (hP_ok e).2.1.map ι.injective
        let fwd := (ι (P e)[k₀] = a)
        let Qdir := if fwd then Q else Q.reverse
        have hQdir_ch : Qdir.IsChain G.Adj := by
          dsimp only [Qdir]; split_ifs; exact hQ_ch; exact List.isChain_reverse.mpr (hQ_ch.imp fun _ _ h => h.symm)
        have hQdir_nd : Qdir.Nodup := by dsimp only [Qdir]; split_ifs; exact hQ_nd; exact List.nodup_reverse.mpr hQ_nd
        have hQdir_h : Qdir.head? = some (ι (P e)[k₀]) := by
          dsimp only [Qdir, fwd]
          rcases hstep_in_P e k₀ hk₀ hna₀ with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [if_pos h1, h1, hQ_h]
          · rw [if_neg (by rw [h1]; exact hab.symm), List.head?_reverse, h1, hQ_l]
        have hQdir_l : Qdir.getLast? = some (ι (P e)[k₀ + 1]) := by
          dsimp only [Qdir, fwd]
          rcases hstep_in_P e k₀ hk₀ hna₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [if_pos h1, h2, hQ_l]
          · rw [if_neg (by rw [h1]; exact hab.symm), List.getLast?_reverse, h2, hQ_h]
        have hQdir_int_mem : ∀ w, w ∈ Qdir.tail.dropLast → w ∈ Qint := by
          intro w hw; dsimp only [Qdir] at hw; split_ifs at hw
          · exact hw
          · -- (Q.reverse).tail.dropLast = Q.tail.dropLast.reverse!
            have hrev : Q.reverse.tail.dropLast = Q.tail.dropLast.reverse := by
              have htail_rev : ∀ L : List (Fin n), L.reverse.tail = L.dropLast.reverse := by
                intro L; induction L with
                | nil => rfl
                | cons a t ih =>
                  cases t with
                  | nil => rfl
                  | cons b s =>
                    rw [List.reverse_cons, List.tail_append_of_ne_nil (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)),
                        ih, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.reverse_cons]
              cases hQ : Q with
              | nil => simp
              | cons x s =>
                cases s with
                | nil => simp
                | cons y r =>
                  rw [List.reverse_cons, List.tail_cons]
                  have hne1 : (y :: r).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil y r)
                  rw [List.tail_append_of_ne_nil hne1, List.dropLast_append_of_ne_nil (by simp),
                    List.dropLast_singleton, List.append_nil, htail_rev]
            rw [hrev, List.mem_reverse] at hw; exact hw
        -- Qdir has length ≥ 2 (since head ≠ last because a ≠ b)
        have hQdir_len2 : 2 ≤ Qdir.length := by
          cases hQ : Qdir with
          | nil => rw [hQ] at hQdir_h; simp at hQdir_h
          | cons x s =>
            cases s with
            | nil =>
              exfalso
              rw [hQ] at hQdir_h hQdir_l
              simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hQdir_h hQdir_l
              have : ι (P e)[k₀] = ι (P e)[k₀ + 1] := hQdir_h.symm.trans hQdir_l
              rcases hstep_in_P e k₀ hk₀ hna₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hab (h1.symm.trans (this.trans h2))
              · exact hab (h2.symm.trans (this.symm.trans h1))
            | cons _ _ => simp
        -- Splice L := M.take (k₀ + 1) ++ Qdir.tail.dropLast ++ M.drop (k₀ + 1)!
        let L := M.take (k₀ + 1) ++ Qdir.tail.dropLast ++ M.drop (k₀ + 1)
        -- Notice: Qdir = [ι (P e)[k₀]] ++ Qdir.tail.dropLast ++ [ι (P e)[k₀ + 1]]!
        have hQdir_decomp : Qdir = [ι (P e)[k₀]] ++ Qdir.tail.dropLast ++ [ι (P e)[k₀ + 1]] := by
          cases hQ : Qdir with
          | nil => rw [hQ] at hQdir_h; simp at hQdir_h
          | cons x s =>
            rw [hQ] at hQdir_h hQdir_l hQdir_len2
            simp only [List.head?_cons, Option.some.injEq] at hQdir_h; subst x
            have hs_ne : s ≠ [] := by intro h; rw [h] at hQdir_len2; simp at hQdir_len2
            rw [List.getLast?_cons_of_ne_nil hs_ne] at hQdir_l
            have hsl : s.getLast hs_ne = ι (P e)[k₀ + 1] := Option.some.inj ((List.getLast?_eq_some_getLast hs_ne).symm.trans hQdir_l)
            simp only [List.tail_cons, List.cons_append, List.nil_append]
            rw [← hsl, List.dropLast_append_getLast hs_ne]
        have hL_ch : L.IsChain G.Adj := by
          have hlen_t : (M.take (k₀ + 1)).length = k₀ + 1 := List.length_take_of_le (by omega)
          have hlen_m : (Qdir.tail.dropLast).length = Qdir.length - 2 := by simp only [List.length_dropLast, List.length_tail]; omega
          have hlen_d : (M.drop (k₀ + 1)).length = M.length - (k₀ + 1) := List.length_drop
          -- Use M.take (k₀ + 1) is chain (since all steps < k₀ are G-edges), Qdir is chain, M.drop (k₀ + 1) is chain!
          have hch1 : (M.take (k₀ + 1)).IsChain G.Adj := by
            rw [List.isChain_iff_getElem]; intro j hj
            rw [hlen_t] at hj
            simp only [List.getElem_take, M, List.getElem_map]
            by_contra hna; have := hk₀_uniq j (by omega) hna; omega
          have hch2 : (M.drop (k₀ + 1)).IsChain G.Adj := by
            rw [List.isChain_iff_getElem]; intro j hj
            rw [hlen_d, hM_len] at hj
            simp only [List.getElem_drop, M, List.getElem_map]
            have hstep : G.Adj (ι ((P e)[k₀ + 1 + j]'(by omega))) (ι ((P e)[(k₀ + 1 + j) + 1]'(by omega))) := by
              by_contra hna; have := hk₀_uniq (k₀ + 1 + j) (by omega) hna; omega
            have heq_idx : k₀ + 1 + (j + 1) = (k₀ + 1 + j) + 1 := by omega
            simp only [heq_idx]; exact hstep
          -- Glue the three chains at indices k₀ and k₀ + Qdir.length - 1 via Qdir_decomp!
          have hget_eq : ∀ {L₁ L₂ : List (Fin n)} (h : L₁ = L₂) (r : ℕ) (hr : r < L₁.length),
              L₁[r]'hr = L₂[r]'(by rw [← h]; exact hr) := by rintro _ _ rfl _ _; rfl
          have hQdir_mid_ch : (M.take (k₀ + 1) ++ Qdir.tail.dropLast ++ M.drop (k₀ + 1)).IsChain G.Adj := by
            rw [List.isChain_iff_getElem]; intro j hj
            simp only [List.length_append, hlen_t, hlen_m, hlen_d, hM_len] at hj
            by_cases h1 : j + 1 < k₀ + 1
            · simp only [List.append_assoc, List.getElem_append_left (by omega : j < (M.take (k₀ + 1)).length),
                List.getElem_append_left (by omega : j + 1 < (M.take (k₀ + 1)).length)]
              exact (List.isChain_iff_getElem.mp hch1) j (by omega)
            · by_cases h2 : j + 1 ≤ k₀ + 1 + (Qdir.length - 2)
              · -- Step inside Qdir = [M[k₀]] ++ Qdir.tail.dropLast ++ [M[k₀+1]]!
                have hq_idx : j - k₀ + 1 < Qdir.length := by omega
                have hq_step := (List.isChain_iff_getElem.mp hQdir_ch) (j - k₀) hq_idx
                have hQdir_decomp' : Qdir = ι (P e)[k₀] :: (Qdir.tail.dropLast ++ [ι (P e)[k₀ + 1]]) :=
                  hQdir_decomp.trans (by rw [List.append_assoc, List.singleton_append])
                have hgetQ : ∀ r (hr : r < Qdir.length),
                    Qdir[r]'hr = (M.take (k₀ + 1) ++ Qdir.tail.dropLast ++ M.drop (k₀ + 1))[k₀ + r]'(by simp [hlen_t, hlen_m, hlen_d, hM_len]; omega) := by
                  intro r hr
                  rw [hget_eq hQdir_decomp' r hr, hget_eq (List.append_assoc (M.take (k₀ + 1)) Qdir.tail.dropLast (M.drop (k₀ + 1))) (k₀ + r) _]
                  by_cases hr0 : r = 0
                  · subst hr0; simp [List.getElem_append_left (by omega : k₀ < (M.take (k₀ + 1)).length), M]
                  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
                    simp only [List.getElem_cons_succ]
                    by_cases hrm : r' + 1 < Qdir.length - 1
                    · have h1' : r' < (Qdir.tail.dropLast).length := by omega
                      simp only [List.getElem_append_left h1',
                        List.getElem_append_right (by omega : (M.take (k₀ + 1)).length ≤ k₀ + (r' + 1)),
                        hlen_t, show k₀ + (r' + 1) - (k₀ + 1) = r' by omega]
                    · have hrend : r' = Qdir.length - 2 := by omega
                      subst hrend
                      simp only [List.getElem_append_right (show (Qdir.tail.dropLast).length ≤ Qdir.length - 2 by omega),
                        hlen_m, Nat.sub_self, List.getElem_cons_zero,
                        List.getElem_append_right (by omega : (M.take (k₀ + 1)).length ≤ k₀ + (Qdir.length - 2 + 1)),
                        hlen_t, List.getElem_append_right (by omega : (Qdir.tail.dropLast).length ≤ k₀ + (Qdir.length - 2 + 1) - (k₀ + 1)),
                        show k₀ + (Qdir.length - 2 + 1) - (k₀ + 1) - (Qdir.length - 2) = 0 by omega, List.getElem_drop, add_zero, M, List.getElem_map]
                have hLHS := hgetQ (j - k₀) (by omega)
                have hRHS := hgetQ (j - k₀ + 1) (by omega)
                rw [hLHS, hRHS] at hq_step
                convert hq_step using 2 <;> omega
              · -- Step inside M.drop (k₀ + 1)!
                have hidx1 : (M.take (k₀ + 1) ++ Qdir.tail.dropLast).length ≤ j := by simp [hlen_t, hlen_m]; omega
                have hidx2 : (M.take (k₀ + 1) ++ Qdir.tail.dropLast).length ≤ j + 1 := by omega
                simp only [List.getElem_append_right hidx1, List.getElem_append_right hidx2]
                have hstep := (List.isChain_iff_getElem.mp hch2) (j - (M.take (k₀ + 1) ++ Qdir.tail.dropLast).length) (by simp [hlen_t, hlen_m, hlen_d, hM_len]; omega)
                convert hstep using 2; omega
          exact hQdir_mid_ch
        have hL_nd : L.Nodup := by
          have hdisj_MQ : List.Disjoint M Qdir.tail.dropLast := fun w hwM hwQ => by
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hwM
            exact hQ_disj _ (hQdir_int_mem _ hwQ) ⟨u, rfl⟩
          have hsplitM : (M.take (k₀ + 1) ++ M.drop (k₀ + 1)).Nodup := by rwa [List.take_append_drop]
          rw [List.nodup_append] at hsplitM ⊢
          refine ⟨List.nodup_append.mpr ⟨hsplitM.1, hQdir_nd.sublist ((List.dropLast_sublist _).trans (List.tail_sublist _)),
            fun u hu v hv => fun heq => hdisj_MQ (List.mem_of_mem_take hu) (heq ▸ hv)⟩, hsplitM.2.1, fun u hu v hv => ?_⟩
          rw [List.mem_append] at hu
          rcases hu with hu1 | hu2
          · exact hsplitM.2.2 u hu1 v hv
          · exact fun heq => hdisj_MQ (List.mem_of_mem_drop hv) (heq ▸ hu2)
        have hL_h : L.head? = some (ι (φ e.val.1)) := by
          have hne : M.take (k₀ + 1) ≠ [] := by intro h; have := List.length_take_of_le (show k₀ + 1 ≤ M.length by omega); rw [h] at this; simp at this
          dsimp only [L]; rw [List.append_assoc, List.head?_append_of_ne_nil _ hne]
          cases hMeq : M with
          | nil => rw [hMeq] at hM_len; simp at hM_len; omega
          | cons hd tl =>
            simp only [List.take_succ_cons, List.head?_cons]
            have := congr_arg (Option.map ι) (hP_ok e).2.2.1
            rw [← List.head?_map, show (P e).map ι = M from rfl, hMeq] at this
            simpa using this
        have hL_l : L.getLast? = some (ι (φ e.val.2)) := by
          have hne : M.drop (k₀ + 1) ≠ [] := by intro h; have := congr_arg List.length h; simp [hM_len] at this; omega
          dsimp only [L]; rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
          have hlastM : M.getLast (by intro h; rw [h] at hM_len; simp at hM_len; omega) = ι (φ e.val.2) := by
            have h1 : M.getLast? = some (ι (φ e.val.2)) := by dsimp only [M]; rw [List.getLast?_map, (hP_ok e).2.2.2]; rfl
            exact Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans h1)
          rw [← hlastM, List.getLast_eq_getElem]
          congr 1; simp only [List.getElem_drop, List.length_drop, show k₀ + 1 + (M.length - (k₀ + 1) - 1) = M.length - 1 by omega]
        refine ⟨L, hL_ch, hL_nd, hL_h, hL_l, fun w hw => ?_⟩
        -- w ∈ L.tail.dropLast ⊆ L \ {ι (φ e.1), ι (φ e.2)}!
        have hwL : w ∈ L := List.mem_of_mem_tail (List.dropLast_subset _ hw)
        have hwn1 : w ≠ ι (φ e.val.1) := by
          cases hLeq : L with
          | nil => rw [hLeq] at hL_h; simp at hL_h
          | cons hd tl =>
            rw [hLeq] at hL_h hL_nd hw; simp only [List.head?_cons, Option.some.injEq] at hL_h; subst hd
            exact fun h => (List.nodup_cons.mp hL_nd).1 (h ▸ List.dropLast_subset _ (by simpa using hw))
        have hwn2 : w ≠ ι (φ e.val.2) := by
          have hL_len2 : 2 ≤ L.length := by
            simp only [L, List.length_append, List.length_take_of_le (show k₀ + 1 ≤ M.length by omega), List.length_drop]; omega
          have hLne : L ≠ [] := by intro h; rw [h] at hL_len2; simp at hL_len2
          have hLt_ne : L.tail ≠ [] := by intro h; have := congr_arg List.length h; simp at this; omega
          have hlastL : L.tail.getLast hLt_ne = ι (φ e.val.2) := by
            have hget : ∀ (L' : List (Fin n)) (h1 : L' ≠ []) (h2 : L'.tail ≠ []), L'.tail.getLast h2 = L'.getLast h1 := by
              intro L'
              cases L' with
              | nil => intro h1; exact absurd rfl h1
              | cons _ tl => intro _ h2; exact (List.getLast_cons h2).symm
            rw [hget L hLne hLt_ne]
            exact Option.some.inj ((List.getLast?_eq_some_getLast hLne).symm.trans hL_l)
          have hsp := List.dropLast_append_getLast hLt_ne; rw [hlastL] at hsp
          have hnd_t : L.tail.Nodup := hL_nd.sublist (List.tail_sublist L)
          rw [← hsp, List.nodup_append] at hnd_t
          exact fun h => hnd_t.2.2 w hw _ (by simp) h
        simp only [L, List.mem_append] at hwL
        rcases hwL with (hw1 | hwQ) | hw2
        · left
          have hwM : w ∈ M := List.mem_of_mem_take hw1
          obtain ⟨u, huP, rfl⟩ := List.mem_map.mp hwM
          refine List.mem_map_of_mem ?_
          have hu1 : u ≠ φ e.val.1 := fun h => hwn1 (congr_arg ι h)
          have hu2 : u ≠ φ e.val.2 := fun h => hwn2 (congr_arg ι h)
          cases hPe : P e with
          | nil => rw [hPe] at huP; simp at huP
          | cons hd tl =>
            rw [hPe] at huP
            have hh := (hP_ok e).2.2.1; rw [hPe, List.head?_cons, Option.some.injEq] at hh
            rcases List.mem_cons.mp huP with rfl | htl
            · exact absurd hh hu1
            · simp only [List.tail_cons]
              have htl_ne : tl ≠ [] := by intro h; rw [h] at htl; simp at htl
              have hl := (hP_ok e).2.2.2; rw [hPe, List.getLast?_cons_of_ne_nil htl_ne] at hl
              have hlast := Option.some.inj ((List.getLast?_eq_some_getLast htl_ne).symm.trans hl)
              have hsp := List.dropLast_append_getLast htl_ne; rw [hlast] at hsp
              rw [← hsp, List.mem_append, List.mem_singleton] at htl
              rcases htl with hd' | rfl; exact hd'; exact absurd rfl hu2
        · right; exact ⟨⟨k₀, hk₀, hna₀⟩, hQdir_int_mem w hwQ⟩
        · left
          have hwM : w ∈ M := List.mem_of_mem_drop hw2
          obtain ⟨u, huP, rfl⟩ := List.mem_map.mp hwM
          refine List.mem_map_of_mem ?_
          have hu1 : u ≠ φ e.val.1 := fun h => hwn1 (congr_arg ι h)
          have hu2 : u ≠ φ e.val.2 := fun h => hwn2 (congr_arg ι h)
          cases hPe : P e with
          | nil => rw [hPe] at huP; simp at huP
          | cons hd tl =>
            rw [hPe] at huP
            have hh := (hP_ok e).2.2.1; rw [hPe, List.head?_cons, Option.some.injEq] at hh
            rcases List.mem_cons.mp huP with rfl | htl
            · exact absurd hh hu1
            · simp only [List.tail_cons]
              have htl_ne : tl ≠ [] := by intro h; rw [h] at htl; simp at htl
              have hl := (hP_ok e).2.2.2; rw [hPe, List.getLast?_cons_of_ne_nil htl_ne] at hl
              have hlast := Option.some.inj ((List.getLast?_eq_some_getLast htl_ne).symm.trans hl)
              have hsp := List.dropLast_append_getLast htl_ne; rw [hlast] at hsp
              rw [← hsp, List.mem_append, List.mem_singleton] at htl
              rcases htl with hd' | rfl; exact hd'; exact absurd rfl hu2
      · -- No bad step in P e: (P e).map ι is ALREADY a valid G-chain!
        push Not at hbad
        refine ⟨(P e).map ι, ?_, (hP_ok e).2.1.map ι.injective,
          by rw [List.head?_map, (hP_ok e).2.2.1]; rfl, by rw [List.getLast?_map, (hP_ok e).2.2.2]; rfl, fun w hw => ?_⟩
        · rw [List.isChain_iff_getElem]; intro j hj; simp only [List.length_map] at hj; simp only [List.getElem_map]; exact hbad j hj
        · left
          have hsub_map : ((P e).map ι).tail.dropLast = ((P e).tail.dropLast).map ι := by
            cases hPe : P e with
            | nil => simp
            | cons _ t =>
              simp only [List.map_cons, List.tail_cons]
              induction t with
              | nil => simp
              | cons x s ih =>
                cases s with
                | nil => simp
                | cons y r => simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
          rwa [hsub_map] at hw
    let P' : Edge H → List (Fin n) := fun e => Classical.choose (hsplice_ex e)
    have hP'_spec := fun e => Classical.choose_spec (hsplice_ex e)
    refine ⟨φ.trans ι, P', fun e => ⟨(hP'_spec e).1, (hP'_spec e).2.1, (hP'_spec e).2.2.1, (hP'_spec e).2.2.2.1⟩, fun e w hw => ?_, fun e₁ e₂ hne => ?_⟩
    · rcases (hP'_spec e).2.2.2.2 w hw with hM | ⟨_, hQ⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hM
        rintro ⟨x, hx⟩; exact hP_int e u hu ⟨x, ι.injective hx⟩
      · rintro ⟨x, hx⟩; exact hQ_disj w hQ ⟨φ x, hx⟩
    · rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [List.mem_toFinset] at hw1 hw2
      rcases (hP'_spec e₁).2.2.2.2 w hw1 with hM1 | ⟨hbad1, hQ1⟩ <;>
        rcases (hP'_spec e₂).2.2.2.2 w hw2 with hM2 | ⟨hbad2, hQ2⟩
      · obtain ⟨u₁, hu1, rfl⟩ := List.mem_map.mp hM1
        obtain ⟨u₂, hu2, heq⟩ := List.mem_map.mp hM2
        exact Finset.disjoint_left.mp (hP_disj e₁ e₂ hne) (List.mem_toFinset.mpr hu1) (List.mem_toFinset.mpr (ι.injective heq ▸ hu2))
      · obtain ⟨u₁, _, rfl⟩ := List.mem_map.mp hM1
        exact hQ_disj _ hQ2 ⟨u₁, rfl⟩
      · obtain ⟨u₂, _, rfl⟩ := List.mem_map.mp hM2
        exact hQ_disj _ hQ1 ⟨u₂, rfl⟩
      · exact hne (huniq_edge e₁ e₂ hbad1 hbad2)

/-- Disjointness of `psiBot '' stdTriUp` and `psiTop '' stdTriOpen`. -/
lemma disjoint_psiBot_up_psiTop_open : Disjoint (psiBot '' stdTriUp) (psiTop '' stdTriOpen) :=
  Disjoint.mono_right (Set.image_mono stdTriOpen_subset_up) disjoint_psiBot_up_psiTop_up

/-- Disjointness of `psiBot '' stdTriOpen` and `psiTop '' stdTriClosed`. -/
lemma disjoint_psiBot_open_psiTop_closed : Disjoint (psiBot '' stdTriOpen) (psiTop '' stdTriClosed) := by
  rw [Set.disjoint_left]
  rintro q ⟨p₁, ⟨hp1a, hp1b⟩, rfl⟩ ⟨p₂, ⟨hp2a, hp2b⟩, h2⟩
  have hx := congr_arg Prod.fst h2
  have hy := congr_arg Prod.snd h2
  simp only [psiBot, psiTop] at hx hy
  rw [hx] at hy
  linarith

/-- Helper: `psiBot (2t - 1, 0) ∉ psiTop '' stdTriClosed` for `t ∈ Ioo 0 1`. -/
lemma psiBot_bottom_not_mem_psiTop_closed {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    psiBot (2 * t - 1, 0) ∉ psiTop '' stdTriClosed := by
  rintro ⟨p₂, ⟨hp2a, hp2b⟩, h2⟩
  have hx := congr_arg Prod.fst h2
  have hy := congr_arg Prod.snd h2
  simp only [psiBot, psiTop] at hx hy
  have habs : |2 * t - 1| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hx] at hy; linarith

/-- Helper: in a 2-connected graph, any 2-separator `{a, b}` has `a ≠ b`. -/
lemma ne_of_isSepSet_pair {n : ℕ} {G : SimpleGraph (Fin n)} (h2 : IsTwoConn G)
    {a b : Fin n} {S : Finset (Fin n)} (hsep : IsSepSet G {a, b} S) : a ≠ b := by
  rintro rfl
  obtain ⟨u, huS⟩ := hsep.1
  obtain ⟨v, hvT⟩ := hsep.2.2.1
  rw [Finset.mem_sdiff, Finset.mem_union] at hvT
  have hua : u ≠ a := fun h => Finset.disjoint_left.mp hsep.2.1 huS (by simp [h])
  have hva : v ≠ a := fun h => hvT.2 (Or.inr (by simp [h]))
  have hvS : v ∉ S := fun h => hvT.2 (Or.inl h)
  obtain ⟨P, hch, hh, hl, hno⟩ := h2.2 a u v hua hva
  obtain ⟨w, hwP, hwab⟩ := chain_hits_sep hsep P u v hch hh hl huS hvS
  simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hwab
  exact hno w hwP hwab

/-- Helper: 2-cut decomposition for a 2-connected, non-3-connected, Kuratowski-free graph `G` with root edge `e₀`. -/
lemma twoCut_decomp_of_not_threeConn {n : ℕ} {G : SimpleGraph (Fin n)}
    (h2 : IsTwoConn G) (hnot3 : ¬ IsThreeConn G) (hnoK : ThreeConnGood G)
    (hn4 : 4 ≤ n) (e₀ : Edge G) :
    ∃ (n₁ n₂ : ℕ) (_ : n₁ < n) (_ : n₂ < n)
      (ι₁ : Fin n₁ ↪o Fin n) (ι₂ : Fin n₂ ↪o Fin n)
      (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
      (a₁ b₁ : Fin n₁) (a₂ b₂ : Fin n₂),
      a₁ < b₁ ∧ a₂ < b₂ ∧ ι₁ a₁ = ι₂ a₂ ∧ ι₁ b₁ = ι₂ b₂ ∧
      IsTwoConn G₁ ∧ IsTwoConn G₂ ∧ ThreeConnGood G₁ ∧ ThreeConnGood G₂ ∧
      (∀ u v : Fin n₁, G₁.Adj u v ↔ G.Adj (ι₁ u) (ι₁ v) ∨ (u = a₁ ∧ v = b₁) ∨ (u = b₁ ∧ v = a₁)) ∧
      (∀ u v : Fin n₂, G₂.Adj u v ↔ G.Adj (ι₂ u) (ι₂ v) ∨ (u = a₂ ∧ v = b₂) ∨ (u = b₂ ∧ v = a₂)) ∧
      (∀ w : Fin n, w ∈ Set.range ι₁ ∨ w ∈ Set.range ι₂) ∧
      (∀ (u₁ : Fin n₁) (u₂ : Fin n₂), ι₁ u₁ = ι₂ u₂ → (u₁ = a₁ ∧ u₂ = a₂) ∨ (u₁ = b₁ ∧ u₂ = b₂)) ∧
      (∀ u v : Fin n, G.Adj u v →
        (u ∈ Set.range ι₁ ∧ v ∈ Set.range ι₁) ∨ (u ∈ Set.range ι₂ ∧ v ∈ Set.range ι₂)) ∧
      (e₀.val.1 ∈ Set.range ι₁ ∧ e₀.val.2 ∈ Set.range ι₁) := by
  have hex_sep : ∃ a b : Fin n, ∃ S : Finset (Fin n), IsSepSet G {a, b} S := by
    by_contra hno; push Not at hno
    exact hnot3 ((isThreeConn_iff_no_sepSet G).mpr ⟨hn4, hno⟩)
  obtain ⟨a₀, b₀, S₀, hsep₀⟩ := hex_sep
  have hab₀ : a₀ ≠ b₀ := ne_of_isSepSet_pair h2 hsep₀
  obtain ⟨a, b, hab_lt, hsep_ab⟩ : ∃ a b : Fin n, a < b ∧ IsSepSet G {a, b} S₀ := by
    rcases lt_or_gt_of_ne hab₀ with hlt | hgt
    · exact ⟨a₀, b₀, hlt, hsep₀⟩
    · refine ⟨b₀, a₀, hgt, ?_⟩
      have hpair : ({b₀, a₀} : Finset (Fin n)) = {a₀, b₀} := by ext x; simp [or_comm]
      rwa [hpair]
  obtain ⟨S, hsep, he0_in⟩ : ∃ S : Finset (Fin n), IsSepSet G {a, b} S ∧
      e₀.val.1 ∈ S ∪ {a, b} ∧ e₀.val.2 ∈ S ∪ {a, b} := by
    by_cases h1 : e₀.val.1 ∈ S₀ ∪ {a, b} ∧ e₀.val.2 ∈ S₀ ∪ {a, b}
    · exact ⟨S₀, hsep_ab, h1⟩
    · refine ⟨Finset.univ \ (S₀ ∪ {a, b}), isSepSet_compl hsep_ab, ?_⟩
      have hne1 : e₀.val.1 ∉ S₀ := by
        intro h1S; apply h1; refine ⟨Finset.mem_union_left _ h1S, ?_⟩
        rcases hsep_ab.2.2.2 e₀.val.1 h1S e₀.val.2 e₀.2.2 with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      have hne2 : e₀.val.2 ∉ S₀ := by
        intro h2S; apply h1; refine ⟨?_, Finset.mem_union_left _ h2S⟩
        rcases hsep_ab.2.2.2 e₀.val.2 h2S e₀.val.1 e₀.2.2.symm with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      constructor
      · by_cases h : e₀.val.1 ∈ ({a, b} : Finset (Fin n))
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_union.mp hm).elim hne1 h⟩)
      · by_cases h : e₀.val.2 ∈ ({a, b} : Finset (Fin n))
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_union.mp hm).elim hne2 h⟩)
  let T : Finset (Fin n) := Finset.univ \ (S ∪ {a, b})
  have hsepT : IsSepSet G {a, b} T := isSepSet_compl hsep
  let A : Finset (Fin n) := S ∪ {a, b}
  let B : Finset (Fin n) := T ∪ {a, b}
  have hAB_union : ∀ w : Fin n, w ∈ A ∨ w ∈ B := fun w => by
    by_cases h : w ∈ A; exact Or.inl h; exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
  have hAB_inter : ∀ w : Fin n, w ∈ A → w ∈ B → w = a ∨ w = b := by
    intro w hwA hwB
    rcases Finset.mem_union.mp hwB with hwT | hwab
    · exact absurd hwA (Finset.mem_sdiff.mp hwT).2
    · simpa using hwab
  have hn1_lt : A.card < n := by
    obtain ⟨t₀, ht₀⟩ := hsep.2.2.1
    have hss : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h =>
      (Finset.mem_sdiff.mp ht₀).2 (by change t₀ ∈ A; rw [h]; exact Finset.mem_univ _)⟩
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  have hn2_lt : B.card < n := by
    obtain ⟨s₀, hs₀⟩ := hsep.1
    have hsB : s₀ ∉ B := by
      intro h; rcases Finset.mem_union.mp h with hT | hab
      · exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_union_left _ hs₀)
      · exact Finset.disjoint_left.mp hsep.2.1 hs₀ hab
    have hss : B ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hsB (h.symm ▸ Finset.mem_univ _)⟩
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  have hA3 : 3 ≤ A.card := by
    obtain ⟨s₀, hs₀⟩ := hsep.1
    have hsub : ({s₀, a, b} : Finset (Fin n)) ⊆ A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_union_left _ hs₀
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_right _ (by simp)
    have h1 : s₀ ≠ a := fun h => Finset.disjoint_left.mp hsep.2.1 hs₀ (by simp [h])
    have h2' : s₀ ≠ b := fun h => Finset.disjoint_left.mp hsep.2.1 hs₀ (by simp [h])
    have hc : ({s₀, a, b} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h1, h2']), Finset.card_pair (ne_of_lt hab_lt)]
    exact hc ▸ Finset.card_le_card hsub
  have hB3 : 3 ≤ B.card := by
    obtain ⟨t₀, ht₀⟩ := hsepT.1
    have hsub : ({t₀, a, b} : Finset (Fin n)) ⊆ B := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_union_left _ ht₀
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_right _ (by simp)
    have h1 : t₀ ≠ a := fun h => Finset.disjoint_left.mp hsepT.2.1 ht₀ (by simp [h])
    have h2' : t₀ ≠ b := fun h => Finset.disjoint_left.mp hsepT.2.1 ht₀ (by simp [h])
    have hc : ({t₀, a, b} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h1, h2']), Finset.card_pair (ne_of_lt hab_lt)]
    exact hc ▸ Finset.card_le_card hsub
  let ι₁ : Fin A.card ↪o Fin n := A.orderEmbOfFin rfl
  let ι₂ : Fin B.card ↪o Fin n := B.orderEmbOfFin rfl
  have hrange1 : Set.range ι₁ = (A : Set (Fin n)) := Finset.range_orderEmbOfFin A rfl
  have hrange2 : Set.range ι₂ = (B : Set (Fin n)) := Finset.range_orderEmbOfFin B rfl
  have haA : a ∈ Set.range ι₁ := by rw [hrange1]; exact Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp))
  have hbA : b ∈ Set.range ι₁ := by rw [hrange1]; exact Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp))
  have haB : a ∈ Set.range ι₂ := by rw [hrange2]; exact Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp))
  have hbB : b ∈ Set.range ι₂ := by rw [hrange2]; exact Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp))
  obtain ⟨a₁, ha1⟩ := haA; obtain ⟨b₁, hb1⟩ := hbA
  obtain ⟨a₂, ha2⟩ := haB; obtain ⟨b₂, hb2⟩ := hbB
  have ha1b1 : a₁ < b₁ := ι₁.lt_iff_lt.mp (by rw [ha1, hb1]; exact hab_lt)
  have ha2b2 : a₂ < b₂ := ι₂.lt_iff_lt.mp (by rw [ha2, hb2]; exact hab_lt)
  let G₁ : SimpleGraph (Fin A.card) := {
    Adj := fun u v => G.Adj (ι₁ u) (ι₁ v) ∨ (u = a₁ ∧ v = b₁) ∨ (u = b₁ ∧ v = a₁)
    symm := ⟨fun _ _ h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    loopless := ⟨fun u h => by rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩; exact G.loopless.irrefl _ h; exact ne_of_lt ha1b1 h; exact ne_of_gt ha1b1 h⟩
  }
  let G₂ : SimpleGraph (Fin B.card) := {
    Adj := fun u v => G.Adj (ι₂ u) (ι₂ v) ∨ (u = a₂ ∧ v = b₂) ∨ (u = b₂ ∧ v = a₂)
    symm := ⟨fun _ _ h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    loopless := ⟨fun u h => by rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩; exact G.loopless.irrefl _ h; exact ne_of_lt ha2b2 h; exact ne_of_gt ha2b2 h⟩
  }
  have htwoConn_side : ∀ {k : ℕ} (hk3 : 3 ≤ k) (S' : Finset (Fin n)) (hs : IsSepSet G {a, b} S')
      (ι : Fin k ↪o Fin n) (hRg : Set.range ι = ((S' ∪ {a, b} : Finset (Fin n)) : Set (Fin n)))
      (a' b' : Fin k) (ha' : ι a' = a) (hb' : ι b' = b)
      (K : SimpleGraph (Fin k)) (hK : ∀ u v, K.Adj u v ↔ G.Adj (ι u) (ι v) ∨ (u = a' ∧ v = b') ∨ (u = b' ∧ v = a')),
      IsTwoConn K := by
    intro k hk3 S' hs ι hRg a' b' ha' hb' K hK
    refine ⟨hk3, fun c u v huc hvc => ?_⟩
    obtain ⟨P0, hP0ch, hP0h, hP0l, hP0no⟩ := h2.2 (ι c) (ι u) (ι v) (fun h => huc (ι.injective h)) (fun h => hvc (ι.injective h))
    suffices hproj : ∀ m : ℕ, ∀ (P : List (Fin n)) (x y : Fin k),
        P.length ≤ m → P.IsChain G.Adj → P.head? = some (ι x) → P.getLast? = some (ι y) →
        (∀ w ∈ P, w ≠ ι c) →
        ∃ Q : List (Fin k), Q.IsChain K.Adj ∧ Q.head? = some x ∧ Q.getLast? = some y ∧ ∀ w ∈ Q, w ≠ c from
      hproj P0.length P0 u v le_rfl hP0ch hP0h hP0l hP0no
    intro m
    induction m with
    | zero => intro P x _ hlen _ hh _ _; cases P with | nil => simp at hh | cons _ _ => simp at hlen
    | succ m ih =>
      intro P x y hlen hch hh hl hno
      have hPne : P ≠ [] := by intro h; rw [h] at hh; simp at hh
      by_cases hall : ∀ w ∈ P, w ∈ Set.range ι
      · let f : Fin n → Fin k := fun w => if hw : w ∈ Set.range ι then Classical.choose hw else x
        have hf_eq : ∀ w, (hw : w ∈ Set.range ι) → ι (f w) = w := fun w hw => by
          dsimp only [f]; rw [dif_pos hw]; exact Classical.choose_spec hw
        refine ⟨P.map f, ?_, ?_, ?_, ?_⟩
        · rw [List.isChain_iff_getElem]; intro j hj; simp only [List.length_map] at hj
          simp only [List.getElem_map]
          have hstep := (List.isChain_iff_getElem.mp hch) j hj
          rw [hK]; left
          rw [hf_eq _ (hall _ (List.getElem_mem _)), hf_eq _ (hall _ (List.getElem_mem _))]; exact hstep
        · rw [List.head?_map, hh]; simp only [Option.map_some, Option.some.injEq]
          exact ι.injective (hf_eq (ι x) ⟨x, rfl⟩)
        · rw [List.getLast?_map, hl]; simp only [Option.map_some, Option.some.injEq]
          exact ι.injective (hf_eq (ι y) ⟨y, rfl⟩)
        · intro w hw; obtain ⟨z, hzP, rfl⟩ := List.mem_map.mp hw
          intro heq; exact hno z hzP (by rw [← heq, hf_eq z (hall z hzP)])
      · push Not at hall
        have hex_out : ∃ j : ℕ, ∃ hj : j < P.length, P[j]'hj ∉ Set.range ι := by
          obtain ⟨w, hwP, hw_out⟩ := hall; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwP; exact ⟨j, hj, hw_out⟩
        let j := Nat.find hex_out
        obtain ⟨hj_lt, hj_out⟩ := Nat.find_spec hex_out
        have hj_pos : 0 < j := by
          by_contra h0; have hj0 : j = 0 := by omega
          have hP0 : P[0]'(by omega) = ι x := by
            have := hh; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
          have hPj0 : P[j]'hj_lt = ι x := by convert hP0
          exact hj_out (hPj0 ▸ ⟨x, rfl⟩)
        have hprev_in : P[j - 1]'(by omega) ∈ Set.range ι := by
          by_contra hbad; exact Nat.find_min hex_out (by omega : j - 1 < j) ⟨by omega, hbad⟩
        have hadj_exit : G.Adj (P[j - 1]'(by omega)) (P[j]'hj_lt) := by
          have := (List.isChain_iff_getElem.mp hch) (j - 1) (by omega)
          simpa [Nat.sub_add_cancel hj_pos] using this
        have hprev_ab : P[j - 1]'(by omega) = a ∨ P[j - 1]'(by omega) = b := by
          have hmem : P[j - 1]'(by omega) ∈ S' ∪ {a, b} := by
            have h1 : P[j - 1]'(by omega) ∈ ((S' ∪ {a, b} : Finset (Fin n)) : Set (Fin n)) := hRg ▸ hprev_in
            exact Finset.mem_coe.mp h1
          rcases Finset.mem_union.mp hmem with hS' | hab
          · exfalso
            have hnext : P[j]'hj_lt ∈ ((S' ∪ {a, b} : Finset (Fin n)) : Set (Fin n)) := by
              rw [Finset.mem_coe]
              rcases hs.2.2.2 _ hS' _ hadj_exit with h | h; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ h
            exact hj_out (hRg.symm.subset hnext)
          · simpa using hab
        have hex_back : ∃ r : ℕ, j < r ∧ ∃ hr : r < P.length, P[r]'hr ∈ Set.range ι := by
          have hPl : P[P.length - 1]'(by omega) = ι y := by
            rw [← List.getLast_eq_getElem hPne]
            exact Option.some.inj ((List.getLast?_eq_some_getLast hPne).symm.trans hl)
          refine ⟨P.length - 1, ?_, by omega, by rw [hPl]; exact ⟨y, rfl⟩⟩
          by_contra hle; have hjeq : j = P.length - 1 := by omega
          have hPje : P[j]'hj_lt = ι y := by convert hPl
          exact hj_out (hPje ▸ ⟨y, rfl⟩)
        let r := Nat.find hex_back
        obtain ⟨hjr, hr_lt, hr_in⟩ := Nat.find_spec hex_back
        have hrm1_out : P[r - 1]'(by omega) ∉ Set.range ι := by
          by_cases heq : r - 1 = j
          · simp only [heq]; exact hj_out
          · intro hmem; exact Nat.find_min hex_back (by omega : r - 1 < r) ⟨by omega, by omega, hmem⟩
        have hadj_enter : G.Adj (P[r - 1]'(by omega)) (P[r]'hr_lt) := by
          have := (List.isChain_iff_getElem.mp hch) (r - 1) (by omega)
          simpa [Nat.sub_add_cancel (by omega : 0 < r)] using this
        have hr_ab : P[r]'hr_lt = a ∨ P[r]'hr_lt = b := by
          have hmem : P[r]'hr_lt ∈ S' ∪ {a, b} := by
            have h1 : P[r]'hr_lt ∈ ((S' ∪ {a, b} : Finset (Fin n)) : Set (Fin n)) := hRg ▸ hr_in
            exact Finset.mem_coe.mp h1
          rcases Finset.mem_union.mp hmem with hS' | hab
          · exfalso
            have hprev : P[r - 1]'(by omega) ∈ ((S' ∪ {a, b} : Finset (Fin n)) : Set (Fin n)) := by
              rw [Finset.mem_coe]
              rcases hs.2.2.2 _ hS' _ hadj_enter.symm with h | h; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ h
            exact hrm1_out (hRg.symm.subset hprev)
          · simpa using hab
        obtain ⟨p_exit, hp_exit⟩ : ∃ p_exit : Fin k, ι p_exit = P[j - 1]'(by omega) := hprev_in
        obtain ⟨p_enter, hp_enter⟩ : ∃ p_enter : Fin k, ι p_enter = P[r]'hr_lt := hr_in
        have hpref_len : (P.take j).length ≤ m := by rw [List.length_take]; omega
        have hpref_ch : (P.take j).IsChain G.Adj := hch.take j
        have hpref_h : (P.take j).head? = some (ι x) := by
          cases hP : P with
          | nil => exact absurd hP hPne
          | cons hd tl =>
            rw [hP] at hh
            rw [show j = (j - 1) + 1 by omega, List.take_succ_cons, List.head?_cons]
            exact hh
        have hpref_l : (P.take j).getLast? = some (ι p_exit) := by
          have hlen_t : (P.take j).length = j := List.length_take_of_le (by omega)
          have hne_t : P.take j ≠ [] := by intro h; rw [h] at hlen_t; simp at hlen_t; omega
          rw [List.getLast?_eq_some_getLast hne_t, List.getLast_eq_getElem]; congr 1
          simp only [List.getElem_take, hlen_t, hp_exit]
        obtain ⟨Q₁, hQ1ch, hQ1h, hQ1l, hQ1no⟩ := ih (P.take j) x p_exit hpref_len hpref_ch hpref_h hpref_l
          (fun w hw => hno w (List.mem_of_mem_take hw))
        have hsuf_len : (P.drop r).length ≤ m := by rw [List.length_drop]; omega
        have hsuf_ch : (P.drop r).IsChain G.Adj := hch.drop r
        have hsuf_h : (P.drop r).head? = some (ι p_enter) := by
          rw [List.head?_drop, List.getElem?_eq_getElem hr_lt, hp_enter]
        have hsuf_l : (P.drop r).getLast? = some (ι y) := by
          have hlen_d : (P.drop r).length = P.length - r := List.length_drop
          have hne_d : P.drop r ≠ [] := by intro h; rw [h] at hlen_d; simp at hlen_d; omega
          rw [List.getLast?_eq_some_getLast hne_d, List.getLast_eq_getElem]; congr 1
          simp only [List.getElem_drop, hlen_d, show r + (P.length - r - 1) = P.length - 1 by omega]
          rw [← List.getLast_eq_getElem hPne]
          exact Option.some.inj ((List.getLast?_eq_some_getLast hPne).symm.trans hl)
        obtain ⟨Q₂, hQ2ch, hQ2h, hQ2l, hQ2no⟩ := ih (P.drop r) p_enter y hsuf_len hsuf_ch hsuf_h hsuf_l
          (fun w hw => hno w (List.mem_of_mem_drop hw))
        have hQ1ne : Q₁ ≠ [] := by intro h; rw [h] at hQ1h; simp at hQ1h
        have hQ2ne : Q₂ ≠ [] := by intro h; rw [h] at hQ2h; simp at hQ2h
        by_cases hpeq : p_exit = p_enter
        · refine ⟨Q₁ ++ Q₂.tail, ?_, ?_, ?_, ?_⟩
          · cases hQ2eq : Q₂ with
            | nil => exact absurd hQ2eq hQ2ne
            | cons hd tl =>
              rw [hQ2eq] at hQ2ch hQ2h; simp only [List.head?_cons, Option.some.injEq] at hQ2h; subst hd
              simp only [List.tail_cons]
              cases htl : tl with
              | nil => simpa using hQ1ch
              | cons b' s' =>
                rw [htl] at hQ2ch
                have hQ1l' : Q₁.getLast hQ1ne = p_enter := hpeq ▸ Option.some.inj ((List.getLast?_eq_some_getLast hQ1ne).symm.trans hQ1l)
                rw [List.isChain_append]; refine ⟨hQ1ch, (List.isChain_cons_cons.mp hQ2ch).2, fun u₁ hu₁ u₂ hu₂ => ?_⟩
                simp only [List.getLast?_eq_some_getLast hQ1ne, Option.mem_def, Option.some.injEq] at hu₁
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu₂
                rw [← hu₁, hQ1l', ← hu₂]; exact (List.isChain_cons_cons.mp hQ2ch).1
          · rw [List.head?_append_of_ne_nil _ hQ1ne]; exact hQ1h
          · cases hQ2eq : Q₂ with
            | nil => exact absurd hQ2eq hQ2ne
            | cons hd tl =>
              rw [hQ2eq] at hQ2h hQ2l; simp only [List.head?_cons, Option.some.injEq] at hQ2h; subst hd
              simp only [List.tail_cons]
              cases htl : tl with
              | nil => rw [htl, List.getLast?_singleton, Option.some.injEq] at hQ2l; rw [List.append_nil, hQ1l, hpeq, hQ2l]
              | cons b' s' => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rw [htl, List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hQ2l; exact hQ2l
          · intro w hw; rcases List.mem_append.mp hw with h1 | h2; exact hQ1no w h1; exact hQ2no w (List.mem_of_mem_tail h2)
        · have hadj_K : K.Adj p_exit p_enter := by
            rw [hK]; right
            rcases hprev_ab with h1 | h1 <;> rcases hr_ab with h2 | h2
            · exact absurd (ι.injective (hp_exit.trans (h1.trans (h2.symm.trans hp_enter.symm)))) hpeq
            · exact Or.inl ⟨ι.injective (hp_exit.trans (h1.trans ha'.symm)), ι.injective (hp_enter.trans (h2.trans hb'.symm))⟩
            · exact Or.inr ⟨ι.injective (hp_exit.trans (h1.trans hb'.symm)), ι.injective (hp_enter.trans (h2.trans ha'.symm))⟩
            · exact absurd (ι.injective (hp_exit.trans (h1.trans (h2.symm.trans hp_enter.symm)))) hpeq
          refine ⟨Q₁ ++ Q₂, ?_, ?_, ?_, ?_⟩
          · rw [List.isChain_append]; refine ⟨hQ1ch, hQ2ch, fun u₁ hu₁ u₂ hu₂ => ?_⟩
            rw [hQ1l, Option.mem_def, Option.some.injEq] at hu₁
            rw [hQ2h, Option.mem_def, Option.some.injEq] at hu₂
            rwa [← hu₁, ← hu₂]
          · rw [List.head?_append_of_ne_nil _ hQ1ne]; exact hQ1h
          · rw [List.getLast?_append_of_ne_nil _ hQ2ne]; exact hQ2l
          · intro w hw; rcases List.mem_append.mp hw with h1 | h2; exact hQ1no w h1; exact hQ2no w h2
  have h2_G1 : IsTwoConn G₁ := htwoConn_side hA3 S hsep ι₁ hrange1 a₁ b₁ ha1 hb1 G₁ (fun _ _ => Iff.rfl)
  have h2_G2 : IsTwoConn G₂ := htwoConn_side hB3 T hsepT ι₂ hrange2 a₂ b₂ ha2 hb2 G₂ (fun _ _ => Iff.rfl)
  obtain ⟨Q₂, hQ2ch, hQ2nd, hQ2h, hQ2l, _, hQ2int⟩ := exists_internal_path_through_sep h2 (ne_of_lt hab_lt) hsepT
  obtain ⟨Q₁, hQ1ch, hQ1nd, hQ1h, hQ1l, _, hQ1int⟩ := exists_internal_path_through_sep h2 (ne_of_lt hab_lt) hsep
  have hnoK1 : ThreeConnGood G₁ := by
    have hadj1 : ∀ u v : Fin A.card, G₁.Adj u v → G.Adj (ι₁ u) (ι₁ v) ∨ (ι₁ u = a ∧ ι₁ v = b) ∨ (ι₁ u = b ∧ ι₁ v = a) :=
      fun u v hadj => by rcases hadj with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h; exact Or.inr (Or.inl ⟨ha1, hb1⟩); exact Or.inr (Or.inr ⟨hb1, ha1⟩)
    have hdisj2 : ∀ w ∈ Q₂.tail.dropLast, w ∉ Set.range ι₁ := fun w hw hrg => by
      rw [hrange1, Finset.mem_coe] at hrg; exact (Finset.mem_sdiff.mp (hQ2int w hw)).2 hrg
    intro m H hsub h3
    exact hnoK m H (isSubdiv_of_virtual_edge ι₁.toEmbedding (ne_of_lt hab_lt) hadj1 hQ2ch hQ2nd hQ2h hQ2l hdisj2 hsub) h3
  have hnoK2 : ThreeConnGood G₂ := by
    have hadj2 : ∀ u v : Fin B.card, G₂.Adj u v → G.Adj (ι₂ u) (ι₂ v) ∨ (ι₂ u = a ∧ ι₂ v = b) ∨ (ι₂ u = b ∧ ι₂ v = a) :=
      fun u v hadj => by rcases hadj with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h; exact Or.inr (Or.inl ⟨ha2, hb2⟩); exact Or.inr (Or.inr ⟨hb2, ha2⟩)
    have hdisj1 : ∀ w ∈ Q₁.tail.dropLast, w ∉ Set.range ι₂ := fun w hw hrg => by
      rw [hrange2, Finset.mem_coe, Finset.mem_union] at hrg
      rcases hrg with hT | hab
      · exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_union_left _ (hQ1int w hw))
      · exact Finset.disjoint_left.mp hsep.2.1 (hQ1int w hw) hab
    intro m H hsub h3
    exact hnoK m H (isSubdiv_of_virtual_edge ι₂.toEmbedding (ne_of_lt hab_lt) hadj2 hQ1ch hQ1nd hQ1h hQ1l hdisj1 hsub) h3
  refine ⟨A.card, B.card, hn1_lt, hn2_lt, ι₁, ι₂, G₁, G₂, a₁, b₁, a₂, b₂,
    ha1b1, ha2b2, ha1.trans ha2.symm, hb1.trans hb2.symm, h2_G1, h2_G2, hnoK1, hnoK2,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro w; rw [hrange1, hrange2]; exact hAB_union w
  · intro u₁ u₂ heq
    have hu1 : ι₁ u₁ ∈ A := by rw [← Finset.mem_coe, ← hrange1]; exact ⟨u₁, rfl⟩
    have hu2 : ι₁ u₁ ∈ B := by rw [← Finset.mem_coe, ← hrange2]; exact ⟨u₂, heq.symm⟩
    rcases hAB_inter (ι₁ u₁) hu1 hu2 with h | h
    · exact Or.inl ⟨ι₁.injective (h.trans ha1.symm), ι₂.injective (heq.symm.trans (h.trans ha2.symm))⟩
    · exact Or.inr ⟨ι₁.injective (h.trans hb1.symm), ι₂.injective (heq.symm.trans (h.trans hb2.symm))⟩
  · intro u v huv
    by_cases huS : u ∈ S
    · left; rw [hrange1, Finset.mem_coe, Finset.mem_coe]
      refine ⟨Finset.mem_union_left _ huS, ?_⟩
      rcases hsep.2.2.2 u huS v huv with h | h; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ h
    · by_cases hvS : v ∈ S
      · left; rw [hrange1, Finset.mem_coe, Finset.mem_coe]
        refine ⟨?_, Finset.mem_union_left _ hvS⟩
        rcases hsep.2.2.2 v hvS u huv.symm with h | h; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ h
      · right; rw [hrange2, Finset.mem_coe, Finset.mem_coe]
        have hmemB : ∀ w, w ∉ S → w ∈ B := fun w hwS => by
          by_cases h : w ∈ ({a, b} : Finset (Fin n))
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_union.mp hm).elim hwS h⟩)
        exact ⟨hmemB u huS, hmemB v hvS⟩
  · rw [hrange1, Finset.mem_coe, Finset.mem_coe]; exact he0_in

/-- Geometric 2-cut gluing of `BoxedFramedPlanar`! -/
lemma twoCut_glue_boxed {n n₁ n₂ : ℕ} {G : SimpleGraph (Fin n)}
    {ι₁ : Fin n₁ ↪o Fin n} {ι₂ : Fin n₂ ↪o Fin n}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    {a₁ b₁ : Fin n₁} {a₂ b₂ : Fin n₂}
    (ha1b1 : a₁ < b₁) (ha2b2 : a₂ < b₂) (ha_eq : ι₁ a₁ = ι₂ a₂) (hb_eq : ι₁ b₁ = ι₂ b₂)
    (hG1 : ∀ u v : Fin n₁, G₁.Adj u v ↔ G.Adj (ι₁ u) (ι₁ v) ∨ (u = a₁ ∧ v = b₁) ∨ (u = b₁ ∧ v = a₁))
    (hG2 : ∀ u v : Fin n₂, G₂.Adj u v ↔ G.Adj (ι₂ u) (ι₂ v) ∨ (u = a₂ ∧ v = b₂) ∨ (u = b₂ ∧ v = a₂))
    (hcov : ∀ w : Fin n, w ∈ Set.range ι₁ ∨ w ∈ Set.range ι₂)
    (hinter : ∀ (u₁ : Fin n₁) (u₂ : Fin n₂), ι₁ u₁ = ι₂ u₂ → (u₁ = a₁ ∧ u₂ = a₂) ∨ (u₁ = b₁ ∧ u₂ = b₂))
    (hedges : ∀ u v : Fin n, G.Adj u v → (u ∈ Set.range ι₁ ∧ v ∈ Set.range ι₁) ∨ (u ∈ Set.range ι₂ ∧ v ∈ Set.range ι₂))
    {e₀ : Edge G} (he0_1 : e₀.val.1 ∈ Set.range ι₁ ∧ e₀.val.2 ∈ Set.range ι₁)
    (e₀₁ : Edge G₁) (he01_1 : ι₁ e₀₁.val.1 = e₀.val.1) (he01_2 : ι₁ e₀₁.val.2 = e₀.val.2)
    (hB1 : BoxedFramedPlanar G₁ e₀₁)
    (hB2 : BoxedFramedPlanar G₂ ⟨(a₂, b₂), ha2b2, (hG2 a₂ b₂).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩) :
    BoxedFramedPlanar G e₀ := by
  let e_ab₁ : Edge G₁ := ⟨(a₁, b₁), ha1b1, (hG1 a₁ b₁).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let e_ab₂ : Edge G₂ := ⟨(a₂, b₂), ha2b2, (hG2 a₂ b₂).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  obtain ⟨v₁, p₁, fr₁, hv1_inj, hv1_01, hv1_02, hv1_open, hp1_0, hp1_ok, hp1_open, hp1_disj, hfr1_ok, hfr1_disj⟩ := hB1
  obtain ⟨v₂, p₂, fr₂, hv2_inj, hv2_a, hv2_b, hv2_open, hp2_0, hp2_ok, hp2_open, hp2_disj, hfr2_ok, hfr2_disj⟩ := hB2
  have hlift_e1 : ∀ e : Edge G, e.val.1 ∈ Set.range ι₁ → e.val.2 ∈ Set.range ι₁ →
      ∃ e₁ : Edge G₁, ι₁ e₁.val.1 = e.val.1 ∧ ι₁ e₁.val.2 = e.val.2 := by
    intro e ⟨u, hu⟩ ⟨w, hw⟩
    refine ⟨⟨(u, w), ι₁.lt_iff_lt.mp (by rw [hu, hw]; exact e.2.1), (hG1 u w).mpr (Or.inl (by rw [hu, hw]; exact e.2.2))⟩, hu, hw⟩
  have hlift_e2 : ∀ e : Edge G, ¬ (e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁) →
      ∃ e₂ : Edge G₂, e₂ ≠ e_ab₂ ∧ ι₂ e₂.val.1 = e.val.1 ∧ ι₂ e₂.val.2 = e.val.2 := by
    intro e hnot1
    have h2 := (hedges e.val.1 e.val.2 e.2.2).resolve_left hnot1
    obtain ⟨u, hu⟩ := h2.1; obtain ⟨w, hw⟩ := h2.2
    let e₂ : Edge G₂ := ⟨(u, w), ι₂.lt_iff_lt.mp (by rw [hu, hw]; exact e.2.1), (hG2 u w).mpr (Or.inl (by rw [hu, hw]; exact e.2.2))⟩
    have hne : e₂ ≠ e_ab₂ := by
      intro h; have h1 : u = a₂ := congr_arg (fun z : Edge G₂ => z.val.1) h
      have h2' : w = b₂ := congr_arg (fun z : Edge G₂ => z.val.2) h
      exact hnot1 ⟨⟨a₁, ha_eq.trans (h1 ▸ hu)⟩, ⟨b₁, hb_eq.trans (h2' ▸ hw)⟩⟩
    exact ⟨e₂, hne, hu, hw⟩
  have hrange2_of_not1 : ∀ w : Fin n, w ∉ Set.range ι₁ → ∃ u₂ : Fin n₂, u₂ ≠ a₂ ∧ u₂ ≠ b₂ ∧ ι₂ u₂ = w := by
    intro w hw1
    obtain ⟨u₂, hu₂⟩ := (hcov w).resolve_left hw1
    refine ⟨u₂, fun h => hw1 ⟨a₁, ha_eq.trans (h ▸ hu₂)⟩, fun h => hw1 ⟨b₁, hb_eq.trans (h ▸ hu₂)⟩, hu₂⟩
  by_cases hroot_ab : e₀₁ = e_ab₁
  · have h1a : v₁ a₁ = (-1, 0) := by
      have h : a₁ = e₀₁.val.1 := by rw [hroot_ab]
      rw [h, hv1_01]
    have h1b : v₁ b₁ = (1, 0) := by
      have h : b₁ = e₀₁.val.2 := by rw [hroot_ab]
      rw [h, hv1_02]
    let vG : Fin n → Point := fun w =>
      if h1 : w ∈ Set.range ι₁ then psiBot (v₁ (Classical.choose h1))
      else psiTop (v₂ (Classical.choose (hrange2_of_not1 w h1)))
    have hv_on_1 : ∀ u₁ : Fin n₁, vG (ι₁ u₁) = psiBot (v₁ u₁) := fun u₁ => by
      dsimp only [vG]; rw [dif_pos ⟨u₁, rfl⟩]; congr 2
      exact ι₁.injective (Classical.choose_spec (⟨u₁, rfl⟩ : ι₁ u₁ ∈ Set.range ι₁))
    have hv_on_2 : ∀ u₂ : Fin n₂, vG (ι₂ u₂) = psiTop (v₂ u₂) := fun u₂ => by
      by_cases h1 : ι₂ u₂ ∈ Set.range ι₁
      · obtain ⟨u₁, hu1⟩ := h1; rw [← hu1, hv_on_1]
        rcases hinter u₁ u₂ hu1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [h1a, hv2_a, psiTop_left]; ext <;> simp [psiBot]
        · rw [h1b, hv2_b, psiTop_right]; ext <;> simp [psiBot]
      · dsimp only [vG]; rw [dif_neg h1]; congr 2
        exact ι₂.injective (Classical.choose_spec (hrange2_of_not1 (ι₂ u₂) h1)).2.2
    let pG : Edge G → ℝ → Point := fun e t =>
      if h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁ then
        psiBot (p₁ (Classical.choose (hlift_e1 e h1.1 h1.2)) t)
      else psiTop (p₂ (Classical.choose (hlift_e2 e h1)) t)
    let frG : (e : Edge G) → e ≠ e₀ → Point → Point := fun e hne q =>
      if h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁ then
        let e₁ := Classical.choose (hlift_e1 e h1.1 h1.2)
        have he1_ne : e₁ ≠ e₀₁ := fun h => hne (by
          have hs := Classical.choose_spec (hlift_e1 e h1.1 h1.2)
          dsimp only [e₁] at h
          exact Subtype.ext (Prod.ext (by rw [← hs.1, h, he01_1]) (by rw [← hs.2, h, he01_2])))
        psiBot (fr₁ e₁ he1_ne q)
      else
        let e₂ := Classical.choose (hlift_e2 e h1)
        psiTop (fr₂ e₂ (Classical.choose_spec (hlift_e2 e h1)).1 q)
    have hv1_in_open : ∀ u₁ : Fin n₁, u₁ ≠ a₁ → u₁ ≠ b₁ → v₁ u₁ ∈ stdTriOpen := fun u₁ ha hb =>
      hv1_open u₁ (by rwa [hroot_ab]) (by rwa [hroot_ab])
    have hv_mem_bot_or_top : ∀ w : Fin n, (w = e₀.val.1 ∧ vG w = (-1, 0)) ∨
        (w = e₀.val.2 ∧ vG w = (1, 0)) ∨
        (∃ u₁ : Fin n₁, u₁ ≠ e₀₁.val.1 ∧ u₁ ≠ e₀₁.val.2 ∧ ι₁ u₁ = w ∧ vG w = psiBot (v₁ u₁)) ∨
        (∃ u₂ : Fin n₂, u₂ ≠ a₂ ∧ u₂ ≠ b₂ ∧ ι₂ u₂ = w ∧ vG w = psiTop (v₂ u₂)) := by
      intro w
      by_cases h1 : w ∈ Set.range ι₁
      · obtain ⟨u₁, rfl⟩ := h1
        by_cases h1' : u₁ = e₀₁.val.1
        · left; subst h1'; exact ⟨he01_1, by rw [hv_on_1, hv1_01]; ext <;> simp [psiBot]⟩
        · by_cases h2' : u₁ = e₀₁.val.2
          · right; left; subst h2'; exact ⟨he01_2, by rw [hv_on_1, hv1_02]; ext <;> simp [psiBot]⟩
          · right; right; left; exact ⟨u₁, h1', h2', rfl, hv_on_1 u₁⟩
      · obtain ⟨u₂, ha, hb, hu2⟩ := hrange2_of_not1 w h1
        right; right; right; exact ⟨u₂, ha, hb, hu2, by rw [← hu2, hv_on_2]⟩
    have hv_inj : Function.Injective vG := by
      intro w₁ w₂ heq
      by_cases h1 : w₁ ∈ Set.range ι₁ <;> by_cases h2 : w₂ ∈ Set.range ι₁
      · obtain ⟨u₁, rfl⟩ := h1; obtain ⟨u₂, rfl⟩ := h2
        rw [hv_on_1, hv_on_1] at heq; exact congr_arg ι₁ (hv1_inj (psiBot_inj heq))
      · exfalso; obtain ⟨u₁, rfl⟩ := h1; obtain ⟨u₂, ha, hb, rfl⟩ := hrange2_of_not1 w₂ h2
        rw [hv_on_1, hv_on_2] at heq
        have hv2o : v₂ u₂ ∈ stdTriOpen := hv2_open u₂ ha hb
        by_cases hu1a : u₁ = a₁
        · subst hu1a; rw [h1a] at heq; have hmem : psiTop (v₂ u₂) ∈ stdTriOpen := psiTop_maps_open hv2o; rw [← heq] at hmem; simp [psiBot, stdTriOpen] at hmem
        · by_cases hu1b : u₁ = b₁
          · subst hu1b; rw [h1b] at heq; have hmem : psiTop (v₂ u₂) ∈ stdTriOpen := psiTop_maps_open hv2o; rw [← heq] at hmem; simp [psiBot, stdTriOpen] at hmem
          · exact Set.disjoint_left.mp disjoint_psiBot_open_psiTop_closed
              ⟨v₁ u₁, hv1_in_open u₁ hu1a hu1b, rfl⟩ ⟨v₂ u₂, stdTriUp_subset_closed (stdTriOpen_subset_up hv2o), heq.symm⟩
      · exfalso; obtain ⟨u₁, ha, hb, rfl⟩ := hrange2_of_not1 w₁ h1; obtain ⟨u₂, rfl⟩ := h2
        rw [hv_on_2, hv_on_1] at heq
        have hv2o : v₂ u₁ ∈ stdTriOpen := hv2_open u₁ ha hb
        by_cases hu2a : u₂ = a₁
        · subst hu2a; rw [h1a] at heq; have hmem : psiTop (v₂ u₁) ∈ stdTriOpen := psiTop_maps_open hv2o; rw [heq] at hmem; simp [psiBot, stdTriOpen] at hmem
        · by_cases hu2b : u₂ = b₁
          · subst hu2b; rw [h1b] at heq; have hmem : psiTop (v₂ u₁) ∈ stdTriOpen := psiTop_maps_open hv2o; rw [heq] at hmem; simp [psiBot, stdTriOpen] at hmem
          · exact Set.disjoint_left.mp disjoint_psiBot_open_psiTop_closed
              ⟨v₁ u₂, hv1_in_open u₂ hu2a hu2b, rfl⟩ ⟨v₂ u₁, stdTriUp_subset_closed (stdTriOpen_subset_up hv2o), heq⟩
      · obtain ⟨u₁, _, _, rfl⟩ := hrange2_of_not1 w₁ h1; obtain ⟨u₂, _, _, rfl⟩ := hrange2_of_not1 w₂ h2
        rw [hv_on_2, hv_on_2] at heq; exact congr_arg ι₂ (hv2_inj (psiTop_inj heq))
    have hpG_on_1 : ∀ (e : Edge G) (h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁),
        pG e = fun t => psiBot (p₁ (Classical.choose (hlift_e1 e h1.1 h1.2)) t) := fun e h1 => by funext t; dsimp only [pG]; rw [dif_pos h1]
    have hpG_on_2 : ∀ (e : Edge G) (h1 : ¬ (e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁)),
        pG e = fun t => psiTop (p₂ (Classical.choose (hlift_e2 e h1)) t) := fun e h1 => by funext t; dsimp only [pG]; rw [dif_neg h1]
    have he1_eq_e01 : ∀ (e : Edge G) (h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁),
        Classical.choose (hlift_e1 e h1.1 h1.2) = e₀₁ ↔ e = e₀ := by
      intro e h1; have hs := Classical.choose_spec (hlift_e1 e h1.1 h1.2)
      constructor
      · intro h; exact Subtype.ext (Prod.ext (by rw [← hs.1, h, he01_1]) (by rw [← hs.2, h, he01_2]))
      · intro h; subst h; exact Subtype.ext (Prod.ext (ι₁.injective (hs.1.trans he01_1.symm)) (ι₁.injective (hs.2.trans he01_2.symm)))
    have hdisj_bot_top_pt : ∀ {q₁ q₂ : Point}, (q₁ ∈ stdTriOpen ∨ ∃ t ∈ Ioo (0 : ℝ) 1, q₁ = (2 * t - 1, 0)) →
        q₂ ∈ stdTriOpen → psiBot q₁ ≠ psiTop q₂ := by
      intro q₁ q₂ h1 h2 heq
      rcases h1 with ho | ⟨t, ht, rfl⟩
      · exact Set.disjoint_left.mp disjoint_psiBot_open_psiTop_closed ⟨q₁, ho, rfl⟩ ⟨q₂, stdTriUp_subset_closed (stdTriOpen_subset_up h2), heq.symm⟩
      · exact psiBot_bottom_not_mem_psiTop_closed ht ⟨q₂, stdTriUp_subset_closed (stdTriOpen_subset_up h2), heq.symm⟩
    refine ⟨vG, pG, frG, hv_inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← he01_1, hv_on_1, hv1_01]; ext <;> simp [psiBot]
    · rw [← he01_2, hv_on_1, hv1_02]; ext <;> simp [psiBot]
    · intro w hw1 hw2
      rcases hv_mem_bot_or_top w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨u₁, h1, h2, _, heq⟩ | ⟨u₂, ha, hb, _, heq⟩
      · exact absurd rfl hw1
      · exact absurd rfl hw2
      · rw [heq]; exact psiBot_maps_up_to_open (stdTriOpen_subset_up (hv1_open u₁ h1 h2))
      · rw [heq]; exact psiTop_maps_open (hv2_open u₂ ha hb)
    · funext t; rw [hpG_on_1 e₀ he0_1, (he1_eq_e01 e₀ he0_1).mpr rfl, hp1_0]; exact psiBot_bottom t
    · intro e
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁
      · let e₁ := Classical.choose (hlift_e1 e h1.1 h1.2)
        have hs := Classical.choose_spec (hlift_e1 e h1.1 h1.2)
        rw [hpG_on_1 e h1]
        refine ⟨psiBot_continuous.comp_continuousOn (hp1_ok e₁).1,
          psiBot_inj.injOn.comp (hp1_ok e₁).2.1 (Set.mapsTo_image _ _),
          by change psiBot (p₁ e₁ 0) = vG e.val.1; rw [(hp1_ok e₁).2.2.1, ← hv_on_1, hs.1],
          by change psiBot (p₁ e₁ 1) = vG e.val.2; rw [(hp1_ok e₁).2.2.2.1, ← hv_on_1, hs.2], ?_⟩
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hweq⟩
        change vG w = psiBot (p₁ e₁ t) at hweq
        rcases hv_mem_bot_or_top w with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨u₁, _, _, _, hw⟩ | ⟨u₂, ha, hb, _, hw⟩
        · have : psiBot (p₁ e₁ t) = psiBot (v₁ e₀₁.val.1) := by rw [← hweq, hw, hv1_01]; ext <;> simp [psiBot]
          exact Set.disjoint_left.mp (hp1_ok e₁).2.2.2.2 ⟨t, ht, rfl⟩ ⟨e₀₁.val.1, (psiBot_inj this).symm⟩
        · have : psiBot (p₁ e₁ t) = psiBot (v₁ e₀₁.val.2) := by rw [← hweq, hw, hv1_02]; ext <;> simp [psiBot]
          exact Set.disjoint_left.mp (hp1_ok e₁).2.2.2.2 ⟨t, ht, rfl⟩ ⟨e₀₁.val.2, (psiBot_inj this).symm⟩
        · exact Set.disjoint_left.mp (hp1_ok e₁).2.2.2.2 ⟨t, ht, rfl⟩ ⟨u₁, (psiBot_inj (hweq.symm.trans hw)).symm⟩
        · have hp_in : p₁ e₁ t ∈ stdTriOpen ∨ ∃ s ∈ Ioo (0 : ℝ) 1, p₁ e₁ t = (2 * s - 1, 0) := by
            by_cases he : e₁ = e₀₁; right; exact ⟨t, ht, by rw [he, hp1_0]⟩; left; exact hp1_open e₁ he ⟨t, ht, rfl⟩
          exact hdisj_bot_top_pt hp_in (hv2_open u₂ ha hb) (hweq.symm.trans hw)
      · let e₂ := Classical.choose (hlift_e2 e h1)
        have hs := Classical.choose_spec (hlift_e2 e h1)
        rw [hpG_on_2 e h1]
        refine ⟨psiTop_continuous.comp_continuousOn (hp2_ok e₂).1,
          psiTop_inj.injOn.comp (hp2_ok e₂).2.1 (Set.mapsTo_image _ _),
          by change psiTop (p₂ e₂ 0) = vG e.val.1; rw [(hp2_ok e₂).2.2.1, ← hv_on_2, hs.2.1],
          by change psiTop (p₂ e₂ 1) = vG e.val.2; rw [(hp2_ok e₂).2.2.2.1, ← hv_on_2, hs.2.2], ?_⟩
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hweq⟩
        change vG w = psiTop (p₂ e₂ t) at hweq
        have hp2o : p₂ e₂ t ∈ stdTriOpen := hp2_open e₂ hs.1 ⟨t, ht, rfl⟩
        rcases hv_mem_bot_or_top w with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨u₁, hu1a, hu1b, _, hw⟩ | ⟨u₂, _, _, _, hw⟩
        · have hmem : psiTop (p₂ e₂ t) ∈ stdTriOpen := psiTop_maps_open hp2o; rw [← hweq, hw] at hmem; simp [stdTriOpen] at hmem
        · have hmem : psiTop (p₂ e₂ t) ∈ stdTriOpen := psiTop_maps_open hp2o; rw [← hweq, hw] at hmem; simp [stdTriOpen] at hmem
        · exact hdisj_bot_top_pt (Or.inl (hv1_open u₁ hu1a hu1b)) hp2o (hw.symm.trans hweq)
        · exact Set.disjoint_left.mp (hp2_ok e₂).2.2.2.2 ⟨t, ht, rfl⟩ ⟨u₂, (psiTop_inj (hweq.symm.trans hw)).symm⟩
    · intro e hne
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁
      · rw [hpG_on_1 e h1]; rintro _ ⟨t, ht, rfl⟩
        exact psiBot_maps_up_to_open (stdTriOpen_subset_up (hp1_open _ (fun h => hne ((he1_eq_e01 e h1).mp h)) ⟨t, ht, rfl⟩))
      · rw [hpG_on_2 e h1]; rintro _ ⟨t, ht, rfl⟩
        exact psiTop_maps_open (hp2_open _ (Classical.choose_spec (hlift_e2 e h1)).1 ⟨t, ht, rfl⟩)
    · intro e f hne
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁ <;>
        by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
      · rw [hpG_on_1 e h1, hpG_on_1 f h2, Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        have hne1 : Classical.choose (hlift_e1 e h1.1 h1.2) ≠ Classical.choose (hlift_e1 f h2.1 h2.2) := fun h => hne (by
          have s1 := Classical.choose_spec (hlift_e1 e h1.1 h1.2); have s2 := Classical.choose_spec (hlift_e1 f h2.1 h2.2)
          exact Subtype.ext (Prod.ext (by rw [← s1.1, h, s2.1]) (by rw [← s1.2, h, s2.2])))
        exact Set.disjoint_left.mp (hp1_disj _ _ hne1) ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, psiBot_inj heq⟩
      · rw [hpG_on_1 e h1, hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        have h1_in : p₁ (Classical.choose (hlift_e1 e h1.1 h1.2)) t₁ ∈ stdTriOpen ∨
            ∃ s ∈ Ioo (0 : ℝ) 1, p₁ (Classical.choose (hlift_e1 e h1.1 h1.2)) t₁ = (2 * s - 1, 0) := by
          by_cases he : Classical.choose (hlift_e1 e h1.1 h1.2) = e₀₁; right; exact ⟨t₁, ht₁, by rw [he, hp1_0]⟩; left; exact hp1_open _ he ⟨t₁, ht₁, rfl⟩
        exact hdisj_bot_top_pt h1_in (hp2_open _ (Classical.choose_spec (hlift_e2 f h2)).1 ⟨t₂, ht₂, rfl⟩) heq.symm
      · rw [hpG_on_2 e h1, hpG_on_1 f h2, Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        have h2_in : p₁ (Classical.choose (hlift_e1 f h2.1 h2.2)) t₂ ∈ stdTriOpen ∨
            ∃ s ∈ Ioo (0 : ℝ) 1, p₁ (Classical.choose (hlift_e1 f h2.1 h2.2)) t₂ = (2 * s - 1, 0) := by
          by_cases hf : Classical.choose (hlift_e1 f h2.1 h2.2) = e₀₁; right; exact ⟨t₂, ht₂, by rw [hf, hp1_0]⟩; left; exact hp1_open _ hf ⟨t₂, ht₂, rfl⟩
        exact hdisj_bot_top_pt h2_in (hp2_open _ (Classical.choose_spec (hlift_e2 e h1)).1 ⟨t₁, ht₁, rfl⟩) heq
      · rw [hpG_on_2 e h1, hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        have hne2 : Classical.choose (hlift_e2 e h1) ≠ Classical.choose (hlift_e2 f h2) := fun h => hne (by
          have s1 := Classical.choose_spec (hlift_e2 e h1); have s2 := Classical.choose_spec (hlift_e2 f h2)
          exact Subtype.ext (Prod.ext (by rw [← s1.2.1, h, s2.2.1]) (by rw [← s1.2.2, h, s2.2.2])))
        exact Set.disjoint_left.mp (hp2_disj _ _ hne2) ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, psiTop_inj heq⟩
    · intro e hne
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁
      · let e₁ := Classical.choose (hlift_e1 e h1.1 h1.2)
        have he1_ne : e₁ ≠ e₀₁ := fun h => hne ((he1_eq_e01 e h1).mp h)
        have hfr_eq : frG e hne = fun q => psiBot (fr₁ e₁ he1_ne q) := by funext q; dsimp only [frG]; rw [dif_pos h1]
        rw [hfr_eq]
        refine ⟨psiBot_continuous.comp_continuousOn (hfr1_ok e₁ he1_ne).1,
          psiBot_inj.injOn.comp (hfr1_ok e₁ he1_ne).2.1 (Set.mapsTo_image _ _),
          fun t ht => by dsimp only; rw [(hfr1_ok e₁ he1_ne).2.2.1 t ht, hpG_on_1 e h1],
          by rintro _ ⟨q, hq, rfl⟩; exact psiBot_maps_up_to_open (stdTriOpen_subset_up ((hfr1_ok e₁ he1_ne).2.2.2.1 ⟨q, hq, rfl⟩)),
          ?_, fun f => ?_⟩
        · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hweq⟩
          dsimp only at hweq
          have hqo : fr₁ e₁ he1_ne q ∈ stdTriOpen := (hfr1_ok e₁ he1_ne).2.2.2.1 ⟨q, hq, rfl⟩
          rcases hv_mem_bot_or_top w with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨u₁, _, _, _, hw⟩ | ⟨u₂, ha, hb, _, hw⟩
          · have : psiBot (fr₁ e₁ he1_ne q) = psiBot (v₁ e₀₁.val.1) := by rw [← hweq, hw, hv1_01]; ext <;> simp [psiBot]
            exact Set.disjoint_left.mp (hfr1_ok e₁ he1_ne).2.2.2.2.1 ⟨q, hq, rfl⟩ ⟨e₀₁.val.1, (psiBot_inj this).symm⟩
          · have : psiBot (fr₁ e₁ he1_ne q) = psiBot (v₁ e₀₁.val.2) := by rw [← hweq, hw, hv1_02]; ext <;> simp [psiBot]
            exact Set.disjoint_left.mp (hfr1_ok e₁ he1_ne).2.2.2.2.1 ⟨q, hq, rfl⟩ ⟨e₀₁.val.2, (psiBot_inj this).symm⟩
          · exact Set.disjoint_left.mp (hfr1_ok e₁ he1_ne).2.2.2.2.1 ⟨q, hq, rfl⟩ ⟨u₁, (psiBot_inj (hweq.symm.trans hw)).symm⟩
          · exact hdisj_bot_top_pt (Or.inl hqo) (hv2_open u₂ ha hb) (hweq.symm.trans hw)
        · by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
          · rw [hpG_on_1 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
            exact Set.disjoint_left.mp ((hfr1_ok e₁ he1_ne).2.2.2.2.2 _) ⟨q, hq, rfl⟩ ⟨t, ht, psiBot_inj heq⟩
          · rw [hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
            exact hdisj_bot_top_pt (Or.inl ((hfr1_ok e₁ he1_ne).2.2.2.1 ⟨q, hq, rfl⟩))
              (hp2_open _ (Classical.choose_spec (hlift_e2 f h2)).1 ⟨t, ht, rfl⟩) heq.symm
      · let e₂ := Classical.choose (hlift_e2 e h1)
        have he2_ne : e₂ ≠ e_ab₂ := (Classical.choose_spec (hlift_e2 e h1)).1
        have hfr_eq : frG e hne = fun q => psiTop (fr₂ e₂ he2_ne q) := by funext q; dsimp only [frG]; rw [dif_neg h1]
        rw [hfr_eq]
        refine ⟨psiTop_continuous.comp_continuousOn (hfr2_ok e₂ he2_ne).1,
          psiTop_inj.injOn.comp (hfr2_ok e₂ he2_ne).2.1 (Set.mapsTo_image _ _),
          fun t ht => by dsimp only; rw [(hfr2_ok e₂ he2_ne).2.2.1 t ht, hpG_on_2 e h1],
          by rintro _ ⟨q, hq, rfl⟩; exact psiTop_maps_open ((hfr2_ok e₂ he2_ne).2.2.2.1 ⟨q, hq, rfl⟩),
          ?_, fun f => ?_⟩
        · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hweq⟩
          dsimp only at hweq
          have hqo : fr₂ e₂ he2_ne q ∈ stdTriOpen := (hfr2_ok e₂ he2_ne).2.2.2.1 ⟨q, hq, rfl⟩
          rcases hv_mem_bot_or_top w with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨u₁, hu1a, hu1b, _, hw⟩ | ⟨u₂, _, _, _, hw⟩
          · have hmem : psiTop (fr₂ e₂ he2_ne q) ∈ stdTriOpen := psiTop_maps_open hqo; rw [← hweq, hw] at hmem; simp [stdTriOpen] at hmem
          · have hmem : psiTop (fr₂ e₂ he2_ne q) ∈ stdTriOpen := psiTop_maps_open hqo; rw [← hweq, hw] at hmem; simp [stdTriOpen] at hmem
          · exact hdisj_bot_top_pt (Or.inl (hv1_open u₁ hu1a hu1b)) hqo (hw.symm.trans hweq)
          · exact Set.disjoint_left.mp (hfr2_ok e₂ he2_ne).2.2.2.2.1 ⟨q, hq, rfl⟩ ⟨u₂, (psiTop_inj (hweq.symm.trans hw)).symm⟩
        · by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
          · rw [hpG_on_1 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
            have h2_in : p₁ (Classical.choose (hlift_e1 f h2.1 h2.2)) t ∈ stdTriOpen ∨
                ∃ s ∈ Ioo (0 : ℝ) 1, p₁ (Classical.choose (hlift_e1 f h2.1 h2.2)) t = (2 * s - 1, 0) := by
              by_cases hf : Classical.choose (hlift_e1 f h2.1 h2.2) = e₀₁; right; exact ⟨t, ht, by rw [hf, hp1_0]⟩; left; exact hp1_open _ hf ⟨t, ht, rfl⟩
            exact hdisj_bot_top_pt h2_in ((hfr2_ok e₂ he2_ne).2.2.2.1 ⟨q, hq, rfl⟩) heq
          · rw [hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
            exact Set.disjoint_left.mp ((hfr2_ok e₂ he2_ne).2.2.2.2.2 _) ⟨q, hq, rfl⟩ ⟨t, ht, psiTop_inj heq⟩
    · intro e hne f hnf hef
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁ <;>
        by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
      · rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
        dsimp only [frG] at heq; rw [dif_pos h1, dif_pos h2] at heq
        have hne1 : Classical.choose (hlift_e1 e h1.1 h1.2) ≠ Classical.choose (hlift_e1 f h2.1 h2.2) := fun h => hef (by
          have s1 := Classical.choose_spec (hlift_e1 e h1.1 h1.2); have s2 := Classical.choose_spec (hlift_e1 f h2.1 h2.2)
          exact Subtype.ext (Prod.ext (by rw [← s1.1, h, s2.1]) (by rw [← s1.2, h, s2.2])))
        exact Set.disjoint_left.mp (hfr1_disj _ _ _ _ hne1) ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, psiBot_inj heq⟩
      · rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
        dsimp only [frG] at heq; rw [dif_pos h1, dif_neg h2] at heq
        exact hdisj_bot_top_pt (Or.inl ((hfr1_ok _ _).2.2.2.1 ⟨q₁, hq₁, rfl⟩))
          ((hfr2_ok _ _).2.2.2.1 ⟨q₂, hq₂, rfl⟩) heq.symm
      · rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
        dsimp only [frG] at heq; rw [dif_neg h1, dif_pos h2] at heq
        exact hdisj_bot_top_pt (Or.inl ((hfr1_ok _ _).2.2.2.1 ⟨q₂, hq₂, rfl⟩))
          ((hfr2_ok _ _).2.2.2.1 ⟨q₁, hq₁, rfl⟩) heq
      · rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
        dsimp only [frG] at heq; rw [dif_neg h1, dif_neg h2] at heq
        have hne2 : Classical.choose (hlift_e2 e h1) ≠ Classical.choose (hlift_e2 f h2) := fun h => hef (by
          have s1 := Classical.choose_spec (hlift_e2 e h1); have s2 := Classical.choose_spec (hlift_e2 f h2)
          exact Subtype.ext (Prod.ext (by rw [← s1.2.1, h, s2.2.1]) (by rw [← s1.2.2, h, s2.2.2])))
        exact Set.disjoint_left.mp (hfr2_disj _ _ _ _ hne2) ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, psiTop_inj heq⟩
  · -- CASE 2: e₀₁ ≠ e_ab₁
    have hab_ne_e01 : e_ab₁ ≠ e₀₁ := fun h => hroot_ab h.symm
    let Φ : Point → Point := fun q => fr₁ e_ab₁ hab_ne_e01 (psiTop q)
    have hΦ_cont : ContinuousOn Φ stdTriClosed :=
      (hfr1_ok e_ab₁ hab_ne_e01).1.comp psiTop_continuous.continuousOn (fun _ h => psiTop_maps_closed h)
    have hΦ_inj : InjOn Φ stdTriClosed :=
      (hfr1_ok e_ab₁ hab_ne_e01).2.1.comp psiTop_inj.injOn (fun _ h => psiTop_maps_closed h)
    have hΦ_left : Φ (-1, 0) = v₁ a₁ := by
      dsimp only [Φ]; rw [psiTop_left]
      have h0 := (hfr1_ok e_ab₁ hab_ne_e01).2.2.1 0 (by simp)
      norm_num at h0; rw [h0, (hp1_ok e_ab₁).2.2.1]
    have hΦ_right : Φ (1, 0) = v₁ b₁ := by
      dsimp only [Φ]; rw [psiTop_right]
      have h1 := (hfr1_ok e_ab₁ hab_ne_e01).2.2.1 1 (by simp)
      norm_num at h1; rw [h1, (hp1_ok e_ab₁).2.2.2.1]
    have hΦ_open_in_up : Φ '' stdTriOpen ⊆ fr₁ e_ab₁ hab_ne_e01 '' stdTriUp := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨psiTop q, stdTriOpen_subset_up (psiTop_maps_open hq), rfl⟩
    have hΦ_open_in_std : Φ '' stdTriOpen ⊆ stdTriOpen :=
      Set.Subset.trans hΦ_open_in_up (hfr1_ok e_ab₁ hab_ne_e01).2.2.2.1
    let vG : Fin n → Point := fun w =>
      if h1 : w ∈ Set.range ι₁ then v₁ (Classical.choose h1)
      else Φ (v₂ (Classical.choose (hrange2_of_not1 w h1)))
    have hv_on_1 : ∀ u₁ : Fin n₁, vG (ι₁ u₁) = v₁ u₁ := fun u₁ => by
      dsimp only [vG]; rw [dif_pos ⟨u₁, rfl⟩]; congr 1
      exact ι₁.injective (Classical.choose_spec (⟨u₁, rfl⟩ : ι₁ u₁ ∈ Set.range ι₁))
    have hv_on_2 : ∀ u₂ : Fin n₂, vG (ι₂ u₂) = Φ (v₂ u₂) := fun u₂ => by
      by_cases h1 : ι₂ u₂ ∈ Set.range ι₁
      · obtain ⟨u₁, hu1⟩ := h1; rw [← hu1, hv_on_1]
        rcases hinter u₁ u₂ hu1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hv2_a, hΦ_left]
        · rw [hv2_b, hΦ_right]
      · dsimp only [vG]; rw [dif_neg h1]; congr 2
        exact ι₂.injective (Classical.choose_spec (hrange2_of_not1 (ι₂ u₂) h1)).2.2
    let pG : Edge G → ℝ → Point := fun e t =>
      if h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁ then
        p₁ (Classical.choose (hlift_e1 e h1.1 h1.2)) t
      else Φ (p₂ (Classical.choose (hlift_e2 e h1)) t)
    let frG : (e : Edge G) → e ≠ e₀ → Point → Point := fun e hne q =>
      if h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁ then
        let e₁ := Classical.choose (hlift_e1 e h1.1 h1.2)
        have he1_ne : e₁ ≠ e₀₁ := fun h => hne (by
          have hs := Classical.choose_spec (hlift_e1 e h1.1 h1.2)
          dsimp only [e₁] at h
          exact Subtype.ext (Prod.ext (by rw [← hs.1, h, he01_1]) (by rw [← hs.2, h, he01_2])))
        if e₁ = e_ab₁ then fr₁ e_ab₁ hab_ne_e01 (psiBot q) else fr₁ e₁ he1_ne q
      else Φ (fr₂ (Classical.choose (hlift_e2 e h1)) (Classical.choose_spec (hlift_e2 e h1)).1 q)
    have he1_eq_e01 : ∀ (e : Edge G) (h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁),
        Classical.choose (hlift_e1 e h1.1 h1.2) = e₀₁ ↔ e = e₀ := by
      intro e h1; have hs := Classical.choose_spec (hlift_e1 e h1.1 h1.2)
      constructor
      · intro h; exact Subtype.ext (Prod.ext (by rw [← hs.1, h, he01_1]) (by rw [← hs.2, h, he01_2]))
      · intro h; subst h; exact Subtype.ext (Prod.ext (ι₁.injective (hs.1.trans he01_1.symm)) (ι₁.injective (hs.2.trans he01_2.symm)))
    have hv_inj : Function.Injective vG := by
      intro w₁ w₂ heq
      by_cases h1 : w₁ ∈ Set.range ι₁ <;> by_cases h2 : w₂ ∈ Set.range ι₁
      · obtain ⟨u₁, rfl⟩ := h1; obtain ⟨u₂, rfl⟩ := h2; rw [hv_on_1, hv_on_1] at heq; exact congr_arg ι₁ (hv1_inj heq)
      · exfalso; obtain ⟨u₁, rfl⟩ := h1; obtain ⟨u₂, ha, hb, rfl⟩ := hrange2_of_not1 w₂ h2; rw [hv_on_1, hv_on_2] at heq
        exact Set.disjoint_left.mp (hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.1 (hΦ_open_in_up ⟨v₂ u₂, hv2_open u₂ ha hb, rfl⟩) ⟨u₁, heq⟩
      · exfalso; obtain ⟨u₁, ha, hb, rfl⟩ := hrange2_of_not1 w₁ h1; obtain ⟨u₂, rfl⟩ := h2; rw [hv_on_2, hv_on_1] at heq
        exact Set.disjoint_left.mp (hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.1 (hΦ_open_in_up ⟨v₂ u₁, hv2_open u₁ ha hb, rfl⟩) ⟨u₂, heq.symm⟩
      · obtain ⟨u₁, ha1, hb1, rfl⟩ := hrange2_of_not1 w₁ h1; obtain ⟨u₂, ha2, hb2, rfl⟩ := hrange2_of_not1 w₂ h2
        rw [hv_on_2, hv_on_2] at heq
        exact congr_arg ι₂ (hv2_inj (hΦ_inj (stdTriUp_subset_closed (stdTriOpen_subset_up (hv2_open u₁ ha1 hb1)))
          (stdTriUp_subset_closed (stdTriOpen_subset_up (hv2_open u₂ ha2 hb2))) heq))
    have hpG_on_1 : ∀ (e : Edge G) (h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁),
        pG e = p₁ (Classical.choose (hlift_e1 e h1.1 h1.2)) := fun e h1 => by funext t; dsimp only [pG]; rw [dif_pos h1]
    have hpG_on_2 : ∀ (e : Edge G) (h1 : ¬ (e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁)),
        pG e = fun t => Φ (p₂ (Classical.choose (hlift_e2 e h1)) t) := fun e h1 => by funext t; dsimp only [pG]; rw [dif_neg h1]
    have hdisj_bot_Φ : Disjoint (fr₁ e_ab₁ hab_ne_e01 '' (psiBot '' stdTriUp)) (Φ '' stdTriOpen) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, ⟨q₁, hq₁, rfl⟩, rfl⟩ ⟨q₂, hq₂, heq⟩
      have h1c : psiBot q₁ ∈ stdTriClosed := psiBot_maps_closed (stdTriUp_subset_closed hq₁)
      have h2c : psiTop q₂ ∈ stdTriClosed := psiTop_maps_closed (stdTriUp_subset_closed (stdTriOpen_subset_up hq₂))
      have heqp := (hfr1_ok e_ab₁ hab_ne_e01).2.1 h2c h1c heq
      exact Set.disjoint_left.mp disjoint_psiBot_up_psiTop_open ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heqp⟩
    refine ⟨vG, pG, frG, hv_inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← he01_1, hv_on_1, hv1_01]
    · rw [← he01_2, hv_on_1, hv1_02]
    · intro w hw1 hw2
      by_cases h1 : w ∈ Set.range ι₁
      · obtain ⟨u₁, rfl⟩ := h1; rw [hv_on_1]
        exact hv1_open u₁ (fun h => hw1 (by rw [h, he01_1])) (fun h => hw2 (by rw [h, he01_2]))
      · obtain ⟨u₂, ha, hb, rfl⟩ := hrange2_of_not1 w h1; rw [hv_on_2]
        exact hΦ_open_in_std ⟨v₂ u₂, hv2_open u₂ ha hb, rfl⟩
    · rw [hpG_on_1 e₀ he0_1, (he1_eq_e01 e₀ he0_1).mpr rfl, hp1_0]
    · intro e
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁
      · let e₁ := Classical.choose (hlift_e1 e h1.1 h1.2)
        have hs := Classical.choose_spec (hlift_e1 e h1.1 h1.2)
        rw [hpG_on_1 e h1]
        refine ⟨(hp1_ok e₁).1, (hp1_ok e₁).2.1, by rw [(hp1_ok e₁).2.2.1, ← hv_on_1, hs.1],
          by rw [(hp1_ok e₁).2.2.2.1, ← hv_on_1, hs.2], ?_⟩
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hweq⟩
        by_cases hw1 : w ∈ Set.range ι₁
        · obtain ⟨u₁, rfl⟩ := hw1; rw [hv_on_1] at hweq
          exact Set.disjoint_left.mp (hp1_ok e₁).2.2.2.2 ⟨t, ht, rfl⟩ ⟨u₁, hweq⟩
        · obtain ⟨u₂, ha, hb, rfl⟩ := hrange2_of_not1 w hw1; rw [hv_on_2] at hweq
          exact Set.disjoint_left.mp ((hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.2 e₁)
            (hΦ_open_in_up ⟨v₂ u₂, hv2_open u₂ ha hb, rfl⟩) ⟨t, ht, hweq.symm⟩
      · let e₂ := Classical.choose (hlift_e2 e h1)
        have hs := Classical.choose_spec (hlift_e2 e h1)
        rw [hpG_on_2 e h1]
        have hp2_sub : Set.MapsTo (p₂ e₂) (Icc 0 1) stdTriClosed := by
          intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · rw [(hp2_ok e₂).2.2.1]
            by_cases h : e₂.val.1 = a₂; rw [h, hv2_a]; simp [stdTriClosed]
            by_cases h' : e₂.val.1 = b₂; rw [h', hv2_b]; simp [stdTriClosed]
            exact stdTriUp_subset_closed (stdTriOpen_subset_up (hv2_open _ h h'))
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · rw [(hp2_ok e₂).2.2.2.1]
              by_cases h : e₂.val.2 = a₂; rw [h, hv2_a]; simp [stdTriClosed]
              by_cases h' : e₂.val.2 = b₂; rw [h', hv2_b]; simp [stdTriClosed]
              exact stdTriUp_subset_closed (stdTriOpen_subset_up (hv2_open _ h h'))
            · exact stdTriUp_subset_closed (stdTriOpen_subset_up (hp2_open e₂ hs.1 ⟨t, ⟨ht0, ht1⟩, rfl⟩))
        refine ⟨hΦ_cont.comp (hp2_ok e₂).1 hp2_sub, hΦ_inj.comp (hp2_ok e₂).2.1 hp2_sub,
          by dsimp only; rw [(hp2_ok e₂).2.2.1, ← hv_on_2, hs.2.1],
          by dsimp only; rw [(hp2_ok e₂).2.2.2.1, ← hv_on_2, hs.2.2], ?_⟩
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hweq⟩
        have hp2o : p₂ e₂ t ∈ stdTriOpen := hp2_open e₂ hs.1 ⟨t, ht, rfl⟩
        by_cases hw1 : w ∈ Set.range ι₁
        · obtain ⟨u₁, rfl⟩ := hw1; rw [hv_on_1] at hweq
          exact Set.disjoint_left.mp (hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.1
            (hΦ_open_in_up ⟨p₂ e₂ t, hp2o, rfl⟩) ⟨u₁, hweq⟩
        · obtain ⟨u₂, ha, hb, rfl⟩ := hrange2_of_not1 w hw1; rw [hv_on_2] at hweq
          have h2o : v₂ u₂ ∈ stdTriOpen := hv2_open u₂ ha hb
          have heq := hΦ_inj (stdTriUp_subset_closed (stdTriOpen_subset_up h2o))
            (stdTriUp_subset_closed (stdTriOpen_subset_up hp2o)) hweq
          exact Set.disjoint_left.mp (hp2_ok e₂).2.2.2.2 ⟨t, ht, rfl⟩ ⟨u₂, heq⟩
    · intro e hne
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁
      · rw [hpG_on_1 e h1]; exact hp1_open _ (fun h => hne ((he1_eq_e01 e h1).mp h))
      · rw [hpG_on_2 e h1]; rintro _ ⟨t, ht, rfl⟩
        exact hΦ_open_in_std ⟨p₂ _ t, hp2_open _ (Classical.choose_spec (hlift_e2 e h1)).1 ⟨t, ht, rfl⟩, rfl⟩
    · intro e f hne
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁ <;>
        by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
      · rw [hpG_on_1 e h1, hpG_on_1 f h2]
        have hne1 : Classical.choose (hlift_e1 e h1.1 h1.2) ≠ Classical.choose (hlift_e1 f h2.1 h2.2) := fun h => hne (by
          have s1 := Classical.choose_spec (hlift_e1 e h1.1 h1.2); have s2 := Classical.choose_spec (hlift_e1 f h2.1 h2.2)
          exact Subtype.ext (Prod.ext (by rw [← s1.1, h, s2.1]) (by rw [← s1.2, h, s2.2])))
        exact hp1_disj _ _ hne1
      · rw [hpG_on_1 e h1, hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        exact Set.disjoint_left.mp ((hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.2 _)
          (hΦ_open_in_up ⟨p₂ _ t₂, hp2_open _ (Classical.choose_spec (hlift_e2 f h2)).1 ⟨t₂, ht₂, rfl⟩, rfl⟩)
          ⟨t₁, ht₁, heq.symm⟩
      · rw [hpG_on_2 e h1, hpG_on_1 f h2, Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        exact Set.disjoint_left.mp ((hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.2 _)
          (hΦ_open_in_up ⟨p₂ _ t₁, hp2_open _ (Classical.choose_spec (hlift_e2 e h1)).1 ⟨t₁, ht₁, rfl⟩, rfl⟩)
          ⟨t₂, ht₂, heq⟩
      · rw [hpG_on_2 e h1, hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        have hne2 : Classical.choose (hlift_e2 e h1) ≠ Classical.choose (hlift_e2 f h2) := fun h => hne (by
          have s1 := Classical.choose_spec (hlift_e2 e h1); have s2 := Classical.choose_spec (hlift_e2 f h2)
          exact Subtype.ext (Prod.ext (by rw [← s1.2.1, h, s2.2.1]) (by rw [← s1.2.2, h, s2.2.2])))
        have h1o := hp2_open _ (Classical.choose_spec (hlift_e2 e h1)).1 ⟨t₁, ht₁, rfl⟩
        have h2o := hp2_open _ (Classical.choose_spec (hlift_e2 f h2)).1 ⟨t₂, ht₂, rfl⟩
        exact Set.disjoint_left.mp (hp2_disj _ _ hne2) ⟨t₁, ht₁, rfl⟩
          ⟨t₂, ht₂, hΦ_inj (stdTriUp_subset_closed (stdTriOpen_subset_up h2o)) (stdTriUp_subset_closed (stdTriOpen_subset_up h1o)) heq⟩
    · intro e hne
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁
      · let e₁ := Classical.choose (hlift_e1 e h1.1 h1.2)
        have he1_ne : e₁ ≠ e₀₁ := fun h => hne ((he1_eq_e01 e h1).mp h)
        by_cases heab : e₁ = e_ab₁
        · have hfr_eq : frG e hne = fun q => fr₁ e_ab₁ hab_ne_e01 (psiBot q) := by
            funext q; dsimp only [frG]; rw [dif_pos h1, if_pos heab]
          rw [hfr_eq]
          refine ⟨(hfr1_ok e_ab₁ hab_ne_e01).1.comp psiBot_continuous.continuousOn (fun _ h => psiBot_maps_closed h),
            (hfr1_ok e_ab₁ hab_ne_e01).2.1.comp psiBot_inj.injOn (fun _ h => psiBot_maps_closed h),
            fun t ht => by dsimp only; rw [psiBot_bottom, (hfr1_ok e_ab₁ hab_ne_e01).2.2.1 t ht, hpG_on_1 e h1]; exact congr_fun (congr_arg p₁ heab.symm) t,
            by rintro _ ⟨q, hq, rfl⟩; exact (hfr1_ok e_ab₁ hab_ne_e01).2.2.2.1 ⟨psiBot q, stdTriOpen_subset_up (psiBot_maps_up_to_open hq), rfl⟩,
            ?_, fun f => ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hweq⟩
            by_cases hw1 : w ∈ Set.range ι₁
            · obtain ⟨u₁, rfl⟩ := hw1; rw [hv_on_1] at hweq
              exact Set.disjoint_left.mp (hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.1
                ⟨psiBot q, stdTriOpen_subset_up (psiBot_maps_up_to_open hq), rfl⟩ ⟨u₁, hweq⟩
            · obtain ⟨u₂, ha, hb, rfl⟩ := hrange2_of_not1 w hw1; rw [hv_on_2] at hweq
              exact Set.disjoint_left.mp hdisj_bot_Φ ⟨psiBot q, ⟨q, hq, rfl⟩, rfl⟩ ⟨v₂ u₂, hv2_open u₂ ha hb, hweq⟩
          · by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
            · rw [hpG_on_1 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
              exact Set.disjoint_left.mp ((hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.2 _)
                ⟨psiBot q, stdTriOpen_subset_up (psiBot_maps_up_to_open hq), rfl⟩ ⟨t, ht, heq⟩
            · rw [hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
              exact Set.disjoint_left.mp hdisj_bot_Φ ⟨psiBot q, ⟨q, hq, rfl⟩, rfl⟩
                ⟨p₂ _ t, hp2_open _ (Classical.choose_spec (hlift_e2 f h2)).1 ⟨t, ht, rfl⟩, heq⟩
        · have hfr_eq : frG e hne = fr₁ e₁ he1_ne := by funext q; dsimp only [frG]; rw [dif_pos h1, if_neg heab]
          rw [hfr_eq]
          refine ⟨(hfr1_ok e₁ he1_ne).1, (hfr1_ok e₁ he1_ne).2.1,
            fun t ht => by rw [(hfr1_ok e₁ he1_ne).2.2.1 t ht, hpG_on_1 e h1],
            (hfr1_ok e₁ he1_ne).2.2.2.1, ?_, fun f => ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hweq⟩
            by_cases hw1 : w ∈ Set.range ι₁
            · obtain ⟨u₁, rfl⟩ := hw1; rw [hv_on_1] at hweq
              exact Set.disjoint_left.mp (hfr1_ok e₁ he1_ne).2.2.2.2.1 ⟨q, hq, rfl⟩ ⟨u₁, hweq⟩
            · obtain ⟨u₂, ha, hb, rfl⟩ := hrange2_of_not1 w hw1; rw [hv_on_2] at hweq
              exact Set.disjoint_left.mp (hfr1_disj e₁ he1_ne e_ab₁ hab_ne_e01 heab)
                ⟨q, hq, rfl⟩ (hΦ_open_in_up ⟨v₂ u₂, hv2_open u₂ ha hb, hweq⟩)
          · by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
            · rw [hpG_on_1 f h2]; exact (hfr1_ok e₁ he1_ne).2.2.2.2.2 _
            · rw [hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
              exact Set.disjoint_left.mp (hfr1_disj e₁ he1_ne e_ab₁ hab_ne_e01 heab) ⟨q, hq, rfl⟩
                (hΦ_open_in_up ⟨p₂ _ t, hp2_open _ (Classical.choose_spec (hlift_e2 f h2)).1 ⟨t, ht, rfl⟩, heq⟩)
      · let e₂ := Classical.choose (hlift_e2 e h1)
        have he2_ne : e₂ ≠ e_ab₂ := (Classical.choose_spec (hlift_e2 e h1)).1
        have hfr_eq : frG e hne = fun q => Φ (fr₂ e₂ he2_ne q) := by funext q; dsimp only [frG]; rw [dif_neg h1]
        rw [hfr_eq]
        have hfr2_sub : Set.MapsTo (fr₂ e₂ he2_ne) stdTriClosed stdTriClosed := by
          intro q hq
          rcases eq_or_lt_of_le hq.1 with hq0 | hq0
          · have h2t : q = (2 * ((q.1 + 1) / 2) - 1, 0) := by ext <;> [ring; exact hq0.symm]
            have ht : (q.1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
              have ha := abs_le.mp (show |q.1| ≤ 1 by linarith [hq.2]); exact ⟨by linarith, by linarith⟩
            rw [h2t, (hfr2_ok e₂ he2_ne).2.2.1 _ ht]
            rcases eq_or_lt_of_le ht.1 with ht0 | ht0
            · rw [← ht0, (hp2_ok e₂).2.2.1]
              by_cases h : e₂.val.1 = a₂; rw [h, hv2_a]; simp [stdTriClosed]
              by_cases h' : e₂.val.1 = b₂; rw [h', hv2_b]; simp [stdTriClosed]
              exact stdTriUp_subset_closed (stdTriOpen_subset_up (hv2_open _ h h'))
            · rcases eq_or_lt_of_le ht.2 with ht1 | ht1
              · rw [ht1, (hp2_ok e₂).2.2.2.1]
                by_cases h : e₂.val.2 = a₂; rw [h, hv2_a]; simp [stdTriClosed]
                by_cases h' : e₂.val.2 = b₂; rw [h', hv2_b]; simp [stdTriClosed]
                exact stdTriUp_subset_closed (stdTriOpen_subset_up (hv2_open _ h h'))
              · exact stdTriUp_subset_closed (stdTriOpen_subset_up (hp2_open e₂ he2_ne ⟨_, ⟨ht0, ht1⟩, rfl⟩))
          · exact stdTriUp_subset_closed (stdTriOpen_subset_up ((hfr2_ok e₂ he2_ne).2.2.2.1 ⟨q, ⟨hq0, hq.2⟩, rfl⟩))
        refine ⟨hΦ_cont.comp (hfr2_ok e₂ he2_ne).1 hfr2_sub, hΦ_inj.comp (hfr2_ok e₂ he2_ne).2.1 hfr2_sub,
          fun t ht => by dsimp only; rw [(hfr2_ok e₂ he2_ne).2.2.1 t ht, hpG_on_2 e h1],
          by rintro _ ⟨q, hq, rfl⟩; exact hΦ_open_in_std ⟨fr₂ e₂ he2_ne q, (hfr2_ok e₂ he2_ne).2.2.2.1 ⟨q, hq, rfl⟩, rfl⟩,
          ?_, fun f => ?_⟩
        · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hweq⟩
          have hqo := (hfr2_ok e₂ he2_ne).2.2.2.1 ⟨q, hq, rfl⟩
          by_cases hw1 : w ∈ Set.range ι₁
          · obtain ⟨u₁, rfl⟩ := hw1; rw [hv_on_1] at hweq
            exact Set.disjoint_left.mp (hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.1 (hΦ_open_in_up ⟨_, hqo, rfl⟩) ⟨u₁, hweq⟩
          · obtain ⟨u₂, ha, hb, rfl⟩ := hrange2_of_not1 w hw1; rw [hv_on_2] at hweq
            have h2o := hv2_open u₂ ha hb
            exact Set.disjoint_left.mp (hfr2_ok e₂ he2_ne).2.2.2.2.1 ⟨q, hq, rfl⟩
              ⟨u₂, hΦ_inj (stdTriUp_subset_closed (stdTriOpen_subset_up h2o)) (stdTriUp_subset_closed (stdTriOpen_subset_up hqo)) hweq⟩
        · by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
          · rw [hpG_on_1 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
            exact Set.disjoint_left.mp ((hfr1_ok e_ab₁ hab_ne_e01).2.2.2.2.2 _)
              (hΦ_open_in_up ⟨_, (hfr2_ok e₂ he2_ne).2.2.2.1 ⟨q, hq, rfl⟩, rfl⟩) ⟨t, ht, heq⟩
          · rw [hpG_on_2 f h2, Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, heq⟩
            have hqo := (hfr2_ok e₂ he2_ne).2.2.2.1 ⟨q, hq, rfl⟩
            have hpo := hp2_open _ (Classical.choose_spec (hlift_e2 f h2)).1 ⟨t, ht, rfl⟩
            exact Set.disjoint_left.mp ((hfr2_ok e₂ he2_ne).2.2.2.2.2 _) ⟨q, hq, rfl⟩
              ⟨t, ht, hΦ_inj (stdTriUp_subset_closed (stdTriOpen_subset_up hpo)) (stdTriUp_subset_closed (stdTriOpen_subset_up hqo)) heq⟩
    · intro e hne f hnf hef
      by_cases h1 : e.val.1 ∈ Set.range ι₁ ∧ e.val.2 ∈ Set.range ι₁ <;>
        by_cases h2 : f.val.1 ∈ Set.range ι₁ ∧ f.val.2 ∈ Set.range ι₁
      · let e₁ := Classical.choose (hlift_e1 e h1.1 h1.2)
        let f₁ := Classical.choose (hlift_e1 f h2.1 h2.2)
        have hne1 : e₁ ≠ f₁ := fun h => hef (by
          dsimp only [e₁, f₁] at h
          have s1 := Classical.choose_spec (hlift_e1 e h1.1 h1.2); have s2 := Classical.choose_spec (hlift_e1 f h2.1 h2.2)
          exact Subtype.ext (Prod.ext (by rw [← s1.1, h, s2.1]) (by rw [← s1.2, h, s2.2])))
        rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
        dsimp only [frG] at heq; rw [dif_pos h1, dif_pos h2] at heq
        by_cases hea : e₁ = e_ab₁ <;> by_cases hfa : f₁ = e_ab₁
        · exact hne1 (hea.trans hfa.symm)
        · rw [if_pos hea, if_neg hfa] at heq
          exact Set.disjoint_left.mp (hfr1_disj e_ab₁ hab_ne_e01 f₁ _ (fun h => hfa h.symm))
            ⟨psiBot q₁, stdTriOpen_subset_up (psiBot_maps_up_to_open hq₁), rfl⟩ ⟨q₂, hq₂, heq⟩
        · rw [if_neg hea, if_pos hfa] at heq
          exact Set.disjoint_left.mp (hfr1_disj e₁ _ e_ab₁ hab_ne_e01 hea)
            ⟨q₁, hq₁, rfl⟩ ⟨psiBot q₂, stdTriOpen_subset_up (psiBot_maps_up_to_open hq₂), heq⟩
        · rw [if_neg hea, if_neg hfa] at heq
          exact Set.disjoint_left.mp (hfr1_disj e₁ _ f₁ _ hne1) ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
      · let e₁ := Classical.choose (hlift_e1 e h1.1 h1.2)
        rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
        dsimp only [frG] at heq; rw [dif_pos h1, dif_neg h2] at heq
        have h2o := (hfr2_ok (Classical.choose (hlift_e2 f h2)) (Classical.choose_spec (hlift_e2 f h2)).1).2.2.2.1 ⟨q₂, hq₂, rfl⟩
        by_cases hea : e₁ = e_ab₁
        · rw [if_pos hea] at heq
          exact Set.disjoint_left.mp hdisj_bot_Φ ⟨psiBot q₁, ⟨q₁, hq₁, rfl⟩, rfl⟩ ⟨_, h2o, heq⟩
        · rw [if_neg hea] at heq
          exact Set.disjoint_left.mp (hfr1_disj e₁ _ e_ab₁ hab_ne_e01 hea) ⟨q₁, hq₁, rfl⟩ (hΦ_open_in_up ⟨_, h2o, heq⟩)
      · let f₁ := Classical.choose (hlift_e1 f h2.1 h2.2)
        rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
        dsimp only [frG] at heq; rw [dif_neg h1, dif_pos h2] at heq
        have h1o := (hfr2_ok (Classical.choose (hlift_e2 e h1)) (Classical.choose_spec (hlift_e2 e h1)).1).2.2.2.1 ⟨q₁, hq₁, rfl⟩
        by_cases hfa : f₁ = e_ab₁
        · rw [if_pos hfa] at heq
          exact Set.disjoint_left.mp hdisj_bot_Φ ⟨psiBot q₂, ⟨q₂, hq₂, rfl⟩, rfl⟩ ⟨_, h1o, heq.symm⟩
        · rw [if_neg hfa] at heq
          exact Set.disjoint_left.mp (hfr1_disj f₁ _ e_ab₁ hab_ne_e01 hfa) ⟨q₂, hq₂, rfl⟩ (hΦ_open_in_up ⟨_, h1o, heq.symm⟩)
      · rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
        dsimp only [frG] at heq; rw [dif_neg h1, dif_neg h2] at heq
        have hne2 : Classical.choose (hlift_e2 e h1) ≠ Classical.choose (hlift_e2 f h2) := fun h => hef (by
          have s1 := Classical.choose_spec (hlift_e2 e h1); have s2 := Classical.choose_spec (hlift_e2 f h2)
          exact Subtype.ext (Prod.ext (by rw [← s1.2.1, h, s2.2.1]) (by rw [← s1.2.2, h, s2.2.2])))
        have h1o := (hfr2_ok (Classical.choose (hlift_e2 e h1)) (Classical.choose_spec (hlift_e2 e h1)).1).2.2.2.1 ⟨q₁, hq₁, rfl⟩
        have h2o := (hfr2_ok (Classical.choose (hlift_e2 f h2)) (Classical.choose_spec (hlift_e2 f h2)).1).2.2.2.1 ⟨q₂, hq₂, rfl⟩
        exact Set.disjoint_left.mp (hfr2_disj _ _ _ _ hne2) ⟨q₁, hq₁, rfl⟩
          ⟨q₂, hq₂, hΦ_inj (stdTriUp_subset_closed (stdTriOpen_subset_up h2o)) (stdTriUp_subset_closed (stdTriOpen_subset_up h1o)) heq⟩

/-- Handshaking identity in `ZMod 2`: the sum of boundary degrees over all vertices is `0`. -/
lemma sum_boundary_eq_zero {n : ℕ} {G : SimpleGraph (Fin n)} (x : Edge G → ZMod 2) :
    letI := Fintype.ofFinite (Edge G)
    ∑ v : Fin n, ∑ e : Edge G, (if v = e.val.1 ∨ v = e.val.2 then x e else 0) = 0 := by
  let _ := Fintype.ofFinite (Edge G)
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.2.1
  have hpair : (∑ v : Fin n, if v = e.val.1 ∨ v = e.val.2 then x e else 0) =
      ∑ v ∈ ({e.val.1, e.val.2} : Finset (Fin n)), x e := by
    rw [← Finset.sum_filter]
    congr 1; ext v; simp
  rw [hpair, Finset.sum_pair hne, CharTwo.add_self_eq_zero]

/-- Helper: in any 2-connected graph `G`, every edge `e` lies in some flow `x` with `x e = 1`! -/
lemma exists_flow_support_edge_of_twoConn {n : ℕ} {G : SimpleGraph (Fin n)} (h2 : IsTwoConn G) (e : Edge G) :
    ∃ x : Edge G → ZMod 2, IsFlow x ∧ x e = 1 := by
  have hc_ex : ∃ c : Fin n, c ≠ e.val.1 ∧ c ≠ e.val.2 := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {e.val.1, e.val.2} := fun w _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; by_cases h : w = e.val.1; exact Or.inl h; exact Or.inr (hno w h)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_fin, Finset.card_pair (ne_of_lt e.2.1)] at hc; have := h2.1; omega
  obtain ⟨c, hc1, hc2⟩ := hc_ex
  obtain ⟨P₁, h1ch, h1h, h1l, h1no⟩ := h2.2 e.val.2 e.val.1 c (ne_of_lt e.2.1) hc2
  obtain ⟨P₂, h2ch, h2h, h2l, h2no⟩ := h2.2 e.val.1 c e.val.2 hc1 (ne_of_gt e.2.1)
  have hP1ne : P₁ ≠ [] := by intro h; rw [h] at h1h; simp at h1h
  have hP2ne : P₂ ≠ [] := by intro h; rw [h] at h2h; simp at h2h
  let P := P₁ ++ P₂.tail
  let G' : SimpleGraph (Fin n) := {
    Adj := fun u v => G.Adj u v ∧ ¬ ((u = e.val.1 ∧ v = e.val.2) ∨ (u = e.val.2 ∧ v = e.val.1))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by tauto)⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩
  }
  have hP_ch' : P.IsChain G'.Adj := by
    have h1ch' : P₁.IsChain G'.Adj := by
      rw [List.isChain_iff_getElem]; intro j hj
      refine ⟨(List.isChain_iff_getElem.mp h1ch) j hj, ?_⟩
      rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact h1no _ (List.getElem_mem _) h2; exact h1no _ (List.getElem_mem _) h1
    have h2ch' : P₂.IsChain G'.Adj := by
      rw [List.isChain_iff_getElem]; intro j hj
      refine ⟨(List.isChain_iff_getElem.mp h2ch) j hj, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact h2no _ (List.getElem_mem _) h1; exact h2no _ (List.getElem_mem _) h2
    cases hP2 : P₂ with
    | nil => exact absurd hP2 hP2ne
    | cons hd tl =>
      rw [hP2] at h2ch' h2h; simp only [List.head?_cons, Option.some.injEq] at h2h; subst hd
      dsimp only [P]; rw [hP2, List.tail_cons]
      cases htl : tl with
      | nil => simpa using h1ch'
      | cons b s =>
        rw [htl] at h2ch'; rw [List.isChain_append]
        refine ⟨h1ch', (List.isChain_cons_cons.mp h2ch').2, fun u₁ hu₁ u₂ hu₂ => ?_⟩
        rw [h1l, Option.mem_def, Option.some.injEq] at hu₁
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hu₂
        rw [← hu₁, ← hu₂]; exact (List.isChain_cons_cons.mp h2ch').1
  have hP_h : P.head? = some e.val.1 := by dsimp only [P]; rw [List.head?_append_of_ne_nil _ hP1ne]; exact h1h
  have hP_l : P.getLast? = some e.val.2 := by
    cases hP2 : P₂ with
    | nil => exact absurd hP2 hP2ne
    | cons hd tl =>
      rw [hP2] at h2h h2l; simp only [List.head?_cons, Option.some.injEq] at h2h; subst hd
      dsimp only [P]; rw [hP2, List.tail_cons]
      cases htl : tl with
      | nil => rw [htl, List.getLast?_singleton, Option.some.injEq] at h2l; exact absurd h2l hc2
      | cons b s => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rw [htl, List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h2l; exact h2l
  obtain ⟨Q, hQch', hQnd, hQh, hQl, _⟩ := simple_path_of_chain (G := G') P e.val.1 e.val.2 hP_ch' hP_h hP_l
  have hQlen : 3 ≤ Q.length := by
    cases hQ : Q with
    | nil => rw [hQ] at hQh; simp at hQh
    | cons a t =>
      cases ht : t with
      | nil => rw [hQ, ht] at hQh hQl; simp at hQh hQl; exact absurd (hQh.symm.trans hQl) (ne_of_lt e.2.1)
      | cons b s =>
        cases hs : s with
        | nil =>
          rw [hQ, ht, hs] at hQh hQl hQch'
          simp at hQh hQl; subst a; subst b
          exact absurd (Or.inl ⟨rfl, rfl⟩) (List.isChain_cons_cons.mp hQch').1.2
        | cons _ _ => simp
  have hQcyc : IsCycle G Q := by
    refine ⟨hQlen, hQnd, fun p hp => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := (mem_cycEdges_iff (by omega) p.1 p.2).mp hp
    by_cases hlast : k.val = Q.length - 1
    · have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen
      have hp1 : p.1 = e.val.2 := by
        rw [← hk1, List.get_eq_getElem]; simp only [hlast, ← List.getLast_eq_getElem hQne]
        exact Option.some.inj ((List.getLast?_eq_some_getLast hQne).symm.trans hQl)
      have hp2 : p.2 = e.val.1 := by
        rw [← hk2, List.get_eq_getElem]
        have h0 : (k.val + 1) % Q.length = 0 := by rw [hlast, show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self]
        simp only [h0]; have := hQh; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      rw [hp1, hp2]; exact e.2.2.symm
    · have hlt : k.val + 1 < Q.length := by have := k.isLt; omega
      have hstep := (List.isChain_iff_getElem.mp hQch') k.val hlt
      have hp1 : p.1 = Q[k.val]'k.isLt := by rw [← hk1, List.get_eq_getElem]
      have hp2 : p.2 = Q[k.val + 1]'hlt := by rw [← hk2, List.get_eq_getElem]; simp [Nat.mod_eq_of_lt hlt]
      rw [hp1, hp2]; exact hstep.1
  have he_mem : (e.val.2, e.val.1) ∈ cycEdges Q := by
    rw [mem_cycEdges_iff (by omega)]
    have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen
    refine ⟨⟨Q.length - 1, by omega⟩, ?_, ?_⟩
    · rw [List.get_eq_getElem, ← List.getLast_eq_getElem hQne]
      exact Option.some.inj ((List.getLast?_eq_some_getLast hQne).symm.trans hQl)
    · rw [List.get_eq_getElem]
      have h0 : (Q.length - 1 + 1) % Q.length = 0 := by rw [show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self]
      simp only [h0]; have := hQh; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
  refine ⟨cycleFlow G Q, ?_, by simp [cycleFlow, he_mem]⟩
  -- Prove IsFlow (cycleFlow G Q) directly via directed edge bijection!
  classical
  let _ := Fintype.ofFinite (Edge G)
  intro v
  -- Each edge of cycle Q contributes 1 to out-degree and 1 to in-degree of every vertex in Q!
  have hF_eq : ∀ f : Edge G, (if v = f.val.1 ∨ v = f.val.2 then cycleFlow G Q f else 0) =
      (if (v = f.val.1 ∧ (f.val.1, f.val.2) ∈ cycEdges Q) ∨ (v = f.val.2 ∧ (f.val.2, f.val.1) ∈ cycEdges Q) then (1 : ZMod 2) else 0) +
      (if (v = f.val.2 ∧ (f.val.1, f.val.2) ∈ cycEdges Q) ∨ (v = f.val.1 ∧ (f.val.2, f.val.1) ∈ cycEdges Q) then (1 : ZMod 2) else 0) := by
    intro f; dsimp only [cycleFlow]
    have hne := ne_of_lt f.2.1
    have hnot_both : ¬ ((f.val.1, f.val.2) ∈ cycEdges Q ∧ (f.val.2, f.val.1) ∈ cycEdges Q) := by
      rintro ⟨h1, h2⟩
      obtain ⟨k₁, hk1a, hk1b⟩ := (mem_cycEdges_iff (by omega) f.val.1 f.val.2).mp h1
      obtain ⟨k₂, hk2b, hk2a⟩ := (mem_cycEdges_iff (by omega) f.val.2 f.val.1).mp h2
      have hinj := List.nodup_iff_injective_get.mp hQnd
      have he1 := congr_arg Fin.val (hinj (hk1b.trans hk2b.symm)); dsimp only at he1
      have he2 := congr_arg Fin.val (hinj (hk2a.trans hk1a.symm)); dsimp only at he2
      have h1lt := k₁.isLt; have h2lt := k₂.isLt
      by_cases c1 : k₁.val + 1 < Q.length <;> by_cases c2 : k₂.val + 1 < Q.length
      · rw [Nat.mod_eq_of_lt c1] at he1; rw [Nat.mod_eq_of_lt c2] at he2; omega
      · rw [Nat.mod_eq_of_lt c1] at he1; rw [show k₂.val + 1 = Q.length by omega, Nat.mod_self] at he2; omega
      · rw [show k₁.val + 1 = Q.length by omega, Nat.mod_self] at he1; rw [Nat.mod_eq_of_lt c2] at he2; omega
      · rw [show k₁.val + 1 = Q.length by omega, Nat.mod_self] at he1; rw [show k₂.val + 1 = Q.length by omega, Nat.mod_self] at he2; omega
    by_cases h1 : v = f.val.1 <;> by_cases h2 : v = f.val.2
    · exact absurd (h1.symm.trans h2) hne
    · subst h1
      by_cases ha : (f.val.1, f.val.2) ∈ cycEdges Q <;> by_cases hb : (f.val.2, f.val.1) ∈ cycEdges Q
      · exact absurd ⟨ha, hb⟩ hnot_both
      · simp [hne, ha, hb]
      · simp [hne, ha, hb]
      · simp [hne, ha, hb]
    · subst h2
      by_cases ha : (f.val.1, f.val.2) ∈ cycEdges Q <;> by_cases hb : (f.val.2, f.val.1) ∈ cycEdges Q
      · exact absurd ⟨ha, hb⟩ hnot_both
      · simp [hne.symm, ha, hb]
      · simp [hne.symm, ha, hb]
      · simp [hne.symm, ha, hb]
    · simp [h1, h2]
  simp_rw [hF_eq, Finset.sum_add_distrib, Finset.sum_boole]
  -- Both filtered sets have cardinality equal to (if v ∈ Q then 1 else 0), hence equal!
  have hcard_out : (Finset.univ.filter fun f : Edge G =>
      (v = f.val.1 ∧ (f.val.1, f.val.2) ∈ cycEdges Q) ∨ (v = f.val.2 ∧ (f.val.2, f.val.1) ∈ cycEdges Q)).card =
      if v ∈ Q then 1 else 0 := by
    by_cases hvQ : v ∈ Q
    · rw [if_pos hvQ]
      obtain ⟨k₀, hk₀⟩ := List.mem_iff_get.mp hvQ
      let u := Q.get ⟨(k₀.val + 1) % Q.length, Nat.mod_lt _ (by omega)⟩
      have hvu : (v, u) ∈ cycEdges Q := (mem_cycEdges_iff (by omega) v u).mpr ⟨k₀, hk₀, rfl⟩
      let f₀ := mkEdge (hQcyc.2.2 (v, u) hvu)
      have heq_set : (Finset.univ.filter fun f : Edge G =>
          (v = f.val.1 ∧ (f.val.1, f.val.2) ∈ cycEdges Q) ∨ (v = f.val.2 ∧ (f.val.2, f.val.1) ∈ cycEdges Q)) = {f₀} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro (⟨h1, hm⟩ | ⟨h2, hm⟩)
          · obtain ⟨k, hka, hkb⟩ := (mem_cycEdges_iff (by omega) f.val.1 f.val.2).mp hm
            have hk_eq : k = k₀ := List.nodup_iff_injective_get.mp hQnd (hka.trans (h1.symm.trans hk₀.symm))
            have hf2 : f.val.2 = u := by rw [← hkb, hk_eq]
            dsimp only [f₀, mkEdge]; rw [dif_pos (h1 ▸ hf2 ▸ f.2.1)]
            exact Subtype.ext (Prod.ext h1.symm hf2)
          · obtain ⟨k, hka, hkb⟩ := (mem_cycEdges_iff (by omega) f.val.2 f.val.1).mp hm
            have hk_eq : k = k₀ := List.nodup_iff_injective_get.mp hQnd (hka.trans (h2.symm.trans hk₀.symm))
            have hf1 : f.val.1 = u := by rw [← hkb, hk_eq]
            dsimp only [f₀, mkEdge]; rw [dif_neg (not_lt_of_gt (h2 ▸ hf1 ▸ f.2.1))]
            exact Subtype.ext (Prod.ext hf1 h2.symm)
        · rintro rfl; dsimp only [f₀, mkEdge]; split_ifs
          · exact Or.inl ⟨rfl, hvu⟩
          · exact Or.inr ⟨rfl, hvu⟩
      rw [heq_set]; simp
    · rw [if_neg hvQ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro f _ (⟨rfl, hm⟩ | ⟨rfl, hm⟩)
      · obtain ⟨k, hka, _⟩ := (mem_cycEdges_iff (by omega) f.val.1 f.val.2).mp hm; exact hvQ (hka ▸ List.get_mem _ k)
      · obtain ⟨k, hka, _⟩ := (mem_cycEdges_iff (by omega) f.val.2 f.val.1).mp hm; exact hvQ (hka ▸ List.get_mem _ k)
  have hcard_in : (Finset.univ.filter fun f : Edge G =>
      (v = f.val.2 ∧ (f.val.1, f.val.2) ∈ cycEdges Q) ∨ (v = f.val.1 ∧ (f.val.2, f.val.1) ∈ cycEdges Q)).card =
      if v ∈ Q then 1 else 0 := by
    by_cases hvQ : v ∈ Q
    · rw [if_pos hvQ]
      obtain ⟨k₀, hk₀⟩ := List.mem_iff_get.mp hvQ
      let k_p : Fin Q.length := ⟨(k₀.val + Q.length - 1) % Q.length, Nat.mod_lt _ (by omega)⟩
      have hkp_next : (⟨(k_p.val + 1) % Q.length, Nat.mod_lt _ (by omega)⟩ : Fin Q.length) = k₀ := by
        apply Fin.ext; dsimp only [k_p]; have hklt := k₀.isLt
        by_cases hk0 : k₀.val = 0
        · have hmod : (Q.length - 1) % Q.length = Q.length - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hk0, zero_add, hmod, show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self]
        · have hmod : (k₀.val - 1) % Q.length = k₀.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [show k₀.val + Q.length - 1 = (k₀.val - 1) + Q.length by omega, Nat.add_mod_right, hmod,
              show k₀.val - 1 + 1 = k₀.val by omega, Nat.mod_eq_of_lt hklt]
      let u := Q.get k_p
      have huv : (u, v) ∈ cycEdges Q := (mem_cycEdges_iff (by omega) u v).mpr ⟨k_p, rfl, by rw [hkp_next]; exact hk₀⟩
      let f₀ := mkEdge (hQcyc.2.2 (u, v) huv)
      have hnext_inj : ∀ k : Fin Q.length, Q.get ⟨(k.val + 1) % Q.length, Nat.mod_lt _ (by omega)⟩ = v → k = k_p := by
        intro k hk
        have heq := congr_arg Fin.val (List.nodup_iff_injective_get.mp hQnd (hk.trans hk₀.symm)); dsimp only at heq
        apply Fin.ext; dsimp only [k_p]; have h1 := k.isLt; have h2 := k₀.isLt
        by_cases c1 : k.val + 1 < Q.length
        · rw [Nat.mod_eq_of_lt c1] at heq
          rw [← heq, show k.val + 1 + Q.length - 1 = k.val + Q.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        · rw [show k.val + 1 = Q.length by omega, Nat.mod_self] at heq
          rw [← heq, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      have heq_set : (Finset.univ.filter fun f : Edge G =>
          (v = f.val.2 ∧ (f.val.1, f.val.2) ∈ cycEdges Q) ∨ (v = f.val.1 ∧ (f.val.2, f.val.1) ∈ cycEdges Q)) = {f₀} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro (⟨h2, hm⟩ | ⟨h1, hm⟩)
          · obtain ⟨k, hka, hkb⟩ := (mem_cycEdges_iff (by omega) f.val.1 f.val.2).mp hm
            have hk_eq := hnext_inj k (hkb.trans h2.symm)
            have hf1 : f.val.1 = u := by rw [← hka, hk_eq]
            dsimp only [f₀, mkEdge]; rw [dif_pos (h2 ▸ hf1 ▸ f.2.1)]
            exact Subtype.ext (Prod.ext hf1 h2.symm)
          · obtain ⟨k, hka, hkb⟩ := (mem_cycEdges_iff (by omega) f.val.2 f.val.1).mp hm
            have hk_eq := hnext_inj k (hkb.trans h1.symm)
            have hf2 : f.val.2 = u := by rw [← hka, hk_eq]
            dsimp only [f₀, mkEdge]; rw [dif_neg (not_lt_of_gt (h1 ▸ hf2 ▸ f.2.1))]
            exact Subtype.ext (Prod.ext h1.symm hf2)
        · rintro rfl; dsimp only [f₀, mkEdge]; split_ifs
          · exact Or.inl ⟨rfl, huv⟩
          · exact Or.inr ⟨rfl, huv⟩
      rw [heq_set]; simp
    · rw [if_neg hvQ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro f _ (⟨rfl, hm⟩ | ⟨rfl, hm⟩)
      · obtain ⟨k, _, hkb⟩ := (mem_cycEdges_iff (by omega) f.val.1 f.val.2).mp hm; exact hvQ (hkb ▸ List.get_mem _ _)
      · obtain ⟨k, _, hkb⟩ := (mem_cycEdges_iff (by omega) f.val.2 f.val.1).mp hm; exact hvQ (hkb ▸ List.get_mem _ _)
  rw [hcard_out, hcard_in, CharTwo.add_self_eq_zero]

/-- Algebraic 2-cut gluing of `MacLaneRooted`! -/
lemma twoCut_glue_macLane {n n₁ n₂ : ℕ} {G : SimpleGraph (Fin n)}
    {ι₁ : Fin n₁ ↪o Fin n} {ι₂ : Fin n₂ ↪o Fin n}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    {a₁ v₁ : Fin n₁} {a₂ v₂ : Fin n₂}
    (ha1b1 : a₁ < v₁) (ha2b2 : a₂ < v₂) (ha_eq : ι₁ a₁ = ι₂ a₂) (hb_eq : ι₁ v₁ = ι₂ v₂)
    (h2_1 : IsTwoConn G₁) (h2_2 : IsTwoConn G₂)
    (hG1 : ∀ u v : Fin n₁, G₁.Adj u v ↔ G.Adj (ι₁ u) (ι₁ v) ∨ (u = a₁ ∧ v = v₁) ∨ (u = v₁ ∧ v = a₁))
    (hG2 : ∀ u v : Fin n₂, G₂.Adj u v ↔ G.Adj (ι₂ u) (ι₂ v) ∨ (u = a₂ ∧ v = v₂) ∨ (u = v₂ ∧ v = a₂))
    (hinter : ∀ (u₁ : Fin n₁) (u₂ : Fin n₂), ι₁ u₁ = ι₂ u₂ → (u₁ = a₁ ∧ u₂ = a₂) ∨ (u₁ = v₁ ∧ u₂ = v₂))
    (hedges : ∀ u v : Fin n, G.Adj u v → (u ∈ Set.range ι₁ ∧ v ∈ Set.range ι₁) ∨ (u ∈ Set.range ι₂ ∧ v ∈ Set.range ι₂))
    {e₀ : Edge G} (e₀₁ : Edge G₁) (he01_1 : ι₁ e₀₁.val.1 = e₀.val.1) (he01_2 : ι₁ e₀₁.val.2 = e₀.val.2)
    (hM1 : MacLaneRooted G₁ e₀₁)
    (hM2 : MacLaneRooted G₂ ⟨(a₂, v₂), ha2b2, (hG2 a₂ v₂).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩) :
    MacLaneRooted G e₀ := by
  classical
  let _ := Fintype.ofFinite (Edge G)
  let _ := Fintype.ofFinite (Edge G₁)
  let _ := Fintype.ofFinite (Edge G₂)
  let e_ab₁ : Edge G₁ := ⟨(a₁, v₁), ha1b1, (hG1 a₁ v₁).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let e_ab₂ : Edge G₂ := ⟨(a₂, v₂), ha2b2, (hG2 a₂ v₂).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  obtain ⟨k₁, b₁, hb1_flow, hb1_basis, hb1_deg, hb1_root⟩ := hM1
  obtain ⟨k₂, b₂, hb2_flow, hb2_basis, hb2_deg, hb2_root⟩ := hM2
  have hnc_eq : ∀ {k : ℕ} (P : Fin k → Prop) [DecidablePred P], Nat.card {i : Fin k // P i} = (Finset.univ.filter P).card := fun P _ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hz2_ne : ∀ z : ZMod 2, z ≠ 0 ↔ z = 1 := fun z => by
    fin_cases z
    · exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => one_ne_zero⟩
  have hsum_deg : ∀ {k : ℕ} (f : Fin k → ZMod 2), (Finset.univ.filter fun i => f i ≠ 0).card ≤ 2 →
      ((∑ i : Fin k, f i) ≠ 0 ↔ (Finset.univ.filter fun i => f i ≠ 0).card = 1) := by
    intro k f hle
    have hsum_eq : ∑ i : Fin k, f i = ((Finset.univ.filter fun i => f i ≠ 0).card : ZMod 2) := by
      rw [← Finset.sum_filter_ne_zero]
      calc ∑ i ∈ Finset.univ.filter (fun i => f i ≠ 0), f i
          = ∑ _i ∈ Finset.univ.filter (fun i => f i ≠ 0), (1 : ZMod 2) :=
            Finset.sum_congr rfl fun i hi => (hz2_ne _).mp (Finset.mem_filter.mp hi).2
        _ = ((Finset.univ.filter fun i => f i ≠ 0).card : ZMod 2) := by simp
    rw [hsum_eq]
    have hcases : (Finset.univ.filter fun i => f i ≠ 0).card = 0 ∨
        (Finset.univ.filter fun i => f i ≠ 0).card = 1 ∨
        (Finset.univ.filter fun i => f i ≠ 0).card = 2 := by omega
    rcases hcases with h | h | h
    · simp [h]
    · simp [h]
    · rw [h]; decide
  -- Unique j₀ : Fin k₂ with b₂ j₀ e_ab₂ = 1!
  have hex_j0 : ∃! j₀ : Fin k₂, b₂ j₀ e_ab₂ ≠ 0 := by
    obtain ⟨x₂, hx2f, hx2e⟩ := exists_flow_support_edge_of_twoConn h2_2 e_ab₂
    obtain ⟨c, hc, _⟩ := hb2_basis x₂ hx2f
    have hne : ∃ j : Fin k₂, b₂ j e_ab₂ ≠ 0 := by
      by_contra hall; push Not at hall; have h0 := hc e_ab₂; simp [hall, hx2e] at h0
    obtain ⟨j₀, hj0⟩ := hne
    refine ⟨j₀, hj0, fun j hj => ?_⟩
    have hc1 : (Finset.univ.filter fun i : Fin k₂ => b₂ i e_ab₂ ≠ 0).card ≤ 1 := by rw [← hnc_eq]; exact hb2_root
    by_contra hne'
    have hsub : ({j₀, j} : Finset (Fin k₂)) ⊆ Finset.univ.filter fun i => b₂ i e_ab₂ ≠ 0 := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne')] at h2; omega
  obtain ⟨j₀, hj0_ne, hj0_uniq⟩ := hex_j0
  have hj0_one : b₂ j₀ e_ab₂ = 1 := (hz2_ne _).mp hj0_ne
  have hj0_other : ∀ j : Fin k₂, j ≠ j₀ → b₂ j e_ab₂ = 0 := fun j hj => by by_contra hne; exact hj (hj0_uniq j hne)
  let b₂_all : Edge G₂ → ZMod 2 := fun e => ∑ j : Fin k₂, b₂ j e
  have hb2_all_flow : IsFlow b₂_all := by
    intro v; dsimp only [b₂_all]
    have hsw : (∑ e : Edge G₂, if v = e.val.1 ∨ v = e.val.2 then ∑ j : Fin k₂, b₂ j e else 0) =
        ∑ j : Fin k₂, ∑ e : Edge G₂, if v = e.val.1 ∨ v = e.val.2 then b₂ j e else 0 := by
      rw [Finset.sum_comm]; congr 1; ext e; split_ifs <;> simp
    rw [hsw]; exact Finset.sum_eq_zero fun j _ => hb2_flow j v
  have hb2_all_ab : b₂_all e_ab₂ = 1 := by
    dsimp only [b₂_all]; rw [Finset.sum_eq_single j₀ (fun j _ hj => hj0_other j hj) (fun h => absurd (Finset.mem_univ _) h)]; exact hj0_one
  -- Non-virtual edge embeddings emb₁, emb₂ into Edge G!
  have h1_to_G : ∀ e₁ : Edge G₁, e₁ ≠ e_ab₁ → G.Adj (ι₁ e₁.val.1) (ι₁ e₁.val.2) := by
    intro e₁ hne
    rcases (hG1 _ _).mp e₁.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd (Subtype.ext (Prod.ext h1 h2)) hne
    · exfalso; have := e₁.2.1; rw [h1, h2] at this; exact absurd this (not_lt_of_gt ha1b1)
  have h2_to_G : ∀ e₂ : Edge G₂, e₂ ≠ e_ab₂ → G.Adj (ι₂ e₂.val.1) (ι₂ e₂.val.2) := by
    intro e₂ hne
    rcases (hG2 _ _).mp e₂.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd (Subtype.ext (Prod.ext h1 h2)) hne
    · exfalso; have := e₂.2.1; rw [h1, h2] at this; exact absurd this (not_lt_of_gt ha2b2)
  let emb₁ : {e₁ : Edge G₁ // e₁ ≠ e_ab₁} → Edge G := fun ⟨e₁, hne⟩ =>
    ⟨(ι₁ e₁.val.1, ι₁ e₁.val.2), ι₁.lt_iff_lt.mpr e₁.2.1, h1_to_G e₁ hne⟩
  let emb₂ : {e₂ : Edge G₂ // e₂ ≠ e_ab₂} → Edge G := fun ⟨e₂, hne⟩ =>
    ⟨(ι₂ e₂.val.1, ι₂ e₂.val.2), ι₂.lt_iff_lt.mpr e₂.2.1, h2_to_G e₂ hne⟩
  have hemb1_inj : Function.Injective emb₁ := fun ⟨e₁, _⟩ ⟨f₁, _⟩ h => Subtype.ext (Subtype.ext (Prod.ext
    (ι₁.injective (congr_arg (fun z : Edge G => z.val.1) h)) (ι₁.injective (congr_arg (fun z : Edge G => z.val.2) h))))
  have hemb2_inj : Function.Injective emb₂ := fun ⟨e₂, _⟩ ⟨f₂, _⟩ h => Subtype.ext (Subtype.ext (Prod.ext
    (ι₂.injective (congr_arg (fun z : Edge G => z.val.1) h)) (ι₂.injective (congr_arg (fun z : Edge G => z.val.2) h))))
  have hemb_disj : ∀ e₁ e₂, emb₁ e₁ ≠ emb₂ e₂ := by
    rintro ⟨e₁, hne1⟩ ⟨e₂, hne2⟩ h
    have h1 := congr_arg (fun z : Edge G => z.val.1) h; have h2 := congr_arg (fun z : Edge G => z.val.2) h
    dsimp only [emb₁, emb₂] at h1 h2
    rcases hinter e₁.val.1 e₂.val.1 h1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
      rcases hinter e₁.val.2 e₂.val.2 h2 with ⟨h1b, _⟩ | ⟨h1b, _⟩
    · exact ne_of_lt e₁.2.1 (h1a.trans h1b.symm)
    · exact hne1 (Subtype.ext (Prod.ext h1a h1b))
    · have := e₁.2.1; rw [h1a, h1b] at this; exact absurd this (not_lt_of_gt ha1b1)
    · exact ne_of_lt e₁.2.1 (h1a.trans h1b.symm)
  have hedge_trichotomy : ∀ e : Edge G,
      (∃ u₁ : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, emb₁ u₁ = e) ∨
      (∃ u₂ : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, emb₂ u₂ = e) ∨
      (e.val.1 = ι₁ a₁ ∧ e.val.2 = ι₁ v₁) := by
    intro e
    rcases hedges e.val.1 e.val.2 e.2.2 with ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ | ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    · let e₁ : Edge G₁ := ⟨(u, w), ι₁.lt_iff_lt.mp (by rw [hu, hw]; exact e.2.1), (hG1 u w).mpr (Or.inl (by rw [hu, hw]; exact e.2.2))⟩
      by_cases hne : e₁ = e_ab₁
      · right; right
        exact ⟨hu.symm.trans (congr_arg ι₁ (congr_arg (fun z : Edge G₁ => z.val.1) hne)),
               hw.symm.trans (congr_arg ι₁ (congr_arg (fun z : Edge G₁ => z.val.2) hne))⟩
      · left; exact ⟨⟨e₁, hne⟩, Subtype.ext (Prod.ext hu hw)⟩
    · let e₂ : Edge G₂ := ⟨(u, w), ι₂.lt_iff_lt.mp (by rw [hu, hw]; exact e.2.1), (hG2 u w).mpr (Or.inl (by rw [hu, hw]; exact e.2.2))⟩
      by_cases hne : e₂ = e_ab₂
      · right; right
        exact ⟨(hu.symm.trans (congr_arg ι₂ (congr_arg (fun z : Edge G₂ => z.val.1) hne))).trans ha_eq.symm,
               (hw.symm.trans (congr_arg ι₂ (congr_arg (fun z : Edge G₂ => z.val.2) hne))).trans hb_eq.symm⟩
      · right; left; exact ⟨⟨e₂, hne⟩, Subtype.ext (Prod.ext hu hw)⟩
  -- Partition of Finset.univ : Finset (Edge G) into S₁ ∪ S₂ ∪ Sab!
  let S₁ : Finset (Edge G) := Finset.univ.image emb₁
  let S₂ : Finset (Edge G) := Finset.univ.image emb₂
  let Sab : Finset (Edge G) := Finset.univ.filter fun e : Edge G => e.val.1 = ι₁ a₁ ∧ e.val.2 = ι₁ v₁
  have hsum_split_G : ∀ (g : Edge G → ZMod 2),
      ∑ e : Edge G, g e =
      (∑ x : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, g (emb₁ x)) +
      (∑ x : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, g (emb₂ x)) +
      (if hadj : G.Adj (ι₁ a₁) (ι₁ v₁) then g ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj⟩ else 0) := by
    intro g
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hemb_disj u₁ u₂ heq.symm
    have hdisj1ab : Disjoint S₁ Sab := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨⟨e₁, hne⟩, _, rfl⟩ := Finset.mem_image.mp h1
      have hab := (Finset.mem_filter.mp h2).2
      exact hne (Subtype.ext (Prod.ext (ι₁.injective hab.1) (ι₁.injective hab.2)))
    have hdisj2ab : Disjoint S₂ Sab := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨⟨e₂, hne⟩, _, rfl⟩ := Finset.mem_image.mp h1
      have hab := (Finset.mem_filter.mp h2).2
      exact hne (Subtype.ext (Prod.ext (ι₂.injective (hab.1.trans ha_eq)) (ι₂.injective (hab.2.trans hb_eq))))
    have huniv : (Finset.univ : Finset (Edge G)) = S₁ ∪ S₂ ∪ Sab := by
      ext e; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      rcases hedge_trichotomy e with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
    rw [huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj1ab, hdisj2ab⟩), Finset.sum_union hdisj12,
        Finset.sum_image (fun a _ b _ h => hemb1_inj h), Finset.sum_image (fun a _ b _ h => hemb2_inj h)]
    congr 1
    by_cases hadj : G.Adj (ι₁ a₁) (ι₁ v₁)
    · rw [dif_pos hadj]
      let eab : Edge G := ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj⟩
      have hSab : Sab = {eab} := by ext e; simp [Sab, Subtype.ext_iff, Prod.ext_iff, eab]
      rw [hSab, Finset.sum_singleton]
    · rw [dif_neg hadj]
      have hSab : Sab = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he; have hab := (Finset.mem_filter.mp he).2
        exact hadj (hab.1 ▸ hab.2 ▸ e.2.2)
      rw [hSab, Finset.sum_empty]
  -- Glue vector construction and characterization (opaque via `obtain` so `rw` never unfolds `glueVec`)!
  obtain ⟨glueVec, hglue_on_1, hglue_on_2, hglue_on_ab, hglue_isFlow⟩ :
      ∃ glueVec : (Edge G₁ → ZMod 2) → (Edge G₂ → ZMod 2) → ZMod 2 → Edge G → ZMod 2,
        (∀ f₁ f₂ val_ab (e₁ : Edge G₁) (hne : e₁ ≠ e_ab₁), glueVec f₁ f₂ val_ab (emb₁ ⟨e₁, hne⟩) = f₁ e₁) ∧
        (∀ f₁ f₂ val_ab (e₂ : Edge G₂) (hne : e₂ ≠ e_ab₂), glueVec f₁ f₂ val_ab (emb₂ ⟨e₂, hne⟩) = f₂ e₂) ∧
        (∀ f₁ f₂ val_ab (e : Edge G), e.val.1 = ι₁ a₁ → e.val.2 = ι₁ v₁ → glueVec f₁ f₂ val_ab e = val_ab) ∧
        (∀ (f₁ : Edge G₁ → ZMod 2) (f₂ : Edge G₂ → ZMod 2) (val_ab : ZMod 2),
          IsFlow f₁ → IsFlow f₂ →
          (if G.Adj (ι₁ a₁) (ι₁ v₁) then f₁ e_ab₁ + f₂ e_ab₂ = val_ab else f₁ e_ab₁ = f₂ e_ab₂) →
          IsFlow (glueVec f₁ f₂ val_ab)) := by
    let glueVec (f₁ : Edge G₁ → ZMod 2) (f₂ : Edge G₂ → ZMod 2) (val_ab : ZMod 2) : Edge G → ZMod 2 := fun e =>
      if h1 : ∃ u₁ : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, emb₁ u₁ = e then f₁ (Classical.choose h1).val
      else if h2 : ∃ u₂ : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, emb₂ u₂ = e then f₂ (Classical.choose h2).val
      else val_ab
    have hglue_on_1 : ∀ f₁ f₂ val_ab (e₁ : Edge G₁) (hne : e₁ ≠ e_ab₁),
        glueVec f₁ f₂ val_ab (emb₁ ⟨e₁, hne⟩) = f₁ e₁ := fun f₁ f₂ val_ab e₁ hne => by
      have hex : ∃ u₁ : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, emb₁ u₁ = emb₁ ⟨e₁, hne⟩ := ⟨⟨e₁, hne⟩, rfl⟩
      dsimp only [glueVec]; rw [dif_pos hex]
      have h1 : Classical.choose hex = ⟨e₁, hne⟩ := hemb1_inj (Classical.choose_spec hex)
      rw [h1]
    have hglue_on_2 : ∀ f₁ f₂ val_ab (e₂ : Edge G₂) (hne : e₂ ≠ e_ab₂),
        glueVec f₁ f₂ val_ab (emb₂ ⟨e₂, hne⟩) = f₂ e₂ := fun f₁ f₂ val_ab e₂ hne => by
      have hex : ∃ u₂ : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, emb₂ u₂ = emb₂ ⟨e₂, hne⟩ := ⟨⟨e₂, hne⟩, rfl⟩
      dsimp only [glueVec]; rw [dif_neg (fun ⟨u₁, hu₁⟩ => hemb_disj u₁ ⟨e₂, hne⟩ hu₁), dif_pos hex]
      have h2 : Classical.choose hex = ⟨e₂, hne⟩ := hemb2_inj (Classical.choose_spec hex)
      rw [h2]
    have hglue_on_ab : ∀ f₁ f₂ val_ab (e : Edge G), e.val.1 = ι₁ a₁ → e.val.2 = ι₁ v₁ →
        glueVec f₁ f₂ val_ab e = val_ab := fun f₁ f₂ val_ab e h1 h2 => by
      dsimp only [glueVec]; rw [dif_neg, dif_neg]
      · rintro ⟨⟨e₂, hne2⟩, heq⟩
        exact hne2 (Subtype.ext (Prod.ext (ι₂.injective ((congr_arg (fun z : Edge G => z.val.1) heq).trans (h1.trans ha_eq)))
          (ι₂.injective ((congr_arg (fun z : Edge G => z.val.2) heq).trans (h2.trans hb_eq)))))
      · rintro ⟨⟨e₁, hne1⟩, heq⟩
        exact hne1 (Subtype.ext (Prod.ext (ι₁.injective ((congr_arg (fun z : Edge G => z.val.1) heq).trans h1))
          (ι₁.injective ((congr_arg (fun z : Edge G => z.val.2) heq).trans h2))))
    refine ⟨glueVec, hglue_on_1, hglue_on_2, hglue_on_ab, ?_⟩
    intro f₁ f₂ val_ab hf1 hf2 hmatch w
    rw [hsum_split_G]
    have hsum1 : (∑ x : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, if w = (emb₁ x).val.1 ∨ w = (emb₁ x).val.2 then glueVec f₁ f₂ val_ab (emb₁ x) else 0) =
        if hw1 : w ∈ Set.range ι₁ then if Classical.choose hw1 = a₁ ∨ Classical.choose hw1 = v₁ then f₁ e_ab₁ else 0 else 0 := by
      by_cases hw1 : w ∈ Set.range ι₁
      · rw [dif_pos hw1]; let u₁ := Classical.choose hw1; have hu1 : ι₁ u₁ = w := Classical.choose_spec hw1
        have hf1v := hf1 u₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₁)] at hf1v
        have hsub : (∑ x : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, if w = (emb₁ x).val.1 ∨ w = (emb₁ x).val.2 then glueVec f₁ f₂ val_ab (emb₁ x) else 0) =
            ∑ e₁ ∈ Finset.univ.erase e_ab₁, if u₁ = e₁.val.1 ∨ u₁ = e₁.val.2 then f₁ e₁ else 0 :=
          Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun e₁ he₁ => ⟨⟨e₁, (Finset.mem_erase.mp he₁).1⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ => by
              rw [hglue_on_1 f₁ f₂ val_ab x.val x.2]
              have hiff : (w = (emb₁ x).val.1 ∨ w = (emb₁ x).val.2) ↔ (u₁ = x.val.val.1 ∨ u₁ = x.val.val.2) := by
                rw [← hu1]; exact ⟨fun h => h.imp (fun h' => ι₁.injective h') (fun h' => ι₁.injective h'), fun h => h.imp (congr_arg ι₁) (congr_arg ι₁)⟩
              simp [hiff])
        rw [hsub]; dsimp only [e_ab₁] at hf1v; exact eq_of_sub_eq_zero (by rw [CharTwo.sub_eq_add, add_comm]; exact hf1v)
      · rw [dif_neg hw1]; exact Finset.sum_eq_zero fun x _ => by rw [if_neg]; rintro (h | h) <;> exact hw1 ⟨_, h.symm⟩
    have hsum2 : (∑ x : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, if w = (emb₂ x).val.1 ∨ w = (emb₂ x).val.2 then glueVec f₁ f₂ val_ab (emb₂ x) else 0) =
        if hw2 : w ∈ Set.range ι₂ then if Classical.choose hw2 = a₂ ∨ Classical.choose hw2 = v₂ then f₂ e_ab₂ else 0 else 0 := by
      by_cases hw2 : w ∈ Set.range ι₂
      · rw [dif_pos hw2]; let u₂ := Classical.choose hw2; have hu2 : ι₂ u₂ = w := Classical.choose_spec hw2
        have hf2v := hf2 u₂; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₂)] at hf2v
        have hsub : (∑ x : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, if w = (emb₂ x).val.1 ∨ w = (emb₂ x).val.2 then glueVec f₁ f₂ val_ab (emb₂ x) else 0) =
            ∑ e₂ ∈ Finset.univ.erase e_ab₂, if u₂ = e₂.val.1 ∨ u₂ = e₂.val.2 then f₂ e₂ else 0 :=
          Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun e₂ he₂ => ⟨⟨e₂, (Finset.mem_erase.mp he₂).1⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ => by
              rw [hglue_on_2 f₁ f₂ val_ab x.val x.2]
              have hiff : (w = (emb₂ x).val.1 ∨ w = (emb₂ x).val.2) ↔ (u₂ = x.val.val.1 ∨ u₂ = x.val.val.2) := by
                rw [← hu2]; exact ⟨fun h => h.imp (fun h' => ι₂.injective h') (fun h' => ι₂.injective h'), fun h => h.imp (congr_arg ι₂) (congr_arg ι₂)⟩
              simp [hiff])
        rw [hsub]; dsimp only [e_ab₂] at hf2v; exact eq_of_sub_eq_zero (by rw [CharTwo.sub_eq_add, add_comm]; exact hf2v)
      · rw [dif_neg hw2]; exact Finset.sum_eq_zero fun x _ => by rw [if_neg]; rintro (h | h) <;> exact hw2 ⟨_, h.symm⟩
    rw [hsum1, hsum2]
    by_cases hwa : w = ι₁ a₁ ∨ w = ι₁ v₁
    · have hw1 : w ∈ Set.range ι₁ := by rcases hwa with rfl | rfl; exact ⟨a₁, rfl⟩; exact ⟨v₁, rfl⟩
      have hw2 : w ∈ Set.range ι₂ := by rcases hwa with rfl | rfl; exact ⟨a₂, ha_eq.symm⟩; exact ⟨v₂, hb_eq.symm⟩
      rw [dif_pos hw1, dif_pos hw2]
      have hu1 : Classical.choose hw1 = a₁ ∨ Classical.choose hw1 = v₁ := by
        have hs := Classical.choose_spec hw1
        rcases hwa with h | h; exact Or.inl (ι₁.injective (hs.trans h)); exact Or.inr (ι₁.injective (hs.trans h))
      have hu2 : Classical.choose hw2 = a₂ ∨ Classical.choose hw2 = v₂ := by
        have hs := Classical.choose_spec hw2
        rcases hwa with h | h; exact Or.inl (ι₂.injective (hs.trans (h.trans ha_eq))); exact Or.inr (ι₂.injective (hs.trans (h.trans hb_eq)))
      rw [if_pos hu1, if_pos hu2]
      by_cases hadj : G.Adj (ι₁ a₁) (ι₁ v₁)
      · rw [if_pos hadj] at hmatch; rw [dif_pos hadj, if_pos hwa, hglue_on_ab f₁ f₂ val_ab _ rfl rfl, hmatch, CharTwo.add_self_eq_zero]
      · rw [if_neg hadj] at hmatch; rw [dif_neg hadj, add_zero, hmatch, CharTwo.add_self_eq_zero]
    · have h1z : (if hw1 : w ∈ Set.range ι₁ then if Classical.choose hw1 = a₁ ∨ Classical.choose hw1 = v₁ then f₁ e_ab₁ else 0 else 0) = 0 := by
        split_ifs with hw1 hu1
        · exfalso; have hs := Classical.choose_spec hw1
          rcases hu1 with h | h; exact hwa (Or.inl (hs.symm.trans (congr_arg ι₁ h))); exact hwa (Or.inr (hs.symm.trans (congr_arg ι₁ h)))
        · rfl
        · rfl
      have h2z : (if hw2 : w ∈ Set.range ι₂ then if Classical.choose hw2 = a₂ ∨ Classical.choose hw2 = v₂ then f₂ e_ab₂ else 0 else 0) = 0 := by
        split_ifs with hw2 hu2
        · exfalso; have hs := Classical.choose_spec hw2
          rcases hu2 with h | h; exact hwa (Or.inl (hs.symm.trans ((congr_arg ι₂ h).trans ha_eq.symm))); exact hwa (Or.inr (hs.symm.trans ((congr_arg ι₂ h).trans hb_eq.symm)))
        · rfl
        · rfl
      rw [h1z, h2z, add_zero, zero_add]
      by_cases hadj : G.Adj (ι₁ a₁) (ι₁ v₁)
      · rw [dif_pos hadj, if_neg hwa]
      · rw [dif_neg hadj]
  -- Decompose ANY flow `x` of `G` into flows `(x₁, x₂)` of `G₁` and `G₂` via the handshaking identity!
  have hdecomp_flow : ∀ x : Edge G → ZMod 2, IsFlow x →
      ∃ (x₁ : Edge G₁ → ZMod 2) (x₂ : Edge G₂ → ZMod 2),
        IsFlow x₁ ∧ IsFlow x₂ ∧
        (∀ (e₁ : Edge G₁) (hne : e₁ ≠ e_ab₁), x₁ e₁ = x (emb₁ ⟨e₁, hne⟩)) ∧
        (∀ (e₂ : Edge G₂) (hne : e₂ ≠ e_ab₂), x₂ e₂ = x (emb₂ ⟨e₂, hne⟩)) ∧
        (∀ (e : Edge G), e.val.1 = ι₁ a₁ → e.val.2 = ι₁ v₁ → x₁ e_ab₁ + x₂ e_ab₂ = x e) ∧
        (¬ G.Adj (ι₁ a₁) (ι₁ v₁) → x₁ e_ab₁ = x₂ e_ab₂) := by
    intro x hx
    let val2 : ZMod 2 := ∑ e₂ : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, if a₂ = e₂.val.val.1 ∨ a₂ = e₂.val.val.2 then x (emb₂ e₂) else 0
    let x_ab : ZMod 2 := if hadj : G.Adj (ι₁ a₁) (ι₁ v₁) then x ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj⟩ else 0
    let x₂ : Edge G₂ → ZMod 2 := fun e₂ => if h : e₂ = e_ab₂ then val2 else x (emb₂ ⟨e₂, h⟩)
    let x₁ : Edge G₁ → ZMod 2 := fun e₁ => if h : e₁ = e_ab₁ then x_ab + val2 else x (emb₁ ⟨e₁, h⟩)
    have hx2_nonb : ∀ u₂ : Fin n₂, u₂ ≠ v₂ →
        (∑ e₂ : Edge G₂, if u₂ = e₂.val.1 ∨ u₂ = e₂.val.2 then x₂ e₂ else 0) = 0 := by
      intro u₂ hub
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₂)]
      have hsub : (∑ e₂ ∈ Finset.univ.erase e_ab₂, if u₂ = e₂.val.1 ∨ u₂ = e₂.val.2 then x₂ e₂ else 0) =
          ∑ y : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, if u₂ = y.val.val.1 ∨ u₂ = y.val.val.2 then x (emb₂ y) else 0 :=
        Finset.sum_bij (fun e₂ he₂ => ⟨e₂, (Finset.mem_erase.mp he₂).1⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h) (fun y _ => ⟨y.val, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
          (fun e₂ he₂ => by dsimp only [x₂]; rw [dif_neg (Finset.mem_erase.mp he₂).1])
      rw [hsub]
      by_cases hua : u₂ = a₂
      · subst hua; rw [if_pos (Or.inl rfl)]; dsimp only [x₂]; rw [dif_pos rfl, CharTwo.add_self_eq_zero]
      · rw [if_neg (by tauto), zero_add]
        have hxu := hx (ι₂ u₂); rw [hsum_split_G] at hxu
        have hz1 : (∑ y : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, if ι₂ u₂ = (emb₁ y).val.1 ∨ ι₂ u₂ = (emb₁ y).val.2 then x (emb₁ y) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by
            rw [if_neg]; rintro (h | h)
            · rcases hinter _ u₂ h.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hua rfl; exact hub rfl
            · rcases hinter _ u₂ h.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hua rfl; exact hub rfl
        have hzab : (if hadj : G.Adj (ι₁ a₁) (ι₁ v₁) then if ι₂ u₂ = ι₁ a₁ ∨ ι₂ u₂ = ι₁ v₁ then x ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj⟩ else 0 else 0) = 0 := by
          split_ifs with _ h
          · rcases h with h | h
            · exact absurd (ι₂.injective (h.trans ha_eq)) hua
            · exact absurd (ι₂.injective (h.trans hb_eq)) hub
          · rfl
          · rfl
        rw [hz1, zero_add, hzab, add_zero] at hxu
        have heq_s : (∑ y : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, if u₂ = y.val.val.1 ∨ u₂ = y.val.val.2 then x (emb₂ y) else 0) =
            ∑ y : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, if ι₂ u₂ = (emb₂ y).val.1 ∨ ι₂ u₂ = (emb₂ y).val.2 then x (emb₂ y) else 0 :=
          Finset.sum_congr rfl fun y _ => by
            have hiff : (u₂ = y.val.val.1 ∨ u₂ = y.val.val.2) ↔ (ι₂ u₂ = (emb₂ y).val.1 ∨ ι₂ u₂ = (emb₂ y).val.2) :=
              ⟨fun h => h.imp (congr_arg ι₂) (congr_arg ι₂), fun h => h.imp (fun h' => ι₂.injective h') (fun h' => ι₂.injective h')⟩
            simp [hiff]
        rw [heq_s]; exact hxu
    have hx2_flow : IsFlow x₂ := by
      intro u₂; by_cases hub : u₂ = v₂
      · subst u₂
        have hhand := sum_boundary_eq_zero x₂
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₂)] at hhand
        rw [Finset.sum_eq_zero (fun v hv => hx2_nonb v (Finset.mem_erase.mp hv).1), add_zero] at hhand
        exact hhand
      · exact hx2_nonb u₂ hub
    have hx1_nonb : ∀ u₁ : Fin n₁, u₁ ≠ v₁ →
        (∑ e₁ : Edge G₁, if u₁ = e₁.val.1 ∨ u₁ = e₁.val.2 then x₁ e₁ else 0) = 0 := by
      intro u₁ hub
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₁)]
      have hsub : (∑ e₁ ∈ Finset.univ.erase e_ab₁, if u₁ = e₁.val.1 ∨ u₁ = e₁.val.2 then x₁ e₁ else 0) =
          ∑ y : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, if u₁ = y.val.val.1 ∨ u₁ = y.val.val.2 then x (emb₁ y) else 0 :=
        Finset.sum_bij (fun e₁ he₁ => ⟨e₁, (Finset.mem_erase.mp he₁).1⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h) (fun y _ => ⟨y.val, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
          (fun e₁ he₁ => by dsimp only [x₁]; rw [dif_neg (Finset.mem_erase.mp he₁).1])
      rw [hsub]
      have hxu := hx (ι₁ u₁); rw [hsum_split_G] at hxu
      have heq1 : (∑ y : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, if u₁ = y.val.val.1 ∨ u₁ = y.val.val.2 then x (emb₁ y) else 0) =
          ∑ y : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, if ι₁ u₁ = (emb₁ y).val.1 ∨ ι₁ u₁ = (emb₁ y).val.2 then x (emb₁ y) else 0 :=
        Finset.sum_congr rfl fun y _ => by
          have hiff : (u₁ = y.val.val.1 ∨ u₁ = y.val.val.2) ↔ (ι₁ u₁ = (emb₁ y).val.1 ∨ ι₁ u₁ = (emb₁ y).val.2) :=
            ⟨fun h => h.imp (congr_arg ι₁) (congr_arg ι₁), fun h => h.imp (fun h' => ι₁.injective h') (fun h' => ι₁.injective h')⟩
          simp [hiff]
      by_cases hua : u₁ = a₁
      · subst u₁; rw [if_pos (Or.inl rfl), heq1]; dsimp only [x₁]; rw [dif_pos rfl]
        have heq2 : (∑ y : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, if ι₁ a₁ = (emb₂ y).val.1 ∨ ι₁ a₁ = (emb₂ y).val.2 then x (emb₂ y) else 0) = val2 :=
          Finset.sum_congr rfl fun y _ => by
            have hiff : (ι₁ a₁ = (emb₂ y).val.1 ∨ ι₁ a₁ = (emb₂ y).val.2) ↔ (a₂ = y.val.val.1 ∨ a₂ = y.val.val.2) := by
              rw [ha_eq]; exact ⟨fun h => h.imp (fun h' => ι₂.injective h') (fun h' => ι₂.injective h'), fun h => h.imp (congr_arg ι₂) (congr_arg ι₂)⟩
            simp [hiff]
        have heqab : (if hadj : G.Adj (ι₁ a₁) (ι₁ v₁) then if ι₁ a₁ = ι₁ a₁ ∨ ι₁ a₁ = ι₁ v₁ then x ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj⟩ else 0 else 0) = x_ab := by
          dsimp only [x_ab]; by_cases hadj : G.Adj (ι₁ a₁) (ι₁ v₁)
          · rw [dif_pos hadj, dif_pos hadj, if_pos (Or.inl rfl)]
          · rw [dif_neg hadj, dif_neg hadj]
        rw [heq2, heqab] at hxu
        calc (x_ab + val2) + (∑ y : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, if ι₁ a₁ = (emb₁ y).val.1 ∨ ι₁ a₁ = (emb₁ y).val.2 then x (emb₁ y) else 0)
            = (∑ y : {e₁ : Edge G₁ // e₁ ≠ e_ab₁}, if ι₁ a₁ = (emb₁ y).val.1 ∨ ι₁ a₁ = (emb₁ y).val.2 then x (emb₁ y) else 0) + val2 + x_ab := by ring
          _ = 0 := hxu
      · rw [if_neg (by tauto), zero_add, heq1]
        have hz2 : (∑ y : {e₂ : Edge G₂ // e₂ ≠ e_ab₂}, if ι₁ u₁ = (emb₂ y).val.1 ∨ ι₁ u₁ = (emb₂ y).val.2 then x (emb₂ y) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by
            rw [if_neg]; rintro (h | h)
            · rcases hinter u₁ _ h with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hua rfl; exact hub rfl
            · rcases hinter u₁ _ h with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hua rfl; exact hub rfl
        have hzab : (if hadj : G.Adj (ι₁ a₁) (ι₁ v₁) then if ι₁ u₁ = ι₁ a₁ ∨ ι₁ u₁ = ι₁ v₁ then x ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj⟩ else 0 else 0) = 0 := by
          split_ifs with _ h
          · rcases h with h | h; exact absurd (ι₁.injective h) hua; exact absurd (ι₁.injective h) hub
          · rfl
          · rfl
        rw [hz2, add_zero, hzab, add_zero] at hxu; exact hxu
    have hx1_flow : IsFlow x₁ := by
      intro u₁; by_cases hub : u₁ = v₁
      · subst u₁
        have hhand := sum_boundary_eq_zero x₁
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁)] at hhand
        rw [Finset.sum_eq_zero (fun v hv => hx1_nonb v (Finset.mem_erase.mp hv).1), add_zero] at hhand
        exact hhand
      · exact hx1_nonb u₁ hub
    refine ⟨x₁, x₂, hx1_flow, hx2_flow,
      fun e₁ hne => by dsimp only [x₁]; rw [dif_neg hne],
      fun e₂ hne => by dsimp only [x₂]; rw [dif_neg hne],
      fun e h1 h2 => by
        dsimp only [x₁, x₂, x_ab]; rw [dif_pos rfl, dif_pos rfl]
        have hadj : G.Adj (ι₁ a₁) (ι₁ v₁) := h1 ▸ h2 ▸ e.2.2
        rw [dif_pos hadj]
        have he_eq : (⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj⟩ : Edge G) = e := Subtype.ext (Prod.ext h1.symm h2.symm)
        rw [he_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero],
      fun hno => by dsimp only [x₁, x₂, x_ab]; rw [dif_pos rfl, dif_pos rfl, dif_neg hno, zero_add]⟩
  -- Helper: package a basis indexed by a Fintype `ι` into `MacLaneRooted G e₀`!
  have hpack : ∀ {ι : Type} [Fintype ι] (B : ι → Edge G → ZMod 2),
      (∀ s, IsFlow (B s)) →
      (∀ x : Edge G → ZMod 2, IsFlow x → ∃! c : ι → ZMod 2, ∀ e, x e = ∑ s, c s * B s e) →
      (∀ e, (Finset.univ.filter fun s : ι => B s e ≠ 0).card ≤ 2) →
      (Finset.univ.filter fun s : ι => B s e₀ ≠ 0).card ≤ 1 →
      MacLaneRooted G e₀ := by
    intro ι _ B hBf hBb hBd hBr
    let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, fun i => B (eqv i), fun i => hBf (eqv i), fun x hx => ?_, fun e => ?_, ?_⟩
    · obtain ⟨c, hc, huniq⟩ := hBb x hx
      refine ⟨fun i => c (eqv i), fun e => ?_, fun c' hc' => ?_⟩
      · rw [hc e]; exact (Equiv.sum_comp eqv (fun s => c s * B s e)).symm
      · have h1 : (fun s => c' (eqv.symm s)) = c := huniq _ fun e => by
          rw [hc' e]; exact (Equiv.sum_comp eqv.symm (fun i => c' i * B (eqv i) e)).symm |> fun h => by simpa using h
        funext i; have := congr_fun h1 (eqv i); simpa using this
    · rw [hnc_eq]; dsimp only
      have hcard : (Finset.univ.filter fun i : Fin (Fintype.card ι) => B (eqv i) e ≠ 0).card =
          (Finset.univ.filter fun s : ι => B s e ≠ 0).card :=
        Finset.card_bij (fun i _ => eqv i) (fun i hi => by simpa using hi) (fun _ _ _ _ h => eqv.injective h)
          (fun s hs => ⟨eqv.symm s, by simpa using hs, eqv.apply_symm_apply s⟩)
      rw [hcard]; exact hBd e
    · rw [hnc_eq]; dsimp only
      have hcard : (Finset.univ.filter fun i : Fin (Fintype.card ι) => B (eqv i) e₀ ≠ 0).card =
          (Finset.univ.filter fun s : ι => B s e₀ ≠ 0).card :=
        Finset.card_bij (fun i _ => eqv i) (fun i hi => by simpa using hi) (fun _ _ _ _ h => eqv.injective h)
          (fun s hs => ⟨eqv.symm s, by simpa using hs, eqv.apply_symm_apply s⟩)
      rw [hcard]; exact hBr
  -- Helper: classify the support of `b₁ · e_ab₁` (either size 1 or size 2)!
  have hex_i1 : ∃ i₁ : Fin k₁, b₁ i₁ e_ab₁ ≠ 0 := by
    obtain ⟨x₁, hx1f, hx1e⟩ := exists_flow_support_edge_of_twoConn h2_1 e_ab₁
    obtain ⟨c, hc, _⟩ := hb1_basis x₁ hx1f
    by_contra hall; push Not at hall; have h0 := hc e_ab₁; simp [hall, hx1e] at h0
  obtain ⟨i₁, hi1_ne⟩ := hex_i1
  have hi1_one : b₁ i₁ e_ab₁ = 1 := (hz2_ne _).mp hi1_ne
  -- Helper: split into Case A (e₀₁ = e_ab₁), Case B (e₀₁ ≠ e_ab₁ ∧ G.Adj a b), Case C (¬ G.Adj a b)!
  by_cases hroot_ab : e₀₁ = e_ab₁
  · -- CASE A: e₀₁ = e_ab₁ (so G.Adj a b holds, and i₁ is the UNIQUE index with b₁ i e_ab₁ ≠ 0!)
    have hadj_ab : G.Adj (ι₁ a₁) (ι₁ v₁) := by
      have h1 : ι₁ a₁ = e₀.val.1 := by rw [← he01_1, hroot_ab]
      have h2 : ι₁ v₁ = e₀.val.2 := by rw [← he01_2, hroot_ab]
      rw [h1, h2]; exact e₀.2.2
    have hi1_uniq : ∀ i : Fin k₁, b₁ i e_ab₁ ≠ 0 → i = i₁ := by
      intro i hi
      have hc1 : (Finset.univ.filter fun u : Fin k₁ => b₁ u e_ab₁ ≠ 0).card ≤ 1 := by rw [← hnc_eq, ← hroot_ab]; exact hb1_root
      by_contra hne
      have hsub : ({i₁, i} : Finset (Fin k₁)) ⊆ Finset.univ.filter fun u => b₁ u e_ab₁ ≠ 0 := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne)] at h2; omega
    have hi1_other : ∀ i : Fin k₁, i ≠ i₁ → b₁ i e_ab₁ = 0 := fun i hi => by by_contra hne; exact hi (hi1_uniq i hne)
    let b₁_all : Edge G₁ → ZMod 2 := fun e => ∑ i : Fin k₁, b₁ i e
    have hb1_all_flow : IsFlow b₁_all := by
      intro v; dsimp only [b₁_all]
      have hsw : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, b₁ i e else 0) =
          ∑ i : Fin k₁, ∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then b₁ i e else 0 := by
        rw [Finset.sum_comm]; congr 1; ext e; split_ifs <;> simp
      rw [hsw]; exact Finset.sum_eq_zero fun i _ => hb1_flow i v
    have hb1_all_ab : b₁_all e_ab₁ = 1 := by
      dsimp only [b₁_all]; rw [Finset.sum_eq_single i₁ (fun i _ hi => hi1_other i hi) (fun h => absurd (Finset.mem_univ _) h)]; exact hi1_one
    let B : Fin k₁ ⊕ Fin k₂ → Edge G → ZMod 2 := fun s => match s with
      | Sum.inl i => glueVec (b₁ i) (fun _ => 0) (b₁ i e_ab₁)
      | Sum.inr j => if j = j₀ then glueVec b₁_all (b₂ j₀) 0 else glueVec (fun _ => 0) (b₂ j) 0
    refine hpack B ?_ ?_ ?_ ?_
    · rintro (i | j)
      · exact hglue_isFlow (b₁ i) (fun _ => 0) (b₁ i e_ab₁) (hb1_flow i) (fun _ => by simp) (by rw [if_pos hadj_ab, add_zero])
      · dsimp only [B]; split_ifs with hj
        · exact hglue_isFlow b₁_all (b₂ j₀) 0 hb1_all_flow (hb2_flow j₀) (by rw [if_pos hadj_ab, hb1_all_ab, hj0_one]; decide)
        · exact hglue_isFlow (fun _ => 0) (b₂ j) 0 (fun _ => by simp) (hb2_flow j) (by rw [if_pos hadj_ab, zero_add, hj0_other j hj])
    · intro x hx
      obtain ⟨x₁, x₂, hx1f, hx2f, hx1_eq, hx2_eq, hxab_eq, _⟩ := hdecomp_flow x hx
      obtain ⟨c₁, hc1, hc1_uniq⟩ := hb1_basis x₁ hx1f
      obtain ⟨c₂, hc2, hc2_uniq⟩ := hb2_basis x₂ hx2f
      let c : Fin k₁ ⊕ Fin k₂ → ZMod 2 := fun s => match s with
        | Sum.inl i => c₁ i + c₂ j₀
        | Sum.inr j => c₂ j
      refine ⟨c, fun e => ?_, fun c' hc' => ?_⟩
      · rw [Fintype.sum_sum_type]
        rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
        · rw [← hx1_eq e₁ hne1, hc1 e₁]
          have hS1 : (∑ i : Fin k₁, (c₁ i + c₂ j₀) * B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩)) =
              (∑ i : Fin k₁, c₁ i * b₁ i e₁) + c₂ j₀ * b₁_all e₁ := by
            simp_rw [B, hglue_on_1 _ _ _ e₁ hne1, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
          have hS2 : (∑ j : Fin k₂, c₂ j * B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩)) = c₂ j₀ * b₁_all e₁ := by
            rw [Finset.sum_eq_single j₀ (fun j _ hj => by dsimp only [B]; rw [if_neg hj, hglue_on_1 _ _ _ e₁ hne1, mul_zero])
              (fun h => absurd (Finset.mem_univ _) h)]
            dsimp only [B]; rw [if_pos rfl, hglue_on_1 _ _ _ e₁ hne1]
          rw [hS1, hS2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rw [← hx2_eq e₂ hne2, hc2 e₂]
          have hS1 : (∑ i : Fin k₁, (c₁ i + c₂ j₀) * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) = 0 :=
            Finset.sum_eq_zero fun i _ => by dsimp only [B]; rw [hglue_on_2 _ _ _ e₂ hne2, mul_zero]
          have hS2 : (∑ j : Fin k₂, c₂ j * B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩)) = ∑ j : Fin k₂, c₂ j * b₂ j e₂ :=
            Finset.sum_congr rfl fun j _ => by dsimp only [B]; split_ifs with hj; subst hj; rw [hglue_on_2 _ _ _ e₂ hne2]; rw [hglue_on_2 _ _ _ e₂ hne2]
          rw [hS1, zero_add, hS2]
        · rw [← hxab_eq e h1 h2, hc1 e_ab₁, hc2 e_ab₂]
          have h1s : (∑ i : Fin k₁, c₁ i * b₁ i e_ab₁) = c₁ i₁ := by
            rw [Finset.sum_eq_single i₁ (fun i _ hi => by rw [hi1_other i hi, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hi1_one, mul_one]
          have h2s : (∑ j : Fin k₂, c₂ j * b₂ j e_ab₂) = c₂ j₀ := by
            rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
          have hS1 : (∑ i : Fin k₁, (c₁ i + c₂ j₀) * B (Sum.inl i) e) = c₁ i₁ + c₂ j₀ := by
            rw [Finset.sum_eq_single i₁ (fun i _ hi => by dsimp only [B]; rw [hglue_on_ab _ _ _ e h1 h2, hi1_other i hi, mul_zero])
              (fun h => absurd (Finset.mem_univ _) h)]
            dsimp only [B]; rw [hglue_on_ab _ _ _ e h1 h2, hi1_one, mul_one]
          have hS2 : (∑ j : Fin k₂, c₂ j * B (Sum.inr j) e) = 0 :=
            Finset.sum_eq_zero fun j _ => by dsimp only [B]; split_ifs <;> rw [hglue_on_ab _ _ _ e h1 h2, mul_zero]
          rw [h1s, h2s, hS1, hS2, add_zero]
      · -- Uniqueness in Case A!
        have hc2'_eq : (fun j => c' (Sum.inr j)) = c₂ := hc2_uniq _ fun e₂ => by
          by_cases hne2 : e₂ = e_ab₂
          · subst hne2
            have he0_ab : e₀.val.1 = ι₁ a₁ ∧ e₀.val.2 = ι₁ v₁ := ⟨by rw [← he01_1, hroot_ab], by rw [← he01_2, hroot_ab]⟩
            -- Need ∑ c'(inr j) * b₂ j e_ab₂ = x₂ e_ab₂! Wait: x₂ e_ab₂ is determined by x₂ on Edge G₂ \ {e_ab₂} via IsFlow x₂!
            have hdiff_flow : IsFlow (fun f : Edge G₂ => x₂ f + ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j f) := by
              intro v
              have h1 := hx2f v
              have h2 : (∑ e : Edge G₂, if v = e.val.1 ∨ v = e.val.2 then ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j e else 0) = 0 := by
                have hsw : (∑ e : Edge G₂, if v = e.val.1 ∨ v = e.val.2 then ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j e else 0) =
                    ∑ j : Fin k₂, c' (Sum.inr j) * ∑ e : Edge G₂, if v = e.val.1 ∨ v = e.val.2 then b₂ j e else 0 := by
                  trans (∑ e : Edge G₂, ∑ j : Fin k₂, if v = e.val.1 ∨ v = e.val.2 then c' (Sum.inr j) * b₂ j e else 0)
                  · congr 1; ext e; split_ifs <;> simp
                  · rw [Finset.sum_comm]; congr 1; ext j; rw [Finset.mul_sum]; congr 1; ext e; split_ifs <;> ring
                rw [hsw]; exact Finset.sum_eq_zero fun j _ => by rw [hb2_flow j v, mul_zero]
              have hadd : (∑ e : Edge G₂, if v = e.val.1 ∨ v = e.val.2 then x₂ e + ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j e else 0) =
                  (∑ e : Edge G₂, if v = e.val.1 ∨ v = e.val.2 then x₂ e else 0) +
                  (∑ e : Edge G₂, if v = e.val.1 ∨ v = e.val.2 then ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j e else 0) := by
                rw [← Finset.sum_add_distrib]; congr 1; ext e; split_ifs <;> ring
              rw [hadd, h1, h2, add_zero]
            have hda := hdiff_flow a₂
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₂), if_pos (Or.inl rfl)] at hda
            have hz_other : (∑ f ∈ Finset.univ.erase e_ab₂, if a₂ = f.val.1 ∨ a₂ = f.val.2 then x₂ f + ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j f else 0) = 0 :=
              Finset.sum_eq_zero fun f hf => by
                have hne := (Finset.mem_erase.mp hf).1
                have hfeq := hc' (emb₂ ⟨f, hne⟩); rw [Fintype.sum_sum_type] at hfeq
                have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₂ ⟨f, hne⟩)) = 0 :=
                  Finset.sum_eq_zero fun i _ => by dsimp only [B]; rw [hglue_on_2 _ _ _ f hne, mul_zero]
                have hS2 : (∑ j : Fin k₂, c' (Sum.inr j) * B (Sum.inr j) (emb₂ ⟨f, hne⟩)) = ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j f :=
                  Finset.sum_congr rfl fun j _ => by dsimp only [B]; split_ifs with hj; subst hj; rw [hglue_on_2 _ _ _ f hne]; rw [hglue_on_2 _ _ _ f hne]
                rw [hS1, zero_add, hS2, ← hx2_eq f hne] at hfeq
                rw [hfeq, CharTwo.add_self_eq_zero, ite_self]
            rw [hz_other, add_zero] at hda
            exact eq_of_sub_eq_zero (by rw [CharTwo.sub_eq_add]; exact hda)
          · have hfeq := hc' (emb₂ ⟨e₂, hne2⟩); rw [Fintype.sum_sum_type] at hfeq
            have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) = 0 :=
              Finset.sum_eq_zero fun i _ => by dsimp only [B]; rw [hglue_on_2 _ _ _ e₂ hne2, mul_zero]
            have hS2 : (∑ j : Fin k₂, c' (Sum.inr j) * B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩)) = ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j e₂ :=
              Finset.sum_congr rfl fun j _ => by dsimp only [B]; split_ifs with hj; subst hj; rw [hglue_on_2 _ _ _ e₂ hne2]; rw [hglue_on_2 _ _ _ e₂ hne2]
            rw [hS1, zero_add, hS2, ← hx2_eq e₂ hne2] at hfeq; exact hfeq
        have hc1'_eq : (fun i => c' (Sum.inl i) + c₂ j₀) = c₁ := hc1_uniq _ fun e₁ => by
          by_cases hne1 : e₁ = e_ab₁
          · subst hne1
            have hfeq := hc' ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj_ab⟩
            rw [Fintype.sum_sum_type] at hfeq
            have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj_ab⟩) = c' (Sum.inl i₁) := by
              rw [Finset.sum_eq_single i₁ (fun i _ hi => by dsimp only [B]; rw [hglue_on_ab _ _ _ _ rfl rfl, hi1_other i hi, mul_zero])
                (fun h => absurd (Finset.mem_univ _) h)]
              dsimp only [B]; rw [hglue_on_ab _ _ _ _ rfl rfl, hi1_one, mul_one]
            have hS2 : (∑ j : Fin k₂, c' (Sum.inr j) * B (Sum.inr j) ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj_ab⟩) = 0 :=
              Finset.sum_eq_zero fun j _ => by dsimp only [B]; split_ifs <;> rw [hglue_on_ab _ _ _ _ rfl rfl, mul_zero]
            rw [hS1, hS2, add_zero, ← hxab_eq _ rfl rfl] at hfeq
            have hx2ab : x₂ e_ab₂ = c₂ j₀ := by
              rw [hc2 e_ab₂, Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
            have hsum_l : (∑ i : Fin k₁, (c' (Sum.inl i) + c₂ j₀) * b₁ i e_ab₁) = c' (Sum.inl i₁) + c₂ j₀ := by
              rw [Finset.sum_eq_single i₁ (fun i _ hi => by rw [hi1_other i hi, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hi1_one, mul_one]
            rw [hx2ab] at hfeq; rw [hsum_l]
            rw [← hfeq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          · have hfeq := hc' (emb₁ ⟨e₁, hne1⟩); rw [Fintype.sum_sum_type] at hfeq
            have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩)) = ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e₁ :=
              Finset.sum_congr rfl fun i _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ e₁ hne1]
            have hS2 : (∑ j : Fin k₂, c' (Sum.inr j) * B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩)) = c₂ j₀ * b₁_all e₁ := by
              rw [Finset.sum_eq_single j₀ (fun j _ hj => by dsimp only [B]; rw [if_neg hj, hglue_on_1 _ _ _ e₁ hne1, mul_zero])
                (fun h => absurd (Finset.mem_univ _) h)]
              dsimp only [B]; rw [if_pos rfl, hglue_on_1 _ _ _ e₁ hne1, congr_fun hc2'_eq j₀]
            rw [hS1, hS2, ← hx1_eq e₁ hne1] at hfeq
            rw [hfeq]; simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        funext s; cases s with
        | inl i =>
          have := congr_fun hc1'_eq i
          dsimp only [c]; rw [← this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        | inr j => exact congr_fun hc2'_eq j
    · -- Degree ≤ 2 for every edge e in Case A!
      intro e
      have hsplit_sum : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s e ≠ 0).card =
          (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).card +
          (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).card := by
        have hun : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s e ≠ 0) =
            (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext s; cases s <;> simp
        rw [hun, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
        rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
      rw [hsplit_sum]
      rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
      · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card =
            (Finset.univ.filter fun i : Fin k₁ => b₁ i e₁ ≠ 0).card := by
          congr 1; ext i; simp [B, hglue_on_1 _ _ _ e₁ hne1]
        have h2c : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card =
            if b₁_all e₁ ≠ 0 then 1 else 0 := by
          by_cases hne : b₁_all e₁ ≠ 0
          · rw [if_pos hne]
            have hset : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩) ≠ 0) = {j₀} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, B]
              by_cases hj : j = j₀
              · subst hj; simp [hglue_on_1 _ _ _ e₁ hne1, hne]
              · simp [hj, hglue_on_1 _ _ _ e₁ hne1]
            rw [hset]; simp
          · rw [if_neg hne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _; dsimp only [B]; split_ifs <;> simp [hglue_on_1 _ _ _ e₁ hne1, hne]
        have hle1 : (Finset.univ.filter fun i : Fin k₁ => b₁ i e₁ ≠ 0).card ≤ 2 := by rw [← hnc_eq]; exact hb1_deg e₁
        have hiff := hsum_deg (fun i => b₁ i e₁) hle1
        rw [h1c, h2c]
        by_cases hne : b₁_all e₁ ≠ 0
        · rw [if_pos hne]; have := hiff.mp hne; omega
        · rw [if_neg hne]; omega
      · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [B, hglue_on_2 _ _ _ e₂ hne2]
        have h2c : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
            (Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).card := by
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
          split_ifs with hj; subst hj; rw [hglue_on_2 _ _ _ e₂ hne2]; rw [hglue_on_2 _ _ _ e₂ hne2]
        rw [h1c, zero_add, h2c, ← hnc_eq]; exact hb2_deg e₂
      · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).card ≤ 1 := by
          have : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0) = Finset.univ.filter fun i => b₁ i e_ab₁ ≠ 0 := by
            ext i; simp [B, hglue_on_ab _ _ _ e h1 h2]
          rw [this, ← hnc_eq, ← hroot_ab]; exact hb1_root
        have h2c : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; dsimp only [B]; split_ifs <;> simp [hglue_on_ab _ _ _ e h1 h2]
        omega
    · -- Root edge e₀ = e_ab has count ≤ 1!
      have h1 : e₀.val.1 = ι₁ a₁ := by rw [← he01_1, hroot_ab]
      have h2 : e₀.val.2 = ι₁ v₁ := by rw [← he01_2, hroot_ab]
      have hsub : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s e₀ ≠ 0) ⊆ {Sum.inl i₁} := by
        rintro (i | j) hs
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, hglue_on_ab _ _ _ e₀ h1 h2] at hs
          simp [hi1_uniq i hs]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hs
          split_ifs at hs <;> simp [hglue_on_ab _ _ _ e₀ h1 h2] at hs
      exact le_trans (Finset.card_le_card hsub) (by simp)
  · -- e₀₁ ≠ e_ab₁! So e₀ = emb₁ ⟨e₀₁, hroot_ab⟩!
    have he0_emb : emb₁ ⟨e₀₁, hroot_ab⟩ = e₀ := Subtype.ext (Prod.ext he01_1 he01_2)
    -- Split into Case B (G.Adj a b) and Case C (¬ G.Adj a b)!
    by_cases hadj_ab : G.Adj (ι₁ a₁) (ι₁ v₁)
    · -- CASE B: e₀₁ ≠ e_ab₁ ∧ G.Adj a b!
      -- Check whether count₁(e_ab₁) = 1 or = 2!
      by_cases hex2 : ∃ i₂ : Fin k₁, i₂ ≠ i₁ ∧ b₁ i₂ e_ab₁ ≠ 0
      · -- Subcase B2: count₁(e_ab₁) = 2 (i₁ ≠ i₂)! Modify ONLY B (inl i₁) to use b₂_all and 0 on e_ab!
        obtain ⟨i₂, hi2_ne1, hi2_ne⟩ := hex2
        have hi2_one : b₁ i₂ e_ab₁ = 1 := (hz2_ne _).mp hi2_ne
        have hi12_other : ∀ i : Fin k₁, i ≠ i₁ → i ≠ i₂ → b₁ i e_ab₁ = 0 := by
          intro i h1 h2; by_contra hne
          have hsub : ({i, i₁, i₂} : Finset (Fin k₁)) ⊆ Finset.univ.filter fun u => b₁ u e_ab₁ ≠ 0 := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair hi2_ne1.symm] at hc
          have hle := hb1_deg e_ab₁; rw [hnc_eq] at hle; omega
        let B : Fin k₁ ⊕ Fin k₂ → Edge G → ZMod 2 := fun s => match s with
          | Sum.inl i => if i = i₁ then glueVec (b₁ i₁) b₂_all 0 else glueVec (b₁ i) (fun _ => 0) (b₁ i e_ab₁)
          | Sum.inr j => glueVec (fun _ => 0) (b₂ j) (b₂ j e_ab₂)
        refine hpack B ?_ ?_ ?_ ?_
        · rintro (i | j)
          · dsimp only [B]; split_ifs with hi
            · exact hglue_isFlow (b₁ i₁) b₂_all 0 (hb1_flow i₁) hb2_all_flow (by rw [if_pos hadj_ab, hi1_one, hb2_all_ab]; decide)
            · exact hglue_isFlow (b₁ i) (fun _ => 0) (b₁ i e_ab₁) (hb1_flow i) (fun _ => by simp) (by rw [if_pos hadj_ab, add_zero])
          · exact hglue_isFlow (fun _ => 0) (b₂ j) (b₂ j e_ab₂) (fun _ => by simp) (hb2_flow j) (by rw [if_pos hadj_ab, zero_add])
        · intro x hx
          obtain ⟨x₁, x₂, hx1f, hx2f, hx1_eq, hx2_eq, hxab_eq, _⟩ := hdecomp_flow x hx
          obtain ⟨c₁, hc1, hc1_uniq⟩ := hb1_basis x₁ hx1f
          obtain ⟨c₂, hc2, hc2_uniq⟩ := hb2_basis x₂ hx2f
          let c : Fin k₁ ⊕ Fin k₂ → ZMod 2 := fun s => match s with
            | Sum.inl i => c₁ i
            | Sum.inr j => c₂ j + c₁ i₁
          refine ⟨c, fun e => ?_, fun c' hc' => ?_⟩
          · rw [Fintype.sum_sum_type]
            rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
            · rw [← hx1_eq e₁ hne1, hc1 e₁]
              have hS1 : (∑ i : Fin k₁, c₁ i * B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩)) = ∑ i : Fin k₁, c₁ i * b₁ i e₁ :=
                Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with hi; subst hi; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
              have hS2 : (∑ j : Fin k₂, (c₂ j + c₁ i₁) * B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩)) = 0 :=
                Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ e₁ hne1, mul_zero]
              rw [hS1, hS2, add_zero]
            · rw [← hx2_eq e₂ hne2, hc2 e₂]
              have hS1 : (∑ i : Fin k₁, c₁ i * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) = c₁ i₁ * b₂_all e₂ := by
                rw [Finset.sum_eq_single i₁ (fun i _ hi => by dsimp only [B]; rw [if_neg hi, hglue_on_2 _ _ _ e₂ hne2, mul_zero])
                  (fun h => absurd (Finset.mem_univ _) h)]
                dsimp only [B]; rw [if_pos rfl, hglue_on_2 _ _ _ e₂ hne2]
              have hS2 : (∑ j : Fin k₂, (c₂ j + c₁ i₁) * B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩)) =
                  (∑ j : Fin k₂, c₂ j * b₂ j e₂) + c₁ i₁ * b₂_all e₂ := by
                simp_rw [B, hglue_on_2 _ _ _ e₂ hne2, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
              rw [hS1, hS2, add_comm (c₁ i₁ * b₂_all e₂), add_assoc, CharTwo.add_self_eq_zero, add_zero]
            · rw [← hxab_eq e h1 h2, hc1 e_ab₁, hc2 e_ab₂]
              have h1s : (∑ i : Fin k₁, c₁ i * b₁ i e_ab₁) = c₁ i₁ + c₁ i₂ := by
                have hpair : (∑ i : Fin k₁, c₁ i * b₁ i e_ab₁) = ∑ i ∈ ({i₁, i₂} : Finset (Fin k₁)), c₁ i * b₁ i e_ab₁ :=
                  (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                    rw [hi12_other i hi.1 hi.2, mul_zero]).symm
                rw [hpair, Finset.sum_pair hi2_ne1.symm, hi1_one, hi2_one, mul_one, mul_one]
              have h2s : (∑ j : Fin k₂, c₂ j * b₂ j e_ab₂) = c₂ j₀ := by
                rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
              have hS1 : (∑ i : Fin k₁, c₁ i * B (Sum.inl i) e) = c₁ i₂ := by
                rw [Finset.sum_eq_single i₂ (fun i _ hi => by
                  dsimp only [B]; by_cases h1i : i = i₁
                  · rw [if_pos h1i, hglue_on_ab _ _ _ e h1 h2, mul_zero]
                  · rw [if_neg h1i, hglue_on_ab _ _ _ e h1 h2, hi12_other i h1i hi, mul_zero])
                  (fun h => absurd (Finset.mem_univ _) h)]
                dsimp only [B]; rw [if_neg hi2_ne1, hglue_on_ab _ _ _ e h1 h2, hi2_one, mul_one]
              have hS2 : (∑ j : Fin k₂, (c₂ j + c₁ i₁) * B (Sum.inr j) e) = c₂ j₀ + c₁ i₁ := by
                rw [Finset.sum_eq_single j₀ (fun j _ hj => by dsimp only [B]; rw [hglue_on_ab _ _ _ e h1 h2, hj0_other j hj, mul_zero])
                  (fun h => absurd (Finset.mem_univ _) h)]
                dsimp only [B]; rw [hglue_on_ab _ _ _ e h1 h2, hj0_one, mul_one]
              rw [h1s, h2s, hS1, hS2]; ring
          · -- Uniqueness in Subcase B2!
            have hc1'_eq : (fun i => c' (Sum.inl i)) = c₁ := hc1_uniq _ fun e₁ => by
              by_cases hne1 : e₁ = e_ab₁
              · subst hne1
                have hdiff_flow : IsFlow (fun f : Edge G₁ => x₁ f + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f) := by
                  intro v
                  have h1 := hx1f v
                  have h2 : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) = 0 := by
                    have hsw : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) =
                        ∑ i : Fin k₁, c' (Sum.inl i) * ∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then b₁ i e else 0 := by
                      trans (∑ e : Edge G₁, ∑ i : Fin k₁, if v = e.val.1 ∨ v = e.val.2 then c' (Sum.inl i) * b₁ i e else 0)
                      · congr 1; ext e; split_ifs <;> simp
                      · rw [Finset.sum_comm]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext e; split_ifs <;> ring
                    rw [hsw]; exact Finset.sum_eq_zero fun i _ => by rw [hb1_flow i v, mul_zero]
                  have hadd : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then x₁ e + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) =
                      (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then x₁ e else 0) +
                      (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) := by
                    rw [← Finset.sum_add_distrib]; congr 1; ext e; split_ifs <;> ring
                  rw [hadd, h1, h2, add_zero]
                have hda := hdiff_flow a₁
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₁), if_pos (Or.inl rfl)] at hda
                have hz_other : (∑ f ∈ Finset.univ.erase e_ab₁, if a₁ = f.val.1 ∨ a₁ = f.val.2 then x₁ f + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f else 0) = 0 :=
                  Finset.sum_eq_zero fun f hf => by
                    have hne := (Finset.mem_erase.mp hf).1
                    have hfeq := hc' (emb₁ ⟨f, hne⟩); rw [Fintype.sum_sum_type] at hfeq
                    have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₁ ⟨f, hne⟩)) = ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f :=
                      Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with hi; subst hi; rw [hglue_on_1 _ _ _ f hne]; rw [hglue_on_1 _ _ _ f hne]
                    have hS2 : (∑ j : Fin k₂, c' (Sum.inr j) * B (Sum.inr j) (emb₁ ⟨f, hne⟩)) = 0 :=
                      Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ f hne, mul_zero]
                    rw [hS1, hS2, add_zero, ← hx1_eq f hne] at hfeq
                    rw [hfeq, CharTwo.add_self_eq_zero, ite_self]
                rw [hz_other, add_zero] at hda
                exact eq_of_sub_eq_zero (by rw [CharTwo.sub_eq_add]; exact hda)
              · have hfeq := hc' (emb₁ ⟨e₁, hne1⟩); rw [Fintype.sum_sum_type] at hfeq
                have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩)) = ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e₁ :=
                  Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with hi; subst hi; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
                have hS2 : (∑ j : Fin k₂, c' (Sum.inr j) * B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩)) = 0 :=
                  Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ e₁ hne1, mul_zero]
                rw [hS1, hS2, add_zero, ← hx1_eq e₁ hne1] at hfeq; exact hfeq
            have hc2'_eq : (fun j => c' (Sum.inr j) + c₁ i₁) = c₂ := hc2_uniq _ fun e₂ => by
              by_cases hne2 : e₂ = e_ab₂
              · subst hne2
                have hfeq := hc' ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj_ab⟩
                rw [Fintype.sum_sum_type] at hfeq
                have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj_ab⟩) = c₁ i₂ := by
                  rw [Finset.sum_eq_single i₂ (fun i _ hi => by
                    dsimp only [B]; by_cases h1i : i = i₁
                    · rw [if_pos h1i, hglue_on_ab _ _ _ _ rfl rfl, mul_zero]
                    · rw [if_neg h1i, hglue_on_ab _ _ _ _ rfl rfl, hi12_other i h1i hi, mul_zero])
                    (fun h => absurd (Finset.mem_univ _) h)]
                  dsimp only [B]; rw [if_neg hi2_ne1, hglue_on_ab _ _ _ _ rfl rfl, hi2_one, mul_one, congr_fun hc1'_eq i₂]
                have hS2 : (∑ j : Fin k₂, c' (Sum.inr j) * B (Sum.inr j) ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj_ab⟩) = c' (Sum.inr j₀) := by
                  rw [Finset.sum_eq_single j₀ (fun j _ hj => by dsimp only [B]; rw [hglue_on_ab _ _ _ _ rfl rfl, hj0_other j hj, mul_zero])
                    (fun h => absurd (Finset.mem_univ _) h)]
                  dsimp only [B]; rw [hglue_on_ab _ _ _ _ rfl rfl, hj0_one, mul_one]
                rw [hS1, hS2, ← hxab_eq _ rfl rfl] at hfeq
                have hx1ab : x₁ e_ab₁ = c₁ i₁ + c₁ i₂ := by
                  rw [hc1 e_ab₁]
                  have hpair : (∑ i : Fin k₁, c₁ i * b₁ i e_ab₁) = ∑ i ∈ ({i₁, i₂} : Finset (Fin k₁)), c₁ i * b₁ i e_ab₁ :=
                    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; rw [hi12_other i hi.1 hi.2, mul_zero]).symm
                  rw [hpair, Finset.sum_pair hi2_ne1.symm, hi1_one, hi2_one, mul_one, mul_one]
                have hsum_r : (∑ j : Fin k₂, (c' (Sum.inr j) + c₁ i₁) * b₂ j e_ab₂) = c' (Sum.inr j₀) + c₁ i₁ := by
                  rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
                rw [hx1ab] at hfeq; rw [hsum_r]
                exact eq_of_sub_eq_zero (by
                  rw [CharTwo.sub_eq_add]
                  calc x₂ e_ab₂ + (c' (Sum.inr j₀) + c₁ i₁)
                      = x₂ e_ab₂ + (c' (Sum.inr j₀) + c₁ i₁) + 0 := by ring
                    _ = x₂ e_ab₂ + (c' (Sum.inr j₀) + c₁ i₁) + (c₁ i₂ + c₁ i₂) := by rw [CharTwo.add_self_eq_zero]
                    _ = (c₁ i₁ + c₁ i₂ + x₂ e_ab₂) + (c₁ i₂ + c' (Sum.inr j₀)) := by ring
                    _ = 0 := by rw [hfeq, CharTwo.add_self_eq_zero])
              · have hfeq := hc' (emb₂ ⟨e₂, hne2⟩); rw [Fintype.sum_sum_type] at hfeq
                have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) = c₁ i₁ * b₂_all e₂ := by
                  rw [Finset.sum_eq_single i₁ (fun i _ hi => by dsimp only [B]; rw [if_neg hi, hglue_on_2 _ _ _ e₂ hne2, mul_zero])
                    (fun h => absurd (Finset.mem_univ _) h)]
                  dsimp only [B]; rw [if_pos rfl, hglue_on_2 _ _ _ e₂ hne2, congr_fun hc1'_eq i₁]
                have hS2 : (∑ j : Fin k₂, c' (Sum.inr j) * B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩)) = ∑ j : Fin k₂, c' (Sum.inr j) * b₂ j e₂ :=
                  Finset.sum_congr rfl fun j _ => by dsimp only [B]; rw [hglue_on_2 _ _ _ e₂ hne2]
                rw [hS1, hS2, ← hx2_eq e₂ hne2] at hfeq
                rw [hfeq]; simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
            funext s; cases s with
            | inl i => exact congr_fun hc1'_eq i
            | inr j =>
              have := congr_fun hc2'_eq j
              dsimp only [c]; rw [← this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · -- Degree ≤ 2 in Subcase B2!
          intro e
          have hsplit_sum : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s e ≠ 0).card =
              (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).card +
              (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).card := by
            have hun : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s e ≠ 0) =
                (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).map ⟨Sum.inr, Sum.inr_injective⟩ := by
              ext s; cases s <;> simp
            rw [hun, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
            rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
          rw [hsplit_sum]
          rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
          · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card =
                (Finset.univ.filter fun i : Fin k₁ => b₁ i e₁ ≠ 0).card := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
              split_ifs with hi; subst hi; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
            have h2c : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; simp [B, hglue_on_1 _ _ _ e₁ hne1]
            rw [h1c, h2c, add_zero, ← hnc_eq]; exact hb1_deg e₁
          · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
                if b₂_all e₂ ≠ 0 then 1 else 0 := by
              by_cases hne : b₂_all e₂ ≠ 0
              · rw [if_pos hne]
                have hset : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) ≠ 0) = {i₁} := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, B]
                  by_cases hi : i = i₁; subst hi; simp [hglue_on_2 _ _ _ e₂ hne2, hne]; simp [hi, hglue_on_2 _ _ _ e₂ hne2]
                rw [hset]; simp
              · rw [if_neg hne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro i _; dsimp only [B]; split_ifs <;> simp [hglue_on_2 _ _ _ e₂ hne2, hne]
            have h2c : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
                (Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).card := by
              congr 1; ext j; simp [B, hglue_on_2 _ _ _ e₂ hne2]
            have hle2 : (Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).card ≤ 2 := by rw [← hnc_eq]; exact hb2_deg e₂
            have hiff := hsum_deg (fun j => b₂ j e₂) hle2
            rw [h1c, h2c]
            by_cases hne : b₂_all e₂ ≠ 0
            · rw [if_pos hne]; have := hiff.mp hne; omega
            · rw [if_neg hne]; omega
          · have h1sub : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0) ⊆ {i₂} := by
              intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hi
              by_cases h1i : i = i₁
              · rw [if_pos h1i, hglue_on_ab _ _ _ e h1 h2] at hi; exact absurd rfl hi
              · rw [if_neg h1i, hglue_on_ab _ _ _ e h1 h2] at hi
                by_contra h2i; exact hi (hi12_other i h1i (by simpa using h2i))
            have h2sub : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0) ⊆ {j₀} := by
              intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, hglue_on_ab _ _ _ e h1 h2] at hj
              simp [hj0_uniq j hj]
            have hc1 : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).card ≤ 1 :=
              le_trans (Finset.card_le_card h1sub) (by simp)
            have hc2 : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).card ≤ 1 :=
              le_trans (Finset.card_le_card h2sub) (by simp)
            omega
        · -- Root e₀ = emb₁ ⟨e₀₁, hroot_ab⟩ has count ≤ 1!
          rw [← he0_emb]
          have hsub : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s (emb₁ ⟨e₀₁, hroot_ab⟩) ≠ 0) =
              (Finset.univ.filter fun i : Fin k₁ => b₁ i e₀₁ ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ := by
            ext s; cases s with
            | inl i =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, B]
              split_ifs with hi; subst hi; rw [hglue_on_1 _ _ _ e₀₁ hroot_ab]; rw [hglue_on_1 _ _ _ e₀₁ hroot_ab]
            | inr j => simp [B, hglue_on_1 _ _ _ e₀₁ hroot_ab]
          rw [hsub, Finset.card_map, ← hnc_eq]; exact hb1_root
      · -- Subcase B1: count₁(e_ab₁) = 1 (unmodified disjoint sum v₁ ⊕ v₂)!
        push Not at hex2
        have hi1_other : ∀ i : Fin k₁, i ≠ i₁ → b₁ i e_ab₁ = 0 := hex2
        let B : Fin k₁ ⊕ Fin k₂ → Edge G → ZMod 2 := fun s => match s with
          | Sum.inl i => glueVec (b₁ i) (fun _ => 0) (b₁ i e_ab₁)
          | Sum.inr j => glueVec (fun _ => 0) (b₂ j) (b₂ j e_ab₂)
        refine hpack B ?_ ?_ ?_ ?_
        · rintro (i | j)
          · exact hglue_isFlow (b₁ i) (fun _ => 0) (b₁ i e_ab₁) (hb1_flow i) (fun _ => by simp) (by rw [if_pos hadj_ab, add_zero])
          · exact hglue_isFlow (fun _ => 0) (b₂ j) (b₂ j e_ab₂) (fun _ => by simp) (hb2_flow j) (by rw [if_pos hadj_ab, zero_add])
        · intro x hx
          obtain ⟨x₁, x₂, hx1f, hx2f, hx1_eq, hx2_eq, hxab_eq, _⟩ := hdecomp_flow x hx
          obtain ⟨c₁, hc1, hc1_uniq⟩ := hb1_basis x₁ hx1f
          obtain ⟨c₂, hc2, hc2_uniq⟩ := hb2_basis x₂ hx2f
          let c : Fin k₁ ⊕ Fin k₂ → ZMod 2 := fun s => match s with | Sum.inl i => c₁ i | Sum.inr j => c₂ j
          refine ⟨c, fun e => ?_, fun c' hc' => ?_⟩
          · rw [Fintype.sum_sum_type]
            rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
            · rw [← hx1_eq e₁ hne1, hc1 e₁]
              simp_rw [B, hglue_on_1 _ _ _ e₁ hne1, mul_zero, Finset.sum_const_zero, add_zero]; rfl
            · rw [← hx2_eq e₂ hne2, hc2 e₂]
              simp_rw [B, hglue_on_2 _ _ _ e₂ hne2, mul_zero, Finset.sum_const_zero, zero_add]; rfl
            · rw [← hxab_eq e h1 h2, hc1 e_ab₁, hc2 e_ab₂]
              simp_rw [B, hglue_on_ab _ _ _ e h1 h2]; rfl
          · have hc1'_eq : (fun i => c' (Sum.inl i)) = c₁ := hc1_uniq _ fun e₁ => by
              by_cases hne1 : e₁ = e_ab₁
              · subst hne1
                have hdiff_flow : IsFlow (fun f : Edge G₁ => x₁ f + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f) := by
                  intro v; have h1 := hx1f v
                  have h2 : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) = 0 := by
                    have hsw : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) =
                        ∑ i : Fin k₁, c' (Sum.inl i) * ∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then b₁ i e else 0 := by
                      trans (∑ e : Edge G₁, ∑ i : Fin k₁, if v = e.val.1 ∨ v = e.val.2 then c' (Sum.inl i) * b₁ i e else 0)
                      · congr 1; ext e; split_ifs <;> simp
                      · rw [Finset.sum_comm]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext e; split_ifs <;> ring
                    rw [hsw]; exact Finset.sum_eq_zero fun i _ => by rw [hb1_flow i v, mul_zero]
                  have hadd : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then x₁ e + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) =
                      (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then x₁ e else 0) +
                      (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) := by
                    rw [← Finset.sum_add_distrib]; congr 1; ext e; split_ifs <;> ring
                  rw [hadd, h1, h2, add_zero]
                have hda := hdiff_flow a₁
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₁), if_pos (Or.inl rfl)] at hda
                have hz_other : (∑ f ∈ Finset.univ.erase e_ab₁, if a₁ = f.val.1 ∨ a₁ = f.val.2 then x₁ f + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f else 0) = 0 :=
                  Finset.sum_eq_zero fun f hf => by
                    have hne := (Finset.mem_erase.mp hf).1
                    have hfeq := hc' (emb₁ ⟨f, hne⟩); rw [Fintype.sum_sum_type] at hfeq
                    simp_rw [B, hglue_on_1 _ _ _ f hne, mul_zero, Finset.sum_const_zero, add_zero] at hfeq
                    rw [← hx1_eq f hne] at hfeq; rw [hfeq, CharTwo.add_self_eq_zero, ite_self]
                rw [hz_other, add_zero] at hda; exact eq_of_sub_eq_zero (by rw [CharTwo.sub_eq_add]; exact hda)
              · have hfeq := hc' (emb₁ ⟨e₁, hne1⟩); rw [Fintype.sum_sum_type] at hfeq
                simp_rw [B, hglue_on_1 _ _ _ e₁ hne1, mul_zero, Finset.sum_const_zero, add_zero] at hfeq
                rwa [← hx1_eq e₁ hne1] at hfeq
            have hc2'_eq : (fun j => c' (Sum.inr j)) = c₂ := hc2_uniq _ fun e₂ => by
              by_cases hne2 : e₂ = e_ab₂
              · subst hne2
                let eab : Edge G := ⟨(ι₁ a₁, ι₁ v₁), ι₁.lt_iff_lt.mpr ha1b1, hadj_ab⟩
                have hfeq := hc' eab
                rw [Fintype.sum_sum_type] at hfeq
                simp_rw [B, hglue_on_ab _ _ _ eab rfl rfl] at hfeq
                rw [← hxab_eq eab rfl rfl, hc1 e_ab₁] at hfeq
                have h1eq : (∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e_ab₁) = ∑ i : Fin k₁, c₁ i * b₁ i e_ab₁ :=
                  Finset.sum_congr rfl fun i _ => by rw [congr_fun hc1'_eq i]
                rw [h1eq] at hfeq
                exact eq_of_sub_eq_zero (by
                  rw [CharTwo.sub_eq_add]
                  calc x₂ e_ab₂ + ∑ j, c' (Sum.inr j) * b₂ j e_ab₂
                      = x₂ e_ab₂ + (∑ j, c' (Sum.inr j) * b₂ j e_ab₂) + 0 := by ring
                    _ = x₂ e_ab₂ + (∑ j, c' (Sum.inr j) * b₂ j e_ab₂) +
                        ((∑ i, c₁ i * b₁ i e_ab₁) + ∑ i, c₁ i * b₁ i e_ab₁) := by rw [CharTwo.add_self_eq_zero]
                    _ = ((∑ i, c₁ i * b₁ i e_ab₁) + x₂ e_ab₂) + ((∑ i, c₁ i * b₁ i e_ab₁) + ∑ j, c' (Sum.inr j) * b₂ j e_ab₂) := by ring
                    _ = 0 := by rw [hfeq, CharTwo.add_self_eq_zero])
              · have hfeq := hc' (emb₂ ⟨e₂, hne2⟩); rw [Fintype.sum_sum_type] at hfeq
                simp_rw [B, hglue_on_2 _ _ _ e₂ hne2, mul_zero, Finset.sum_const_zero, zero_add] at hfeq
                rwa [← hx2_eq e₂ hne2] at hfeq
            funext s; cases s with | inl i => exact congr_fun hc1'_eq i | inr j => exact congr_fun hc2'_eq j
        · intro e
          have hsplit_sum : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s e ≠ 0).card =
              (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).card +
              (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).card := by
            have hun : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s e ≠ 0) =
                (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).map ⟨Sum.inr, Sum.inr_injective⟩ := by
              ext s; cases s <;> simp
            rw [hun, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
            rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
          rw [hsplit_sum]
          rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
          · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card =
                (Finset.univ.filter fun i : Fin k₁ => b₁ i e₁ ≠ 0).card := by congr 1; ext i; simp [B, hglue_on_1 _ _ _ e₁ hne1]
            have h2c : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; simp [B, hglue_on_1 _ _ _ e₁ hne1]
            rw [h1c, h2c, add_zero, ← hnc_eq]; exact hb1_deg e₁
          · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [B, hglue_on_2 _ _ _ e₂ hne2]
            have h2c : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
                (Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).card := by congr 1; ext j; simp [B, hglue_on_2 _ _ _ e₂ hne2]
            rw [h1c, zero_add, h2c, ← hnc_eq]; exact hb2_deg e₂
          · have h1sub : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0) ⊆ {i₁} := by
              intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, hglue_on_ab _ _ _ e h1 h2] at hi
              by_contra hne; exact hi (hi1_other i (by simpa using hne))
            have h2sub : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0) ⊆ {j₀} := by
              intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, hglue_on_ab _ _ _ e h1 h2] at hj
              simp [hj0_uniq j hj]
            have hc1 : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).card ≤ 1 :=
              le_trans (Finset.card_le_card h1sub) (by simp)
            have hc2 : (Finset.univ.filter fun j : Fin k₂ => B (Sum.inr j) e ≠ 0).card ≤ 1 :=
              le_trans (Finset.card_le_card h2sub) (by simp)
            omega
        · rw [← he0_emb]
          have hsub : (Finset.univ.filter fun s : Fin k₁ ⊕ Fin k₂ => B s (emb₁ ⟨e₀₁, hroot_ab⟩) ≠ 0) =
              (Finset.univ.filter fun i : Fin k₁ => b₁ i e₀₁ ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ := by
            ext s; cases s with
            | inl i => simp [B, hglue_on_1 _ _ _ e₀₁ hroot_ab]
            | inr j => simp [B, hglue_on_1 _ _ _ e₀₁ hroot_ab]
          rw [hsub, Finset.card_map, ← hnc_eq]; exact hb1_root
    · -- CASE C: ¬ G.Adj (ι₁ a₁) (ι₁ v₁)! Basis indexed by Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀}!
      have hno_ab : ∀ e : Edge G, ¬ (e.val.1 = ι₁ a₁ ∧ e.val.2 = ι₁ v₁) := fun e ⟨h1, h2⟩ => hadj_ab (h1 ▸ h2 ▸ e.2.2)
      -- Split on whether ∃ i₂ ≠ i₁ with b₁ i₂ e_ab₁ ≠ 0!
      by_cases hex2 : ∃ i₂ : Fin k₁, i₂ ≠ i₁ ∧ b₁ i₂ e_ab₁ ≠ 0
      · -- Subcase C2: count₁(e_ab₁) = 2 -> inl i₁ gets (b₁ i₁, b₂ j₀), inl i₂ gets (b₁ i₂, b₂_all), inr j (j ≠ j₀) gets (0, b₂ j)!
        obtain ⟨i₂, hi2_ne1, hi2_ne⟩ := hex2
        have hi2_one : b₁ i₂ e_ab₁ = 1 := (hz2_ne _).mp hi2_ne
        have hi12_other : ∀ i : Fin k₁, i ≠ i₁ → i ≠ i₂ → b₁ i e_ab₁ = 0 := by
          intro i h1 h2; by_contra hne
          have hsub : ({i, i₁, i₂} : Finset (Fin k₁)) ⊆ Finset.univ.filter fun u => b₁ u e_ab₁ ≠ 0 := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair hi2_ne1.symm] at hc
          have hle := hb1_deg e_ab₁; rw [hnc_eq] at hle; omega
        let B : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} → Edge G → ZMod 2 := fun s => match s with
          | Sum.inl i =>
            if i = i₁ then glueVec (b₁ i₁) (b₂ j₀) 0
            else if i = i₂ then glueVec (b₁ i₂) b₂_all 0
            else glueVec (b₁ i) (fun _ => 0) 0
          | Sum.inr j => glueVec (fun _ => 0) (b₂ j.val) 0
        refine hpack B ?_ ?_ ?_ ?_
        · rintro (i | ⟨j, hj⟩)
          · dsimp only [B]; split_ifs with h1 h2
            · exact hglue_isFlow (b₁ i₁) (b₂ j₀) 0 (hb1_flow i₁) (hb2_flow j₀) (by rw [if_neg hadj_ab, hi1_one, hj0_one])
            · exact hglue_isFlow (b₁ i₂) b₂_all 0 (hb1_flow i₂) hb2_all_flow (by rw [if_neg hadj_ab, hi2_one, hb2_all_ab])
            · exact hglue_isFlow (b₁ i) (fun _ => 0) 0 (hb1_flow i) (fun _ => by simp) (by rw [if_neg hadj_ab, hi12_other i h1 h2])
          · exact hglue_isFlow (fun _ => 0) (b₂ j) 0 (fun _ => by simp) (hb2_flow j) (by rw [if_neg hadj_ab, hj0_other j hj])
        · intro x hx
          obtain ⟨x₁, x₂, hx1f, hx2f, hx1_eq, hx2_eq, _, hxab_eq⟩ := hdecomp_flow x hx
          obtain ⟨c₁, hc1, hc1_uniq⟩ := hb1_basis x₁ hx1f
          obtain ⟨c₂, hc2, hc2_uniq⟩ := hb2_basis x₂ hx2f
          have hpar : c₁ i₁ + c₁ i₂ = c₂ j₀ := by
            have h1 : x₁ e_ab₁ = c₁ i₁ + c₁ i₂ := by
              rw [hc1 e_ab₁]
              have hpair : (∑ i : Fin k₁, c₁ i * b₁ i e_ab₁) = ∑ i ∈ ({i₁, i₂} : Finset (Fin k₁)), c₁ i * b₁ i e_ab₁ :=
                (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; rw [hi12_other i hi.1 hi.2, mul_zero]).symm
              rw [hpair, Finset.sum_pair hi2_ne1.symm, hi1_one, hi2_one, mul_one, mul_one]
            have h2 : x₂ e_ab₂ = c₂ j₀ := by
              rw [hc2 e_ab₂, Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
            rw [← h1, ← h2, hxab_eq hadj_ab]
          let c : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} → ZMod 2 := fun s => match s with
            | Sum.inl i => c₁ i
            | Sum.inr j => c₂ j.val + c₁ i₂
          refine ⟨c, fun e => ?_, fun c' hc' => ?_⟩
          · rw [Fintype.sum_sum_type]
            rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
            · rw [← hx1_eq e₁ hne1, hc1 e₁]
              have hS1 : (∑ i : Fin k₁, c₁ i * B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩)) = ∑ i : Fin k₁, c₁ i * b₁ i e₁ :=
                Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with h1 h2; subst h1; rw [hglue_on_1 _ _ _ e₁ hne1]; subst h2; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
              have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, (c₂ j.val + c₁ i₂) * B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩)) = 0 :=
                Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ e₁ hne1, mul_zero]
              rw [hS1, hS2, add_zero]
            · rw [← hx2_eq e₂ hne2, hc2 e₂]
              have hS1 : (∑ i : Fin k₁, c₁ i * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) = c₁ i₁ * b₂ j₀ e₂ + c₁ i₂ * b₂_all e₂ := by
                have hpair : (∑ i : Fin k₁, c₁ i * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) =
                    ∑ i ∈ ({i₁, i₂} : Finset (Fin k₁)), c₁ i * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) :=
                  (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                    dsimp only [B]; rw [if_neg hi.1, if_neg hi.2, hglue_on_2 _ _ _ e₂ hne2, mul_zero]).symm
                rw [hpair, Finset.sum_pair hi2_ne1.symm]
                dsimp only [B]; rw [if_pos rfl, if_neg hi2_ne1, if_pos rfl, hglue_on_2 _ _ _ e₂ hne2, hglue_on_2 _ _ _ e₂ hne2]
              have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, (c₂ j.val + c₁ i₂) * B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩)) =
                  ∑ j ∈ Finset.univ.erase j₀, (c₂ j + c₁ i₂) * b₂ j e₂ :=
                Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
                  (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
                  (fun j _ => by dsimp only [B]; rw [hglue_on_2 _ _ _ e₂ hne2])
              have hb2_split : b₂_all e₂ = b₂ j₀ e₂ + ∑ j ∈ Finset.univ.erase j₀, b₂ j e₂ :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
              rw [hS1, hS2, hb2_split, ← Finset.add_sum_erase _ (fun j => c₂ j * b₂ j e₂) (Finset.mem_univ j₀), ← hpar]
              simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hdup : c₁ i₂ * (∑ x ∈ Finset.univ.erase j₀, b₂ x e₂) + c₁ i₂ * (∑ x ∈ Finset.univ.erase j₀, b₂ x e₂) = 0 :=
                CharTwo.add_self_eq_zero _
              calc c₁ i₁ * b₂ j₀ e₂ + c₁ i₂ * b₂ j₀ e₂ + ∑ x ∈ Finset.univ.erase j₀, c₂ x * b₂ x e₂
                  = c₁ i₁ * b₂ j₀ e₂ + c₁ i₂ * b₂ j₀ e₂ + (∑ x ∈ Finset.univ.erase j₀, c₂ x * b₂ x e₂) + 0 := by ring
                _ = c₁ i₁ * b₂ j₀ e₂ + c₁ i₂ * b₂ j₀ e₂ + (∑ x ∈ Finset.univ.erase j₀, c₂ x * b₂ x e₂) +
                    (c₁ i₂ * (∑ x ∈ Finset.univ.erase j₀, b₂ x e₂) + c₁ i₂ * (∑ x ∈ Finset.univ.erase j₀, b₂ x e₂)) := by rw [hdup]
                _ = c₁ i₁ * b₂ j₀ e₂ + c₁ i₂ * (b₂ j₀ e₂ + ∑ x ∈ Finset.univ.erase j₀, b₂ x e₂) +
                    ((∑ x ∈ Finset.univ.erase j₀, c₂ x * b₂ x e₂) + c₁ i₂ * ∑ x ∈ Finset.univ.erase j₀, b₂ x e₂) := by ring
            · exact absurd ⟨h1, h2⟩ (hno_ab e)
          · -- Uniqueness in Subcase C2!
            have hc1'_eq : (fun i => c' (Sum.inl i)) = c₁ := hc1_uniq _ fun e₁ => by
              by_cases hne1 : e₁ = e_ab₁
              · subst hne1
                have hdiff_flow : IsFlow (fun f : Edge G₁ => x₁ f + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f) := by
                  intro v; have h1 := hx1f v
                  have h2 : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) = 0 := by
                    have hsw : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) =
                        ∑ i : Fin k₁, c' (Sum.inl i) * ∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then b₁ i e else 0 := by
                      trans (∑ e : Edge G₁, ∑ i : Fin k₁, if v = e.val.1 ∨ v = e.val.2 then c' (Sum.inl i) * b₁ i e else 0)
                      · congr 1; ext e; split_ifs <;> simp
                      · rw [Finset.sum_comm]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext e; split_ifs <;> ring
                    rw [hsw]; exact Finset.sum_eq_zero fun i _ => by rw [hb1_flow i v, mul_zero]
                  have hadd : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then x₁ e + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) =
                      (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then x₁ e else 0) +
                      (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) := by
                    rw [← Finset.sum_add_distrib]; congr 1; ext e; split_ifs <;> ring
                  rw [hadd, h1, h2, add_zero]
                have hda := hdiff_flow a₁
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₁), if_pos (Or.inl rfl)] at hda
                have hz_other : (∑ f ∈ Finset.univ.erase e_ab₁, if a₁ = f.val.1 ∨ a₁ = f.val.2 then x₁ f + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f else 0) = 0 :=
                  Finset.sum_eq_zero fun f hf => by
                    have hne := (Finset.mem_erase.mp hf).1
                    have hfeq := hc' (emb₁ ⟨f, hne⟩); rw [Fintype.sum_sum_type] at hfeq
                    have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₁ ⟨f, hne⟩)) = ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f :=
                      Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with h1 h2; subst h1; rw [hglue_on_1 _ _ _ f hne]; subst h2; rw [hglue_on_1 _ _ _ f hne]; rw [hglue_on_1 _ _ _ f hne]
                    have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, c' (Sum.inr j) * B (Sum.inr j) (emb₁ ⟨f, hne⟩)) = 0 :=
                      Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ f hne, mul_zero]
                    rw [hS1, hS2, add_zero, ← hx1_eq f hne] at hfeq; rw [hfeq, CharTwo.add_self_eq_zero, ite_self]
                rw [hz_other, add_zero] at hda; exact eq_of_sub_eq_zero (by rw [CharTwo.sub_eq_add]; exact hda)
              · have hfeq := hc' (emb₁ ⟨e₁, hne1⟩); rw [Fintype.sum_sum_type] at hfeq
                have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩)) = ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e₁ :=
                  Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with h1 h2; subst h1; rw [hglue_on_1 _ _ _ e₁ hne1]; subst h2; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
                have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, c' (Sum.inr j) * B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩)) = 0 :=
                  Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ e₁ hne1, mul_zero]
                rw [hS1, hS2, add_zero, ← hx1_eq e₁ hne1] at hfeq; exact hfeq
            let d₂ : Fin k₂ → ZMod 2 := fun j => if hj : j = j₀ then c₁ i₁ + c₁ i₂ else c' (Sum.inr ⟨j, hj⟩) + c₁ i₂
            have hd2_eq : d₂ = c₂ := hc2_uniq d₂ fun e₂ => by
              by_cases hne2 : e₂ = e_ab₂
              · subst hne2
                rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
                dsimp only [d₂]; rw [dif_pos rfl, hpar, hc2 e_ab₂,
                  Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
              · have hfeq := hc' (emb₂ ⟨e₂, hne2⟩); rw [Fintype.sum_sum_type] at hfeq
                have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) = c₁ i₁ * b₂ j₀ e₂ + c₁ i₂ * b₂_all e₂ := by
                  have hpair : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) =
                      ∑ i ∈ ({i₁, i₂} : Finset (Fin k₁)), c' (Sum.inl i) * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) :=
                    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                      dsimp only [B]; rw [if_neg hi.1, if_neg hi.2, hglue_on_2 _ _ _ e₂ hne2, mul_zero]).symm
                  rw [hpair, Finset.sum_pair hi2_ne1.symm]
                  dsimp only [B]; rw [if_pos rfl, if_neg hi2_ne1, if_pos rfl, hglue_on_2 _ _ _ e₂ hne2, hglue_on_2 _ _ _ e₂ hne2,
                    congr_fun hc1'_eq i₁, congr_fun hc1'_eq i₂]
                have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, c' (Sum.inr j) * B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩)) =
                    ∑ j ∈ Finset.univ.erase j₀, (if hj : j = j₀ then 0 else c' (Sum.inr ⟨j, hj⟩)) * b₂ j e₂ :=
                  Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
                    (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
                    (fun j _ => by dsimp only [B]; rw [dif_neg j.2, hglue_on_2 _ _ _ e₂ hne2])
                rw [hS1, hS2, ← hx2_eq e₂ hne2] at hfeq
                rw [hfeq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
                have hb2_split : b₂_all e₂ = b₂ j₀ e₂ + ∑ j ∈ Finset.univ.erase j₀, b₂ j e₂ :=
                  (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
                have hd2_er : (∑ j ∈ Finset.univ.erase j₀, d₂ j * b₂ j e₂) =
                    (∑ j ∈ Finset.univ.erase j₀, (if hj : j = j₀ then 0 else c' (Sum.inr ⟨j, hj⟩)) * b₂ j e₂) +
                    c₁ i₂ * ∑ j ∈ Finset.univ.erase j₀, b₂ j e₂ := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j hj => by
                    have hne := (Finset.mem_erase.mp hj).1; dsimp only [d₂]; rw [dif_neg hne, dif_neg hne]; ring
                rw [hd2_er, hb2_split]; dsimp only [d₂]; rw [dif_pos rfl]; ring
            funext s; cases s with
            | inl i => exact congr_fun hc1'_eq i
            | inr j =>
              have := congr_fun hd2_eq j.val; dsimp only [d₂] at this; rw [dif_neg j.2] at this
              dsimp only [c]; rw [← this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · -- Degree ≤ 2 in Subcase C2!
          intro e
          have hsplit_sum : (Finset.univ.filter fun s : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} => B s e ≠ 0).card =
              (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).card +
              (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) e ≠ 0).card := by
            have hun : (Finset.univ.filter fun s : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} => B s e ≠ 0) =
                (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) e ≠ 0).map ⟨Sum.inr, Sum.inr_injective⟩ := by
              ext s; cases s <;> simp
            rw [hun, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
            rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
          rw [hsplit_sum]
          rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
          · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card =
                (Finset.univ.filter fun i : Fin k₁ => b₁ i e₁ ≠ 0).card := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
              split_ifs with h1 h2; subst h1; rw [hglue_on_1 _ _ _ e₁ hne1]; subst h2; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
            have h2c : (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; simp [B, hglue_on_1 _ _ _ e₁ hne1]
            rw [h1c, h2c, add_zero, ← hnc_eq]; exact hb1_deg e₁
          · -- On emb₂ e₂: inl i₁ gives b₂ j₀ e₂, inl i₂ gives b₂_all e₂, inr j (j ≠ j₀) gives b₂ j e₂!
            have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
                (if b₂ j₀ e₂ ≠ 0 then 1 else 0) + (if b₂_all e₂ ≠ 0 then 1 else 0) := by
              have hset : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) ≠ 0) =
                  (if b₂ j₀ e₂ ≠ 0 then {i₁} else ∅) ∪ (if b₂_all e₂ ≠ 0 then {i₂} else ∅) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B]
                by_cases h1 : i = i₁
                · subst h1; by_cases hj : b₂ j₀ e₂ ≠ 0 <;> by_cases ha : b₂_all e₂ ≠ 0 <;> simp [hj, ha, hi2_ne1.symm, hglue_on_2 _ _ _ e₂ hne2]
                · by_cases h2 : i = i₂
                  · subst h2; by_cases hj : b₂ j₀ e₂ ≠ 0 <;> by_cases ha : b₂_all e₂ ≠ 0 <;> simp [hj, ha, h1, hglue_on_2 _ _ _ e₂ hne2]
                  · by_cases hj : b₂ j₀ e₂ ≠ 0 <;> by_cases ha : b₂_all e₂ ≠ 0 <;> simp [hj, ha, h1, h2, hglue_on_2 _ _ _ e₂ hne2]
              rw [hset, Finset.card_union_of_disjoint]
              · split_ifs <;> simp
              · rw [Finset.disjoint_left]; intro i ha hb
                split_ifs at ha hb <;> simp at ha hb; exact hi2_ne1 (hb.symm.trans ha)
            have h2c : (if b₂ j₀ e₂ ≠ 0 then 1 else 0) +
                (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
                (Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).card := by
              have hbij : (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
                  ((Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).erase j₀).card :=
                Finset.card_bij (fun j _ => j.val)
                  (fun j hj => Finset.mem_erase.mpr ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := (Finset.mem_filter.mp hj).2; dsimp only [B] at this; rwa [hglue_on_2 _ _ _ e₂ hne2] at this⟩⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2; dsimp only [B]; rwa [hglue_on_2 _ _ _ e₂ hne2]⟩, rfl⟩)
              rw [hbij]
              by_cases hj0 : b₂ j₀ e₂ ≠ 0
              · have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin k₂ => b₂ j e₂ ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
                rw [if_pos hj0, add_comm, Finset.card_erase_add_one hmem]
              · rw [if_neg hj0, zero_add, Finset.erase_eq_of_notMem (by simp [hj0])]
            have hle2 : (Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).card ≤ 2 := by rw [← hnc_eq]; exact hb2_deg e₂
            have hiff := hsum_deg (fun j => b₂ j e₂) hle2
            rw [h1c]
            by_cases hne : b₂_all e₂ ≠ 0
            · rw [if_pos hne]; have := hiff.mp hne; omega
            · rw [if_neg hne]; omega
          · exact absurd ⟨h1, h2⟩ (hno_ab e)
        · rw [← he0_emb]
          have hsub : (Finset.univ.filter fun s : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} => B s (emb₁ ⟨e₀₁, hroot_ab⟩) ≠ 0) =
              (Finset.univ.filter fun i : Fin k₁ => b₁ i e₀₁ ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ := by
            ext s; cases s with
            | inl i =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, B]
              split_ifs with h1 h2; subst h1; rw [hglue_on_1 _ _ _ e₀₁ hroot_ab]; subst h2; rw [hglue_on_1 _ _ _ e₀₁ hroot_ab]; rw [hglue_on_1 _ _ _ e₀₁ hroot_ab]
            | inr j => simp [B, hglue_on_1 _ _ _ e₀₁ hroot_ab]
          rw [hsub, Finset.card_map, ← hnc_eq]; exact hb1_root
      · -- Subcase C1: count₁(e_ab₁) = 1 -> inl i₁ gets (b₁ i₁, b₂ j₀), all other inl i get (b₁ i, 0), inr j (j ≠ j₀) gets (0, b₂ j)!
        push Not at hex2
        have hi1_other : ∀ i : Fin k₁, i ≠ i₁ → b₁ i e_ab₁ = 0 := hex2
        let B : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} → Edge G → ZMod 2 := fun s => match s with
          | Sum.inl i => if i = i₁ then glueVec (b₁ i₁) (b₂ j₀) 0 else glueVec (b₁ i) (fun _ => 0) 0
          | Sum.inr j => glueVec (fun _ => 0) (b₂ j.val) 0
        refine hpack B ?_ ?_ ?_ ?_
        · rintro (i | ⟨j, hj⟩)
          · dsimp only [B]; split_ifs with h1
            · exact hglue_isFlow (b₁ i₁) (b₂ j₀) 0 (hb1_flow i₁) (hb2_flow j₀) (by rw [if_neg hadj_ab, hi1_one, hj0_one])
            · exact hglue_isFlow (b₁ i) (fun _ => 0) 0 (hb1_flow i) (fun _ => by simp) (by rw [if_neg hadj_ab, hi1_other i h1])
          · exact hglue_isFlow (fun _ => 0) (b₂ j) 0 (fun _ => by simp) (hb2_flow j) (by rw [if_neg hadj_ab, hj0_other j hj])
        · intro x hx
          obtain ⟨x₁, x₂, hx1f, hx2f, hx1_eq, hx2_eq, _, hxab_eq⟩ := hdecomp_flow x hx
          obtain ⟨c₁, hc1, hc1_uniq⟩ := hb1_basis x₁ hx1f
          obtain ⟨c₂, hc2, hc2_uniq⟩ := hb2_basis x₂ hx2f
          have hpar : c₁ i₁ = c₂ j₀ := by
            have h1 : x₁ e_ab₁ = c₁ i₁ := by
              rw [hc1 e_ab₁, Finset.sum_eq_single i₁ (fun i _ hi => by rw [hi1_other i hi, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hi1_one, mul_one]
            have h2 : x₂ e_ab₂ = c₂ j₀ := by
              rw [hc2 e_ab₂, Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
            rw [← h1, ← h2, hxab_eq hadj_ab]
          let c : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} → ZMod 2 := fun s => match s with | Sum.inl i => c₁ i | Sum.inr j => c₂ j.val
          refine ⟨c, fun e => ?_, fun c' hc' => ?_⟩
          · rw [Fintype.sum_sum_type]
            rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
            · rw [← hx1_eq e₁ hne1, hc1 e₁]
              have hS1 : (∑ i : Fin k₁, c₁ i * B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩)) = ∑ i : Fin k₁, c₁ i * b₁ i e₁ :=
                Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with h1; subst h1; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
              have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, c₂ j.val * B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩)) = 0 :=
                Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ e₁ hne1, mul_zero]
              rw [hS1, hS2, add_zero]
            · rw [← hx2_eq e₂ hne2, hc2 e₂]
              have hS1 : (∑ i : Fin k₁, c₁ i * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) = c₂ j₀ * b₂ j₀ e₂ := by
                rw [Finset.sum_eq_single i₁ (fun i _ hi => by dsimp only [B]; rw [if_neg hi, hglue_on_2 _ _ _ e₂ hne2, mul_zero])
                  (fun h => absurd (Finset.mem_univ _) h)]
                dsimp only [B]; rw [if_pos rfl, hglue_on_2 _ _ _ e₂ hne2, hpar]
              have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, c₂ j.val * B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩)) =
                  ∑ j ∈ Finset.univ.erase j₀, c₂ j * b₂ j e₂ :=
                Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
                  (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
                  (fun j _ => by dsimp only [B]; rw [hglue_on_2 _ _ _ e₂ hne2])
              rw [hS1, hS2, Finset.add_sum_erase Finset.univ (fun j => c₂ j * b₂ j e₂) (Finset.mem_univ j₀)]
            · exact absurd ⟨h1, h2⟩ (hno_ab e)
          · have hc1'_eq : (fun i => c' (Sum.inl i)) = c₁ := hc1_uniq _ fun e₁ => by
              by_cases hne1 : e₁ = e_ab₁
              · subst hne1
                have hdiff_flow : IsFlow (fun f : Edge G₁ => x₁ f + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f) := by
                  intro v; have h1 := hx1f v
                  have h2 : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) = 0 := by
                    have hsw : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) =
                        ∑ i : Fin k₁, c' (Sum.inl i) * ∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then b₁ i e else 0 := by
                      trans (∑ e : Edge G₁, ∑ i : Fin k₁, if v = e.val.1 ∨ v = e.val.2 then c' (Sum.inl i) * b₁ i e else 0)
                      · congr 1; ext e; split_ifs <;> simp
                      · rw [Finset.sum_comm]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext e; split_ifs <;> ring
                    rw [hsw]; exact Finset.sum_eq_zero fun i _ => by rw [hb1_flow i v, mul_zero]
                  have hadd : (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then x₁ e + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) =
                      (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then x₁ e else 0) +
                      (∑ e : Edge G₁, if v = e.val.1 ∨ v = e.val.2 then ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e else 0) := by
                    rw [← Finset.sum_add_distrib]; congr 1; ext e; split_ifs <;> ring
                  rw [hadd, h1, h2, add_zero]
                have hda := hdiff_flow a₁
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_ab₁), if_pos (Or.inl rfl)] at hda
                have hz_other : (∑ f ∈ Finset.univ.erase e_ab₁, if a₁ = f.val.1 ∨ a₁ = f.val.2 then x₁ f + ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f else 0) = 0 :=
                  Finset.sum_eq_zero fun f hf => by
                    have hne := (Finset.mem_erase.mp hf).1
                    have hfeq := hc' (emb₁ ⟨f, hne⟩); rw [Fintype.sum_sum_type] at hfeq
                    have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₁ ⟨f, hne⟩)) = ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i f :=
                      Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with h1; subst h1; rw [hglue_on_1 _ _ _ f hne]; rw [hglue_on_1 _ _ _ f hne]
                    have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, c' (Sum.inr j) * B (Sum.inr j) (emb₁ ⟨f, hne⟩)) = 0 :=
                      Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ f hne, mul_zero]
                    rw [hS1, hS2, add_zero, ← hx1_eq f hne] at hfeq; rw [hfeq, CharTwo.add_self_eq_zero, ite_self]
                rw [hz_other, add_zero] at hda; exact eq_of_sub_eq_zero (by rw [CharTwo.sub_eq_add]; exact hda)
              · have hfeq := hc' (emb₁ ⟨e₁, hne1⟩); rw [Fintype.sum_sum_type] at hfeq
                have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩)) = ∑ i : Fin k₁, c' (Sum.inl i) * b₁ i e₁ :=
                  Finset.sum_congr rfl fun i _ => by dsimp only [B]; split_ifs with h1; subst h1; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
                have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, c' (Sum.inr j) * B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩)) = 0 :=
                  Finset.sum_eq_zero fun j _ => by dsimp only [B]; rw [hglue_on_1 _ _ _ e₁ hne1, mul_zero]
                rw [hS1, hS2, add_zero, ← hx1_eq e₁ hne1] at hfeq; exact hfeq
            let d₂ : Fin k₂ → ZMod 2 := fun j => if hj : j = j₀ then c₁ i₁ else c' (Sum.inr ⟨j, hj⟩)
            have hd2_eq : d₂ = c₂ := hc2_uniq d₂ fun e₂ => by
              by_cases hne2 : e₂ = e_ab₂
              · subst hne2
                rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
                dsimp only [d₂]; rw [dif_pos rfl, hpar, hc2 e_ab₂,
                  Finset.sum_eq_single j₀ (fun j _ hj => by rw [hj0_other j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hj0_one, mul_one]
              · have hfeq := hc' (emb₂ ⟨e₂, hne2⟩); rw [Fintype.sum_sum_type] at hfeq
                have hS1 : (∑ i : Fin k₁, c' (Sum.inl i) * B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩)) = c₁ i₁ * b₂ j₀ e₂ := by
                  rw [Finset.sum_eq_single i₁ (fun i _ hi => by dsimp only [B]; rw [if_neg hi, hglue_on_2 _ _ _ e₂ hne2, mul_zero])
                    (fun h => absurd (Finset.mem_univ _) h)]
                  dsimp only [B]; rw [if_pos rfl, hglue_on_2 _ _ _ e₂ hne2, congr_fun hc1'_eq i₁]
                have hS2 : (∑ j : {j : Fin k₂ // j ≠ j₀}, c' (Sum.inr j) * B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩)) =
                    ∑ j ∈ Finset.univ.erase j₀, d₂ j * b₂ j e₂ :=
                  Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
                    (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
                    (fun j _ => by dsimp only [B, d₂]; rw [dif_neg j.2, hglue_on_2 _ _ _ e₂ hne2])
                rw [hS1, hS2, ← hx2_eq e₂ hne2] at hfeq
                rw [hfeq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; dsimp only [d₂]; rw [dif_pos rfl]
            funext s; cases s with
            | inl i => exact congr_fun hc1'_eq i
            | inr j => have := congr_fun hd2_eq j.val; dsimp only [d₂] at this; rwa [dif_neg j.2] at this
        · intro e
          have hsplit_sum : (Finset.univ.filter fun s : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} => B s e ≠ 0).card =
              (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).card +
              (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) e ≠ 0).card := by
            have hun : (Finset.univ.filter fun s : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} => B s e ≠ 0) =
                (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) e ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) e ≠ 0).map ⟨Sum.inr, Sum.inr_injective⟩ := by
              ext s; cases s <;> simp
            rw [hun, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
            rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
          rw [hsplit_sum]
          rcases hedge_trichotomy e with ⟨⟨e₁, hne1⟩, rfl⟩ | ⟨⟨e₂, hne2⟩, rfl⟩ | ⟨h1, h2⟩
          · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card =
                (Finset.univ.filter fun i : Fin k₁ => b₁ i e₁ ≠ 0).card := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
              split_ifs with h1; subst h1; rw [hglue_on_1 _ _ _ e₁ hne1]; rw [hglue_on_1 _ _ _ e₁ hne1]
            have h2c : (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) (emb₁ ⟨e₁, hne1⟩) ≠ 0).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; simp [B, hglue_on_1 _ _ _ e₁ hne1]
            rw [h1c, h2c, add_zero, ← hnc_eq]; exact hb1_deg e₁
          · have h1c : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
                if b₂ j₀ e₂ ≠ 0 then 1 else 0 := by
              by_cases hj : b₂ j₀ e₂ ≠ 0
              · rw [if_pos hj]
                have hset : (Finset.univ.filter fun i : Fin k₁ => B (Sum.inl i) (emb₂ ⟨e₂, hne2⟩) ≠ 0) = {i₁} := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, B]
                  by_cases hi : i = i₁; subst hi; simp [hglue_on_2 _ _ _ e₂ hne2, hj]; simp [hi, hglue_on_2 _ _ _ e₂ hne2]
                rw [hset]; simp
              · rw [if_neg hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro i _; dsimp only [B]; split_ifs <;> simp [hglue_on_2 _ _ _ e₂ hne2, hj]
            have hbij : (Finset.univ.filter fun j : {j : Fin k₂ // j ≠ j₀} => B (Sum.inr j) (emb₂ ⟨e₂, hne2⟩) ≠ 0).card =
                ((Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).erase j₀).card :=
              Finset.card_bij (fun j _ => j.val)
                (fun j hj => Finset.mem_erase.mpr ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have := (Finset.mem_filter.mp hj).2; dsimp only [B] at this; rwa [hglue_on_2 _ _ _ e₂ hne2] at this⟩⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2; dsimp only [B]; rwa [hglue_on_2 _ _ _ e₂ hne2]⟩, rfl⟩)
            rw [h1c, hbij]
            by_cases hj0 : b₂ j₀ e₂ ≠ 0
            · have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin k₂ => b₂ j e₂ ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
              rw [if_pos hj0, add_comm, Finset.card_erase_add_one hmem, ← hnc_eq]
              exact hb2_deg e₂
            · rw [if_neg hj0, zero_add, Finset.erase_eq_of_notMem (by simp [hj0]), ← hnc_eq]; exact hb2_deg e₂
          · exact absurd ⟨h1, h2⟩ (hno_ab e)
        · rw [← he0_emb]
          have hsub : (Finset.univ.filter fun s : Fin k₁ ⊕ {j : Fin k₂ // j ≠ j₀} => B s (emb₁ ⟨e₀₁, hroot_ab⟩) ≠ 0) =
              (Finset.univ.filter fun i : Fin k₁ => b₁ i e₀₁ ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ := by
            ext s; cases s with
            | inl i =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, B]
              split_ifs with h1; subst h1; rw [hglue_on_1 _ _ _ e₀₁ hroot_ab]; rw [hglue_on_1 _ _ _ e₀₁ hroot_ab]
            | inr j => simp [B, hglue_on_1 _ _ _ e₀₁ hroot_ab]
          rw [hsub, Finset.card_map, ← hnc_eq]; exact hb1_root

/-- Full 2-connected theorem: every 2-connected Kuratowski-free graph admits BOTH a
`BoxedFramedPlanar G e₀` drawing AND a `MacLaneRooted G e₀` basis for any root edge `e₀`! -/
theorem twoConn_boxed_and_macLane : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsTwoConn G → ThreeConnGood G → ∀ e₀ : Edge G, BoxedFramedPlanar G e₀ ∧ MacLaneRooted G e₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G h2 hnoK e₀
    by_cases hn3 : n = 3
    · subst hn3; exact twoConn_three_boxed_and_macLane h2 e₀
    · have hn4 : 4 ≤ n := by have := h2.1; omega
      by_cases h3 : IsThreeConn G
      · exact hnoK n G (isSubdiv_refl G) h3 e₀
      · obtain ⟨n₁, n₂, hn1, hn2, ι₁, ι₂, G₁, G₂, a₁, b₁, a₂, b₂, ha1b1, ha2b2, ha_eq, hb_eq,
          h2_1, h2_2, hnoK1, hnoK2, hG1, hG2, hcov, hinter, hedges, he0_1⟩ :=
          twoCut_decomp_of_not_threeConn h2 h3 hnoK hn4 e₀
        obtain ⟨u₁, hu₁⟩ := he0_1.1; obtain ⟨w₁, hw₁⟩ := he0_1.2
        let e₀₁ : Edge G₁ := ⟨(u₁, w₁), ι₁.lt_iff_lt.mp (by rw [hu₁, hw₁]; exact e₀.2.1),
          (hG1 u₁ w₁).mpr (Or.inl (by rw [hu₁, hw₁]; exact e₀.2.2))⟩
        let e_ab₂ : Edge G₂ := ⟨(a₂, b₂), ha2b2, (hG2 a₂ b₂).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        have ⟨hB1, hM1⟩ := ih n₁ hn1 G₁ h2_1 hnoK1 e₀₁
        have ⟨hB2, hM2⟩ := ih n₂ hn2 G₂ h2_2 hnoK2 e_ab₂
        exact ⟨twoCut_glue_boxed ha1b1 ha2b2 ha_eq hb_eq hG1 hG2 hcov hinter hedges he0_1 e₀₁ hu₁ hw₁ hB1 hB2,
          twoCut_glue_macLane ha1b1 ha2b2 ha_eq hb_eq h2_1 h2_2 hG1 hG2 hinter hedges e₀₁ hu₁ hw₁ hM1 hM2⟩

/-! ### Part 4.4: Cut-Vertex Gluing, Disconnected Gluing, and Main Theorem (`Planar G ↔ MacLane G`) -/

/-- Closed standard cone `K = {(x, y) | 0 ≤ y ≤ 1, |x| ≤ y}` with apex `(0, 0)`. -/
def stdConeClosed : Set Point :=
  {p | 0 ≤ p.2 ∧ |p.1| ≤ p.2 ∧ p.2 ≤ 1}

/-- Punctured cone `K \ {(0, 0)} = {(x, y) | 0 < y ≤ 1, |x| ≤ y}`. -/
def stdConeUp : Set Point :=
  {p | 0 < p.2 ∧ |p.1| ≤ p.2 ∧ p.2 ≤ 1}

/-- Open standard cone `int(K) = {(x, y) | 0 < y < 1, |x| < y}`. -/
def stdConeOpen : Set Point :=
  {p | 0 < p.2 ∧ |p.1| < p.2 ∧ p.2 < 1}

lemma stdConeOpen_subset_up : stdConeOpen ⊆ stdConeUp := fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2.le, h3.le⟩
lemma stdConeUp_subset_closed : stdConeUp ⊆ stdConeClosed := fun _ ⟨h1, h2, h3⟩ => ⟨h1.le, h2, h3⟩

/-- Left sub-cone map sending `K` into `K ∩ {x < 0}` (preserving `(0, 0)`). -/
noncomputable def coneL (p : Point) : Point := (p.1 / 6 - p.2 / 3, 3 * p.2 / 4)

/-- Right sub-cone map sending `K` into `K ∩ {x > 0}` (preserving `(0, 0)`). -/
noncomputable def coneR (p : Point) : Point := (p.1 / 6 + p.2 / 3, 3 * p.2 / 4)

lemma coneL_continuous : Continuous coneL := by unfold coneL; fun_prop
lemma coneR_continuous : Continuous coneR := by unfold coneR; fun_prop
lemma coneL_zero : coneL (0, 0) = (0, 0) := by ext <;> simp [coneL]
lemma coneR_zero : coneR (0, 0) = (0, 0) := by ext <;> simp [coneR]

lemma coneL_inj : Function.Injective coneL := fun p q h => by
  have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
  dsimp only [coneL] at h1 h2; exact Prod.ext (by linarith) (by linarith)

lemma coneR_inj : Function.Injective coneR := fun p q h => by
  have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
  dsimp only [coneR] at h1 h2; exact Prod.ext (by linarith) (by linarith)

lemma coneL_maps_closed {p : Point} (hp : p ∈ stdConeClosed) : coneL p ∈ stdConeClosed := by
  rcases hp with ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
  refine ⟨by simp [coneL]; linarith, ?_, by simp [coneL]; linarith⟩
  dsimp only [coneL]; rw [abs_le]; constructor <;> linarith

lemma coneR_maps_closed {p : Point} (hp : p ∈ stdConeClosed) : coneR p ∈ stdConeClosed := by
  rcases hp with ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
  refine ⟨by simp [coneR]; linarith, ?_, by simp [coneR]; linarith⟩
  dsimp only [coneR]; rw [abs_le]; constructor <;> linarith

lemma coneL_maps_up_to_open {p : Point} (hp : p ∈ stdConeUp) : coneL p ∈ stdConeOpen := by
  rcases hp with ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
  refine ⟨by simp [coneL]; linarith, ?_, by simp [coneL]; linarith⟩
  dsimp only [coneL]; rw [abs_lt]; constructor <;> linarith

lemma coneR_maps_up_to_open {p : Point} (hp : p ∈ stdConeUp) : coneR p ∈ stdConeOpen := by
  rcases hp with ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
  refine ⟨by simp [coneR]; linarith, ?_, by simp [coneR]; linarith⟩
  dsimp only [coneR]; rw [abs_lt]; constructor <;> linarith

lemma disjoint_coneL_up_coneR_up : Disjoint (coneL '' stdConeUp) (coneR '' stdConeUp) := by
  rw [Set.disjoint_left]
  rintro q ⟨p₁, ⟨h1a, h1b, _⟩, rfl⟩ ⟨p₂, ⟨h2a, h2b, _⟩, hEq⟩
  have hx := congr_arg Prod.fst hEq; dsimp only [coneL, coneR] at hx
  have ha1 := abs_le.mp h1b; have ha2 := abs_le.mp h2b; linarith

/-- Left-corner sub-cone inside `stdTriClosed`, sending `(0, 0) ↦ (-1, 0)` and `stdConeUp` into `stdTriUp ∩ {x < 0}`. -/
noncomputable def cornerL (p : Point) : Point := (-1 + (p.1 + 2 * p.2) / 4, p.2 / 4)

/-- Right-corner sub-cone inside `stdTriClosed`, sending `(0, 0) ↦ (1, 0)` and `stdConeUp` into `stdTriUp ∩ {x > 0}`. -/
noncomputable def cornerR (p : Point) : Point := (1 - (p.1 + 2 * p.2) / 4, p.2 / 4)

lemma cornerL_continuous : Continuous cornerL := by unfold cornerL; fun_prop
lemma cornerR_continuous : Continuous cornerR := by unfold cornerR; fun_prop
lemma cornerL_zero : cornerL (0, 0) = (-1, 0) := by ext <;> simp [cornerL]
lemma cornerR_zero : cornerR (0, 0) = (1, 0) := by ext <;> simp [cornerR]

lemma cornerL_inj : Function.Injective cornerL := fun p q h => by
  have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
  dsimp only [cornerL] at h1 h2; exact Prod.ext (by linarith) (by linarith)

lemma cornerR_inj : Function.Injective cornerR := fun p q h => by
  have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
  dsimp only [cornerR] at h1 h2; exact Prod.ext (by linarith) (by linarith)

lemma cornerL_maps_closed {p : Point} (hp : p ∈ stdConeClosed) : cornerL p ∈ stdTriClosed := by
  rcases hp with ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
  refine ⟨by simp [cornerL]; linarith, ?_⟩
  dsimp only [cornerL]
  have hneg : -1 + (p.1 + 2 * p.2) / 4 ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]; linarith

lemma cornerR_maps_closed {p : Point} (hp : p ∈ stdConeClosed) : cornerR p ∈ stdTriClosed := by
  rcases hp with ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
  refine ⟨by simp [cornerR]; linarith, ?_⟩
  dsimp only [cornerR]
  have hpos : 0 ≤ 1 - (p.1 + 2 * p.2) / 4 := by linarith
  rw [abs_of_nonneg hpos]; linarith

lemma cornerL_maps_up {p : Point} (hp : p ∈ stdConeUp) : cornerL p ∈ stdTriUp := by
  rcases hp with ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
  refine ⟨by simp [cornerL]; linarith, ?_⟩
  dsimp only [cornerL]
  have hneg : -1 + (p.1 + 2 * p.2) / 4 ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]; linarith

lemma cornerR_maps_up {p : Point} (hp : p ∈ stdConeUp) : cornerR p ∈ stdTriUp := by
  rcases hp with ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
  refine ⟨by simp [cornerR]; linarith, ?_⟩
  dsimp only [cornerR]
  have hpos : 0 ≤ 1 - (p.1 + 2 * p.2) / 4 := by linarith
  rw [abs_of_nonneg hpos]; linarith

lemma disjoint_cornerL_up_cornerR_up : Disjoint (cornerL '' stdConeUp) (cornerR '' stdConeUp) := by
  rw [Set.disjoint_left]
  rintro q ⟨p₁, ⟨h1a, h1b, h1c⟩, rfl⟩ ⟨p₂, ⟨h2a, h2b, h2c⟩, hEq⟩
  have hx := congr_arg Prod.fst hEq; dsimp only [cornerL, cornerR] at hx
  have ha1 := abs_le.mp h1b; have ha2 := abs_le.mp h2b; linarith

/-- Affine map sending `stdTriClosed` into `stdConeClosed` with `(-1, 0) ↦ (0, 0)` and
`stdTriClosed \ {(-1, 0)} ⊆ stdConeOpen`. -/
noncomputable def triToConeL (p : Point) : Point := ((1 + p.1 - 3 * p.2) / 4, 3 * (1 + p.1 + p.2) / 8)

/-- Affine map sending `stdTriClosed` into `stdConeClosed` with `(1, 0) ↦ (0, 0)` and
`stdTriClosed \ {(1, 0)} ⊆ stdConeOpen`. -/
noncomputable def triToConeR (p : Point) : Point := triToConeL (triFlip p)

lemma triToConeL_continuous : Continuous triToConeL := by unfold triToConeL; fun_prop
lemma triToConeR_continuous : Continuous triToConeR := triToConeL_continuous.comp triFlip_continuous
lemma triToConeL_left : triToConeL (-1, 0) = (0, 0) := by ext <;> norm_num [triToConeL]
lemma triToConeR_right : triToConeR (1, 0) = (0, 0) := by ext <;> norm_num [triToConeR, triToConeL, triFlip]

lemma triToConeL_inj : Function.Injective triToConeL := fun p q h => by
  have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
  dsimp only [triToConeL] at h1 h2; exact Prod.ext (by linarith) (by linarith)

lemma triToConeR_inj : Function.Injective triToConeR := triToConeL_inj.comp triFlip_inj

lemma triToConeL_maps_ne_left_to_open {p : Point} (hp : p ∈ stdTriClosed) (hne : p ≠ (-1, 0)) :
    triToConeL p ∈ stdConeOpen := by
  rcases hp with ⟨h1, h2⟩
  have ha := abs_le.mp (show |p.1| ≤ 1 - p.2 by linarith)
  have hsum_pos : 0 < 1 + p.1 + p.2 := by
    by_contra hle; push Not at hle
    exact hne (Prod.ext (by linarith) (by linarith))
  refine ⟨by simp [triToConeL]; linarith, ?_, by simp [triToConeL]; linarith⟩
  dsimp only [triToConeL]; rw [abs_lt]; constructor <;> linarith

lemma triToConeR_maps_ne_right_to_open {p : Point} (hp : p ∈ stdTriClosed) (hne : p ≠ (1, 0)) :
    triToConeR p ∈ stdConeOpen :=
  triToConeL_maps_ne_left_to_open (triFlip_maps_closed hp)
    (fun h => hne (by have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only [triFlip] at h1 h2; exact Prod.ext (by linarith) h2))

/-- Rooted vertex-coned planar drawing of `G` inside `stdConeClosed`: root `r` sits at `(0, 0)`,
all other vertices and open edges lie in `stdConeOpen`, and every `u ≠ r` has a disjoint
embedded closed cone `cone u hu : stdConeClosed → stdConeClosed` anchored at `v u`. -/
def ConedPlanar {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  ∃ (v : Fin n → Point) (p : Edge G → ℝ → Point) (cone : (u : Fin n) → u ≠ r → Point → Point),
    Function.Injective v ∧
    v r = (0, 0) ∧
    (∀ u, u ≠ r → v u ∈ stdConeOpen) ∧
    (∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧
      p e '' Ioo 0 1 ⊆ stdConeOpen ∧ Disjoint (p e '' Ioo 0 1) (range v)) ∧
    (∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)) ∧
    (∀ u (hu : u ≠ r),
      ContinuousOn (cone u hu) stdConeClosed ∧
      InjOn (cone u hu) stdConeClosed ∧
      cone u hu (0, 0) = v u ∧
      cone u hu '' stdConeUp ⊆ stdConeOpen ∧
      Disjoint (cone u hu '' stdConeUp) (range v) ∧
      (∀ e, Disjoint (cone u hu '' stdConeUp) (p e '' Ioo 0 1))) ∧
    (∀ u₁ (hu₁ : u₁ ≠ r) u₂ (hu₂ : u₂ ≠ r), u₁ ≠ u₂ →
      Disjoint (cone u₁ hu₁ '' stdConeUp) (cone u₂ hu₂ '' stdConeUp))

lemma two_le_deg_of_isTwoConn {n : ℕ} {G : SimpleGraph (Fin n)} (h2 : IsTwoConn G) (u : Fin n) :
    2 ≤ (Finset.univ.filter fun w => G.Adj u w).card := by
  have hn3 : 3 ≤ n := h2.1
  have herase_card : 2 ≤ (Finset.univ.erase u).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]; omega
  obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase u).card)
  have hw1_ne : w₁ ≠ u := (Finset.mem_erase.mp hw1).1
  have hw2_ne : w₂ ≠ u := (Finset.mem_erase.mp hw2).1
  have hfirst_step : ∀ (a t : Fin n), u ≠ a → t ≠ a → t ≠ u →
      ∃ z : Fin n, G.Adj u z ∧ z ≠ a := by
    intro a t hua hta htu
    obtain ⟨P, hch, hh, hl, hav⟩ := h2.2 a u t hua hta
    cases P with
    | nil => simp at hh
    | cons p0 pt =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases pt with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; exact absurd hl.symm htu
      | cons p1 pt' =>
        have hadj : G.Adj p0 p1 := (List.isChain_cons_cons.mp hch).1
        exact ⟨p1, hadj, hav p1 (by simp)⟩
  obtain ⟨z₁, hz1_adj, hz1_ne⟩ := hfirst_step w₁ w₂ hw1_ne.symm hw12.symm hw2_ne
  obtain ⟨z₂, hz2_adj, hz2_ne⟩ := hfirst_step z₁ w₁ (G.ne_of_adj hz1_adj) hz1_ne.symm hw1_ne
  have hsub : ({z₁, z₂} : Finset (Fin n)) ⊆ Finset.univ.filter fun w => G.Adj u w := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with rfl | rfl; exact hz1_adj; exact hz2_adj
  calc 2 = ({z₁, z₂} : Finset (Fin n)).card := (Finset.card_pair hz2_ne.symm).symm
    _ ≤ (Finset.univ.filter fun w => G.Adj u w).card := Finset.card_le_card hsub

/-- Every 2-connected graph with a `BoxedFramedPlanar` drawing on an edge incident to `r`
admits a `ConedPlanar G r` drawing! -/
lemma conedPlanar_of_boxedFramedPlanar {n : ℕ} {G : SimpleGraph (Fin n)} (h2 : IsTwoConn G)
    (r : Fin n) (e₀ : Edge G) (hr : r = e₀.val.1 ∨ r = e₀.val.2) (hB : BoxedFramedPlanar G e₀) :
    ConedPlanar G r := by
  obtain ⟨v, p, frame, hv_inj, hv1, hv2, hv_open, hp0, hp_ok, hp_open, hp_disj, hfr_ok, hfr_disj⟩ := hB
  -- Choose the affine triangle-to-cone map placing `v r` at `(0, 0)`:
  let Φ : Point → Point := if r = e₀.val.1 then triToConeL else triToConeR
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; split_ifs; exact triToConeL_continuous; exact triToConeR_continuous
  have hΦ_inj : Function.Injective Φ := by dsimp only [Φ]; split_ifs; exact triToConeL_inj; exact triToConeR_inj
  have hΦ_r : Φ (v r) = (0, 0) := by
    dsimp only [Φ]; split_ifs with h1
    · rw [h1, hv1]; exact triToConeL_left
    · have h2r : r = e₀.val.2 := hr.resolve_left h1; rw [h2r, hv2]; exact triToConeR_right
  have hΦ_ne_r : ∀ q ∈ stdTriClosed, q ≠ v r → Φ q ∈ stdConeOpen := by
    intro q hq hne; dsimp only [Φ]; split_ifs with h1
    · rw [h1, hv1] at hne; exact triToConeL_maps_ne_left_to_open hq hne
    · have h2r : r = e₀.val.2 := hr.resolve_left h1; rw [h2r, hv2] at hne
      exact triToConeR_maps_ne_right_to_open hq hne
  have hv_closed : ∀ u : Fin n, v u ∈ stdTriClosed := fun u => by
    by_cases h1 : u = e₀.val.1
    · subst h1; rw [hv1]; exact ⟨le_rfl, by norm_num⟩
    · by_cases h2u : u = e₀.val.2
      · subst h2u; rw [hv2]; exact ⟨le_rfl, by norm_num⟩
      · exact stdTriUp_subset_closed (stdTriOpen_subset_up (hv_open u h1 h2u))
  -- For every vertex `u ≠ r`, pick an incident edge `e_u ≠ e₀`!
  have hex_inc : ∀ u : Fin n, u ≠ r → ∃ e : Edge G, e ≠ e₀ ∧ (e.val.1 = u ∨ e.val.2 = u) := by
    intro u hur
    have hdeg := two_le_deg_of_isTwoConn h2 u
    obtain ⟨z₁, hz1, z₂, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun w => G.Adj u w).card)
    have hadj1 : G.Adj u z₁ := (Finset.mem_filter.mp hz1).2
    have hadj2 : G.Adj u z₂ := (Finset.mem_filter.mp hz2).2
    let e₁ := mkEdge hadj1; let e₂ := mkEdge hadj2
    have he1_inc : e₁.val.1 = u ∨ e₁.val.2 = u := by dsimp only [e₁, mkEdge]; split_ifs <;> simp
    have he2_inc : e₂.val.1 = u ∨ e₂.val.2 = u := by dsimp only [e₂, mkEdge]; split_ifs <;> simp
    by_cases h1 : e₁ ≠ e₀
    · exact ⟨e₁, h1, he1_inc⟩
    · push Not at h1
      have h2ne : e₂ ≠ e₀ := fun heq => by
        have h12 : e₁ = e₂ := h1.trans heq.symm
        have hval := congr_arg Subtype.val h12
        dsimp only [e₁, e₂, mkEdge] at hval; split_ifs at hval with ha hb <;> simp only [Prod.mk.injEq] at hval
        · exact hz12 hval.2
        · exact (G.ne_of_adj hadj1) hval.2.symm
        · exact (G.ne_of_adj hadj1) hval.1.symm
        · exact hz12 hval.1
      exact ⟨e₂, h2ne, he2_inc⟩
  let eOf (u : Fin n) (hu : u ≠ r) : Edge G := Classical.choose (hex_inc u hu)
  have heOf_ne : ∀ u (hu : u ≠ r), eOf u hu ≠ e₀ := fun u hu => (Classical.choose_spec (hex_inc u hu)).1
  have heOf_inc : ∀ u (hu : u ≠ r), (eOf u hu).val.1 = u ∨ (eOf u hu).val.2 = u :=
    fun u hu => (Classical.choose_spec (hex_inc u hu)).2
  let corn (u : Fin n) (hu : u ≠ r) : Point → Point :=
    if (eOf u hu).val.1 = u then cornerL else cornerR
  let cone (u : Fin n) (hu : u ≠ r) : Point → Point :=
    fun q => Φ (frame (eOf u hu) (heOf_ne u hu) (corn u hu q))
  refine ⟨fun u => Φ (v u), fun e t => Φ (p e t), cone, hΦ_inj.comp hv_inj, hΦ_r,
    fun u hu => hΦ_ne_r (v u) (hv_closed u) (fun h => hu (hv_inj h)), ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨hc, hinj, h0, h1, hdv⟩ := hp_ok e
    refine ⟨hΦ_cont.comp_continuousOn hc, hΦ_inj.injOn.comp hinj (fun _ _ => Set.mem_univ _),
      by dsimp only; rw [h0], by dsimp only; rw [h1], ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      have hne_vr : p e t ≠ v r := fun h => Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨r, h.symm⟩
      by_cases he0 : e = e₀
      · subst he0; dsimp only; rw [hp0]
        have hne_vr' : (2 * t - 1, (0 : ℝ)) ≠ v r := by rwa [← congr_fun hp0 t]
        refine hΦ_ne_r (2 * t - 1, 0) ⟨le_rfl, ?_⟩ hne_vr'
        dsimp only; have : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩; linarith
      · exact hΦ_ne_r _ (stdTriUp_subset_closed (stdTriOpen_subset_up (hp_open e he0 ⟨t, ht, rfl⟩))) hne_vr
    · rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
      exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨w, hΦ_inj hw⟩
  · intro e f hef
    rw [Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    exact Set.disjoint_left.mp (hp_disj e f hef) ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hΦ_inj hEq⟩
  · intro u hu
    obtain ⟨hfc, hfinj, hfb, hfu, hfdv, hfdp⟩ := hfr_ok (eOf u hu) (heOf_ne u hu)
    have hcorn_cont : Continuous (corn u hu) := by dsimp only [corn]; split_ifs; exact cornerL_continuous; exact cornerR_continuous
    have hcorn_inj : Function.Injective (corn u hu) := by dsimp only [corn]; split_ifs; exact cornerL_inj; exact cornerR_inj
    have hcorn_cl : ∀ q ∈ stdConeClosed, corn u hu q ∈ stdTriClosed := fun q hq => by
      dsimp only [corn]; split_ifs; exact cornerL_maps_closed hq; exact cornerR_maps_closed hq
    have hcorn_up : ∀ q ∈ stdConeUp, corn u hu q ∈ stdTriUp := fun q hq => by
      dsimp only [corn]; split_ifs; exact cornerL_maps_up hq; exact cornerR_maps_up hq
    have hcone0 : cone u hu (0, 0) = Φ (v u) := by
      dsimp only [cone, corn]; split_ifs with h1
      · rw [cornerL_zero]; have := hfb 0 ⟨le_rfl, zero_le_one⟩; norm_num at this
        rw [this, (hp_ok (eOf u hu)).2.2.1, h1]
      · have h2u : (eOf u hu).val.2 = u := (heOf_inc u hu).resolve_left h1
        rw [cornerR_zero]; have := hfb 1 ⟨zero_le_one, le_rfl⟩; norm_num at this
        rw [this, (hp_ok (eOf u hu)).2.2.2.1, h2u]
    refine ⟨hΦ_cont.comp_continuousOn (hfc.comp hcorn_cont.continuousOn hcorn_cl),
      hΦ_inj.injOn.comp (hfinj.comp hcorn_inj.injOn hcorn_cl) (fun _ _ => Set.mem_univ _), hcone0, ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      have hmem : frame (eOf u hu) (heOf_ne u hu) (corn u hu q) ∈ stdTriOpen := hfu ⟨_, hcorn_up q hq, rfl⟩
      have hne_vr : frame (eOf u hu) (heOf_ne u hu) (corn u hu q) ≠ v r := fun h =>
        Set.disjoint_left.mp hfdv ⟨_, hcorn_up q hq, rfl⟩ ⟨r, h.symm⟩
      exact hΦ_ne_r _ (stdTriUp_subset_closed (stdTriOpen_subset_up hmem)) hne_vr
    · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hw⟩
      exact Set.disjoint_left.mp hfdv ⟨_, hcorn_up q hq, rfl⟩ ⟨w, hΦ_inj hw⟩
    · intro e; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, hEq⟩
      exact Set.disjoint_left.mp (hfdp e) ⟨_, hcorn_up q hq, rfl⟩ ⟨t, ht, hΦ_inj hEq⟩
  · intro u₁ hu₁ u₂ hu₂ hne
    rw [Set.disjoint_left]; rintro _ ⟨q₁, hq1, rfl⟩ ⟨q₂, hq2, hEq⟩
    have hfr_eq := hΦ_inj hEq
    have hup1 : corn u₁ hu₁ q₁ ∈ stdTriUp := by dsimp only [corn]; split_ifs; exact cornerL_maps_up hq1; exact cornerR_maps_up hq1
    have hup2 : corn u₂ hu₂ q₂ ∈ stdTriUp := by dsimp only [corn]; split_ifs; exact cornerL_maps_up hq2; exact cornerR_maps_up hq2
    by_cases he_eq : eOf u₁ hu₁ = eOf u₂ hu₂
    · have hfinj := (hfr_ok (eOf u₁ hu₁) (heOf_ne u₁ hu₁)).2.1
      have hfr_eq' : frame (eOf u₁ hu₁) (heOf_ne u₁ hu₁) (corn u₂ hu₂ q₂) =
          frame (eOf u₁ hu₁) (heOf_ne u₁ hu₁) (corn u₁ hu₁ q₁) := by
        simpa only [he_eq] using hfr_eq
      have hcorn_eq : corn u₂ hu₂ q₂ = corn u₁ hu₁ q₁ :=
        hfinj (stdTriUp_subset_closed hup2) (stdTriUp_subset_closed hup1) hfr_eq'
      dsimp only [corn] at hcorn_eq
      split_ifs at hcorn_eq with h2a h1a h1b
      · exact hne (h1a.symm.trans (he_eq.symm ▸ h2a))
      · exact Set.disjoint_left.mp disjoint_cornerL_up_cornerR_up ⟨q₂, hq2, rfl⟩ ⟨q₁, hq1, hcorn_eq.symm⟩
      · exact Set.disjoint_left.mp disjoint_cornerL_up_cornerR_up ⟨q₁, hq1, rfl⟩ ⟨q₂, hq2, hcorn_eq⟩
      · have hb1 : (eOf u₁ hu₁).val.2 = u₁ := (heOf_inc u₁ hu₁).resolve_left h1b
        have hb2 : (eOf u₂ hu₂).val.2 = u₂ := (heOf_inc u₂ hu₂).resolve_left h2a
        exact hne (hb1.symm.trans (he_eq.symm ▸ hb2))
    · exact Set.disjoint_left.mp (hfr_disj (eOf u₁ hu₁) (heOf_ne u₁ hu₁) (eOf u₂ hu₂) (heOf_ne u₂ hu₂) he_eq)
        ⟨_, hup1, rfl⟩ ⟨_, hup2, hfr_eq⟩

/-- Induced subgraphs inherit Kuratowski-freeness! -/
lemma isSubdiv_comap {m n₁ n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (ι : Fin n₁ ↪ Fin n) (h : IsSubdiv H (G.comap ι)) : IsSubdiv H G := by
  obtain ⟨φ, P, hP, hint, hdisj⟩ := h
  refine ⟨φ.trans ι, fun e => (P e).map ι, fun e => ?_, fun e v hv => ?_, fun e₁ e₂ hne => ?_⟩
  · obtain ⟨hch, hnd, hh, hl⟩ := hP e
    refine ⟨?_, hnd.map ι.injective, by rw [List.head?_map, hh]; rfl, by rw [List.getLast?_map, hl]; rfl⟩
    have hch_map : ∀ L : List (Fin n₁), L.IsChain (G.comap ι).Adj → (L.map ι).IsChain G.Adj := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a t ih =>
        cases t with
        | nil => intro _; simp
        | cons b t' =>
          intro h1; rcases List.isChain_cons_cons.mp h1 with ⟨hab, ht⟩
          exact List.isChain_cons_cons.mpr ⟨hab, ih ht⟩
    exact hch_map (P e) hch
  · have htd : ((P e).map ι).tail.dropLast = ((P e).tail.dropLast).map ι := by
      have hdl : ∀ L : List (Fin n₁), (L.map ι).dropLast = L.dropLast.map ι := by
        intro L; induction L with
        | nil => rfl
        | cons a t ih =>
          cases t with
          | nil => rfl
          | cons b t' => simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact congrArg _ ih
      rw [← List.map_tail, hdl]
    rw [htd, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rintro ⟨a, ha⟩
    exact hint e w hw ⟨a, ι.injective ha⟩
  · have htd : ∀ e, ((P e).map ι).tail.dropLast = ((P e).tail.dropLast).map ι := fun e => by
      have hdl : ∀ L : List (Fin n₁), (L.map ι).dropLast = L.dropLast.map ι := by
        intro L; induction L with
        | nil => rfl
        | cons a t ih =>
          cases t with
          | nil => rfl
          | cons b t' => simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact congrArg _ ih
      rw [← List.map_tail, hdl]
    rw [htd, htd, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [List.mem_toFinset, List.mem_map] at hv1 hv2
    obtain ⟨w₁, hw1, rfl⟩ := hv1; obtain ⟨w₂, hw2, heq⟩ := hv2
    have h12 : w₁ = w₂ := ι.injective heq.symm
    exact Finset.disjoint_left.mp (hdisj e₁ e₂ hne) (List.mem_toFinset.mpr hw1) (List.mem_toFinset.mpr (h12 ▸ hw2))

lemma not_hasKuratowski_comap {n₁ n : ℕ} {G : SimpleGraph (Fin n)} (ι : Fin n₁ ↪ Fin n)
    (hnoK : ThreeConnGood G) : ThreeConnGood (G.comap ι) :=
  fun m H hsub h3 => hnoK m H (isSubdiv_comap ι hsub) h3

/-- Unified direct-sum `MacLane` gluing lemma for BOTH cut-vertex splits (`|range ι₁ ∩ range ι₂| = 1`)
AND disconnected component splits (`range ι₁ ∩ range ι₂ = ∅`)! -/
lemma macLane_of_edge_partition {n n₁ n₂ : ℕ} {G : SimpleGraph (Fin n)}
    (ι₁ : Fin n₁ ↪o Fin n) (ι₂ : Fin n₂ ↪o Fin n)
    (hinter : ∀ u v : Fin n, u ∈ Set.range ι₁ → u ∈ Set.range ι₂ → v ∈ Set.range ι₁ → v ∈ Set.range ι₂ → u = v)
    (hedges : ∀ u v : Fin n, G.Adj u v →
      (u ∈ Set.range ι₁ ∧ v ∈ Set.range ι₁) ∨ (u ∈ Set.range ι₂ ∧ v ∈ Set.range ι₂))
    (hM1 : MacLane (G.comap ι₁)) (hM2 : MacLane (G.comap ι₂)) :
    MacLane G := by
  let G₁ := G.comap ι₁
  let G₂ := G.comap ι₂
  obtain ⟨k₁, b₁, hb1_flow, hb1_uniq, hb1_deg⟩ := hM1
  obtain ⟨k₂, b₂, hb2_flow, hb2_uniq, hb2_deg⟩ := hM2
  let emb₁ : Edge G₁ → Edge G := fun e => ⟨(ι₁ e.val.1, ι₁ e.val.2), ι₁.lt_iff_lt.mpr e.2.1, e.2.2⟩
  let emb₂ : Edge G₂ → Edge G := fun e => ⟨(ι₂ e.val.1, ι₂ e.val.2), ι₂.lt_iff_lt.mpr e.2.1, e.2.2⟩
  have hemb1_inj : Function.Injective emb₁ := fun e₁ e₂ h => Subtype.ext (Prod.ext
    (ι₁.injective (congr_arg (fun e : Edge G => e.val.1) h))
    (ι₁.injective (congr_arg (fun e : Edge G => e.val.2) h)))
  have hemb2_inj : Function.Injective emb₂ := fun e₁ e₂ h => Subtype.ext (Prod.ext
    (ι₂.injective (congr_arg (fun e : Edge G => e.val.1) h))
    (ι₂.injective (congr_arg (fun e : Edge G => e.val.2) h)))
  have hemb_disj : ∀ e₁ e₂, emb₁ e₁ ≠ emb₂ e₂ := fun e₁ e₂ h => by
    have h1 : ι₁ e₁.val.1 = ι₂ e₂.val.1 := congr_arg (fun e : Edge G => e.val.1) h
    have h2 : ι₁ e₁.val.2 = ι₂ e₂.val.2 := congr_arg (fun e : Edge G => e.val.2) h
    have heq := hinter (ι₁ e₁.val.1) (ι₁ e₁.val.2) ⟨_, rfl⟩ ⟨_, h1.symm⟩ ⟨_, rfl⟩ ⟨_, h2.symm⟩
    exact ne_of_lt (ι₁.lt_iff_lt.mpr e₁.2.1) heq
  have hemb_cov : ∀ e : Edge G, (∃ e₁ : Edge G₁, emb₁ e₁ = e) ∨ (∃ e₂ : Edge G₂, emb₂ e₂ = e) := by
    intro e
    rcases hedges e.val.1 e.val.2 e.2.2 with ⟨⟨u₁, hu1⟩, ⟨v₁, hv1⟩⟩ | ⟨⟨u₂, hu2⟩, ⟨v₂, hv2⟩⟩
    · left; refine ⟨⟨(u₁, v₁), ι₁.lt_iff_lt.mp (by rw [hu1, hv1]; exact e.2.1), SimpleGraph.comap_adj.mpr (by rw [hu1, hv1]; exact e.2.2)⟩,
        Subtype.ext (Prod.ext hu1 hv1)⟩
    · right; refine ⟨⟨(u₂, v₂), ι₂.lt_iff_lt.mp (by rw [hu2, hv2]; exact e.2.1), SimpleGraph.comap_adj.mpr (by rw [hu2, hv2]; exact e.2.2)⟩,
        Subtype.ext (Prod.ext hu2 hv2)⟩
  let ext₁ (x₁ : Edge G₁ → ZMod 2) : Edge G → ZMod 2 := fun e =>
    if h : ∃ e₁, emb₁ e₁ = e then x₁ (Classical.choose h) else 0
  let ext₂ (x₂ : Edge G₂ → ZMod 2) : Edge G → ZMod 2 := fun e =>
    if h : ∃ e₂, emb₂ e₂ = e then x₂ (Classical.choose h) else 0
  have hext1_1 : ∀ x₁ e₁, ext₁ x₁ (emb₁ e₁) = x₁ e₁ := fun x₁ e₁ => by
    have hex : ∃ x, emb₁ x = emb₁ e₁ := ⟨e₁, rfl⟩
    dsimp only [ext₁]; rw [dif_pos hex]; exact congrArg x₁ (hemb1_inj (Classical.choose_spec hex))
  have hext1_2 : ∀ x₁ e₂, ext₁ x₁ (emb₂ e₂) = 0 := fun x₁ e₂ => by
    dsimp only [ext₁]; rw [dif_neg]; rintro ⟨e₁, h⟩; exact hemb_disj e₁ e₂ h
  have hext2_1 : ∀ x₂ e₁, ext₂ x₂ (emb₁ e₁) = 0 := fun x₂ e₁ => by
    dsimp only [ext₂]; rw [dif_neg]; rintro ⟨e₂, h⟩; exact hemb_disj e₁ e₂ h.symm
  have hext2_2 : ∀ x₂ e₂, ext₂ x₂ (emb₂ e₂) = x₂ e₂ := fun x₂ e₂ => by
    have hex : ∃ x, emb₂ x = emb₂ e₂ := ⟨e₂, rfl⟩
    dsimp only [ext₂]; rw [dif_pos hex]; exact congrArg x₂ (hemb2_inj (Classical.choose_spec hex))
  let _ := Fintype.ofFinite (Edge G)
  let _ := Fintype.ofFinite (Edge G₁)
  let _ := Fintype.ofFinite (Edge G₂)
  have hsum_split : ∀ (f : Edge G → ZMod 2),
      (∑ e : Edge G, f e) = (∑ e₁ : Edge G₁, f (emb₁ e₁)) + (∑ e₂ : Edge G₂, f (emb₂ e₂)) := by
    intro f
    have hcard_eq : (Finset.univ : Finset (Edge G)) =
        Finset.univ.map ⟨emb₁, hemb1_inj⟩ ∪ Finset.univ.map ⟨emb₂, hemb2_inj⟩ := by
      ext e; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, true_and, true_iff]
      exact hemb_cov e
    have hdisj_s : Disjoint (Finset.univ.map ⟨emb₁, hemb1_inj⟩) (Finset.univ.map ⟨emb₂, hemb2_inj⟩) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨e₁, rfl⟩; rcases h2 with ⟨e₂, h⟩; exact hemb_disj e₁ e₂ h.symm
    rw [hcard_eq, Finset.sum_union hdisj_s, Finset.sum_map, Finset.sum_map]; rfl
  have hflow_ext1 : ∀ x₁, IsFlow x₁ → IsFlow (ext₁ x₁) := by
    intro x₁ hx₁ v
    change (∑ e : Edge G, if v = e.val.1 ∨ v = e.val.2 then ext₁ x₁ e else 0) = 0
    rw [hsum_split]
    have h2z : (∑ e₂ : Edge G₂, if v = (emb₂ e₂).val.1 ∨ v = (emb₂ e₂).val.2 then ext₁ x₁ (emb₂ e₂) else 0) = 0 :=
      Finset.sum_eq_zero fun e₂ _ => by rw [hext1_2, ite_self]
    rw [h2z, add_zero]
    by_cases hv : ∃ u : Fin n₁, ι₁ u = v
    · obtain ⟨u, rfl⟩ := hv
      have heq : (∑ e₁ : Edge G₁, if ι₁ u = (emb₁ e₁).val.1 ∨ ι₁ u = (emb₁ e₁).val.2 then ext₁ x₁ (emb₁ e₁) else 0) =
          ∑ e₁ : Edge G₁, if u = e₁.val.1 ∨ u = e₁.val.2 then x₁ e₁ else 0 :=
        Finset.sum_congr rfl fun e₁ _ => by rw [hext1_1]; simp [emb₁, ι₁.injective.eq_iff]
      rw [heq]; exact hx₁ u
    · exact Finset.sum_eq_zero fun e₁ _ => by
        rw [if_neg]; rintro (h | h); exact hv ⟨e₁.val.1, h.symm⟩; exact hv ⟨e₁.val.2, h.symm⟩
  have hflow_ext2 : ∀ x₂, IsFlow x₂ → IsFlow (ext₂ x₂) := by
    intro x₂ hx₂ v
    change (∑ e : Edge G, if v = e.val.1 ∨ v = e.val.2 then ext₂ x₂ e else 0) = 0
    rw [hsum_split]
    have h1z : (∑ e₁ : Edge G₁, if v = (emb₁ e₁).val.1 ∨ v = (emb₁ e₁).val.2 then ext₂ x₂ (emb₁ e₁) else 0) = 0 :=
      Finset.sum_eq_zero fun e₁ _ => by rw [hext2_1, ite_self]
    rw [h1z, zero_add]
    by_cases hv : ∃ u : Fin n₂, ι₂ u = v
    · obtain ⟨u, rfl⟩ := hv
      have heq : (∑ e₂ : Edge G₂, if ι₂ u = (emb₂ e₂).val.1 ∨ ι₂ u = (emb₂ e₂).val.2 then ext₂ x₂ (emb₂ e₂) else 0) =
          ∑ e₂ : Edge G₂, if u = e₂.val.1 ∨ u = e₂.val.2 then x₂ e₂ else 0 :=
        Finset.sum_congr rfl fun e₂ _ => by rw [hext2_2]; simp [emb₂, ι₂.injective.eq_iff]
      rw [heq]; exact hx₂ u
    · exact Finset.sum_eq_zero fun e₂ _ => by
        rw [if_neg]; rintro (h | h); exact hv ⟨e₂.val.1, h.symm⟩; exact hv ⟨e₂.val.2, h.symm⟩
  have hflow_res1 : ∀ x : Edge G → ZMod 2, IsFlow x → IsFlow (fun e₁ => x (emb₁ e₁)) := by
    intro x hx
    have hbd_not : ∀ u : Fin n₁, ι₁ u ∉ Set.range ι₂ →
        (∑ e₁ : Edge G₁, if u = e₁.val.1 ∨ u = e₁.val.2 then x (emb₁ e₁) else 0) = 0 := by
      intro u hu2
      have hxv := hx (ι₁ u); change (∑ e : Edge G, if ι₁ u = e.val.1 ∨ ι₁ u = e.val.2 then x e else 0) = 0 at hxv
      rw [hsum_split] at hxv
      have h2z : (∑ e₂ : Edge G₂, if ι₁ u = (emb₂ e₂).val.1 ∨ ι₁ u = (emb₂ e₂).val.2 then x (emb₂ e₂) else 0) = 0 :=
        Finset.sum_eq_zero fun e₂ _ => by
          rw [if_neg]; rintro (h | h); exact hu2 ⟨e₂.val.1, h.symm⟩; exact hu2 ⟨e₂.val.2, h.symm⟩
      rw [h2z, add_zero] at hxv
      have heq : (∑ e₁ : Edge G₁, if ι₁ u = (emb₁ e₁).val.1 ∨ ι₁ u = (emb₁ e₁).val.2 then x (emb₁ e₁) else 0) =
          ∑ e₁ : Edge G₁, if u = e₁.val.1 ∨ u = e₁.val.2 then x (emb₁ e₁) else 0 :=
        Finset.sum_congr rfl fun e₁ _ => by simp [emb₁, ι₁.injective.eq_iff]
      rwa [heq] at hxv
    intro u
    by_cases hu2 : ι₁ u ∈ Set.range ι₂
    · have hhand := sum_boundary_eq_zero (fun e₁ : Edge G₁ => x (emb₁ e₁))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hhand
      have hrest : (∑ w ∈ Finset.univ.erase u, ∑ e₁ : Edge G₁, if w = e₁.val.1 ∨ w = e₁.val.2 then x (emb₁ e₁) else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => hbd_not w fun hw2 =>
          (Finset.mem_erase.mp hw).1 (ι₁.injective (hinter (ι₁ w) (ι₁ u) ⟨w, rfl⟩ hw2 ⟨u, rfl⟩ hu2))
      rw [hrest, add_zero] at hhand; exact hhand
    · exact hbd_not u hu2
  have hflow_res2 : ∀ x : Edge G → ZMod 2, IsFlow x → IsFlow (fun e₂ => x (emb₂ e₂)) := by
    intro x hx
    have hbd_not : ∀ u : Fin n₂, ι₂ u ∉ Set.range ι₁ →
        (∑ e₂ : Edge G₂, if u = e₂.val.1 ∨ u = e₂.val.2 then x (emb₂ e₂) else 0) = 0 := by
      intro u hu1
      have hxv := hx (ι₂ u); change (∑ e : Edge G, if ι₂ u = e.val.1 ∨ ι₂ u = e.val.2 then x e else 0) = 0 at hxv
      rw [hsum_split] at hxv
      have h1z : (∑ e₁ : Edge G₁, if ι₂ u = (emb₁ e₁).val.1 ∨ ι₂ u = (emb₁ e₁).val.2 then x (emb₁ e₁) else 0) = 0 :=
        Finset.sum_eq_zero fun e₁ _ => by
          rw [if_neg]; rintro (h | h); exact hu1 ⟨e₁.val.1, h.symm⟩; exact hu1 ⟨e₁.val.2, h.symm⟩
      rw [h1z, zero_add] at hxv
      have heq : (∑ e₂ : Edge G₂, if ι₂ u = (emb₂ e₂).val.1 ∨ ι₂ u = (emb₂ e₂).val.2 then x (emb₂ e₂) else 0) =
          ∑ e₂ : Edge G₂, if u = e₂.val.1 ∨ u = e₂.val.2 then x (emb₂ e₂) else 0 :=
        Finset.sum_congr rfl fun e₂ _ => by simp [emb₂, ι₂.injective.eq_iff]
      rwa [heq] at hxv
    intro u
    by_cases hu1 : ι₂ u ∈ Set.range ι₁
    · have hhand := sum_boundary_eq_zero (fun e₂ : Edge G₂ => x (emb₂ e₂))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hhand
      have hrest : (∑ w ∈ Finset.univ.erase u, ∑ e₂ : Edge G₂, if w = e₂.val.1 ∨ w = e₂.val.2 then x (emb₂ e₂) else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => hbd_not w fun hw1 =>
          (Finset.mem_erase.mp hw).1 (ι₂.injective (hinter (ι₂ w) (ι₂ u) hw1 ⟨w, rfl⟩ hu1 ⟨u, rfl⟩))
      rw [hrest, add_zero] at hhand; exact hhand
    · exact hbd_not u hu1
  -- Direct sum basis on `Fin (k₁ + k₂)` via `finSumFinEquiv`!
  let B : Fin k₁ ⊕ Fin k₂ → Edge G → ZMod 2 := Sum.elim (fun i => ext₁ (b₁ i)) (fun j => ext₂ (b₂ j))
  let e_idx : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂) := finSumFinEquiv
  refine ⟨k₁ + k₂, fun m => B (e_idx.symm m), fun m => ?_, fun x hx => ?_, fun e => ?_⟩
  · dsimp only
    cases h : e_idx.symm m with
    | inl i => dsimp only [B]; exact hflow_ext1 (b₁ i) (hb1_flow i)
    | inr j => dsimp only [B]; exact hflow_ext2 (b₂ j) (hb2_flow j)
  · obtain ⟨c₁, hc1, hc1_u⟩ := hb1_uniq (fun e₁ => x (emb₁ e₁)) (hflow_res1 x hx)
    obtain ⟨c₂, hc2, hc2_u⟩ := hb2_uniq (fun e₂ => x (emb₂ e₂)) (hflow_res2 x hx)
    refine ⟨fun m => (Sum.elim c₁ c₂) (e_idx.symm m), fun e => ?_, fun c' hc' => ?_⟩
    · rw [← e_idx.sum_comp, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, B]
      rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
      · have h1 : (∑ i : Fin k₁, c₁ i * ext₁ (b₁ i) (emb₁ e₁)) = ∑ i : Fin k₁, c₁ i * b₁ i e₁ :=
          Finset.sum_congr rfl fun i _ => by rw [hext1_1]
        have h2 : (∑ j : Fin k₂, c₂ j * ext₂ (b₂ j) (emb₁ e₁)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hext2_1, mul_zero]
        rw [h1, h2, add_zero]; exact hc1 e₁
      · have h1 : (∑ i : Fin k₁, c₁ i * ext₁ (b₁ i) (emb₂ e₂)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hext1_2, mul_zero]
        have h2 : (∑ j : Fin k₂, c₂ j * ext₂ (b₂ j) (emb₂ e₂)) = ∑ j : Fin k₂, c₂ j * b₂ j e₂ :=
          Finset.sum_congr rfl fun j _ => by rw [hext2_2]
        rw [h1, h2, zero_add]; exact hc2 e₂
    · have h1 : (fun i => c' (e_idx (Sum.inl i))) = c₁ := hc1_u _ fun e₁ => by
        have h := hc' (emb₁ e₁); rw [← e_idx.sum_comp, Fintype.sum_sum_type] at h
        simp only [Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, hext1_1, hext2_1, mul_zero,
          Finset.sum_const_zero, add_zero] at h; exact h
      have h2 : (fun j => c' (e_idx (Sum.inr j))) = c₂ := hc2_u _ fun e₂ => by
        have h := hc' (emb₂ e₂); rw [← e_idx.sum_comp, Fintype.sum_sum_type] at h
        simp only [Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, hext1_2, hext2_2, mul_zero,
          Finset.sum_const_zero, zero_add] at h; exact h
      funext m
      cases hm : e_idx.symm m with
      | inl i => have := congr_fun h1 i; rw [← hm, Equiv.apply_symm_apply] at this; exact this
      | inr j => have := congr_fun h2 j; rw [← hm, Equiv.apply_symm_apply] at this; exact this
  · have hnc : ∀ {m : ℕ} (P : Fin m → Prop) [DecidablePred P], Nat.card {a : Fin m // P a} = (Finset.univ.filter P).card := fun P _ => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    dsimp only; rw [hnc]
    rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
    · have hbij : (Finset.univ.filter fun i : Fin k₁ => b₁ i e₁ ≠ 0).card =
          (Finset.univ.filter fun m : Fin (k₁ + k₂) => B (e_idx.symm m) (emb₁ e₁) ≠ 0).card := by
        refine Finset.card_bij (fun i _ => e_idx (Sum.inl i)) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simp only [Equiv.symm_apply_apply, B, Sum.elim_inl, hext1_1]; exact hi
        · intro i₁ _ i₂ _ h; exact Sum.inl.inj (e_idx.injective h)
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          cases hs : e_idx.symm m with
          | inl i =>
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hs] at hm; simpa only [B, Sum.elim_inl, hext1_1] using hm
            · rw [← hs, Equiv.apply_symm_apply]
          | inr j => rw [hs] at hm; simp only [B, Sum.elim_inr, hext2_1, ne_eq, not_true_eq_false] at hm
      rw [← hbij, ← hnc]; exact hb1_deg e₁
    · have hbij : (Finset.univ.filter fun j : Fin k₂ => b₂ j e₂ ≠ 0).card =
          (Finset.univ.filter fun m : Fin (k₁ + k₂) => B (e_idx.symm m) (emb₂ e₂) ≠ 0).card := by
        refine Finset.card_bij (fun j _ => e_idx (Sum.inr j)) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simp only [Equiv.symm_apply_apply, B, Sum.elim_inr, hext2_2]; exact hj
        · intro j₁ _ j₂ _ h; exact Sum.inr.inj (e_idx.injective h)
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          cases hs : e_idx.symm m with
          | inr j =>
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hs] at hm; simpa only [B, Sum.elim_inr, hext2_2] using hm
            · rw [← hs, Equiv.apply_symm_apply]
          | inl i => rw [hs] at hm; simp only [B, Sum.elim_inl, hext1_2, ne_eq, not_true_eq_false] at hm
      rw [← hbij, ← hnc]; exact hb2_deg e₂

/-- Cut-vertex gluing of two `ConedPlanar` drawings at a shared cut vertex `ι₁ c₁ = ι₂ c₂`. -/
lemma cutVertex_glue_coned {n n₁ n₂ : ℕ} {G : SimpleGraph (Fin n)}
    (ι₁ : Fin n₁ ↪o Fin n) (ι₂ : Fin n₂ ↪o Fin n)
    (c₁ : Fin n₁) (c₂ : Fin n₂) (hc_eq : ι₁ c₁ = ι₂ c₂)
    (hcov : ∀ u : Fin n, u ∈ Set.range ι₁ ∨ u ∈ Set.range ι₂)
    (hinter_c : ∀ u : Fin n, u ∈ Set.range ι₁ → u ∈ Set.range ι₂ → u = ι₁ c₁)
    (hedges : ∀ u v : Fin n, G.Adj u v →
      (u ∈ Set.range ι₁ ∧ v ∈ Set.range ι₁) ∨ (u ∈ Set.range ι₂ ∧ v ∈ Set.range ι₂))
    (r₁ : Fin n₁)
    (hC1 : ConedPlanar (G.comap ι₁) r₁) (hC2 : ConedPlanar (G.comap ι₂) c₂) :
    ConedPlanar G (ι₁ r₁) := by
  let G₁ := G.comap ι₁; let G₂ := G.comap ι₂
  obtain ⟨v₁, p₁, cone₁, hv1_inj, hv1_r, hv1_open, hp1_ok, hp1_disj, hcn1_ok, hcn1_disj⟩ := hC1
  obtain ⟨v₂, p₂, cone₂, hv2_inj, hv2_r, hv2_open, hp2_ok, hp2_disj, hcn2_ok, hcn2_disj⟩ := hC2
  let emb₁ : Edge G₁ → Edge G := fun e => ⟨(ι₁ e.val.1, ι₁ e.val.2), ι₁.lt_iff_lt.mpr e.2.1, e.2.2⟩
  let emb₂ : Edge G₂ → Edge G := fun e => ⟨(ι₂ e.val.1, ι₂ e.val.2), ι₂.lt_iff_lt.mpr e.2.1, e.2.2⟩
  have hemb1_inj : Function.Injective emb₁ := fun e₁ e₂ h => Subtype.ext (Prod.ext
    (ι₁.injective (congr_arg (fun e : Edge G => e.val.1) h))
    (ι₁.injective (congr_arg (fun e : Edge G => e.val.2) h)))
  have hemb2_inj : Function.Injective emb₂ := fun e₁ e₂ h => Subtype.ext (Prod.ext
    (ι₂.injective (congr_arg (fun e : Edge G => e.val.1) h))
    (ι₂.injective (congr_arg (fun e : Edge G => e.val.2) h)))
  have hemb_disj : ∀ e₁ e₂, emb₁ e₁ ≠ emb₂ e₂ := fun e₁ e₂ h => by
    have h1 := hinter_c (ι₁ e₁.val.1) ⟨_, rfl⟩ ⟨_, (congr_arg (fun e : Edge G => e.val.1) h).symm⟩
    have h2 := hinter_c (ι₁ e₁.val.2) ⟨_, rfl⟩ ⟨_, (congr_arg (fun e : Edge G => e.val.2) h).symm⟩
    exact ne_of_lt (ι₁.lt_iff_lt.mpr e₁.2.1) (h1.trans h2.symm)
  have hemb_cov : ∀ e : Edge G, (∃ e₁ : Edge G₁, emb₁ e₁ = e) ∨ (∃ e₂ : Edge G₂, emb₂ e₂ = e) := by
    intro e
    rcases hedges e.val.1 e.val.2 e.2.2 with ⟨⟨u₁, hu1⟩, ⟨w₁, hw1⟩⟩ | ⟨⟨u₂, hu2⟩, ⟨w₂, hw2⟩⟩
    · left; exact ⟨⟨(u₁, w₁), ι₁.lt_iff_lt.mp (by rw [hu1, hw1]; exact e.2.1), SimpleGraph.comap_adj.mpr (by rw [hu1, hw1]; exact e.2.2)⟩,
        Subtype.ext (Prod.ext hu1 hw1)⟩
    · right; exact ⟨⟨(u₂, w₂), ι₂.lt_iff_lt.mp (by rw [hu2, hw2]; exact e.2.1), SimpleGraph.comap_adj.mpr (by rw [hu2, hw2]; exact e.2.2)⟩,
        Subtype.ext (Prod.ext hu2 hw2)⟩
  -- Unify Case 1 (`c₁ = r₁`) and Case 2 (`c₁ ≠ r₁`) via maps `ψ₁` on `G₁` and `ψ₂` on `G₂`!
  by_cases hcr : c₁ = r₁
  · -- Case 1 (`c₁ = r₁`): embed `G₁` in `coneL` and `G₂` in `coneR`!
    subst hcr
    let v : Fin n → Point := fun u =>
      if h1 : u ∈ Set.range ι₁ then coneL (v₁ (Classical.choose h1))
      else coneR (v₂ (Classical.choose ((hcov u).resolve_left h1)))
    have hv_1 : ∀ u₁ : Fin n₁, v (ι₁ u₁) = coneL (v₁ u₁) := fun u₁ => by
      have hex : ι₁ u₁ ∈ Set.range ι₁ := ⟨u₁, rfl⟩
      dsimp only [v]; rw [dif_pos hex]; congr 2; exact ι₁.injective (Classical.choose_spec hex)
    have hv_2 : ∀ u₂ : Fin n₂, v (ι₂ u₂) = coneR (v₂ u₂) := fun u₂ => by
      by_cases h1 : ι₂ u₂ ∈ Set.range ι₁
      · have huc : ι₂ u₂ = ι₁ c₁ := hinter_c _ h1 ⟨u₂, rfl⟩
        have hu2 : u₂ = c₂ := ι₂.injective (huc.trans hc_eq)
        rw [huc, hv_1, hu2, hv1_r, hv2_r, coneL_zero, coneR_zero]
      · dsimp only [v]; rw [dif_neg h1]; congr 2; exact ι₂.injective (Classical.choose_spec ((hcov (ι₂ u₂)).resolve_left h1))
    let p : Edge G → ℝ → Point := fun e t =>
      if h1 : ∃ e₁, emb₁ e₁ = e then coneL (p₁ (Classical.choose h1) t)
      else coneR (p₂ (Classical.choose ((hemb_cov e).resolve_left h1)) t)
    have hp_1 : ∀ e₁ t, p (emb₁ e₁) t = coneL (p₁ e₁ t) := fun e₁ t => by
      have hex : ∃ x, emb₁ x = emb₁ e₁ := ⟨e₁, rfl⟩
      dsimp only [p]; rw [dif_pos hex]; congr 2; exact hemb1_inj (Classical.choose_spec hex)
    have hp_2 : ∀ e₂ t, p (emb₂ e₂) t = coneR (p₂ e₂ t) := fun e₂ t => by
      have hneg : ¬ ∃ e₁, emb₁ e₁ = emb₂ e₂ := by rintro ⟨e₁, h⟩; exact hemb_disj e₁ e₂ h
      dsimp only [p]; rw [dif_neg hneg]; congr 2; exact hemb2_inj (Classical.choose_spec ((hemb_cov (emb₂ e₂)).resolve_left hneg))
    let cone : (u : Fin n) → u ≠ ι₁ c₁ → Point → Point := fun u hu q =>
      if h1 : u ∈ Set.range ι₁ then
        coneL (cone₁ (Classical.choose h1) (fun h => hu (by rw [← Classical.choose_spec h1, h])) q)
      else
        coneR (cone₂ (Classical.choose ((hcov u).resolve_left h1))
          (fun h => hu (by rw [← Classical.choose_spec ((hcov u).resolve_left h1), h, ← hc_eq])) q)
    have hcone_1 : ∀ u₁ (hu1 : u₁ ≠ c₁) q, cone (ι₁ u₁) (fun h => hu1 (ι₁.injective h)) q = coneL (cone₁ u₁ hu1 q) := by
      intro u₁ hu1 q
      have hex : ι₁ u₁ ∈ Set.range ι₁ := ⟨u₁, rfl⟩
      dsimp only [cone]; rw [dif_pos hex]
      have hch : Classical.choose hex = u₁ := ι₁.injective (Classical.choose_spec hex)
      congr 1; grind
    have hcone_2 : ∀ u₂ (hu2 : u₂ ≠ c₂) q, cone (ι₂ u₂) (fun h => hu2 (ι₂.injective (h.trans hc_eq))) q = coneR (cone₂ u₂ hu2 q) := by
      intro u₂ hu2 q
      have hneg : ι₂ u₂ ∉ Set.range ι₁ := fun h => hu2 (ι₂.injective ((hinter_c _ h ⟨u₂, rfl⟩).trans hc_eq))
      dsimp only [cone]; rw [dif_neg hneg]
      have hch : Classical.choose ((hcov (ι₂ u₂)).resolve_left hneg) = u₂ := ι₂.injective (Classical.choose_spec ((hcov (ι₂ u₂)).resolve_left hneg))
      congr 1; grind
    have hv_zero_iff : ∀ u, v u = (0, 0) ↔ u = ι₁ c₁ := fun u => by
      constructor
      · intro hv0
        rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
        · rw [hv_1] at hv0
          have := coneL_inj (hv0.trans coneL_zero.symm)
          rw [← hv1_r] at this; rw [hv1_inj this]
        · rw [hv_2] at hv0
          have := coneR_inj (hv0.trans coneR_zero.symm)
          rw [← hv2_r] at this; rw [hv2_inj this, ← hc_eq]
      · rintro rfl; rw [hv_1, hv1_r, coneL_zero]
    refine ⟨v, p, cone, ?_, by rw [hv_1, hv1_r, coneL_zero], ?_, ?_, ?_, ?_, ?_⟩
    · intro u w huw
      rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩ <;> rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
      · rw [hv_1, hv_1] at huw; rw [hv1_inj (coneL_inj huw)]
      · by_cases h1 : u₁ = c₁
        · subst h1; rw [hv_1, hv1_r, coneL_zero] at huw; exact ((hv_zero_iff (ι₂ w₂)).mp huw.symm).symm
        · by_cases h2 : w₂ = c₂
          · subst h2; rw [hv_2, hv2_r, coneR_zero] at huw; exact ((hv_zero_iff (ι₁ u₁)).mp huw).trans hc_eq
          · rw [hv_1, hv_2] at huw
            exact False.elim (Set.disjoint_left.mp disjoint_coneL_up_coneR_up
              ⟨_, stdConeOpen_subset_up (hv1_open u₁ h1), rfl⟩ ⟨_, stdConeOpen_subset_up (hv2_open w₂ h2), huw.symm⟩)
      · by_cases h2 : u₂ = c₂
        · subst h2; rw [hv_2, hv2_r, coneR_zero] at huw; exact hc_eq.symm.trans ((hv_zero_iff (ι₁ w₁)).mp huw.symm).symm
        · by_cases h1 : w₁ = c₁
          · subst h1; rw [hv_1, hv1_r, coneL_zero] at huw; exact (hv_zero_iff (ι₂ u₂)).mp huw
          · rw [hv_2, hv_1] at huw
            exact False.elim (Set.disjoint_left.mp disjoint_coneL_up_coneR_up
              ⟨_, stdConeOpen_subset_up (hv1_open w₁ h1), rfl⟩ ⟨_, stdConeOpen_subset_up (hv2_open u₂ h2), huw⟩)
      · rw [hv_2, hv_2] at huw; rw [hv2_inj (coneR_inj huw)]
    · intro u hu
      rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · rw [hv_1]; exact coneL_maps_up_to_open (stdConeOpen_subset_up (hv1_open u₁ (fun h => hu (congrArg ι₁ h))))
      · rw [hv_2]; exact coneR_maps_up_to_open (stdConeOpen_subset_up (hv2_open u₂ (fun h => hu (by rw [h, ← hc_eq]))))
    · intro e
      rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
      · obtain ⟨hc, hinj, h0, h1, hop, hdv⟩ := hp1_ok e₁
        have hpeq : p (emb₁ e₁) = coneL ∘ p₁ e₁ := funext (hp_1 e₁)
        rw [hpeq]
        refine ⟨coneL_continuous.comp_continuousOn hc, coneL_inj.injOn.comp hinj (fun _ _ => Set.mem_univ _),
          by dsimp only [Function.comp]; rw [h0, ← hv_1],
          by dsimp only [Function.comp]; rw [h1, ← hv_1],
          fun _ ⟨t, ht, hEq⟩ => hEq ▸ coneL_maps_up_to_open (stdConeOpen_subset_up (hop ⟨t, ht, rfl⟩)), ?_⟩
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
        rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
        · rw [hv_1] at hw; exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨w₁, coneL_inj hw⟩
        · by_cases h2 : w₂ = c₂
          · subst h2; rw [hv_2, hv2_r, coneR_zero, ← coneL_zero, ← hv1_r] at hw
            exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨c₁, coneL_inj hw⟩
          · rw [hv_2] at hw
            exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
              ⟨_, stdConeOpen_subset_up (hop ⟨t, ht, rfl⟩), rfl⟩ ⟨_, stdConeOpen_subset_up (hv2_open w₂ h2), hw⟩
      · obtain ⟨hc, hinj, h0, h1, hop, hdv⟩ := hp2_ok e₂
        have hpeq : p (emb₂ e₂) = coneR ∘ p₂ e₂ := funext (hp_2 e₂)
        rw [hpeq]
        refine ⟨coneR_continuous.comp_continuousOn hc, coneR_inj.injOn.comp hinj (fun _ _ => Set.mem_univ _),
          by dsimp only [Function.comp]; rw [h0, ← hv_2],
          by dsimp only [Function.comp]; rw [h1, ← hv_2],
          fun _ ⟨t, ht, hEq⟩ => hEq ▸ coneR_maps_up_to_open (stdConeOpen_subset_up (hop ⟨t, ht, rfl⟩)), ?_⟩
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
        rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
        · by_cases h1 : w₁ = c₁
          · subst h1; rw [hv_1, hv1_r, coneL_zero, ← coneR_zero, ← hv2_r] at hw
            exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨c₂, coneR_inj hw⟩
          · rw [hv_1] at hw
            exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
              ⟨_, stdConeOpen_subset_up (hv1_open w₁ h1), hw⟩ ⟨_, stdConeOpen_subset_up (hop ⟨t, ht, rfl⟩), rfl⟩
        · rw [hv_2] at hw; exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨w₂, coneR_inj hw⟩
    · intro e f hef
      rw [Set.disjoint_left]; rintro _ ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hEq⟩
      rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩ <;> rcases hemb_cov f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
      · rw [hp_1, hp_1] at hEq
        exact Set.disjoint_left.mp (hp1_disj e₁ f₁ (fun h => hef (congrArg emb₁ h))) ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, coneL_inj hEq⟩
      · rw [hp_1, hp_2] at hEq
        exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
          ⟨_, stdConeOpen_subset_up ((hp1_ok e₁).2.2.2.2.1 ⟨t₁, ht1, rfl⟩), rfl⟩
          ⟨_, stdConeOpen_subset_up ((hp2_ok f₂).2.2.2.2.1 ⟨t₂, ht2, rfl⟩), hEq⟩
      · rw [hp_2, hp_1] at hEq
        exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
          ⟨_, stdConeOpen_subset_up ((hp1_ok f₁).2.2.2.2.1 ⟨t₂, ht2, rfl⟩), hEq⟩
          ⟨_, stdConeOpen_subset_up ((hp2_ok e₂).2.2.2.2.1 ⟨t₁, ht1, rfl⟩), rfl⟩
      · rw [hp_2, hp_2] at hEq
        exact Set.disjoint_left.mp (hp2_disj e₂ f₂ (fun h => hef (congrArg emb₂ h))) ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, coneR_inj hEq⟩
    · intro u hu
      rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · have hu1 : u₁ ≠ c₁ := fun h => hu (congrArg ι₁ h)
        obtain ⟨hc, hinj, h0, hop, hdv, hdp⟩ := hcn1_ok u₁ hu1
        have hceq : cone (ι₁ u₁) hu = coneL ∘ cone₁ u₁ hu1 := funext (hcone_1 u₁ hu1)
        rw [hceq]
        refine ⟨coneL_continuous.comp_continuousOn hc, coneL_inj.injOn.comp hinj (fun _ _ => Set.mem_univ _),
          by dsimp only [Function.comp]; rw [h0, hv_1],
          fun _ ⟨q, hq, hEq⟩ => hEq ▸ coneL_maps_up_to_open (stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩)), ?_, ?_⟩
        · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hw⟩
          rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
          · rw [hv_1] at hw; exact Set.disjoint_left.mp hdv ⟨q, hq, rfl⟩ ⟨w₁, coneL_inj hw⟩
          · by_cases h2 : w₂ = c₂
            · subst h2; rw [hv_2, hv2_r, coneR_zero, ← coneL_zero, ← hv1_r] at hw
              exact Set.disjoint_left.mp hdv ⟨q, hq, rfl⟩ ⟨c₁, coneL_inj hw⟩
            · rw [hv_2] at hw
              exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
                ⟨_, stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩), rfl⟩ ⟨_, stdConeOpen_subset_up (hv2_open w₂ h2), hw⟩
        · intro e; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, hEq⟩
          rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
          · rw [hp_1] at hEq; exact Set.disjoint_left.mp (hdp e₁) ⟨q, hq, rfl⟩ ⟨t, ht, coneL_inj hEq⟩
          · rw [hp_2] at hEq
            exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
              ⟨_, stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩), rfl⟩
              ⟨_, stdConeOpen_subset_up ((hp2_ok e₂).2.2.2.2.1 ⟨t, ht, rfl⟩), hEq⟩
      · have hu2 : u₂ ≠ c₂ := fun h => hu (by rw [h, ← hc_eq])
        obtain ⟨hc, hinj, h0, hop, hdv, hdp⟩ := hcn2_ok u₂ hu2
        have hceq : cone (ι₂ u₂) hu = coneR ∘ cone₂ u₂ hu2 := funext (hcone_2 u₂ hu2)
        rw [hceq]
        refine ⟨coneR_continuous.comp_continuousOn hc, coneR_inj.injOn.comp hinj (fun _ _ => Set.mem_univ _),
          by dsimp only [Function.comp]; rw [h0, hv_2],
          fun _ ⟨q, hq, hEq⟩ => hEq ▸ coneR_maps_up_to_open (stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩)), ?_, ?_⟩
        · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hw⟩
          rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
          · by_cases h1 : w₁ = c₁
            · subst h1; rw [hv_1, hv1_r, coneL_zero, ← coneR_zero, ← hv2_r] at hw
              exact Set.disjoint_left.mp hdv ⟨q, hq, rfl⟩ ⟨c₂, coneR_inj hw⟩
            · rw [hv_1] at hw
              exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
                ⟨_, stdConeOpen_subset_up (hv1_open w₁ h1), hw⟩ ⟨_, stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩), rfl⟩
          · rw [hv_2] at hw; exact Set.disjoint_left.mp hdv ⟨q, hq, rfl⟩ ⟨w₂, coneR_inj hw⟩
        · intro e; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, hEq⟩
          rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
          · rw [hp_1] at hEq
            exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
              ⟨_, stdConeOpen_subset_up ((hp1_ok e₁).2.2.2.2.1 ⟨t, ht, rfl⟩), hEq⟩
              ⟨_, stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩), rfl⟩
          · rw [hp_2] at hEq; exact Set.disjoint_left.mp (hdp e₂) ⟨q, hq, rfl⟩ ⟨t, ht, coneR_inj hEq⟩
    · intro u hu w hw huw
      rw [Set.disjoint_left]; rintro _ ⟨q₁, hq1, rfl⟩ ⟨q₂, hq2, hEq⟩
      rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩ <;> rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
      · have hu1 : u₁ ≠ c₁ := fun h => hu (congrArg ι₁ h)
        have hw1 : w₁ ≠ c₁ := fun h => hw (congrArg ι₁ h)
        rw [hcone_1 u₁ hu1, hcone_1 w₁ hw1] at hEq
        exact Set.disjoint_left.mp (hcn1_disj u₁ hu1 w₁ hw1 (fun h => huw (congrArg ι₁ h)))
          ⟨q₁, hq1, rfl⟩ ⟨q₂, hq2, coneL_inj hEq⟩
      · have hu1 : u₁ ≠ c₁ := fun h => hu (congrArg ι₁ h)
        have hw2 : w₂ ≠ c₂ := fun h => hw (by rw [h, ← hc_eq])
        rw [hcone_1 u₁ hu1, hcone_2 w₂ hw2] at hEq
        exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
          ⟨_, stdConeOpen_subset_up ((hcn1_ok u₁ hu1).2.2.2.1 ⟨q₁, hq1, rfl⟩), rfl⟩
          ⟨_, stdConeOpen_subset_up ((hcn2_ok w₂ hw2).2.2.2.1 ⟨q₂, hq2, rfl⟩), hEq⟩
      · have hu2 : u₂ ≠ c₂ := fun h => hu (by rw [h, ← hc_eq])
        have hw1 : w₁ ≠ c₁ := fun h => hw (congrArg ι₁ h)
        rw [hcone_2 u₂ hu2, hcone_1 w₁ hw1] at hEq
        exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up
          ⟨_, stdConeOpen_subset_up ((hcn1_ok w₁ hw1).2.2.2.1 ⟨q₂, hq2, rfl⟩), hEq⟩
          ⟨_, stdConeOpen_subset_up ((hcn2_ok u₂ hu2).2.2.2.1 ⟨q₁, hq1, rfl⟩), rfl⟩
      · have hu2 : u₂ ≠ c₂ := fun h => hu (by rw [h, ← hc_eq])
        have hw2 : w₂ ≠ c₂ := fun h => hw (by rw [h, ← hc_eq])
        rw [hcone_2 u₂ hu2, hcone_2 w₂ hw2] at hEq
        exact Set.disjoint_left.mp (hcn2_disj u₂ hu2 w₂ hw2 (fun h => huw (congrArg ι₂ h)))
          ⟨q₁, hq1, rfl⟩ ⟨q₂, hq2, coneR_inj hEq⟩
  · -- Case 2 (`c₁ ≠ r₁`): keep `G₁`, shrink `cone₁ c₁` to `cone₁ c₁ ∘ coneL`, and embed `G₂` in `ψ := cone₁ c₁ ∘ coneR`!
    obtain ⟨hcc_cont, hcc_inj, hcc_zero, hcc_open, hcc_dv, hcc_dp⟩ := hcn1_ok c₁ hcr
    let ψ : Point → Point := fun q => cone₁ c₁ hcr (coneR q)
    have hψ_cont : ContinuousOn ψ stdConeClosed :=
      hcc_cont.comp coneR_continuous.continuousOn (fun _ hq => coneR_maps_closed hq)
    have hψ_inj : InjOn ψ stdConeClosed :=
      hcc_inj.comp coneR_inj.injOn (fun _ hq => coneR_maps_closed hq)
    have hψ_zero : ψ (0, 0) = v₁ c₁ := by dsimp only [ψ]; rw [coneR_zero, hcc_zero]
    have hψ_up_in : ∀ q ∈ stdConeUp, ψ q ∈ cone₁ c₁ hcr '' stdConeUp := fun q hq =>
      ⟨coneR q, stdConeOpen_subset_up (coneR_maps_up_to_open hq), rfl⟩
    let v : Fin n → Point := fun u =>
      if h1 : u ∈ Set.range ι₁ then v₁ (Classical.choose h1)
      else ψ (v₂ (Classical.choose ((hcov u).resolve_left h1)))
    have hv_1 : ∀ u₁ : Fin n₁, v (ι₁ u₁) = v₁ u₁ := fun u₁ => by
      have hex : ι₁ u₁ ∈ Set.range ι₁ := ⟨u₁, rfl⟩
      dsimp only [v]; rw [dif_pos hex]; congr 1; exact ι₁.injective (Classical.choose_spec hex)
    have hv_2 : ∀ u₂ : Fin n₂, v (ι₂ u₂) = ψ (v₂ u₂) := fun u₂ => by
      by_cases h1 : ι₂ u₂ ∈ Set.range ι₁
      · have huc : ι₂ u₂ = ι₁ c₁ := hinter_c _ h1 ⟨u₂, rfl⟩
        have hu2 : u₂ = c₂ := ι₂.injective (huc.trans hc_eq)
        rw [huc, hv_1, hu2, hv2_r, hψ_zero]
      · dsimp only [v]; rw [dif_neg h1]; congr 2; exact ι₂.injective (Classical.choose_spec ((hcov (ι₂ u₂)).resolve_left h1))
    let p : Edge G → ℝ → Point := fun e t =>
      if h1 : ∃ e₁, emb₁ e₁ = e then p₁ (Classical.choose h1) t
      else ψ (p₂ (Classical.choose ((hemb_cov e).resolve_left h1)) t)
    have hp_1 : ∀ e₁ t, p (emb₁ e₁) t = p₁ e₁ t := fun e₁ t => by
      have hex : ∃ x, emb₁ x = emb₁ e₁ := ⟨e₁, rfl⟩
      dsimp only [p]; rw [dif_pos hex]; congr 1; exact hemb1_inj (Classical.choose_spec hex)
    have hp_2 : ∀ e₂ t, p (emb₂ e₂) t = ψ (p₂ e₂ t) := fun e₂ t => by
      have hneg : ¬ ∃ e₁, emb₁ e₁ = emb₂ e₂ := by rintro ⟨e₁, h⟩; exact hemb_disj e₁ e₂ h
      dsimp only [p]; rw [dif_neg hneg]; congr 2; exact hemb2_inj (Classical.choose_spec ((hemb_cov (emb₂ e₂)).resolve_left hneg))
    have hp2_cl : ∀ e₂ t, t ∈ Icc (0 : ℝ) 1 → p₂ e₂ t ∈ stdConeClosed := fun e₂ t ht => by
      by_cases h0 : t = 0
      · subst h0; rw [(hp2_ok e₂).2.2.1]
        by_cases h1 : e₂.val.1 = c₂; rw [h1, hv2_r]; exact ⟨le_rfl, by norm_num, zero_le_one⟩
        exact stdConeUp_subset_closed (stdConeOpen_subset_up (hv2_open _ h1))
      · by_cases h1 : t = 1
        · subst h1; rw [(hp2_ok e₂).2.2.2.1]
          by_cases h2 : e₂.val.2 = c₂; rw [h2, hv2_r]; exact ⟨le_rfl, by norm_num, zero_le_one⟩
          exact stdConeUp_subset_closed (stdConeOpen_subset_up (hv2_open _ h2))
        · exact stdConeUp_subset_closed (stdConeOpen_subset_up ((hp2_ok e₂).2.2.2.2.1 ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩, rfl⟩))
    let cone : (u : Fin n) → u ≠ ι₁ r₁ → Point → Point := fun u hu q =>
      if h1 : u ∈ Set.range ι₁ then
        let u₁ := Classical.choose h1
        if hc1 : u₁ = c₁ then cone₁ c₁ hcr (coneL q)
        else cone₁ u₁ (fun h => hu (by dsimp only [u₁] at h; rw [← Classical.choose_spec h1, h])) q
      else
        ψ (cone₂ (Classical.choose ((hcov u).resolve_left h1))
          (fun h => h1 (by rw [← Classical.choose_spec ((hcov u).resolve_left h1), h, ← hc_eq]; exact ⟨c₁, rfl⟩)) q)
    have hcone_c : ∀ q, cone (ι₁ c₁) (fun h => hcr (ι₁.injective h)) q = cone₁ c₁ hcr (coneL q) := fun q => by
      have hex : ι₁ c₁ ∈ Set.range ι₁ := ⟨c₁, rfl⟩
      dsimp only [cone]; rw [dif_pos hex]
      have hch : Classical.choose hex = c₁ := ι₁.injective (Classical.choose_spec hex)
      rw [dif_pos hch]
    have hcone_1 : ∀ u₁ (hu1 : u₁ ≠ r₁) (huc : u₁ ≠ c₁) q,
        cone (ι₁ u₁) (fun h => hu1 (ι₁.injective h)) q = cone₁ u₁ hu1 q := fun u₁ hu1 huc q => by
      have hex : ι₁ u₁ ∈ Set.range ι₁ := ⟨u₁, rfl⟩
      dsimp only [cone]; rw [dif_pos hex]
      have hch : Classical.choose hex = u₁ := ι₁.injective (Classical.choose_spec hex)
      rw [dif_neg (by rwa [hch])]; grind
    have hcone_2 : ∀ u₂ (hu2 : u₂ ≠ c₂) (hur : ι₂ u₂ ≠ ι₁ r₁) q,
        cone (ι₂ u₂) hur q = ψ (cone₂ u₂ hu2 q) := fun u₂ hu2 hur q => by
      have hneg : ι₂ u₂ ∉ Set.range ι₁ := fun h => hu2 (ι₂.injective ((hinter_c _ h ⟨u₂, rfl⟩).trans hc_eq))
      dsimp only [cone]; rw [dif_neg hneg]
      have hch : Classical.choose ((hcov (ι₂ u₂)).resolve_left hneg) = u₂ := ι₂.injective (Classical.choose_spec ((hcov (ι₂ u₂)).resolve_left hneg))
      congr 1; grind
    have hdisj_L_R : Disjoint (cone₁ c₁ hcr '' (coneL '' stdConeUp)) (cone₁ c₁ hcr '' (coneR '' stdConeUp)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q₁, hq1, rfl⟩ ⟨q₂, hq2, hEq⟩
      have h1cl : q₁ ∈ stdConeClosed := by obtain ⟨a, ha, rfl⟩ := hq1; exact coneL_maps_closed (stdConeUp_subset_closed ha)
      have h2cl : q₂ ∈ stdConeClosed := by obtain ⟨b, hb, rfl⟩ := hq2; exact coneR_maps_closed (stdConeUp_subset_closed hb)
      exact Set.disjoint_left.mp disjoint_coneL_up_coneR_up hq1 ((hcc_inj h2cl h1cl hEq) ▸ hq2)
    refine ⟨v, p, cone, ?_, by rw [hv_1, hv1_r], ?_, ?_, ?_, ?_, ?_⟩
    · intro u w huw
      rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩ <;> rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
      · rw [hv_1, hv_1] at huw; rw [hv1_inj huw]
      · by_cases h2 : w₂ = c₂
        · subst h2; rw [hv_1, hv_2, hv2_r, hψ_zero] at huw; rw [hv1_inj huw, hc_eq]
        · rw [hv_1, hv_2] at huw
          exact False.elim (Set.disjoint_left.mp hcc_dv (hψ_up_in _ (stdConeOpen_subset_up (hv2_open w₂ h2))) ⟨u₁, huw⟩)
      · by_cases h2 : u₂ = c₂
        · subst h2; rw [hv_2, hv2_r, hψ_zero, hv_1] at huw; rw [← hv1_inj huw, hc_eq]
        · rw [hv_2, hv_1] at huw
          exact False.elim (Set.disjoint_left.mp hcc_dv (hψ_up_in _ (stdConeOpen_subset_up (hv2_open u₂ h2))) ⟨w₁, huw.symm⟩)
      · rw [hv_2, hv_2] at huw
        have hu2_cl : v₂ u₂ ∈ stdConeClosed := by
          by_cases h : u₂ = c₂; rw [h, hv2_r]; exact ⟨le_rfl, by norm_num, zero_le_one⟩
          exact stdConeUp_subset_closed (stdConeOpen_subset_up (hv2_open u₂ h))
        have hw2_cl : v₂ w₂ ∈ stdConeClosed := by
          by_cases h : w₂ = c₂; rw [h, hv2_r]; exact ⟨le_rfl, by norm_num, zero_le_one⟩
          exact stdConeUp_subset_closed (stdConeOpen_subset_up (hv2_open w₂ h))
        rw [hv2_inj (hψ_inj hu2_cl hw2_cl huw)]
    · intro u hu
      rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · rw [hv_1]; exact hv1_open u₁ (fun h => hu (congrArg ι₁ h))
      · by_cases h2 : u₂ = c₂
        · subst h2; rw [← hc_eq, hv_1]; exact hv1_open c₁ hcr
        · rw [hv_2]; exact hcc_open (hψ_up_in _ (stdConeOpen_subset_up (hv2_open u₂ h2)))
    · intro e
      rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
      · obtain ⟨hc, hinj, h0, h1, hop, hdv⟩ := hp1_ok e₁
        have hpeq : p (emb₁ e₁) = p₁ e₁ := funext (hp_1 e₁)
        rw [hpeq]
        refine ⟨hc, hinj, by rw [h0, ← hv_1], by rw [h1, ← hv_1], hop, ?_⟩
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
        rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
        · rw [hv_1] at hw; exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨w₁, hw⟩
        · by_cases h2 : w₂ = c₂
          · subst h2; rw [← hc_eq, hv_1] at hw; exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨c₁, hw⟩
          · rw [hv_2] at hw
            exact Set.disjoint_left.mp (hcc_dp e₁) (hψ_up_in _ (stdConeOpen_subset_up (hv2_open w₂ h2))) ⟨t, ht, hw.symm⟩
      · obtain ⟨hc, hinj, h0, h1, hop, hdv⟩ := hp2_ok e₂
        have hpeq : p (emb₂ e₂) = ψ ∘ p₂ e₂ := funext (hp_2 e₂)
        rw [hpeq]
        refine ⟨hψ_cont.comp hc (hp2_cl e₂), hψ_inj.comp hinj (hp2_cl e₂),
          by dsimp only [Function.comp]; rw [h0, ← hv_2],
          by dsimp only [Function.comp]; rw [h1, ← hv_2],
          fun _ ⟨t, ht, hEq⟩ => hEq ▸ hcc_open (hψ_up_in _ (stdConeOpen_subset_up (hop ⟨t, ht, rfl⟩))), ?_⟩
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
        rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
        · rw [hv_1] at hw
          exact Set.disjoint_left.mp hcc_dv (hψ_up_in _ (stdConeOpen_subset_up (hop ⟨t, ht, rfl⟩))) ⟨w₁, hw⟩
        · rw [hv_2] at hw
          have hw2_cl : v₂ w₂ ∈ stdConeClosed := by
            by_cases h : w₂ = c₂; rw [h, hv2_r]; exact ⟨le_rfl, by norm_num, zero_le_one⟩
            exact stdConeUp_subset_closed (stdConeOpen_subset_up (hv2_open w₂ h))
          exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨w₂, hψ_inj hw2_cl (hp2_cl e₂ t ⟨ht.1.le, ht.2.le⟩) hw⟩
    · intro e f hef
      rw [Set.disjoint_left]; rintro _ ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hEq⟩
      rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩ <;> rcases hemb_cov f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
      · rw [hp_1, hp_1] at hEq
        exact Set.disjoint_left.mp (hp1_disj e₁ f₁ (fun h => hef (congrArg emb₁ h))) ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hEq⟩
      · rw [hp_1, hp_2] at hEq
        exact Set.disjoint_left.mp (hcc_dp e₁) (hψ_up_in _ (stdConeOpen_subset_up ((hp2_ok f₂).2.2.2.2.1 ⟨t₂, ht2, rfl⟩))) ⟨t₁, ht1, hEq.symm⟩
      · rw [hp_2, hp_1] at hEq
        exact Set.disjoint_left.mp (hcc_dp f₁) (hψ_up_in _ (stdConeOpen_subset_up ((hp2_ok e₂).2.2.2.2.1 ⟨t₁, ht1, rfl⟩))) ⟨t₂, ht2, hEq⟩
      · rw [hp_2, hp_2] at hEq
        exact Set.disjoint_left.mp (hp2_disj e₂ f₂ (fun h => hef (congrArg emb₂ h))) ⟨t₁, ht1, rfl⟩
          ⟨t₂, ht2, hψ_inj (hp2_cl f₂ t₂ ⟨ht2.1.le, ht2.2.le⟩) (hp2_cl e₂ t₁ ⟨ht1.1.le, ht1.2.le⟩) hEq⟩
    · intro u hu
      rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · have hu1 : u₁ ≠ r₁ := fun h => hu (congrArg ι₁ h)
        by_cases huc : u₁ = c₁
        · subst u₁
          have hceq : cone (ι₁ c₁) hu = cone₁ c₁ hcr ∘ coneL := funext hcone_c
          rw [hceq]
          refine ⟨hcc_cont.comp coneL_continuous.continuousOn (fun _ hq => coneL_maps_closed hq),
            hcc_inj.comp coneL_inj.injOn (fun _ hq => coneL_maps_closed hq),
            by dsimp only [Function.comp]; rw [coneL_zero, hcc_zero, hv_1],
            fun _ ⟨q, hq, hEq⟩ => hEq ▸ hcc_open ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩, ?_, ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hw⟩
            rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
            · rw [hv_1] at hw; exact Set.disjoint_left.mp hcc_dv ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩ ⟨w₁, hw⟩
            · by_cases h2 : w₂ = c₂
              · subst h2; rw [← hc_eq, hv_1] at hw
                exact Set.disjoint_left.mp hcc_dv ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩ ⟨c₁, hw⟩
              · rw [hv_2] at hw
                exact Set.disjoint_left.mp hdisj_L_R ⟨coneL q, ⟨q, hq, rfl⟩, rfl⟩
                  ⟨coneR (v₂ w₂), ⟨v₂ w₂, stdConeOpen_subset_up (hv2_open w₂ h2), rfl⟩, hw⟩
          · intro e; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, hEq⟩
            rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
            · rw [hp_1] at hEq
              exact Set.disjoint_left.mp (hcc_dp e₁) ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩ ⟨t, ht, hEq⟩
            · rw [hp_2] at hEq
              exact Set.disjoint_left.mp hdisj_L_R ⟨coneL q, ⟨q, hq, rfl⟩, rfl⟩
                ⟨coneR (p₂ e₂ t), ⟨p₂ e₂ t, stdConeOpen_subset_up ((hp2_ok e₂).2.2.2.2.1 ⟨t, ht, rfl⟩), rfl⟩, hEq⟩
        · obtain ⟨hc, hinj, h0, hop, hdv, hdp⟩ := hcn1_ok u₁ hu1
          have hceq : cone (ι₁ u₁) hu = cone₁ u₁ hu1 := funext (hcone_1 u₁ hu1 huc)
          rw [hceq]
          refine ⟨hc, hinj, by rw [h0, hv_1], hop, ?_, ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hw⟩
            rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
            · rw [hv_1] at hw; exact Set.disjoint_left.mp hdv ⟨q, hq, rfl⟩ ⟨w₁, hw⟩
            · by_cases h2 : w₂ = c₂
              · subst h2; rw [← hc_eq, hv_1] at hw; exact Set.disjoint_left.mp hdv ⟨q, hq, rfl⟩ ⟨c₁, hw⟩
              · rw [hv_2] at hw
                exact Set.disjoint_left.mp (hcn1_disj u₁ hu1 c₁ hcr huc) ⟨q, hq, rfl⟩
                  (hw ▸ hψ_up_in _ (stdConeOpen_subset_up (hv2_open w₂ h2)))
          · intro e; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, hEq⟩
            rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
            · rw [hp_1] at hEq; exact Set.disjoint_left.mp (hdp e₁) ⟨q, hq, rfl⟩ ⟨t, ht, hEq⟩
            · rw [hp_2] at hEq
              exact Set.disjoint_left.mp (hcn1_disj u₁ hu1 c₁ hcr huc) ⟨q, hq, rfl⟩
                (hEq ▸ hψ_up_in _ (stdConeOpen_subset_up ((hp2_ok e₂).2.2.2.2.1 ⟨t, ht, rfl⟩)))
      · by_cases h2 : u₂ = c₂
        · subst u₂
          have hceq : cone (ι₂ c₂) hu = cone₁ c₁ hcr ∘ coneL := by
            funext q; simpa only [← hc_eq, Function.comp] using hcone_c q
          rw [hceq]
          refine ⟨hcc_cont.comp coneL_continuous.continuousOn (fun _ hq => coneL_maps_closed hq),
            hcc_inj.comp coneL_inj.injOn (fun _ hq => coneL_maps_closed hq),
            by dsimp only [Function.comp]; rw [coneL_zero, hcc_zero, ← hc_eq, hv_1],
            fun _ ⟨q, hq, hEq⟩ => hEq ▸ hcc_open ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩, ?_, ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hw⟩
            rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
            · rw [hv_1] at hw; exact Set.disjoint_left.mp hcc_dv ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩ ⟨w₁, hw⟩
            · by_cases hw2 : w₂ = c₂
              · subst hw2; rw [← hc_eq, hv_1] at hw
                exact Set.disjoint_left.mp hcc_dv ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩ ⟨c₁, hw⟩
              · rw [hv_2] at hw
                exact Set.disjoint_left.mp hdisj_L_R ⟨coneL q, ⟨q, hq, rfl⟩, rfl⟩
                  ⟨coneR (v₂ w₂), ⟨v₂ w₂, stdConeOpen_subset_up (hv2_open w₂ hw2), rfl⟩, hw⟩
          · intro e; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, hEq⟩
            rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
            · rw [hp_1] at hEq
              exact Set.disjoint_left.mp (hcc_dp e₁) ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩ ⟨t, ht, hEq⟩
            · rw [hp_2] at hEq
              exact Set.disjoint_left.mp hdisj_L_R ⟨coneL q, ⟨q, hq, rfl⟩, rfl⟩
                ⟨coneR (p₂ e₂ t), ⟨p₂ e₂ t, stdConeOpen_subset_up ((hp2_ok e₂).2.2.2.2.1 ⟨t, ht, rfl⟩), rfl⟩, hEq⟩
        · obtain ⟨hc, hinj, h0, hop, hdv, hdp⟩ := hcn2_ok u₂ h2
          have hcn2_cl : ∀ q ∈ stdConeClosed, cone₂ u₂ h2 q ∈ stdConeClosed := fun q hq => by
            by_cases hq0 : q = (0, 0)
            · rw [hq0, h0]; exact stdConeUp_subset_closed (stdConeOpen_subset_up (hv2_open u₂ h2))
            · have hq_up : q ∈ stdConeUp := ⟨lt_of_le_of_ne hq.1 (fun h => hq0 (Prod.ext (by have := abs_le.mp hq.2.1; linarith) h.symm)), hq.2.1, hq.2.2⟩
              exact stdConeUp_subset_closed (stdConeOpen_subset_up (hop ⟨q, hq_up, rfl⟩))
          have hceq : cone (ι₂ u₂) hu = ψ ∘ cone₂ u₂ h2 := funext (hcone_2 u₂ h2 hu)
          rw [hceq]
          refine ⟨hψ_cont.comp hc hcn2_cl, hψ_inj.comp hinj hcn2_cl,
            by dsimp only [Function.comp]; rw [h0, hv_2],
            fun _ ⟨q, hq, hEq⟩ => hEq ▸ hcc_open (hψ_up_in _ (stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩))), ?_, ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨w, hw⟩
            rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
            · rw [hv_1] at hw
              exact Set.disjoint_left.mp hcc_dv (hψ_up_in _ (stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩))) ⟨w₁, hw⟩
            · rw [hv_2] at hw
              have hw2_cl : v₂ w₂ ∈ stdConeClosed := by
                by_cases h : w₂ = c₂; rw [h, hv2_r]; exact ⟨le_rfl, by norm_num, zero_le_one⟩
                exact stdConeUp_subset_closed (stdConeOpen_subset_up (hv2_open w₂ h))
              exact Set.disjoint_left.mp hdv ⟨q, hq, rfl⟩ ⟨w₂, hψ_inj hw2_cl (hcn2_cl q (stdConeUp_subset_closed hq)) hw⟩
          · intro e; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨t, ht, hEq⟩
            rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
            · rw [hp_1] at hEq
              exact Set.disjoint_left.mp (hcc_dp e₁) (hψ_up_in _ (stdConeOpen_subset_up (hop ⟨q, hq, rfl⟩))) ⟨t, ht, hEq⟩
            · rw [hp_2] at hEq
              exact Set.disjoint_left.mp (hdp e₂) ⟨q, hq, rfl⟩
                ⟨t, ht, hψ_inj (hp2_cl e₂ t ⟨ht.1.le, ht.2.le⟩) (hcn2_cl q (stdConeUp_subset_closed hq)) hEq⟩
    · -- Pairwise disjointness of cones in Case 2!
      have hcone_loc : ∀ (u : Fin n) (hu : u ≠ ι₁ r₁),
          (u = ι₁ c₁ ∧ cone u hu '' stdConeUp ⊆ cone₁ c₁ hcr '' (coneL '' stdConeUp)) ∨
          (∃ (u₁ : Fin n₁) (hu1 : u₁ ≠ r₁), u₁ ≠ c₁ ∧ u = ι₁ u₁ ∧ cone u hu '' stdConeUp = cone₁ u₁ hu1 '' stdConeUp) ∨
          (∃ (u₂ : Fin n₂) (hu2 : u₂ ≠ c₂), u = ι₂ u₂ ∧ cone u hu '' stdConeUp = ψ '' (cone₂ u₂ hu2 '' stdConeUp)) := by
        intro u hu
        rcases hcov u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
        · by_cases huc : u₁ = c₁
          · subst huc; left; refine ⟨rfl, ?_⟩
            rintro _ ⟨q, hq, rfl⟩; rw [hcone_c]; exact ⟨coneL q, ⟨q, hq, rfl⟩, rfl⟩
          · right; left; refine ⟨u₁, fun h => hu (congrArg ι₁ h), huc, rfl, ?_⟩
            ext x; simp only [Set.mem_image]; constructor
            · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (hcone_1 u₁ _ huc q).symm⟩
            · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, hcone_1 u₁ _ huc q⟩
        · by_cases h2 : u₂ = c₂
          · subst u₂; left; refine ⟨hc_eq.symm, ?_⟩
            rintro _ ⟨q, hq, rfl⟩
            have : cone (ι₂ c₂) hu q = cone₁ c₁ hcr (coneL q) := by simpa only [← hc_eq] using hcone_c q
            rw [this]; exact ⟨coneL q, ⟨q, hq, rfl⟩, rfl⟩
          · right; right; refine ⟨u₂, h2, rfl, ?_⟩
            ext x; simp only [Set.mem_image]; constructor
            · rintro ⟨q, hq, rfl⟩; rw [hcone_2 u₂ h2 hu q]; exact ⟨cone₂ u₂ h2 q, ⟨q, hq, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, hcone_2 u₂ h2 hu q⟩
      intro u hu w hw huw
      rcases hcone_loc u hu with ⟨rfl, hLu⟩ | ⟨u₁, hu1, huc, rfl, h1u⟩ | ⟨u₂, hu2, rfl, h2u⟩ <;>
      rcases hcone_loc w hw with ⟨hweq, hLw⟩ | ⟨w₁, hw1, hwc, rfl, h1w⟩ | ⟨w₂, hw2, rfl, h2w⟩
      · exact absurd hweq.symm huw
      · refine Disjoint.mono_left (hLu.trans ?_) (h1w ▸ hcn1_disj c₁ hcr w₁ hw1 hwc.symm)
        rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩
      · refine Disjoint.mono hLu (by rw [h2w]; rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨coneR _, ⟨_, stdConeOpen_subset_up ((hcn2_ok w₂ hw2).2.2.2.1 ⟨q, hq, rfl⟩), rfl⟩, rfl⟩) hdisj_L_R
      · subst hweq; refine Disjoint.mono_right (hLw.trans ?_) (h1u ▸ hcn1_disj u₁ hu1 c₁ hcr huc)
        rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨coneL q, stdConeOpen_subset_up (coneL_maps_up_to_open hq), rfl⟩
      · rw [h1u, h1w]; exact hcn1_disj u₁ hu1 w₁ hw1 (fun h => huw (congrArg ι₁ h))
      · rw [h1u, h2w]
        refine Disjoint.mono_right ?_ (hcn1_disj u₁ hu1 c₁ hcr huc)
        rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact hψ_up_in _ (stdConeOpen_subset_up ((hcn2_ok w₂ hw2).2.2.2.1 ⟨q, hq, rfl⟩))
      · subst hweq
        refine Disjoint.mono (by rw [h2u]; rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨coneR _, ⟨_, stdConeOpen_subset_up ((hcn2_ok u₂ hu2).2.2.2.1 ⟨q, hq, rfl⟩), rfl⟩, rfl⟩) hLw hdisj_L_R.symm
      · rw [h2u, h1w]
        refine Disjoint.mono_left ?_ (hcn1_disj c₁ hcr w₁ hw1 hwc.symm)
        rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact hψ_up_in _ (stdConeOpen_subset_up ((hcn2_ok u₂ hu2).2.2.2.1 ⟨q, hq, rfl⟩))
      · rw [h2u, h2w, Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
        have ha_cl : a ∈ stdConeClosed := by obtain ⟨q, hq, rfl⟩ := ha; exact stdConeUp_subset_closed (stdConeOpen_subset_up ((hcn2_ok u₂ hu2).2.2.2.1 ⟨q, hq, rfl⟩))
        have hb_cl : b ∈ stdConeClosed := by obtain ⟨q, hq, rfl⟩ := hb; exact stdConeUp_subset_closed (stdConeOpen_subset_up ((hcn2_ok w₂ hw2).2.2.2.1 ⟨q, hq, rfl⟩))
        exact Set.disjoint_left.mp (hcn2_disj u₂ hu2 w₂ hw2 (fun h => huw (congrArg ι₂ h))) ha ((hψ_inj hb_cl ha_cl hEq) ▸ hb)

/-- Every connected Kuratowski-free graph (`1 ≤ n`) admits BOTH a `ConedPlanar G r` drawing
for any root `r` AND a `MacLane G` 2-basis! -/
theorem connected_conedPlanar_and_macLane : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    1 ≤ n → G.Connected → ThreeConnGood G → ∀ r : Fin n, ConedPlanar G r ∧ MacLane G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn1 hconn hnoK r
    by_cases hn_1 : n = 1
    · subst hn_1
      refine ⟨?_, ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x _ => ⟨fun i => Fin.elim0 i, fun e => ?_, fun c' _ => funext fun i => Fin.elim0 i⟩, fun e => by simp⟩⟩
      · refine ⟨fun _ => (0, 0), fun _ _ => (0, 0), fun _ _ _ => (0, 0),
          fun a b _ => Subsingleton.elim a b, rfl,
          fun u hu => absurd (Subsingleton.elim u r) hu,
          fun e => absurd (Subsingleton.elim e.val.1 e.val.2) (ne_of_lt e.2.1),
          fun e => absurd (Subsingleton.elim e.val.1 e.val.2) (ne_of_lt e.2.1),
          fun u hu => absurd (Subsingleton.elim u r) hu,
          fun u hu => absurd (Subsingleton.elim u r) hu⟩
      · exact absurd (Subsingleton.elim e.val.1 e.val.2) (ne_of_lt e.2.1)
    · by_cases hn_2 : n = 2
      · subst hn_2
        let v : Fin 2 → Point := fun u => if u = r then (0, 0) else (0, 1 / 2)
        have hv_inj : Function.Injective v := fun a b h => by
          dsimp only [v] at h; split_ifs at h with ha hb
          · exact ha.trans hb.symm
          · exfalso; have := congr_arg Prod.snd h; norm_num at this
          · exfalso; have := congr_arg Prod.snd h; norm_num at this
          · omega
        let p : Edge G → ℝ → Point := fun e t => segPt (v e.val.1) (v e.val.2) t
        let cone : (u : Fin 2) → u ≠ r → Point → Point := fun _ _ q => (q.1 / 4, 1 / 2 + q.2 / 4)
        constructor
        · refine ⟨v, p, cone, hv_inj, by simp [v], fun u hu => by simp [v, hu, stdConeOpen]; norm_num, ?_, ?_, ?_, ?_⟩
          · intro e
            have hne_e : v e.val.1 ≠ v e.val.2 := fun h => ne_of_lt e.2.1 (hv_inj h)
            refine ⟨(segPt_continuous _ _).continuousOn, (segPt_injOn hne_e).injOn,
              segPt_zero _ _, segPt_one _ _, ?_, ?_⟩
            · rintro _ ⟨t, ht, rfl⟩
              have h12 : (e.val.1 = r ∧ e.val.2 ≠ r) ∨ (e.val.1 ≠ r ∧ e.val.2 = r) := by
                have := e.2.1; omega
              rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                simp only [p, segPt, v, h1, h2, ↓reduceIte, stdConeOpen, Set.mem_ofPred_eq] <;>
                exact ⟨by linarith [ht.1, ht.2], by norm_num; linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
            · rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
              have h12 : (e.val.1 = r ∧ e.val.2 ≠ r) ∨ (e.val.1 ≠ r ∧ e.val.2 = r) := by
                have := e.2.1; omega
              have hy := congr_arg Prod.snd hw
              rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> by_cases hwr : w = r <;>
                simp only [p, segPt, v, h1, h2, hwr, ↓reduceIte] at hy <;> linarith [ht.1, ht.2]
          · intro e f hef
            exfalso; apply hef; apply Subtype.ext; apply Prod.ext
            · have := e.2.1; have := f.2.1; omega
            · have := e.2.1; have := f.2.1; omega
          · intro u hu
            have hcone_inj : Function.Injective (cone u hu) := fun a b h => by
              have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
              dsimp only [cone] at h1 h2; exact Prod.ext (by linarith) (by linarith)
            refine ⟨(by unfold cone; fun_prop : Continuous (cone u hu)).continuousOn,
              hcone_inj.injOn,
              by simp [cone, v, hu], ?_, ?_, ?_⟩
            · rintro _ ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
              have ha := abs_le.mp hq2
              refine ⟨by simp [cone]; linarith, ?_, by simp [cone]; linarith⟩
              dsimp only [cone]; rw [abs_lt]; constructor <;> linarith
            · rw [Set.disjoint_left]; rintro _ ⟨q, ⟨hq1, _, _⟩, rfl⟩ ⟨w, hw⟩
              have hy := congr_arg Prod.snd hw
              by_cases hwr : w = r <;> simp only [cone, v, hwr, ↓reduceIte] at hy <;> linarith
            · intro e; rw [Set.disjoint_left]; rintro _ ⟨q, ⟨hq1, _, _⟩, rfl⟩ ⟨t, ht, hEq⟩
              have hy := congr_arg Prod.snd hEq
              have h12 : (e.val.1 = r ∧ e.val.2 ≠ r) ∨ (e.val.1 ≠ r ∧ e.val.2 = r) := by
                have := e.2.1; omega
              rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [cone, p, segPt, v, h1, h2, ↓reduceIte] at hy <;> linarith [ht.1, ht.2]
          · intro u₁ hu₁ u₂ hu₂ hne; exfalso; omega
        · -- `MacLane G` for `n = 2` (`k = 0`)!
          refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x hx => ⟨fun i => Fin.elim0 i, fun e => ?_, fun c' _ => funext fun i => Fin.elim0 i⟩, fun e => by simp⟩
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          have hxr := hx e.val.1
          let _ := Fintype.ofFinite (Edge G)
          change (∑ f : Edge G, if e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 then x f else 0) = 0 at hxr
          rw [Finset.sum_eq_single e] at hxr
          · simpa using hxr
          · intro f _ hfe; exfalso; apply hfe; apply Subtype.ext; apply Prod.ext
            · have := e.2.1; have := f.2.1; omega
            · have := e.2.1; have := f.2.1; omega
          · intro h; exact absurd (Finset.mem_univ e) h
      · have hn3 : 3 ≤ n := by omega
        by_cases h2 : IsTwoConn G
        · -- 2-connected case (`n ≥ 3`): pick incident edge `e₀` of `r` and use `twoConn_boxed_and_macLane`!
          have hdeg := two_le_deg_of_isTwoConn h2 r
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun w => G.Adj r w).card)
          have hrw : G.Adj r w := (Finset.mem_filter.mp hw).2
          let e₀ := mkEdge hrw
          have hr_inc : r = e₀.val.1 ∨ r = e₀.val.2 := by dsimp only [e₀, mkEdge]; split_ifs <;> simp
          obtain ⟨hB, k, b, hbf, hbu, hbd, _⟩ := twoConn_boxed_and_macLane n G h2 hnoK e₀
          exact ⟨conedPlanar_of_boxedFramedPlanar h2 r e₀ hr_inc hB, ⟨k, b, hbf, hbu, hbd⟩⟩
        · -- Cut-vertex case (`3 ≤ n`, connected, `¬ IsTwoConn G`)!
          have hcut : ∃ c u₀ v₀ : Fin n, u₀ ≠ c ∧ v₀ ≠ c ∧
              ∀ P : List (Fin n), P.IsChain G.Adj → P.head? = some u₀ → P.getLast? = some v₀ → ∃ z ∈ P, z = c := by
            by_contra hall; push Not at hall
            exact h2 ⟨hn3, fun c u v hu hv => hall c u v hu hv⟩
          obtain ⟨c, u₀, v₀, hu0c, hv0c, hno_path⟩ := hcut
          let S0 : Finset (Fin n) := Finset.univ.filter fun w =>
            w ≠ c ∧ ∃ P : List (Fin n), P.IsChain G.Adj ∧ P.head? = some u₀ ∧ P.getLast? = some w ∧ ∀ z ∈ P, z ≠ c
          let T0 : Finset (Fin n) := Finset.univ \ (S0 ∪ {c})
          have hu0_S0 : u₀ ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0c, [u₀], by simp, rfl, rfl, fun z hz => by simp at hz; rwa [hz]⟩
          have hv0_T0 : v₀ ∈ T0 := by
            rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
            refine ⟨Finset.mem_univ _, fun h => h.elim (fun hS => ?_) (fun hc => hv0c hc)⟩
            obtain ⟨_, P, hch, hh, hl, hav⟩ := (Finset.mem_filter.mp hS).2
            obtain ⟨z, hz, rfl⟩ := hno_path P hch hh hl
            exact hav z hz rfl
          have hno_cross0 : ∀ x ∈ S0, ∀ y ∈ T0, ¬ G.Adj x y := by
            intro x hx y hy hxy
            obtain ⟨_, P, hch, hh, hl, hav⟩ := (Finset.mem_filter.mp hx).2
            have hyc : y ≠ c := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr h)))
            have hyS : y ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, P ++ [y],
              List.isChain_append.mpr ⟨hch, List.isChain_singleton _, fun a ha b hb => by
                rw [hl] at ha; simp at ha hb; subst ha; subst hb; exact hxy⟩,
              by cases P with | nil => simp at hh | cons a t => simpa using hh,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _) ▸ List.getLast?_singleton,
              fun z hz => by rcases List.mem_append.mp hz with h1 | h2; exact hav z h1; simp at h2; rwa [h2]⟩
            exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union.mpr (Or.inl hyS))
          -- Choose `(S, T)` by swapping `(S0, T0)` if `r ∈ T0` so that `r ∈ S ∪ {c}`!
          let S : Finset (Fin n) := if r ∈ T0 then T0 else S0
          let T : Finset (Fin n) := if r ∈ T0 then S0 else T0
          have hS_ne : S.Nonempty := by dsimp only [S]; split_ifs; exact ⟨v₀, hv0_T0⟩; exact ⟨u₀, hu0_S0⟩
          have hT_ne : T.Nonempty := by dsimp only [T]; split_ifs; exact ⟨u₀, hu0_S0⟩; exact ⟨v₀, hv0_T0⟩
          have hc_not_S : c ∉ S := by
            dsimp only [S]; split_ifs
            · intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
            · intro h; exact (Finset.mem_filter.mp h).2.1 rfl
          have hc_not_T : c ∉ T := by
            dsimp only [T]; split_ifs
            · intro h; exact (Finset.mem_filter.mp h).2.1 rfl
            · intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
          have hST_disj : Disjoint S T := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            dsimp only [S, T] at hx1 hx2; split_ifs at hx1 hx2
            · exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union.mpr (Or.inl hx2))
            · exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union.mpr (Or.inl hx1))
          have hST_cov : ∀ u : Fin n, u ∈ S ∨ u ∈ T ∨ u = c := fun u => by
            dsimp only [S, T]; split_ifs
            · by_cases h : u ∈ S0; exact Or.inr (Or.inl h)
              by_cases hc : u = c; exact Or.inr (Or.inr hc)
              exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h, hc]⟩)
            · by_cases h : u ∈ S0; exact Or.inl h
              by_cases hc : u = c; exact Or.inr (Or.inr hc)
              exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h, hc]⟩))
          have hno_cross : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy hxy => by
            dsimp only [S, T] at hx hy; split_ifs at hx hy
            · exact hno_cross0 y hy x hx hxy.symm
            · exact hno_cross0 x hx y hy hxy
          have hr_A : r ∈ S ∪ {c} := by
            rcases hST_cov r with h1 | h2 | rfl
            · exact Finset.mem_union.mpr (Or.inl h1)
            · dsimp only [S, T] at h2 ⊢
              by_cases hrT : r ∈ T0
              · rw [if_pos hrT]; exact Finset.mem_union.mpr (Or.inl hrT)
              · rw [if_neg hrT] at h2; exact absurd h2 hrT
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          let A : Finset (Fin n) := S ∪ {c}
          let B : Finset (Fin n) := T ∪ {c}
          have hA_lt : A.card < n := by
            obtain ⟨t₀, ht0⟩ := hT_ne
            have ht0_not : t₀ ∉ A := by
              rw [Finset.mem_union, Finset.mem_singleton]; rintro (h1 | rfl)
              exact Finset.disjoint_left.mp hST_disj h1 ht0; exact hc_not_T ht0
            have hsub : A ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => ht0_not (h.symm ▸ Finset.mem_univ t₀))
            simpa [Finset.card_fin] using Finset.card_lt_card hsub
          have hB_lt : B.card < n := by
            obtain ⟨s₀, hs0⟩ := hS_ne
            have hs0_not : s₀ ∉ B := by
              rw [Finset.mem_union, Finset.mem_singleton]; rintro (h1 | rfl)
              exact Finset.disjoint_left.mp hST_disj hs0 h1; exact hc_not_S hs0
            have hsub : B ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hs0_not (h.symm ▸ Finset.mem_univ s₀))
            simpa [Finset.card_fin] using Finset.card_lt_card hsub
          have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨c, Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩
          have hB1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨c, Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩
          let ι₁ : Fin A.card ↪o Fin n := A.orderEmbOfFin rfl
          let ι₂ : Fin B.card ↪o Fin n := B.orderEmbOfFin rfl
          have hr1 : Set.range ι₁ = (A : Set (Fin n)) := Finset.range_orderEmbOfFin A rfl
          have hr2 : Set.range ι₂ = (B : Set (Fin n)) := Finset.range_orderEmbOfFin B rfl
          obtain ⟨r₁, hr₁⟩ : ∃ r₁, ι₁ r₁ = r := by rw [← Set.mem_range, hr1]; exact hr_A
          obtain ⟨c₁, hc₁⟩ : ∃ c₁, ι₁ c₁ = c := by rw [← Set.mem_range, hr1]; exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          obtain ⟨c₂, hc₂⟩ : ∃ c₂, ι₂ c₂ = c := by rw [← Set.mem_range, hr2]; exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          have hcov_AB : ∀ u : Fin n, u ∈ Set.range ι₁ ∨ u ∈ Set.range ι₂ := fun u => by
            rw [hr1, hr2]; rcases hST_cov u with h1 | h2 | rfl
            · left; exact Finset.mem_union.mpr (Or.inl h1)
            · right; exact Finset.mem_union.mpr (Or.inl h2)
            · left; exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          have hinter_c : ∀ u : Fin n, u ∈ Set.range ι₁ → u ∈ Set.range ι₂ → u = ι₁ c₁ := fun u h1 h2 => by
            rw [hr1] at h1; rw [hr2] at h2; rw [hc₁]
            rcases Finset.mem_union.mp h1 with hS | hc; swap; exact Finset.mem_singleton.mp hc
            rcases Finset.mem_union.mp h2 with hT | hc; swap; exact Finset.mem_singleton.mp hc
            exact absurd hT (Finset.disjoint_left.mp hST_disj hS)
          have hedges_AB : ∀ u w : Fin n, G.Adj u w →
              (u ∈ Set.range ι₁ ∧ w ∈ Set.range ι₁) ∨ (u ∈ Set.range ι₂ ∧ w ∈ Set.range ι₂) := fun u w huw => by
            rw [hr1, hr2]
            rcases hST_cov u with huS | huT | rfl <;> rcases hST_cov w with hwS | hwT | rfl
            · left; exact ⟨Finset.mem_union.mpr (Or.inl huS), Finset.mem_union.mpr (Or.inl hwS)⟩
            · exact absurd huw (hno_cross u huS w hwT)
            · left; exact ⟨Finset.mem_union.mpr (Or.inl huS), Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩
            · exact absurd huw.symm (hno_cross w hwS u huT)
            · right; exact ⟨Finset.mem_union.mpr (Or.inl huT), Finset.mem_union.mpr (Or.inl hwT)⟩
            · right; exact ⟨Finset.mem_union.mpr (Or.inl huT), Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩
            · left; exact ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl)), Finset.mem_union.mpr (Or.inl hwS)⟩
            · right; exact ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl)), Finset.mem_union.mpr (Or.inl hwT)⟩
            · exact absurd huw (G.loopless.irrefl _)
          -- Prove both `G.comap ι₁` and `G.comap ι₂` are connected by walk induction to `c`!
          have hconn_side : ∀ {m : ℕ} (ι : Fin m ↪o Fin n) (X : Finset (Fin n)) (c₀ : Fin m),
              Set.range ι = ((X ∪ {c} : Finset (Fin n)) : Set (Fin n)) → ι c₀ = c →
              (∀ x ∈ X, ∀ y : Fin n, G.Adj x y → y ∈ X ∪ {c}) → (G.comap ι).Connected := by
            intro m ι X c₀ hrg hc0 hclosed
            have hwalk_c : ∀ (x z : Fin n), G.Walk x z → z = c → ∀ u : Fin m, ι u = x → (G.comap ι).Reachable u c₀ := by
              intro x z w
              induction w with
              | nil => intro hzc u hu; have : u = c₀ := ι.injective (hu.trans (hzc.trans hc0.symm)); rw [this]
              | @cons x y z hadj w' ih_w =>
                intro hzc u hu
                by_cases hxc : x = c
                · have : u = c₀ := ι.injective (hu.trans (hxc.trans hc0.symm)); rw [this]
                · have hxX : x ∈ X := by
                    have hx_in : x ∈ X ∪ {c} := by rw [← Finset.mem_coe, ← hrg]; exact ⟨u, hu⟩
                    rcases Finset.mem_union.mp hx_in with h1 | h2
                    · exact h1
                    · exact absurd (Finset.mem_singleton.mp h2) hxc
                  have hy_in : y ∈ Set.range ι := by rw [hrg]; exact hclosed x hxX y hadj
                  obtain ⟨v, hv⟩ := hy_in
                  have huv : (G.comap ι).Adj u v := by change G.Adj (ι u) (ι v); rw [hu, hv]; exact hadj
                  exact huv.reachable.trans (ih_w hzc v hv)
            have _ : Nonempty (Fin m) := ⟨c₀⟩
            refine ⟨fun u v => ?_⟩
            have hu : (G.comap ι).Reachable u c₀ := hwalk_c (ι u) c (hconn (ι u) c).some rfl u rfl
            have hv : (G.comap ι).Reachable v c₀ := hwalk_c (ι v) c (hconn (ι v) c).some rfl v rfl
            exact hu.trans hv.symm
          have hconn1 : (G.comap ι₁).Connected := hconn_side ι₁ S c₁ hr1 hc₁ fun x hx y hxy => by
            rcases hST_cov y with h1 | h2 | rfl
            · exact Finset.mem_union.mpr (Or.inl h1)
            · exact absurd hxy (hno_cross x hx y h2)
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          have hconn2 : (G.comap ι₂).Connected := hconn_side ι₂ T c₂ hr2 hc₂ fun x hx y hxy => by
            rcases hST_cov y with h1 | h2 | rfl
            · exact absurd hxy.symm (hno_cross y h1 x hx)
            · exact Finset.mem_union.mpr (Or.inl h2)
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          have ⟨hC1, hM1⟩ := ih A.card hA_lt (G.comap ι₁) hA1 hconn1 (not_hasKuratowski_comap ι₁.toEmbedding hnoK) r₁
          have ⟨hC2, hM2⟩ := ih B.card hB_lt (G.comap ι₂) hB1 hconn2 (not_hasKuratowski_comap ι₂.toEmbedding hnoK) c₂
          refine ⟨hr₁ ▸ cutVertex_glue_coned ι₁ ι₂ c₁ c₂ (hc₁.trans hc₂.symm) hcov_AB hinter_c hedges_AB r₁ hC1 hC2,
            macLane_of_edge_partition ι₁ ι₂ (fun u w hu1 hu2 hw1 hw2 => (hinter_c u hu1 hu2).trans (hinter_c w hw1 hw2).symm)
              hedges_AB hM1 hM2⟩

/-- Planar drawing of `G` strictly inside the open unit square `(0, 1) × (0, 1)`. -/
def PlanarInUnitSquare {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (v : Fin n → Point) (p : Edge G → ℝ → Point),
    Function.Injective v ∧
    (∀ u, 0 < (v u).1 ∧ (v u).1 < 1 ∧ 0 < (v u).2 ∧ (v u).2 < 1) ∧
    (∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (p e t).1 ∧ (p e t).1 < 1 ∧ 0 < (p e t).2 ∧ (p e t).2 < 1) ∧
      Disjoint (p e '' Ioo 0 1) (range v)) ∧
    ∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)

lemma planarInUnitSquare_of_conedPlanar {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}
    (hC : ConedPlanar G r) : PlanarInUnitSquare G := by
  obtain ⟨v, p, _, hv_inj, hv_r, hv_open, hp_ok, hp_disj, _, _⟩ := hC
  let σ : Point → Point := fun q => ((q.1 + 2) / 4, (q.2 + 1) / 3)
  have hσ_cont : Continuous σ := by unfold σ; fun_prop
  have hσ_inj : Function.Injective σ := fun a b h => by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
    dsimp only [σ] at h1 h2; exact Prod.ext (by linarith) (by linarith)
  have hσ_box : ∀ q ∈ stdConeClosed, 0 < (σ q).1 ∧ (σ q).1 < 1 ∧ 0 < (σ q).2 ∧ (σ q).2 < 1 := by
    intro q ⟨h1, h2, h3⟩; have ha := abs_le.mp h2
    exact ⟨by simp [σ]; linarith, by simp [σ]; linarith, by simp [σ]; linarith, by simp [σ]; linarith⟩
  refine ⟨fun u => σ (v u), fun e t => σ (p e t), hσ_inj.comp hv_inj, fun u => ?_, fun e => ?_, fun e f hef => ?_⟩
  · by_cases hu : u = r
    · dsimp only; rw [hu, hv_r]; exact hσ_box (0, 0) ⟨le_rfl, by norm_num, zero_le_one⟩
    · exact hσ_box (v u) (stdConeUp_subset_closed (stdConeOpen_subset_up (hv_open u hu)))
  · obtain ⟨hc, hinj, h0, h1, hop, hdv⟩ := hp_ok e
    refine ⟨hσ_cont.comp_continuousOn hc, hσ_inj.injOn.comp hinj (fun _ _ => Set.mem_univ _),
      by dsimp only; rw [h0], by dsimp only; rw [h1],
      fun t ht => hσ_box (p e t) (stdConeUp_subset_closed (stdConeOpen_subset_up (hop ⟨t, ht, rfl⟩))), ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
    exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨w, hσ_inj hw⟩
  · rw [Set.disjoint_left]; rintro _ ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hEq⟩
    exact Set.disjoint_left.mp (hp_disj e f hef) ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hσ_inj hEq⟩

/-- Every Kuratowski-free finite graph admits BOTH a `PlanarInUnitSquare G` drawing AND a `MacLane G` 2-basis! -/
theorem planarInUnitSquare_and_macLane : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ThreeConnGood G → PlanarInUnitSquare G ∧ MacLane G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hnoK
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨⟨fun u => Fin.elim0 u, fun e => Fin.elim0 e.val.1, fun u => Fin.elim0 u, fun u => Fin.elim0 u,
          fun e => Fin.elim0 e.val.1, fun e => Fin.elim0 e.val.1⟩,
        ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun x _ => ⟨fun i => Fin.elim0 i, fun e => Fin.elim0 e.val.1, fun c' _ => funext fun i => Fin.elim0 i⟩,
          fun e => Fin.elim0 e.val.1⟩⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let r₀ : Fin n := ⟨0, hn_pos⟩
      let C : Finset (Fin n) := Finset.univ.filter fun w => G.Reachable r₀ w
      let D : Finset (Fin n) := Finset.univ \ C
      have hr0_C : r₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl r₀⟩
      by_cases hD_empty : D = ∅
      · have _ : Nonempty (Fin n) := ⟨r₀⟩
        have hconn : G.Connected := ⟨fun u v => by
          have hu : G.Reachable r₀ u := by
            have : u ∈ C := by by_contra h; exact (Finset.eq_empty_iff_forall_notMem.mp hD_empty u) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            exact (Finset.mem_filter.mp this).2
          have hv : G.Reachable r₀ v := by
            have : v ∈ C := by by_contra h; exact (Finset.eq_empty_iff_forall_notMem.mp hD_empty v) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            exact (Finset.mem_filter.mp this).2
          exact hu.symm.trans hv⟩
        obtain ⟨hC, hM⟩ := connected_conedPlanar_and_macLane n G hn_pos hconn hnoK r₀
        exact ⟨planarInUnitSquare_of_conedPlanar hC, hM⟩
      · obtain ⟨d₀, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr hD_empty
        have hC_lt : C.card < n := by
          have hsub : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => (Finset.mem_sdiff.mp hd0).2 (h.symm ▸ Finset.mem_univ d₀)
          simpa [Finset.card_fin] using Finset.card_lt_card hsub
        have hD_lt : D.card < n := by
          have hsub : D ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => (Finset.mem_sdiff.mp (h.symm ▸ Finset.mem_univ r₀)).2 hr0_C
          simpa [Finset.card_fin] using Finset.card_lt_card hsub
        let ι₁ : Fin C.card ↪o Fin n := C.orderEmbOfFin rfl
        let ι₂ : Fin D.card ↪o Fin n := D.orderEmbOfFin rfl
        have hr1 : Set.range ι₁ = (C : Set (Fin n)) := Finset.range_orderEmbOfFin C rfl
        have hr2 : Set.range ι₂ = (D : Set (Fin n)) := Finset.range_orderEmbOfFin D rfl
        have hdisj_CD : ∀ u, ¬ (u ∈ Set.range ι₁ ∧ u ∈ Set.range ι₂) := fun u ⟨h1, h2⟩ => by
          rw [hr1] at h1; rw [hr2] at h2; exact (Finset.mem_sdiff.mp h2).2 h1
        have hcov_CD : ∀ u, u ∈ Set.range ι₁ ∨ u ∈ Set.range ι₂ := fun u => by
          rw [hr1, hr2]; by_cases h : u ∈ C; exact Or.inl h; exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        have hedges_CD : ∀ u w, G.Adj u w → (u ∈ Set.range ι₁ ∧ w ∈ Set.range ι₁) ∨ (u ∈ Set.range ι₂ ∧ w ∈ Set.range ι₂) := fun u w huw => by
          rw [hr1, hr2]; by_cases hu : u ∈ C
          · left; exact ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans huw.reachable⟩⟩
          · right; refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hw => hu ?_⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.trans huw.symm.reachable⟩
        obtain ⟨hP1, hM1⟩ := ih C.card hC_lt (G.comap ι₁) (not_hasKuratowski_comap ι₁.toEmbedding hnoK)
        obtain ⟨hP2, hM2⟩ := ih D.card hD_lt (G.comap ι₂) (not_hasKuratowski_comap ι₂.toEmbedding hnoK)
        refine ⟨?_, macLane_of_edge_partition ι₁ ι₂ (fun u _ hu1 hu2 _ _ => absurd ⟨hu1, hu2⟩ (hdisj_CD u)) hedges_CD hM1 hM2⟩
        -- Glue `PlanarInUnitSquare` side by side: `G₁` in `(0, 1/2) × (0, 1)`, `G₂` in `(1/2, 1) × (0, 1)`!
        obtain ⟨v₁, p₁, hv1_inj, hv1_box, hp1_ok, hp1_disj⟩ := hP1
        obtain ⟨v₂, p₂, hv2_inj, hv2_box, hp2_ok, hp2_disj⟩ := hP2
        let fL : Point → Point := fun q => (q.1 / 2, q.2)
        let fR : Point → Point := fun q => (1 / 2 + q.1 / 2, q.2)
        have hfL_cont : Continuous fL := by unfold fL; fun_prop
        have hfR_cont : Continuous fR := by unfold fR; fun_prop
        have hfL_inj : Function.Injective fL := fun a b h => Prod.ext (by have := congr_arg Prod.fst h; dsimp only [fL] at this; linarith) (by have := congr_arg Prod.snd h; dsimp only [fL] at this; exact this)
        have hfR_inj : Function.Injective fR := fun a b h => Prod.ext (by have := congr_arg Prod.fst h; dsimp only [fR] at this; linarith) (by have := congr_arg Prod.snd h; dsimp only [fR] at this; exact this)
        let emb₁ : Edge (G.comap ι₁) → Edge G := fun e => ⟨(ι₁ e.val.1, ι₁ e.val.2), ι₁.lt_iff_lt.mpr e.2.1, e.2.2⟩
        let emb₂ : Edge (G.comap ι₂) → Edge G := fun e => ⟨(ι₂ e.val.1, ι₂ e.val.2), ι₂.lt_iff_lt.mpr e.2.1, e.2.2⟩
        have hemb1_inj : Function.Injective emb₁ := fun e₁ e₂ h => Subtype.ext (Prod.ext
          (ι₁.injective (congr_arg (fun e : Edge G => e.val.1) h)) (ι₁.injective (congr_arg (fun e : Edge G => e.val.2) h)))
        have hemb2_inj : Function.Injective emb₂ := fun e₁ e₂ h => Subtype.ext (Prod.ext
          (ι₂.injective (congr_arg (fun e : Edge G => e.val.1) h)) (ι₂.injective (congr_arg (fun e : Edge G => e.val.2) h)))
        have hemb_disj : ∀ e₁ e₂, emb₁ e₁ ≠ emb₂ e₂ := fun e₁ e₂ h =>
          hdisj_CD (ι₁ e₁.val.1) ⟨⟨_, rfl⟩, ⟨_, (congr_arg (fun e : Edge G => e.val.1) h).symm⟩⟩
        have hemb_cov : ∀ e : Edge G, (∃ e₁, emb₁ e₁ = e) ∨ (∃ e₂, emb₂ e₂ = e) := fun e => by
          rcases hedges_CD e.val.1 e.val.2 e.2.2 with ⟨⟨u₁, hu1⟩, ⟨w₁, hw1⟩⟩ | ⟨⟨u₂, hu2⟩, ⟨w₂, hw2⟩⟩
          · left; exact ⟨⟨(u₁, w₁), ι₁.lt_iff_lt.mp (by rw [hu1, hw1]; exact e.2.1), by change G.Adj (ι₁ u₁) (ι₁ w₁); rw [hu1, hw1]; exact e.2.2⟩, Subtype.ext (Prod.ext hu1 hw1)⟩
          · right; exact ⟨⟨(u₂, w₂), ι₂.lt_iff_lt.mp (by rw [hu2, hw2]; exact e.2.1), by change G.Adj (ι₂ u₂) (ι₂ w₂); rw [hu2, hw2]; exact e.2.2⟩, Subtype.ext (Prod.ext hu2 hw2)⟩
        let v : Fin n → Point := fun u =>
          if h1 : u ∈ Set.range ι₁ then fL (v₁ (Classical.choose h1))
          else fR (v₂ (Classical.choose ((hcov_CD u).resolve_left h1)))
        have hv_1 : ∀ u₁, v (ι₁ u₁) = fL (v₁ u₁) := fun u₁ => by
          have hex : ι₁ u₁ ∈ Set.range ι₁ := ⟨u₁, rfl⟩
          dsimp only [v]; rw [dif_pos hex]; congr 2; exact ι₁.injective (Classical.choose_spec hex)
        have hv_2 : ∀ u₂, v (ι₂ u₂) = fR (v₂ u₂) := fun u₂ => by
          have hneg : ι₂ u₂ ∉ Set.range ι₁ := fun h => hdisj_CD _ ⟨h, ⟨u₂, rfl⟩⟩
          dsimp only [v]; rw [dif_neg hneg]; congr 2; exact ι₂.injective (Classical.choose_spec ((hcov_CD (ι₂ u₂)).resolve_left hneg))
        let p : Edge G → ℝ → Point := fun e t =>
          if h1 : ∃ e₁, emb₁ e₁ = e then fL (p₁ (Classical.choose h1) t)
          else fR (p₂ (Classical.choose ((hemb_cov e).resolve_left h1)) t)
        have hp_1 : ∀ e₁ t, p (emb₁ e₁) t = fL (p₁ e₁ t) := fun e₁ t => by
          have hex : ∃ x, emb₁ x = emb₁ e₁ := ⟨e₁, rfl⟩
          dsimp only [p]; rw [dif_pos hex]; congr 2; exact hemb1_inj (Classical.choose_spec hex)
        have hp_2 : ∀ e₂ t, p (emb₂ e₂) t = fR (p₂ e₂ t) := fun e₂ t => by
          have hneg : ¬ ∃ e₁, emb₁ e₁ = emb₂ e₂ := by rintro ⟨e₁, h⟩; exact hemb_disj e₁ e₂ h
          dsimp only [p]; rw [dif_neg hneg]; congr 2; exact hemb2_inj (Classical.choose_spec ((hemb_cov (emb₂ e₂)).resolve_left hneg))
        refine ⟨v, p, ?_, ?_, ?_, ?_⟩
        · intro u w huw
          rcases hcov_CD u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩ <;> rcases hcov_CD w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
          · rw [hv_1, hv_1] at huw; rw [hv1_inj (hfL_inj huw)]
          · rw [hv_1, hv_2] at huw; exfalso; have hx := congr_arg Prod.fst huw; dsimp only [fL, fR] at hx
            linarith [(hv1_box u₁).2.1, (hv2_box w₂).1]
          · rw [hv_2, hv_1] at huw; exfalso; have hx := congr_arg Prod.fst huw; dsimp only [fL, fR] at hx
            linarith [(hv1_box w₁).2.1, (hv2_box u₂).1]
          · rw [hv_2, hv_2] at huw; rw [hv2_inj (hfR_inj huw)]
        · intro u
          rcases hcov_CD u with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
          · rw [hv_1]; obtain ⟨h1, h2, h3, h4⟩ := hv1_box u₁; exact ⟨by simp [fL]; linarith, by simp [fL]; linarith, h3, h4⟩
          · rw [hv_2]; obtain ⟨h1, h2, h3, h4⟩ := hv2_box u₂; exact ⟨by simp [fR]; linarith, by simp [fR]; linarith, h3, h4⟩
        · intro e
          rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
          · obtain ⟨hc, hinj, h0, h1, hbox, hdv⟩ := hp1_ok e₁
            have hpeq : p (emb₁ e₁) = fL ∘ p₁ e₁ := funext (hp_1 e₁)
            rw [hpeq]
            refine ⟨hfL_cont.comp_continuousOn hc, hfL_inj.injOn.comp hinj (fun _ _ => Set.mem_univ _),
              by dsimp only [Function.comp]; rw [h0, ← hv_1],
              by dsimp only [Function.comp]; rw [h1, ← hv_1],
              fun t ht => by obtain ⟨a, b, c, d⟩ := hbox t ht; exact ⟨by simp [fL]; linarith, by simp [fL]; linarith, c, d⟩, ?_⟩
            rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
            rcases hcov_CD w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
            · rw [hv_1] at hw; exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨w₁, hfL_inj hw⟩
            · rw [hv_2] at hw; have hx := congr_arg Prod.fst hw; dsimp only [fL, fR, Function.comp] at hx
              linarith [(hbox t ht).2.1, (hv2_box w₂).1]
          · obtain ⟨hc, hinj, h0, h1, hbox, hdv⟩ := hp2_ok e₂
            have hpeq : p (emb₂ e₂) = fR ∘ p₂ e₂ := funext (hp_2 e₂)
            rw [hpeq]
            refine ⟨hfR_cont.comp_continuousOn hc, hfR_inj.injOn.comp hinj (fun _ _ => Set.mem_univ _),
              by dsimp only [Function.comp]; rw [h0, ← hv_2],
              by dsimp only [Function.comp]; rw [h1, ← hv_2],
              fun t ht => by obtain ⟨a, b, c, d⟩ := hbox t ht; exact ⟨by simp [fR]; linarith, by simp [fR]; linarith, c, d⟩, ?_⟩
            rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
            rcases hcov_CD w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
            · rw [hv_1] at hw; have hx := congr_arg Prod.fst hw; dsimp only [fL, fR, Function.comp] at hx
              linarith [(hbox t ht).1, (hv1_box w₁).2.1]
            · rw [hv_2] at hw; exact Set.disjoint_left.mp hdv ⟨t, ht, rfl⟩ ⟨w₂, hfR_inj hw⟩
        · intro e f hef
          rw [Set.disjoint_left]; rintro _ ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hEq⟩
          rcases hemb_cov e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩ <;> rcases hemb_cov f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
          · rw [hp_1, hp_1] at hEq
            exact Set.disjoint_left.mp (hp1_disj e₁ f₁ (fun h => hef (congrArg emb₁ h))) ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hfL_inj hEq⟩
          · rw [hp_1, hp_2] at hEq; have hx := congr_arg Prod.fst hEq; dsimp only [fL, fR] at hx
            linarith [((hp1_ok e₁).2.2.2.2.1 t₁ ht1).2.1, ((hp2_ok f₂).2.2.2.2.1 t₂ ht2).1]
          · rw [hp_2, hp_1] at hEq; have hx := congr_arg Prod.fst hEq; dsimp only [fL, fR] at hx
            linarith [((hp2_ok e₂).2.2.2.2.1 t₁ ht1).1, ((hp1_ok f₁).2.2.2.2.1 t₂ ht2).2.1]
          · rw [hp_2, hp_2] at hEq
            exact Set.disjoint_left.mp (hp2_disj e₂ f₂ (fun h => hef (congrArg emb₂ h))) ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hfR_inj hEq⟩

theorem h4_proof : OMA.R_mo_120211_R1.H4 := by
  intro n G hgood
  obtain ⟨⟨v, p, hv_inj, _, hp_ok, hp_disj⟩, hML⟩ := planarInUnitSquare_and_macLane n G hgood
  exact ⟨⟨v, p, hv_inj, fun e => let ⟨hc, hinj, h0, h1, _, hdv⟩ := hp_ok e; ⟨hc, hinj, h0, h1, hdv⟩, hp_disj⟩, hML⟩

end MO120211

theorem OMA.solution : OMA.R_mo_120211_R1.H4 := MO120211.h4_proof

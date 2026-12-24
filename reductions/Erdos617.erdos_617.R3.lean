import FormalConjectures.ErdosProblems.«617»

/-! Reduction Erdos617.erdos_617.R3. Credit: @aptimass.

In the regular case Brooks' theorem would give an r-colouring of each connected
component other than a complete graph on r+1 vertices. One independent class
would then have more than r vertices.

In the irregular case delete a vertex and retain minimal hitting sets for the
independent r-sets in every colour except a reserve colour. Every member of a
minimal hitting set has a private independent r-set. The reserve colour has at
least r+1 neighbours of the deleted vertex, all outside the retained sets.
-/

namespace OMA.R_Erdos617_erdos_617_R3

def H1 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ adj : Sym2 V → Bool,
    (∀ x, (((Finset.univ.erase x).filter fun y => adj s(x, y) = true)).card = r) →
    ∃ (S : Finset V) (b : Bool), S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj s(u, v) = b

def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ {V : Type} [DecidableEq V] (A : Finset V),
    A.card = r ^ 2 → ∀ (c : Sym2 V → Fin r) (h : Fin r) (B : Fin r → Finset V),
    let free := fun (k : Fin r) (S : Finset V) =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k
    let test := fun k (S : Finset V) => S ⊆ A ∧ S.card = r ∧ free k S
    (∀ S ⊆ A, S.card = r + 1 → ∀ k, ¬ free k S) →
    B h = ∅ → (∀ i, B i ⊆ A) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    (∃ i ≠ h, (B i).card < r) →
    (Finset.univ.biUnion B).card + (r + 1) ≤ A.card →
    (∀ k, k ≠ h → ∀ S, test k S → ∃ v ∈ S, v ∈ B k) →
    (∀ k, k ≠ h → ∀ v ∈ B k, ∃ S, test k S ∧ S ∩ B k = {v}) →
    ∃ S, test h S ∧ S ⊆ Finset.univ.biUnion B

lemma thin_blocker {V : Type} [DecidableEq V] (N : Finset V) (P : Finset V → Prop)
    (hit : ∀ S, P S → ∃ v ∈ S, v ∈ N) :
    ∃ B ⊆ N, (∀ S, P S → ∃ v ∈ S, v ∈ B) ∧
      ∀ v ∈ B, ∃ S, P S ∧ S ∩ B = {v} := by
  classical
  let hits (B : Finset V) := ∀ S, P S → ∃ v ∈ S, v ∈ B
  let fam := N.powerset.filter hits
  have mem (B : Finset V) : B ∈ fam ↔ B ⊆ N ∧ hits B := by simp [fam]
  obtain ⟨B, hB, hmin⟩ := fam.exists_min_image Finset.card ⟨N, (mem N).2 ⟨by rfl, hit⟩⟩
  obtain ⟨hBN, hh⟩ := (mem B).1 hB
  refine ⟨B, hBN, hh, ?_⟩
  intro v hv
  have he : ¬ hits (B.erase v) := by
    intro hh'
    have hc := hmin _ ((mem _).2 ⟨(Finset.erase_subset _ _).trans hBN, hh'⟩)
    exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hv)) hc
  change ¬ ∀ S, P S → ∃ w ∈ S, w ∈ B.erase v at he
  push Not at he
  obtain ⟨S, hS, hno⟩ := he
  obtain ⟨w, hwS, hwB⟩ := hh S hS
  have uniq : ∀ z ∈ S, z ∈ B → z = v := by
    intro z hz hzB
    by_contra h
    exact hno z hz (Finset.mem_erase.mpr ⟨h, hzB⟩)
  have hw := uniq w hwS hwB
  subst w
  refine ⟨S, hS, ?_⟩
  ext z
  simp only [Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun hz => uniq z hz.1 hz.2, fun e => e ▸ ⟨hwS, hv⟩⟩

lemma degree_extremes {r : ℕ} (d : Fin r → ℕ) (hs : ∑ i, d i = r ^ 2)
    (hn : ∃ i, d i ≠ r) : (∃ i, d i < r) ∧ ∃ i, r < d i := by
  obtain ⟨k, hk⟩ := hn
  have hc : (∑ _i : Fin r, r) = r ^ 2 := by simp [pow_two]
  constructor
  · by_contra! hall
    have h := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hall i)
      ⟨k, Finset.mem_univ _, by have := hall k; omega⟩
    omega
  · by_contra! hall
    have h := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hall i)
      ⟨k, Finset.mem_univ _, by have := hall k; omega⟩
    omega

lemma extend_free {V : Type} [DecidableEq V] {r : ℕ} (c : Sym2 V → Fin r)
    (x : V) (S : Finset V) (k : Fin r)
    (outside : ∀ v ∈ S, c s(x, v) ≠ k)
    (inside : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k) :
    ∀ u ∈ insert x S, ∀ v ∈ insert x S, u ≠ v → c s(u, v) ≠ k := by
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with eu | huS <;>
    rcases Finset.mem_insert.mp hv with ev | hvS
  all_goals try subst u
  all_goals try subst v
  · exact (huv rfl).elim
  · exact outside v hvS
  · rw [Sym2.eq_swap]
    exact outside u huS
  · exact inside u huS v hvS huv

theorem main : H1 → H2 → type_of% @Erdos617.erdos_617 := by
  classical
  intro h1 h2 r hr V _ _ hV c
  let zero : Fin r := ⟨0, by omega⟩
  let old (x : V) := Finset.univ.erase x
  let N (x : V) (k : Fin r) := (old x).filter fun y => c s(x, y) = k
  by_cases regular : ∀ x, (N x zero).card = r
  · obtain ⟨S, b, hc, hb⟩ := h1 r hr hV (fun e => decide (c e = zero))
      (by simpa [N, old] using regular)
    cases b with
    | false =>
      exact ⟨S, zero, hc, fun u hu v hv huv => by simpa using hb u hu v hv huv⟩
    | true =>
      let one : Fin r := ⟨1, by omega⟩
      refine ⟨S, one, hc, ?_⟩
      intro u hu v hv huv
      have he : c s(u, v) = zero := by simpa using hb u hu v hv huv
      rw [he]
      exact fun h => by have := congrArg Fin.val h; simp [one, zero] at this
  push Not at regular
  obtain ⟨x, hx⟩ := regular
  let A := old x
  have hA : A.card = r ^ 2 := by simp [A, old, Finset.card_erase_of_mem, hV]
  have hsum : ∑ k, (N x k).card = r ^ 2 := by
    rw [← hA]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun v => c s(x, v))
      (s := A) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  obtain ⟨⟨small, hsmall⟩, ⟨h, hlarge⟩⟩ :=
    degree_extremes (fun k => (N x k).card) hsum ⟨zero, hx⟩
  have hne : small ≠ h := by rintro rfl; omega
  by_contra hn
  let free (k : Fin r) (S : Finset V) :=
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k
  let test (k : Fin r) (S : Finset V) := S ⊆ A ∧ S.card = r ∧ free k S
  have meet : ∀ k S, test k S → ∃ v ∈ S, v ∈ N x k := by
    intro k S hS
    obtain ⟨hSA, hc, hf⟩ := hS
    by_contra! hmiss
    have hxS : x ∉ S := fun hxS => (Finset.notMem_erase x Finset.univ) (hSA hxS)
    apply hn
    refine ⟨insert x S, k, by rw [Finset.card_insert_of_notMem hxS, hc], ?_⟩
    apply extend_free c x S k _ hf
    intro v hv he
    exact hmiss v hv (Finset.mem_filter.mpr ⟨hSA hv, he⟩)
  choose D hDN hhit hpriv using fun k => thin_blocker (N x k) (test k) (meet k)
  let B (k : Fin r) := if k = h then ∅ else D k
  have hBN (k : Fin r) : B k ⊆ N x k := by
    by_cases e : k = h <;> simp [B, e, hDN]
  have hBA (k : Fin r) : B k ⊆ A := (hBN k).trans (Finset.filter_subset _ _)
  have color {k : Fin r} {v : V} (hv : v ∈ B k) : c s(x, v) = k :=
    (Finset.mem_filter.mp (hBN k hv)).2
  have disj (i j : Fin r) (ne : i ≠ j) : Disjoint (B i) (B j) :=
    Finset.disjoint_left.mpr fun _ hi hj => ne ((color hi).symm.trans (color hj))
  have not_h {v : V} (hv : v ∈ Finset.univ.biUnion B) : c s(x, v) ≠ h := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hv
    intro he
    have e := (color hk).symm.trans he
    simp [B, e] at hk
  have bound : (Finset.univ.biUnion B).card + (r + 1) ≤ A.card := by
    have hsub : Finset.univ.biUnion B ⊆ A \ N x h := by
      intro v hv
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_sdiff.mpr ⟨hBA k hk, fun he => not_h hv (Finset.mem_filter.mp he).2⟩
    have hcard := Finset.card_le_card hsub
    have hNA : N x h ⊆ A := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hNA] at hcard
    have := Finset.card_le_card hNA
    omega
  obtain ⟨S, ⟨hSA, hc, hf⟩, hSU⟩ := h2 r hr A hA c h B
    (fun S _ hc k hf => hn ⟨S, k, hc, hf⟩) (by simp [B]) hBA disj
    ⟨small, hne, lt_of_le_of_lt (Finset.card_le_card (hBN small)) hsmall⟩ bound
    (fun k hk => by simpa only [B, if_neg hk] using hhit k)
    (fun k hk => by simpa only [B, if_neg hk] using hpriv k)
  have hxS : x ∉ S := fun hxS => (Finset.notMem_erase x Finset.univ) (hSA hxS)
  exact hn ⟨insert x S, h, by rw [Finset.card_insert_of_notMem hxS, hc],
    extend_free c x S h (fun _ hv => not_h (hSU hv)) hf⟩

end OMA.R_Erdos617_erdos_617_R3

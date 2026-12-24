import OMAStatements.S_ramsey_number_even_linked_double_stars

/-!
# Reduction ramsey-number-even-linked-double-stars.R1

Proved here, for all `n ≥ m ≥ 2` and `p ≥ 2`: both Burr lower bounds
`r(S_{2p}(n, m)) ≥ 2n + 2p - 1` (red `K_{n+p-1} ∪ K_{N-(n+p-1)}`, blue complete bipartite) and
`r(S_{2p}(n, m)) ≥ n + 2m + 3p - 1` (red `K_{m+p-1} ∪ K_{N-(m+p-1)}`, blue complete bipartite),
using the proper 2-colouring of `S_{2p}(n, m)` with classes of sizes `n + p` and `m + p`.
So the conjecture of Karamchedu, Karamchedu, Klawe and Vindas-Meléndez (arXiv:2611.19632,
Conjecture 1) reduces to the upper bound `R → mono copy` on `max (2n+2p-1) (n+2m+3p-1)` vertices,
split into three regimes for `2 ≤ m ≤ n`, `2 ≤ p`:

* H1: `p ≤ m + 2` (proved in the source paper, Theorem 31, for `n ≥ m ≥ p - 2 ≥ 0`;
      not formalised here).
* H2: long case `m + 3 ≤ p` with `2m + p ≤ n` (star-dominated, `N = 2n + 2p - 1`).
* H3: long case `m + 3 ≤ p` with `n + 1 ≤ 2m + p` (path-dominated, `N = n + 2m + 3p - 1`).

-/

-- Credit: @PaulClark4AWC

namespace OMA.R_ramsey_number_even_linked_double_stars_R1

open OMA.S_ramsey_number_even_linked_double_stars SimpleGraph

/-- The tree `evenLinkedDoubleStar n m p` is connected (for `p ≥ 1`). -/
private theorem eld_connected (n m p : ℕ) (hp : 1 ≤ p) :
    (evenLinkedDoubleStar n m p).Connected := by
  let T := evenLinkedDoubleStar n m p
  have hpath : ∀ (k : ℕ) (hk : k < 2 * p),
      T.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < 2 * p := by omega
      have hadj : T.Adj (Sum.inl ⟨k, hk'⟩) (Sum.inl ⟨k + 1, hk⟩) := by
        dsimp only [T]
        rw [evenLinkedDoubleStar, SimpleGraph.fromRel_adj]
        refine ⟨?_, Or.inl ?_⟩
        · intro heq
          have hv := congrArg Fin.val (Sum.inl.inj heq)
          dsimp only at hv
          omega
        · dsimp only
          rw [SimpleGraph.pathGraph_adj]
          simp
      exact (ih hk').trans hadj.reachable
  have hreach0 : ∀ v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m),
      T.Reachable (Sum.inl ⟨0, by omega⟩) v := by
    intro v
    cases v with
    | inl i => exact hpath i.val i.isLt
    | inr v' =>
      cases v' with
      | inl x =>
        have hadj : T.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr (Sum.inl x)) := by
          dsimp only [T]
          rw [evenLinkedDoubleStar, SimpleGraph.fromRel_adj]
          exact ⟨(by intro h; cases h), Or.inl rfl⟩
        exact hadj.reachable
      | inr y =>
        have hadj : T.Adj (Sum.inl ⟨2 * p - 1, by omega⟩) (Sum.inr (Sum.inr y)) := by
          dsimp only [T]
          rw [evenLinkedDoubleStar, SimpleGraph.fromRel_adj]
          refine ⟨(by intro h; cases h), Or.inl ?_⟩
          show 2 * p - 1 + 1 = 2 * p
          omega
        exact (hpath (2 * p - 1) (by omega)).trans hadj.reachable
  have : Nonempty (Fin (2 * p) ⊕ (Fin n ⊕ Fin m)) := ⟨Sum.inl ⟨0, by omega⟩⟩
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

private theorem col_proper (n m p : ℕ) :
    let colr := (fun v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) => match v with
      | .inl i => decide (i.val % 2 = 1)
      | .inr (.inl _) => true
      | .inr (.inr _) => false)
    ∀ u v, (evenLinkedDoubleStar n m p).Adj u v → colr u ≠ colr v := by
  intro colr u v huv
  rw [evenLinkedDoubleStar, SimpleGraph.fromRel_adj] at huv
  rcases huv.2 with hdir | hdir
  · cases u with
    | inl i =>
      cases v with
      | inl j =>
        dsimp only at hdir
        rw [SimpleGraph.pathGraph_adj] at hdir
        change decide (i.val % 2 = 1) ≠ decide (j.val % 2 = 1)
        rcases hdir with hdir | hdir <;> (intro heq; simp only [decide_eq_decide] at heq; omega)
      | inr v' =>
        cases v' with
        | inl _ =>
          change i.val = 0 at hdir
          change decide (i.val % 2 = 1) ≠ true
          simp [hdir]
        | inr _ =>
          change i.val + 1 = 2 * p at hdir
          change decide (i.val % 2 = 1) ≠ false
          have : i.val % 2 = 1 := by omega
          simp [this]
    | inr u' => cases u' <;> cases hdir
  · cases v with
    | inl j =>
      cases u with
      | inl i =>
        dsimp only at hdir
        rw [SimpleGraph.pathGraph_adj] at hdir
        change decide (i.val % 2 = 1) ≠ decide (j.val % 2 = 1)
        rcases hdir with hdir | hdir <;> (intro heq; simp only [decide_eq_decide] at heq; omega)
      | inr u' =>
        cases u' with
        | inl _ =>
          change j.val = 0 at hdir
          change true ≠ decide (j.val % 2 = 1)
          simp [hdir]
        | inr _ =>
          change j.val + 1 = 2 * p at hdir
          change false ≠ decide (j.val % 2 = 1)
          have : j.val % 2 = 1 := by omega
          simp [this]
    | inr v' => cases v' <;> cases hdir

private theorem card_true (n m p : ℕ) :
    let colr := (fun v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) => match v with
      | .inl i => decide (i.val % 2 = 1)
      | .inr (.inl _) => true
      | .inr (.inr _) => false)
    n + p ≤ Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true} := by
  intro colr
  let g : (Fin p ⊕ Fin n) → {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true}
    | .inl k => ⟨Sum.inl ⟨2 * k.val + 1, by omega⟩, by
        change decide ((2 * k.val + 1) % 2 = 1) = true
        have : (2 * k.val + 1) % 2 = 1 := by omega
        simp [this]⟩
    | .inr x => ⟨Sum.inr (Sum.inl x), rfl⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hv := congrArg Subtype.val hab
    cases a with
    | inl ka =>
      cases b with
      | inl kb =>
        have := congrArg Fin.val (Sum.inl.inj hv)
        dsimp only at this
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr _ => cases hv
    | inr xa =>
      cases b with
      | inl _ => cases hv
      | inr xb => exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj hv))
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  omega

private theorem card_false (n m p : ℕ) :
    let colr := (fun v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) => match v with
      | .inl i => decide (i.val % 2 = 1)
      | .inr (.inl _) => true
      | .inr (.inr _) => false)
    m + p ≤ Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false} := by
  intro colr
  let g : (Fin p ⊕ Fin m) → {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false}
    | .inl k => ⟨Sum.inl ⟨2 * k.val, by omega⟩, by
        change decide ((2 * k.val) % 2 = 1) = false
        have : (2 * k.val) % 2 = 0 := by omega
        simp [this]⟩
    | .inr x => ⟨Sum.inr (Sum.inr x), rfl⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hv := congrArg Subtype.val hab
    cases a with
    | inl ka =>
      cases b with
      | inl kb =>
        have := congrArg Fin.val (Sum.inl.inj hv)
        dsimp only at this
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr _ => cases hv
    | inr xa =>
      cases b with
      | inl _ => cases hv
      | inr xb => exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hv))
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  omega

/-- Two disjoint cliques, both smaller than the tree, contain no copy of it. -/
private theorem no_copy_red (n m p N k : ℕ) (hp : 1 ≤ p)
    (hk1 : k < n + m + 2 * p) (hk2 : N - k < n + m + 2 * p) :
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < k) = decide (v.val < k))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    ¬ (evenLinkedDoubleStar n m p ⊑ G) := by
  intro G ⟨c⟩
  have hconn := eld_connected n m p hp
  have hwalk : ∀ {a b}, (evenLinkedDoubleStar n m p).Walk a b →
      decide ((c a).val < k) = decide ((c b).val < k) := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      exact (c.toHom.map_rel hadj).2.trans ih
  let v0 : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) := Sum.inl ⟨0, by omega⟩
  have hsame : ∀ v, decide ((c v).val < k) = decide ((c v0).val < k) := fun v =>
    let ⟨w⟩ := hconn.preconnected v v0
    hwalk w
  have hcardT : Fintype.card (Fin (2 * p) ⊕ (Fin n ⊕ Fin m)) = n + m + 2 * p := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  by_cases h0 : (c v0).val < k
  · let f : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) → Fin k := fun v =>
      ⟨(c v).val, by
        have hv := hsame v
        simp [h0] at hv
        exact hv⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hv := congrArg Fin.val hab
      change (c a).val = (c b).val at hv
      exact c.injective (Fin.ext hv)
    have hc := Fintype.card_le_of_injective f hf
    rw [hcardT, Fintype.card_fin] at hc
    omega
  · let f : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) → Fin (N - k) := fun v =>
      ⟨(c v).val - k, by
        have hv := hsame v
        simp [h0] at hv
        have := (c v).isLt
        omega⟩
    have hf : Function.Injective f := by
      intro a b hab
      have h1 := hsame a
      have h2 := hsame b
      simp [h0] at h1 h2
      have hv := congrArg Fin.val hab
      change (c a).val - k = (c b).val - k at hv
      exact c.injective (Fin.ext (show (c a).val = (c b).val by omega))
    have hc := Fintype.card_le_of_injective f hf
    rw [hcardT, Fintype.card_fin] at hc
    omega

/-- The blue graph `K_{k, N-k}` contains no copy of the tree when neither placement of the
colour classes (sizes `≥ n + p` and `≥ m + p`) fits into the two parts. -/
private theorem no_copy_blue (n m p N k : ℕ) (hp : 1 ≤ p)
    (hpart : (k < n + p ∨ N - k < m + p) ∧ (k < m + p ∨ N - k < n + p)) :
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < k) = decide (v.val < k))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    ¬ (evenLinkedDoubleStar n m p ⊑ Gᶜ) := by
  intro G ⟨c⟩
  let colr := (fun v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) => match v with
    | .inl i => decide (i.val % 2 = 1)
    | .inr (.inl _) => true
    | .inr (.inr _) => false)
  have hcol : ∀ u v, (evenLinkedDoubleStar n m p).Adj u v → colr u ≠ colr v := col_proper n m p
  have htrue : n + p ≤ Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true} :=
    card_true n m p
  have hfalse : m + p ≤ Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false} :=
    card_false n m p
  have hGc : ∀ u v, (evenLinkedDoubleStar n m p).Adj u v →
      decide ((c u).val < k) ≠ decide ((c v).val < k) := by
    intro u v huv
    have hcadj := c.toHom.map_rel huv
    rw [SimpleGraph.compl_adj] at hcadj
    intro heq
    exact hcadj.2 ⟨hcadj.1, heq⟩
  have hconn := eld_connected n m p hp
  have hwalk : ∀ {a b}, (evenLinkedDoubleStar n m p).Walk a b →
      (decide ((c a).val < k) == colr a) = (decide ((c b).val < k) == colr b) := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have h1 := hcol a b hadj
      have h2 := hGc a b hadj
      have step : (decide ((c a).val < k) == colr a) =
          (decide ((c b).val < k) == colr b) := by
        cases hca : decide ((c a).val < k) <;> cases hcb : decide ((c b).val < k) <;>
        cases hxa : colr a <;> cases hxb : colr b <;>
        (try rw [hxa, hxb] at h1) <;>
        (try rw [hca, hcb] at h2) <;>
        (try first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
      exact step.trans ih
  let v0 : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) := Sum.inl ⟨0, by omega⟩
  have hparity : ∀ v, (decide ((c v).val < k) == colr v) =
      (decide ((c v0).val < k) == colr v0) := fun v =>
    let ⟨w⟩ := hconn.preconnected v v0
    hwalk w
  have hcard_lt : ∀ (b : Bool),
      (∀ v, colr v = b → (c v).val < k) →
      Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = b} ≤ k := by
    intro b hlt
    let f : {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = b} → Fin k :=
      fun x => ⟨(c x.val).val, hlt x.val x.property⟩
    have hf : Function.Injective f := by
      intro a b' hab
      have hv := congrArg Fin.val hab
      change (c a.val).val = (c b'.val).val at hv
      exact Subtype.ext (c.injective (Fin.ext hv))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hcard_ge : ∀ (b : Bool),
      (∀ v, colr v = b → k ≤ (c v).val) →
      Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = b} ≤ N - k := by
    intro b hge
    let f : {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = b} → Fin (N - k) :=
      fun x => ⟨(c x.val).val - k, by
        have := hge x.val x.property
        have := (c x.val).isLt
        omega⟩
    have hf : Function.Injective f := by
      intro a b' hab
      have ha := hge a.val a.property
      have hb' := hge b'.val b'.property
      have hv := congrArg Fin.val hab
      change (c a.val).val - k = (c b'.val).val - k at hv
      exact Subtype.ext (c.injective (Fin.ext (show (c a.val).val = (c b'.val).val by omega)))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  by_cases h0 : decide ((c v0).val < k) = colr v0
  · have hsame : ∀ v, decide ((c v).val < k) = colr v := by
      intro v
      have hv := hparity v
      rw [h0, beq_self_eq_true, beq_iff_eq] at hv
      exact hv
    have hf_le : Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false} ≤ N - k :=
      hcard_ge false (fun v hv => by have := hsame v; rw [hv] at this; simpa using this)
    have ht_le : Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true} ≤ k :=
      hcard_lt true (fun v hv => by have := hsame v; rw [hv] at this; simpa using this)
    omega
  · have hdiff : ∀ v, decide ((c v).val < k) = !colr v := by
      intro v
      have hv := hparity v
      have h0f : (decide ((c v0).val < k) == colr v0) = false := by
        cases h1 : decide ((c v0).val < k) <;> cases h2 : colr v0
        · exact absurd (h1.trans h2.symm) h0
        · rfl
        · rfl
        · exact absurd (h1.trans h2.symm) h0
      rw [h0f] at hv
      cases h1 : decide ((c v).val < k) <;> cases h2 : colr v
      · rw [h1, h2] at hv; cases hv
      · rfl
      · rfl
      · rw [h1, h2] at hv; cases hv
    have hf_le : Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false} ≤ k :=
      hcard_lt false (fun v hv => by have := hdiff v; rw [hv] at this; simpa using this)
    have ht_le : Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true} ≤ N - k :=
      hcard_ge true (fun v hv => by have := hdiff v; rw [hv] at this; simpa using this)
    omega

/-- Both Burr lower bounds, for all `n ≥ m ≥ 2` (only `m ≤ n` and `p ≥ 1` are used). -/
theorem ramsey_lower_bound (n m p N : ℕ) (hmn : m ≤ n) (hp : 1 ≤ p)
    (hN : N ∈ ramseyOrders (evenLinkedDoubleStar n m p)) :
    max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1) ≤ N := by
  refine max_le ?_ ?_
  · by_contra hlt
    push Not at hlt
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < n + p - 1) = decide (v.val < n + p - 1))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    rcases hN.2 G with hred | hblue
    · exact no_copy_red n m p N (n + p - 1) hp (by omega) (by omega) hred
    · exact no_copy_blue n m p N (n + p - 1) hp ⟨Or.inl (by omega), Or.inr (by omega)⟩ hblue
  · by_contra hlt
    push Not at hlt
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < m + p - 1) = decide (v.val < m + p - 1))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    rcases hN.2 G with hred | hblue
    · exact no_copy_red n m p N (m + p - 1) hp (by omega) (by omega) hred
    · exact no_copy_blue n m p N (m + p - 1) hp ⟨Or.inl (by omega), Or.inl (by omega)⟩ hblue

/-- Transport an upper bound across equal vertex counts. -/
private theorem ramsey_eq_step {n m p M1 M2 : ℕ} (hM : M1 = M2)
    (h : ∀ G : SimpleGraph (Fin M2),
      evenLinkedDoubleStar n m p ⊑ G ∨ evenLinkedDoubleStar n m p ⊑ Gᶜ) :
    ∀ G : SimpleGraph (Fin M1),
      evenLinkedDoubleStar n m p ⊑ G ∨ evenLinkedDoubleStar n m p ⊑ Gᶜ := by
  subst hM
  exact h

/-- Upper bound for `p ≤ m + 2` (proved in arXiv:2611.19632, Theorem 31; Burr–Erdős for `p = 2`). -/
def H1 : Prop :=
  ∀ n m p : ℕ, 2 ≤ m → m ≤ n → 2 ≤ p → p ≤ m + 2 →
    ∀ G : SimpleGraph (Fin (max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1))),
      evenLinkedDoubleStar n m p ⊑ G ∨ evenLinkedDoubleStar n m p ⊑ Gᶜ

/-- Upper bound in the long, star-dominated case `m + 3 ≤ p`, `2m + p ≤ n` (open). -/
def H2 : Prop :=
  ∀ n m p : ℕ, 2 ≤ m → m ≤ n → m + 3 ≤ p → 2 * m + p ≤ n →
    ∀ G : SimpleGraph (Fin (2 * n + 2 * p - 1)),
      evenLinkedDoubleStar n m p ⊑ G ∨ evenLinkedDoubleStar n m p ⊑ Gᶜ

/-- Upper bound in the long, path-dominated case `m + 3 ≤ p`, `n + 1 ≤ 2m + p` (open). -/
def H3 : Prop :=
  ∀ n m p : ℕ, 2 ≤ m → m ≤ n → m + 3 ≤ p → n + 1 ≤ 2 * m + p →
    ∀ G : SimpleGraph (Fin (n + 2 * m + 3 * p - 1)),
      evenLinkedDoubleStar n m p ⊑ G ∨ evenLinkedDoubleStar n m p ⊑ Gᶜ

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_ramsey_number_even_linked_double_stars.main := by
  intro h1 h2 h3 n m p hmn hm hp
  refine ⟨⟨by omega, ?_⟩, fun N hN => ramsey_lower_bound n m p N hmn (by omega) hN⟩
  by_cases hc1 : p ≤ m + 2
  · exact h1 n m p hm hmn hp hc1
  · by_cases hc2 : 2 * m + p ≤ n
    · exact ramsey_eq_step (by omega) (h2 n m p hm hmn (by omega) hc2)
    · exact ramsey_eq_step (by omega) (h3 n m p hm hmn (by omega) (by omega))

end OMA.R_ramsey_number_even_linked_double_stars_R1

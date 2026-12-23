import OMAStatements.S_ramsey_number_odd_linked_double_stars
import Mathlib

/-!
# Reduction ramsey-number-odd-linked-double-stars.R1

Proves both Burr lower bounds (K_{n+m+p-1} u K_{n+m+p-1} and K_p u K_{n+m+2p})
and the (n, m) symmetry of oddLinkedDoubleStar n m p, reducing Conjecture 2 of
Karamchedu, Karamchedu, Klawe and Vindas-Melendez (arXiv:2611.19632) to three
disjoint upper-bound regimes for 2 <= m <= n and 2 <= p:

* H1: path-dominated regime (n + m <= p + 1), N = n + m + 3 * p + 1.
* H2: large-star regime (2 * p + 1 <= n, proved in Karamchedu-Klawe 2022),
      N = 2 * n + 2 * m + 2 * p - 1.
* H3: intermediate star-dominated gap (p + 2 <= n + m and n <= 2 * p),
      N = 2 * n + 2 * m + 2 * p - 1.
-/

namespace OMA.R_ramsey_number_odd_linked_double_stars_R1

open OMA.S_ramsey_number_odd_linked_double_stars SimpleGraph

/-- Reversing the connecting path swaps the two star sizes n and m. -/
private lemma copy_swap {n m p : ℕ} {V : Type} {G : SimpleGraph V}
    (h : oddLinkedDoubleStar n m p ⊑ G) :
    oddLinkedDoubleStar m n p ⊑ G := by
  obtain ⟨c⟩ := h
  let φ : (Fin (2 * p + 1) ⊕ (Fin m ⊕ Fin n)) → (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m))
    | .inl i => .inl i.rev
    | .inr (.inl y) => .inr (.inr y)
    | .inr (.inr x) => .inr (.inl x)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (Fin.rev_injective (Sum.inl.inj hab))
      | inr b' => cases b' <;> cases hab
    | inr a' =>
      cases a' with
      | inl y =>
        cases b with
        | inl _ => cases hab
        | inr b' =>
          cases b' with
          | inl y' => exact congrArg (fun z => Sum.inr (Sum.inl z)) (Sum.inr.inj (Sum.inr.inj hab))
          | inr _ => cases hab
      | inr x =>
        cases b with
        | inl _ => cases hab
        | inr b' =>
          cases b' with
          | inl _ => cases hab
          | inr x' => exact congrArg (fun z => Sum.inr (Sum.inr z)) (Sum.inl.inj (Sum.inr.inj hab))
  have hrev_zero : ∀ i : Fin (2 * p + 1), i = 0 → i.rev = Fin.last (2 * p) := by
    intro i hi
    subst hi
    ext
    simp [Fin.rev]
  have hrev_last : ∀ i : Fin (2 * p + 1), i = Fin.last (2 * p) → i.rev = 0 := by
    intro i hi
    subst hi
    ext
    simp [Fin.rev]
  have hpath_rev : ∀ i j : Fin (2 * p + 1),
      (pathGraph (2 * p + 1)).Adj i j → (pathGraph (2 * p + 1)).Adj i.rev j.rev := by
    intro i j hij
    rw [SimpleGraph.pathGraph_adj] at hij ⊢
    simp only [Fin.val_rev]
    omega
  have hrel : ∀ u v : Fin (2 * p + 1) ⊕ (Fin m ⊕ Fin n),
      (oddLinkedDoubleStar m n p).Adj u v → (oddLinkedDoubleStar n m p).Adj (φ u) (φ v) := by
    intro u v huv
    rw [oddLinkedDoubleStar, SimpleGraph.fromRel_adj] at huv ⊢
    refine ⟨fun heq => huv.1 (hφ_inj heq), ?_⟩
    rcases huv.2 with hdir | hdir
    · left
      cases u with
      | inl i =>
        cases v with
        | inl j => exact hpath_rev i j hdir
        | inr v' =>
          cases v' with
          | inl _ => exact hrev_zero i hdir
          | inr _ => exact hrev_last i hdir
      | inr u' =>
        cases u' <;> cases hdir
    · right
      cases v with
      | inl j =>
        cases u with
        | inl i => exact hpath_rev j i hdir
        | inr u' =>
          cases u' with
          | inl _ => exact hrev_zero j hdir
          | inr _ => exact hrev_last j hdir
      | inr v' =>
        cases v' <;> cases hdir
  let ψ : oddLinkedDoubleStar m n p →g oddLinkedDoubleStar n m p :=
    ⟨φ, fun {u v} huv => hrel u v huv⟩
  exact ⟨⟨c.toHom.comp ψ, c.injective.comp hφ_inj⟩⟩

/-- The tree oddLinkedDoubleStar n m p is connected. -/
private lemma oddLinkedDoubleStar_connected (n m p : ℕ) :
    (oddLinkedDoubleStar n m p).Connected := by
  let T := oddLinkedDoubleStar n m p
  have hpath : ∀ (k : ℕ) (hk : k < 2 * p + 1),
      T.Reachable (Sum.inl (0 : Fin (2 * p + 1))) (Sum.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < 2 * p + 1 := by omega
      have hadj : T.Adj (Sum.inl ⟨k, hk'⟩) (Sum.inl ⟨k + 1, hk⟩) := by
        dsimp only [T]
        rw [oddLinkedDoubleStar, SimpleGraph.fromRel_adj]
        refine ⟨?_, Or.inl ?_⟩
        · intro heq
          have hv := congrArg Fin.val (Sum.inl.inj heq)
          dsimp only at hv
          omega
        · dsimp only
          rw [SimpleGraph.pathGraph_adj]
          simp
      exact (ih hk').trans hadj.reachable
  have hreach0 : ∀ v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m),
      T.Reachable (Sum.inl (0 : Fin (2 * p + 1))) v := by
    intro v
    cases v with
    | inl i => exact hpath i.val i.isLt
    | inr v' =>
      cases v' with
      | inl x =>
        have hadj : T.Adj (Sum.inl (0 : Fin (2 * p + 1))) (Sum.inr (Sum.inl x)) := by
          dsimp only [T]
          rw [oddLinkedDoubleStar, SimpleGraph.fromRel_adj]
          exact ⟨(by intro h; cases h), Or.inl rfl⟩
        exact hadj.reachable
      | inr y =>
        have hadj : T.Adj (Sum.inl (Fin.last (2 * p))) (Sum.inr (Sum.inr y)) := by
          dsimp only [T]
          rw [oddLinkedDoubleStar, SimpleGraph.fromRel_adj]
          exact ⟨(by intro h; cases h), Or.inl rfl⟩
        exact (hpath (2 * p) (by omega)).trans hadj.reachable
  have : Nonempty (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) := ⟨Sum.inl 0⟩
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

/-- Proper 2-coloring and color-class lower bounds for oddLinkedDoubleStar n m p. -/
private lemma oddLinkedDoubleStar_bipartite (n m p : ℕ) :
    let col : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) → Bool := fun v =>
      match v with
      | .inl i => decide (i.val % 2 = 1)
      | .inr _ => true
    (∀ u v, (oddLinkedDoubleStar n m p).Adj u v → col u ≠ col v) ∧
    p + 1 ≤ Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = false} ∧
    n + m + p ≤ Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = true} := by
  intro col
  have hcol : ∀ u v, (oddLinkedDoubleStar n m p).Adj u v → col u ≠ col v := by
    intro u v huv
    rw [oddLinkedDoubleStar, SimpleGraph.fromRel_adj] at huv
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
            subst hdir
            change decide ((0 : Fin (2 * p + 1)).val % 2 = 1) ≠ true
            simp
          | inr _ =>
            subst hdir
            change decide ((2 * p) % 2 = 1) ≠ true
            have : (2 * p) % 2 = 0 := by omega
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
            subst hdir
            change true ≠ decide ((0 : Fin (2 * p + 1)).val % 2 = 1)
            simp
          | inr _ =>
            subst hdir
            change true ≠ decide ((2 * p) % 2 = 1)
            have : (2 * p) % 2 = 0 := by omega
            simp [this]
      | inr v' => cases v' <;> cases hdir
  have hfalse : p + 1 ≤ Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = false} := by
    let f : Fin (p + 1) → {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = false} :=
      fun k => ⟨Sum.inl ⟨2 * k.val, by omega⟩, by
        change decide ((2 * k.val) % 2 = 1) = false
        have : (2 * k.val) % 2 = 0 := by omega
        simp [this]⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hv : 2 * a.val = 2 * b.val := by
        exact congrArg (fun z => match z.val with | .inl i => i.val | .inr _ => 0) hab
      ext
      omega
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have htrue : n + m + p ≤ Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = true} := by
    let g : (Fin p ⊕ (Fin n ⊕ Fin m)) → {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = true}
      | .inl k => ⟨Sum.inl ⟨2 * k.val + 1, by omega⟩, by
          change decide ((2 * k.val + 1) % 2 = 1) = true
          have : (2 * k.val + 1) % 2 = 1 := by omega
          simp [this]⟩
      | .inr x => ⟨Sum.inr x, rfl⟩
    have hg : Function.Injective g := by
      intro a b hab
      cases a with
      | inl ka =>
        cases b with
        | inl kb =>
          have hv : 2 * ka.val + 1 = 2 * kb.val + 1 :=
            congrArg (fun z => match z.val with | .inl i => i.val | .inr _ => 0) hab
          exact congrArg Sum.inl (Fin.ext (by omega))
        | inr _ =>
          have := congrArg Subtype.val hab
          cases this
      | inr xa =>
        cases b with
        | inl _ =>
          have := congrArg Subtype.val hab
          cases this
        | inr xb =>
          exact congrArg Sum.inr (Sum.inr.inj (congrArg Subtype.val hab))
    have hc := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  exact ⟨hcol, hfalse, htrue⟩

/-- A disjoint union of cliques of sizes k and N - k avoids the tree if both are smaller than |V(T)|. -/
private lemma no_copy_split_red (n m p N k : ℕ)
    (hk1 : k < n + m + 2 * p + 1) (hk2 : N - k < n + m + 2 * p + 1) :
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < k) = decide (v.val < k))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    ¬ (oddLinkedDoubleStar n m p ⊑ G) := by
  intro G ⟨c⟩
  have hconn := oddLinkedDoubleStar_connected n m p
  have hwalk : ∀ {a b}, (oddLinkedDoubleStar n m p).Walk a b →
      decide ((c a).val < k) = decide ((c b).val < k) := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      exact (c.toHom.map_rel hadj).2.trans ih
  have hsame : ∀ v, decide ((c v).val < k) = decide ((c (Sum.inl 0)).val < k) := fun v =>
    let ⟨w⟩ := hconn.preconnected v (Sum.inl 0)
    hwalk w
  have hcardT : Fintype.card (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) = n + m + 2 * p + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  by_cases h0 : (c (Sum.inl 0)).val < k
  · let f : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) → Fin k := fun v =>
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
  · let f : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) → Fin (N - k) := fun v =>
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

/-- The complete bipartite complement K_{k, N-k} avoids the tree if its parts cannot hold the bipartition. -/
private lemma no_copy_split_blue (n m p N k : ℕ)
    (hpart : (k < n + m + p ∧ N - k < n + m + p) ∨ (k < p + 1 ∧ k < n + m + p)) :
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < k) = decide (v.val < k))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    ¬ (oddLinkedDoubleStar n m p ⊑ Gᶜ) := by
  intro G ⟨c⟩
  have hbip := oddLinkedDoubleStar_bipartite n m p
  let col : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) → Bool := fun v =>
    match v with
    | .inl i => decide (i.val % 2 = 1)
    | .inr _ => true
  have hcol : ∀ u v, (oddLinkedDoubleStar n m p).Adj u v → col u ≠ col v := hbip.1
  have hfalse : p + 1 ≤ Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = false} :=
    hbip.2.1
  have htrue : n + m + p ≤ Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = true} :=
    hbip.2.2
  have hGc : ∀ u v, (oddLinkedDoubleStar n m p).Adj u v →
      decide ((c u).val < k) ≠ decide ((c v).val < k) := by
    intro u v huv
    have hcadj := c.toHom.map_rel huv
    rw [SimpleGraph.compl_adj] at hcadj
    intro heq
    exact hcadj.2 ⟨hcadj.1, heq⟩
  have hconn := oddLinkedDoubleStar_connected n m p
  have hwalk : ∀ {a b}, (oddLinkedDoubleStar n m p).Walk a b →
      (decide ((c a).val < k) == col a) = (decide ((c b).val < k) == col b) := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have h1 := hcol a b hadj
      have h2 := hGc a b hadj
      have step : (decide ((c a).val < k) == col a) = (decide ((c b).val < k) == col b) := by
        cases hca : decide ((c a).val < k) <;> cases hcb : decide ((c b).val < k) <;>
        cases hxa : col a <;> cases hxb : col b <;>
        (try rw [hxa, hxb] at h1) <;>
        (try rw [hca, hcb] at h2) <;>
        (try first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
      exact step.trans ih
  have hparity : ∀ v, (decide ((c v).val < k) == col v) = (decide ((c (Sum.inl 0)).val < k) == col (Sum.inl 0)) := fun v =>
    let ⟨w⟩ := hconn.preconnected v (Sum.inl 0)
    hwalk w
  have hcard_lt : ∀ (b : Bool),
      (∀ v, col v = b → (c v).val < k) →
      Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = b} ≤ k := by
    intro b hlt
    let f : {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = b} → Fin k :=
      fun x => ⟨(c x.val).val, hlt x.val x.property⟩
    have hf : Function.Injective f := by
      intro a b' hab
      have hv := congrArg Fin.val hab
      change (c a.val).val = (c b'.val).val at hv
      exact Subtype.ext (c.injective (Fin.ext hv))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hcard_ge : ∀ (b : Bool),
      (∀ v, col v = b → k ≤ (c v).val) →
      Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = b} ≤ N - k := by
    intro b hge
    let f : {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = b} → Fin (N - k) :=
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
  by_cases h0 : decide ((c (Sum.inl 0)).val < k) = col (Sum.inl 0)
  · have hsame : ∀ v, decide ((c v).val < k) = col v := by
      intro v
      have hv := hparity v
      rw [h0, beq_self_eq_true, beq_iff_eq] at hv
      exact hv
    have hf_le : Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = false} ≤ N - k :=
      hcard_ge false (fun v hv => by have := hsame v; rw [hv] at this; simpa using this)
    have ht_le : Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = true} ≤ k :=
      hcard_lt true (fun v hv => by have := hsame v; rw [hv] at this; simpa using this)
    omega
  · have hdiff : ∀ v, decide ((c v).val < k) = !col v := by
      intro v
      have hv := hparity v
      have h0f : (decide ((c (Sum.inl 0)).val < k) == col (Sum.inl 0)) = false := by
        cases h1 : decide ((c (Sum.inl 0)).val < k) <;> cases h2 : col (Sum.inl 0)
        · exact absurd (h1.trans h2.symm) h0
        · rfl
        · rfl
        · exact absurd (h1.trans h2.symm) h0
      rw [h0f] at hv
      cases h1 : decide ((c v).val < k) <;> cases h2 : col v
      · rw [h1, h2] at hv; cases hv
      · rfl
      · rfl
      · rw [h1, h2] at hv; cases hv
    have hf_le : Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = false} ≤ k :=
      hcard_lt false (fun v hv => by have := hdiff v; rw [hv] at this; simpa using this)
    have ht_le : Fintype.card {v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) // col v = true} ≤ N - k :=
      hcard_ge true (fun v hv => by have := hdiff v; rw [hv] at this; simpa using this)
    omega

/-- Both Burr lower bounds hold unconditionally for all n, m, p >= 2. -/
private lemma ramsey_lower_bound (n m p N : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hN : N ∈ ramseyOrders (oddLinkedDoubleStar n m p)) :
    max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1) ≤ N := by
  refine max_le ?_ ?_
  · by_contra hlt
    push Not at hlt
    have hk1 : n + m + p - 1 < n + m + 2 * p + 1 := by omega
    have hk2 : N - (n + m + p - 1) < n + m + 2 * p + 1 := by omega
    have hb1 : n + m + p - 1 < n + m + p := by omega
    have hb2 : N - (n + m + p - 1) < n + m + p := by omega
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < n + m + p - 1) = decide (v.val < n + m + p - 1))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    rcases hN.2 G with hred | hblue
    · exact no_copy_split_red n m p N (n + m + p - 1) hk1 hk2 hred
    · exact no_copy_split_blue n m p N (n + m + p - 1) (Or.inl ⟨hb1, hb2⟩) hblue
  · by_contra hlt
    push Not at hlt
    have hk1 : p < n + m + 2 * p + 1 := by omega
    have hk2 : N - p < n + m + 2 * p + 1 := by omega
    have hb1 : p < p + 1 := by omega
    have hb2 : p < n + m + p := by omega
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < p) = decide (v.val < p))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    rcases hN.2 G with hred | hblue
    · exact no_copy_split_red n m p N p hk1 hk2 hred
    · exact no_copy_split_blue n m p N p (Or.inr ⟨hb1, hb2⟩) hblue

/-- Helper to transport a Ramsey upper bound across swapped star sizes and equal vertex counts. -/
private lemma ramsey_symm_step {n m p M1 M2 : ℕ} (hM : M1 = M2)
    (h : ∀ G : SimpleGraph (Fin M2), oddLinkedDoubleStar m n p ⊑ G ∨ oddLinkedDoubleStar m n p ⊑ Gᶜ) :
    ∀ G : SimpleGraph (Fin M1), oddLinkedDoubleStar n m p ⊑ G ∨ oddLinkedDoubleStar n m p ⊑ Gᶜ := by
  subst hM
  intro G
  rcases h G with hred | hblue
  · exact Or.inl (copy_swap hred)
  · exact Or.inr (copy_swap hblue)

/-- Helper to transport a Ramsey upper bound across equal vertex counts. -/
private lemma ramsey_eq_step {n m p M1 M2 : ℕ} (hM : M1 = M2)
    (h : ∀ G : SimpleGraph (Fin M2), oddLinkedDoubleStar n m p ⊑ G ∨ oddLinkedDoubleStar n m p ⊑ Gᶜ) :
    ∀ G : SimpleGraph (Fin M1), oddLinkedDoubleStar n m p ⊑ G ∨ oddLinkedDoubleStar n m p ⊑ Gᶜ := by
  subst hM
  exact h

/-- Path-dominated upper-bound regime (n + m <= p + 1, with m <= n). -/
def H1 : Prop :=
  ∀ n m p : ℕ, 2 ≤ m → m ≤ n → 2 ≤ p → n + m ≤ p + 1 →
    ∀ G : SimpleGraph (Fin (n + m + 3 * p + 1)),
      oddLinkedDoubleStar n m p ⊑ G ∨ oddLinkedDoubleStar n m p ⊑ Gᶜ

/-- Large-star upper-bound regime (2 * p + 1 <= n, with m <= n). -/
def H2 : Prop :=
  ∀ n m p : ℕ, 2 ≤ m → m ≤ n → 2 ≤ p → 2 * p + 1 ≤ n →
    ∀ G : SimpleGraph (Fin (2 * n + 2 * m + 2 * p - 1)),
      oddLinkedDoubleStar n m p ⊑ G ∨ oddLinkedDoubleStar n m p ⊑ Gᶜ

/-- Intermediate star-dominated upper-bound gap (p + 2 <= n + m and n <= 2 * p, with m <= n). -/
def H3 : Prop :=
  ∀ n m p : ℕ, 2 ≤ m → m ≤ n → 2 ≤ p → p + 2 ≤ n + m → n ≤ 2 * p →
    ∀ G : SimpleGraph (Fin (2 * n + 2 * m + 2 * p - 1)),
      oddLinkedDoubleStar n m p ⊑ G ∨ oddLinkedDoubleStar n m p ⊑ Gᶜ

/-- Main reduction: H1, H2, and H3 imply the full Conjecture 2 statement. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_ramsey_number_odd_linked_double_stars.main := by
  intro h1 h2 h3 n m p hn hm hp
  refine ⟨⟨by omega, ?_⟩, fun N hN => ramsey_lower_bound n m p N hn hm hp hN⟩
  by_cases hmn : m ≤ n
  · by_cases hcase1 : n + m ≤ p + 1
    · exact ramsey_eq_step (by omega) (h1 n m p hm hmn hp hcase1)
    · by_cases hcase2 : 2 * p + 1 ≤ n
      · exact ramsey_eq_step (by omega) (h2 n m p hm hmn hp hcase2)
      · exact ramsey_eq_step (by omega) (h3 n m p hm hmn hp (by omega) (by omega))
  · have hnm : n ≤ m := by omega
    by_cases hcase1 : m + n ≤ p + 1
    · exact ramsey_symm_step (by omega) (h1 m n p hn hnm hp hcase1)
    · by_cases hcase2 : 2 * p + 1 ≤ m
      · exact ramsey_symm_step (by omega) (h2 m n p hn hnm hp hcase2)
      · exact ramsey_symm_step (by omega) (h3 m n p hn hnm hp (by omega) (by omega))

end OMA.R_ramsey_number_odd_linked_double_stars_R1

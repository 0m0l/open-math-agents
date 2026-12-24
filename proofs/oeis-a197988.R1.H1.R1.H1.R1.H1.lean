import OMAReductions.R_oeis_a197988_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @qtyan0721
-- AI assistance: OpenAI Codex, GPT-6.
/-!
A size bound without enumerating patches or following boundary components.

Peel all exposed faces at once. For the remaining faces S, f is their
number, d counts directed edges with both sides in S, t counts vertices
surrounded by S, i counts isolated faces of S. The potential 6f-d-6
decreases by at least 8 at each nonterminal peel. The three inputs are
an exterior Euler inequality, transitions on facial cycles and a cut count.
All three are proved below. The proof uses no embedding or simple-boundary
assumption on intermediate levels. The edge-deletion argument works with
vertex colorings. See also Bornhöft, Brinkmann and Greinus (2003) for
classical size bounds on pentagon/hexagon patches.
-/
namespace A197988Peeling
open OMA.S_oeis_a197988
noncomputable section

private theorem count_bound (f d t i : ℕ → ℤ)
    (nonneg : ∀ k, 0 ≤ f k ∧ 0 ≤ i k)
    (core : ∀ k, 0 < f k →
      (i k = f k ∧ d k = 0 ∧ t k = 0) ∨
      (i k < f k ∧ 2 + 2*i k + d k ≤ 2*f k + 2*t k))
    (trans : ∀ k, 0 < f k →
      f (k+1) + i k ≤ f k ∧ f k - f (k+1) - i k + 3*t k ≤ d k)
    (cut : ∀ k, 0 < f (k+1) → 6*f (k+1) - 2 - d (k+1) ≤ t k - t (k+1)) :
    ∀ k, 0 < f k →
      32*f k ≤ (6*f k-d k-6)*(6*f k-d k-6) + 8*(6*f k-d k-6) + 32 := by
  let r := fun k => 6*f k - d k - 6
  have pos (k : ℕ) (h : 0 < f k) : 0 ≤ r k := by
    have hh := core k h
    have ht := trans k h
    have hi := nonneg k
    unfold r
    omega
  have go (fuel k : ℕ) (h : 0 < f k) (le : r k ≤ (fuel : ℤ)) :
      32*f k ≤ r k * r k + 8*r k + 32 := by
    induction fuel using Nat.strong_induction_on generalizing k with
    | h fuel ih =>
      have a := core k h
      have b := trans k h
      have c := nonneg k
      have e := nonneg (k+1)
      have eq : r k = 6*f k-d k-6 := rfl
      by_cases hp : 0 < f (k+1)
      · have z := core (k+1) hp
        have w := cut k hp
        have q := pos (k+1) hp
        have eq' : r (k+1) = 6*f (k+1)-d (k+1)-6 := rfl
        have drop : r (k+1) + 8 ≤ r k := by omega
        have step : 2*(f k - f (k+1)) ≤ r k := by omega
        have ind := ih (r (k+1)).toNat (by omega) (k+1) hp (by omega)
        have prod := Int.mul_nonneg (show 0 ≤ r k - 8 - r (k+1) by omega)
          (show 0 ≤ r k + r (k+1) by omega)
        nlinarith only [prod, ind, step]
      · have last : 2*f k ≤ r k ∨ (f k = 1 ∧ r k = 0) := by omega
        rcases last with small | one
        · nlinarith only [small, sq_nonneg (r k - 4)]
        · rw [one.1, one.2]
          decide
  intro k h
  exact go (r k).toNat k h (by omega)

private lemma orbit_ident {m : ℕ} (q : Equiv.Perm (Fin m)) (x y : Fin m)
    (h : x ∈ orbit q y) : orbit q x = orbit q y := by
  have hxy := (Finset.mem_filter.mp h).2
  ext z
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hxy.trans, hxy.symm.trans⟩

private lemma initial_counts (n : ℕ) (M : MapData) (h : IsPatch (boundary n) M) :
    let U := inside M
    let A := U.biUnion id
    0 < U.card ∧ M.size = 6*U.card + 6*n ∧
      6*U.card ≤ (A.filter (fun x => M.flip x ∈ A)).card + 6*n + 6 := by
  classical
  let U := inside M
  let A := U.biUnion id
  have h5 := h.2.2.2.2.2.2.2.2.2.2.1
  have h56 := h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d,_,hd⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hs (k : ℕ) : (side k).length = 2*k+1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [side, List.replicate_succ, List.flatten_cons, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega
  have hout : (outside M).card = 6*n+3 := by
    have hl : (boundaryWord M d).length = (boundary n).length := by
      rcases hd with he | he
      · rw [he]
      · rw [he, List.length_reverse]
    simp only [boundaryWord, List.length_map, List.length_range, boundary,
      List.length_append, hs] at hl
    omega
  have mem (x : Fin M.size) : x ∈ A ↔ x ∉ outside M := by
    constructor
    · intro hx hxout
      obtain ⟨F,hF,hxF⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hne,hF'⟩ := Finset.mem_erase.mp hF
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hF'
      exact hne ((orbit_ident _ _ _ hxF).symm.trans (orbit_ident _ _ _ hxout))
    · intro hx
      have self : x ∈ orbit (face M) x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Equiv.Perm.SameCycle.rfl⟩
      have ne : orbit (face M) x ≠ outside M := by
        intro he
        exact hx (he ▸ self)
      exact Finset.mem_biUnion.mpr ⟨orbit (face M) x, Finset.mem_erase.mpr
        ⟨ne,Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, self⟩
  have hpart : A.card + (outside M).card = M.size := by
    have he : A = Finset.univ \ outside M := by
      ext x
      simp only [mem, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [he, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hdj : (U : Set (Finset (Fin M.size))).PairwiseDisjoint id := by
    intro F hF G hG hne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hF).2
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hG).2
    change Disjoint (orbit (face M) x) (orbit (face M) y)
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hne ((orbit_ident _ _ _ hz).symm.trans (orbit_ident _ _ _ hz'))
  have hsum : A.card + 3 = 6*U.card := by
    have hA : A.card = ∑ F ∈ U, F.card := Finset.card_biUnion hdj
    have hI : (∑ F ∈ U, if F.card = 5 then (1 : ℕ) else 0) = 3 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact h5
    rw [hA, ← hI, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _F ∈ U, (6 : ℕ) := by
        apply Finset.sum_congr rfl
        intro F hF
        rcases h56 F hF with he | he <;> simp [he]
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcut : (A.filter (fun x => M.flip x ∉ A)).card ≤ (outside M).card := by
    apply Finset.card_le_card_of_injOn M.flip
    · intro x hx
      by_contra hh
      exact (Finset.mem_filter.mp hx).2 ((mem _).mpr hh)
    · exact M.flip.injective.injOn
  have split := Finset.card_filter_add_card_filter_not (s := A) (fun x => M.flip x ∈ A)
  change 0 < U.card ∧ M.size = 6*U.card + 6*n ∧
    6*U.card ≤ (A.filter (fun x => M.flip x ∈ A)).card + 6*n + 6
  omega

/-- Exterior Euler inequality after moving isolated faces to the exterior. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ M : MapData, IsPatch (boundary n) M → ∀ k : ℕ,
    let peel := fun U : Finset (Finset (Fin M.size)) =>
      U.filter (fun F => ∀ x ∈ F, M.flip x ∈ U.biUnion id)
    let S := fun j : ℕ => (peel^[j]) (inside M)
    let A := fun j => (S j).biUnion id
    let f := fun j => ((S j).card : ℤ)
    let d := fun j => (((A j).filter (fun x => M.flip x ∈ A j)).card : ℤ)
    let t := fun j => (((orbits M.turn).filter (fun V => V ⊆ A j)).card : ℤ)
    let i := fun j => (((S j).filter (fun F => ∀ x ∈ F, M.flip x ∉ A j)).card : ℤ)
    0 < f k →
      (i k = f k ∧ d k = 0 ∧ t k = 0) ∨
      (i k < f k ∧ 2 + 2*i k + d k ≤ 2*f k + 2*t k)

/-- A transition for each exposed, nonisolated face. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ M : MapData, IsPatch (boundary n) M → ∀ k : ℕ,
    let peel := fun U : Finset (Finset (Fin M.size)) =>
      U.filter (fun F => ∀ x ∈ F, M.flip x ∈ U.biUnion id)
    let S := fun j : ℕ => (peel^[j]) (inside M)
    let A := fun j => (S j).biUnion id
    let f := fun j => ((S j).card : ℤ)
    let d := fun j => (((A j).filter (fun x => M.flip x ∈ A j)).card : ℤ)
    let t := fun j => (((orbits M.turn).filter (fun V => V ⊆ A j)).card : ℤ)
    let i := fun j => (((S j).filter (fun F => ∀ x ∈ F, M.flip x ∉ A j)).card : ℤ)
    0 < f k →
      f (k+1) + i k ≤ f k ∧ f k - f (k+1) - i k + 3*t k ≤ d k

/-- Cut darts inject into the lost vertices. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ M : MapData, IsPatch (boundary n) M → ∀ k : ℕ,
    let peel := fun U : Finset (Finset (Fin M.size)) =>
      U.filter (fun F => ∀ x ∈ F, M.flip x ∈ U.biUnion id)
    let S := fun j : ℕ => (peel^[j]) (inside M)
    let A := fun j => (S j).biUnion id
    let f := fun j => ((S j).card : ℤ)
    let d := fun j => (((A j).filter (fun x => M.flip x ∈ A j)).card : ℤ)
    let t := fun j => (((orbits M.turn).filter (fun V => V ⊆ A j)).card : ℤ)
    0 < f (k+1) → 6*f (k+1) - 2 - d (k+1) ≤ t k - t (k+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a197988_R1_H1_R1_H1_R1.H1 := by
  intro a b c n hn
  refine ⟨(54*n*n + 120*n + 48) / 8, ?_⟩
  intro M h
  let peel := fun U : Finset (Finset (Fin M.size)) =>
    U.filter (fun F => ∀ x ∈ F, M.flip x ∈ U.biUnion id)
  let S := fun j : ℕ => (peel^[j]) (inside M)
  let A := fun j => (S j).biUnion id
  let f := fun j => ((S j).card : ℤ)
  let d := fun j => (((A j).filter (fun x => M.flip x ∈ A j)).card : ℤ)
  let t := fun j => (((orbits M.turn).filter (fun V => V ⊆ A j)).card : ℤ)
  let i := fun j => (((S j).filter (fun F => ∀ x ∈ F, M.flip x ∉ A j)).card : ℤ)
  have ha := a n hn M h
  have hb := b n hn M h
  have hc := c n hn M h
  have count := count_bound f d t i (by intro k; simp [f, i]) ha hb hc
  obtain ⟨hp,hs,he⟩ := initial_counts n M h
  have hf : f 0 = ((inside M).card : ℤ) := rfl
  have hd : d 0 = ((((inside M).biUnion id).filter
      (fun x => M.flip x ∈ (inside M).biUnion id)).card : ℤ) := rfl
  have z := count 0 (by omega)
  have up : 6*f 0 - d 0 - 6 ≤ 6*(n : ℤ) := by omega
  have low : 0 ≤ 6*f 0 - d 0 - 6 := by
    have A : (i 0 = f 0 ∧ d 0 = 0 ∧ t 0 = 0) ∨
        (i 0 < f 0 ∧ 2 + 2*i 0 + d 0 ≤ 2*f 0 + 2*t 0) := ha 0 (show 0 < f 0 by omega)
    have B : f 1 + i 0 ≤ f 0 ∧ f 0 - f 1 - i 0 + 3*t 0 ≤ d 0 := hb 0 (show 0 < f 0 by omega)
    have I : 0 ≤ i 0 := by simp [i]
    omega
  have prod := Int.mul_nonneg (show 0 ≤ 6*(n : ℤ) - (6*f 0 - d 0 - 6) by omega)
    (show 0 ≤ 6*(n : ℤ) + (6*f 0 - d 0 - 6) by omega)
  have hm : (M.size : ℤ) = 6*f 0 + 6*(n : ℤ) := by omega
  have out : 8*(M.size : ℤ) ≤ 54*(n : ℤ)*n + 120*n + 48 := by
    nlinarith only [prod, up, z, hm]
  have out' : 8*M.size ≤ 54*n*n + 120*n + 48 := by exact_mod_cast out
  omega

variable {M : MapData} {w : List ℕ}

private lemma selfOrb {m : ℕ} (r : Equiv.Perm (Fin m)) (x : Fin m) :
    x ∈ orbit r x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Equiv.Perm.SameCycle.rfl⟩

private lemma inOrb {m : ℕ} (r : Equiv.Perm (Fin m)) (x y : Fin m)
    (h : x ∈ orbit r y) : orbit r x = orbit r y := by
  have hxy := (Finset.mem_filter.mp h).2
  ext z
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hxy.trans, hxy.symm.trans⟩

private lemma turn_ne (h : IsPatch w M) (x : Fin M.size) : M.turn x ≠ x := by
  intro he
  have hs : orbit M.turn x ⊆ {x} := by
    intro z hz
    exact Finset.mem_singleton.mpr (((Finset.mem_filter.mp hz).2.eq_of_left he).symm)
  have hk := Finset.card_le_card hs
  rw [Finset.card_singleton] at hk
  have hd := h.2.2.2.2.2.2.2.2.1 x
  unfold degree at hd
  omega

private lemma small_vertex (h : IsPatch w M) {x y : Fin M.size}
    (hy : y ∈ orbit M.turn x) (hne : x ≠ y) :
    M.turn x = y ∨ M.turn y = x := by
  by_contra! bad
  have xx := turn_ne h x
  have yy := turn_ne h y
  have nxy := M.turn.injective.ne hne
  have hv : ({x, M.turn x, y, M.turn y} : Finset _) ⊆ orbit M.turn x := by
    have a := (Finset.mem_filter.mp hy).2
    simp [Finset.insert_subset_iff, orbit, a, Equiv.Perm.SameCycle.rfl]
  have hc : ({x, M.turn x, y, M.turn y} : Finset _).card = 4 := by
    simp [Finset.card_insert_of_notMem, hne, Ne.symm xx, Ne.symm yy, bad.1,
      Ne.symm bad.2, nxy]
  have hk := Finset.card_le_card hv
  have hd := h.2.2.2.2.2.2.2.2.1 x
  unfold degree at hd
  omega

private lemma across {U : Finset (Finset (Fin M.size))} (hu : U ⊆ inside M)
    (h : IsPatch w M) (x : Fin M.size) :
    M.turn x ∈ U.biUnion id ↔ M.flip x ∈ U.biUnion id := by
  have hf : face M (M.flip x) = M.turn x := by
    change M.turn (M.flip (M.flip x)) = _
    rw [(h.1 x).1]
  rw [← hf, Finset.mem_biUnion, Finset.mem_biUnion]
  apply exists_congr
  intro F
  by_cases hm : F ∈ U
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (hu hm)).2
    simp [orbit]
  · simp [hm]

private lemma cut_count (h : IsPatch w M)
    (A B : Finset (Fin M.size)) (sub : B ⊆ A)
    (past : ∀ x ∈ B, M.flip x ∈ A)
    (a : ∀ x, M.turn x ∈ A ↔ M.flip x ∈ A)
    (b : ∀ x, M.turn x ∈ B ↔ M.flip x ∈ B) :
    (B.filter (fun x => M.flip x ∉ B)).card +
      ((orbits M.turn).filter (fun V => V ⊆ B)).card ≤
      ((orbits M.turn).filter (fun V => V ⊆ A)).card := by
  classical
  let X := (orbits M.turn).filter (fun V => V ⊆ A)
  let Y := (orbits M.turn).filter (fun V => V ⊆ B)
  have incl : Y ⊆ X := by
    intro V hv
    obtain ⟨ho,hs⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨ho,Finset.Subset.trans hs sub⟩
  have lost : (B.filter (fun x => M.flip x ∉ B)).card ≤ (X \ Y).card := by
    apply Finset.card_le_card_of_injOn (orbit M.turn)
    · intro x hx
      obtain ⟨xb,xf⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_sdiff.mpr
      constructor
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),?_⟩
        intro y hy
        by_cases e : x = y
        · exact e ▸ sub xb
        rcases small_vertex h hy e with eq | eq
        · exact eq ▸ (a x).mpr (past x xb)
        · have hb : M.flip y ∈ B := (b y).mp (eq.symm ▸ xb)
          have ha := past _ hb
          rwa [(h.1 y).1] at ha
      · intro hey
        have ht : M.turn x ∈ orbit M.turn x := by simp [orbit, Equiv.Perm.SameCycle.rfl]
        exact xf ((b x).mp ((Finset.mem_filter.mp hey).2 ht))
    · intro x hx y hy he
      obtain ⟨xb,xf⟩ := Finset.mem_filter.mp hx
      obtain ⟨yb,yf⟩ := Finset.mem_filter.mp hy
      by_contra ne
      have hy' : y ∈ orbit M.turn x := by rw [he]; exact selfOrb _ _
      rcases small_vertex h hy' ne with e | e
      · exact xf ((b x).mp (e.symm ▸ yb))
      · exact yf ((b y).mp (e.symm ▸ xb))
  exact (Nat.add_le_add_right lost Y.card).trans_eq (Finset.card_sdiff_add_card_eq_card incl)

private def strip (M : MapData) (U : Finset (Finset (Fin M.size))) :=
  U.filter (fun F => ∀ x ∈ F, M.flip x ∈ U.biUnion id)

private lemma strip_le (M : MapData) (U : Finset (Finset (Fin M.size))) :
    strip M U ⊆ U := Finset.filter_subset _ _

private lemma faces_le (h : IsPatch w M) {U : Finset (Finset (Fin M.size))}
    (hu : U ⊆ inside M) :
    6*(strip M U).card ≤ ((strip M U).biUnion id).card + 2 := by
  classical
  let W := strip M U
  have hw : W ⊆ inside M := Finset.Subset.trans (strip_le M U) hu
  have h56 := h.2.2.2.2.2.2.2.2.2.1
  have h5 := h.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d,hd,F,hF,f5,hx⟩ := h.2.2.2.2.2.2.2.2.2.2.2.1
  have miss : F ∉ W := by
    intro hf
    have out := (Finset.mem_filter.mp hf).2 (M.flip d) hx
    rw [(h.1 d).1] at out
    obtain ⟨G,hG,hg⟩ := Finset.mem_biUnion.mp out
    obtain ⟨ne,go⟩ := Finset.mem_erase.mp (hu hG)
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp go
    exact ne ((inOrb _ _ _ hg).symm.trans (inOrb _ _ _ hd))
  have lt : (W.filter (fun G => G.card = 5)).card < 3 := by
    rw [← h5]
    apply Finset.card_lt_card
    constructor
    · intro G hg
      obtain ⟨g1,g2⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨hw g1,g2⟩
    · intro rev
      exact miss (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨hF,f5⟩))).1
  have hdj : (W : Set (Finset (Fin M.size))).PairwiseDisjoint id := by
    intro G hG H hH hne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (hw hG)).2
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (hw hH)).2
    change Disjoint (orbit (face M) x) (orbit (face M) y)
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hne ((inOrb _ _ _ hz).symm.trans (inOrb _ _ _ hz'))
  have he : (W.biUnion id).card + (W.filter (fun G => G.card = 5)).card = 6*W.card := by
    have hA : (W.biUnion id).card = ∑ G ∈ W, G.card := Finset.card_biUnion hdj
    have hI : (∑ G ∈ W, if G.card = 5 then (1 : ℕ) else 0) =
        (W.filter (fun G => G.card = 5)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hA, ← hI, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _G ∈ W, (6 : ℕ) := by
        apply Finset.sum_congr rfl
        intro G hG
        rcases h56 G (hw hG) with eq | eq <;> simp [eq]
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  change 6*W.card ≤ (W.biUnion id).card + 2
  omega

theorem cut_proved : H3 := by
  intro n _ M h k
  let U := ((strip M)^[k]) (inside M)
  let W := strip M U
  let A := U.biUnion id
  let B := W.biUnion id
  have hu : U ⊆ inside M := by
    unfold U
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.Subset.trans (strip_le M _) ih
  have hw : W ⊆ inside M := Finset.Subset.trans (strip_le M U) hu
  have sub : B ⊆ A := by
    intro x hx
    obtain ⟨G,hG,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨G, strip_le M U hG, hx⟩
  have past : ∀ x ∈ B, M.flip x ∈ A := by
    intro x hx
    obtain ⟨G,hG,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hG).2 x hx
  have s := cut_count h A B sub past (across hu h) (across hw h)
  have q := faces_le h hu
  have c := Finset.card_filter_add_card_filter_not (s := B) (fun x => M.flip x ∈ B)
  have es : ((strip M)^[k+1]) (inside M) = W := Function.iterate_succ_apply' _ _ _
  change 0 < (((((strip M)^[k+1]) (inside M)).card) : ℤ) →
    6*(((((strip M)^[k+1]) (inside M)).card) : ℤ) - 2 -
      ((((((strip M)^[k+1]) (inside M)).biUnion id).filter
        (fun x => M.flip x ∈ (((strip M)^[k+1]) (inside M)).biUnion id)).card : ℤ) ≤
      (((orbits M.turn).filter (fun V => V ⊆ A)).card : ℤ) -
      (((orbits M.turn).filter (fun V => V ⊆ (((strip M)^[k+1]) (inside M)).biUnion id)).card : ℤ)
  rw [es]
  intro _
  change 6*W.card ≤ B.card + 2 at q
  change 6*(W.card : ℤ) - 2 - ((B.filter (fun x => M.flip x ∈ B)).card : ℤ) ≤
      (((orbits M.turn).filter (fun V => V ⊆ A)).card : ℤ) -
      (((orbits M.turn).filter (fun V => V ⊆ B)).card : ℤ)
  omega

private lemma turn_volume (h : IsPatch w M)
    {U : Finset (Finset (Fin M.size))} (hu : U ⊆ inside M) :
    let A := U.biUnion id
    let T := (orbits M.turn).filter (fun V => V ⊆ A)
    (T.biUnion id).card = 3*T.card ∧
      T.biUnion id ⊆ A.filter (fun x => M.flip x ∈ A) := by
  classical
  let A := U.biUnion id
  let T := (orbits M.turn).filter (fun V => V ⊆ A)
  have hdj : (T : Set (Finset (Fin M.size))).PairwiseDisjoint id := by
    intro G hG H hH hne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hG).1
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hH).1
    change Disjoint (orbit M.turn x) (orbit M.turn y)
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hne ((inOrb _ _ _ hz).symm.trans (inOrb _ _ _ hz'))
  constructor
  · calc
      (T.biUnion id).card = ∑ G ∈ T, G.card := Finset.card_biUnion hdj
      _ = ∑ _G ∈ T, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro G hG
        obtain ⟨ho,hs⟩ := Finset.mem_filter.mp hG
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ho
        rcases h.2.2.2.2.2.2.2.2.1 x with h3 | ⟨_,z,hz,hc⟩
        · exact h3
        · have ha := hs (show z ∈ orbit M.turn x from
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
          obtain ⟨G,hg,hzg⟩ := Finset.mem_biUnion.mp ha
          obtain ⟨ne,ho⟩ := Finset.mem_erase.mp (hu hg)
          obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ho
          exact (ne ((inOrb _ _ _ hzg).symm.trans (inOrb _ _ _ hz))).elim
      _ = 3*T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro x hx
    obtain ⟨V,hv,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ho,hs⟩ := Finset.mem_filter.mp hv
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ho
    refine Finset.mem_filter.mpr ⟨hs hx, (across hu h x).mp (hs ?_)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_apply_right.mpr
      (Finset.mem_filter.mp hx).2⟩

private lemma mixed_face (_h : IsPatch w M)
    {U : Finset (Finset (Fin M.size))} (hu : U ⊆ inside M)
    {F : Finset (Fin M.size)} (hf : F ∈ U)
    (hout : F ∉ strip M U)
    (hin : ¬ ∀ x ∈ F, M.flip x ∉ U.biUnion id) :
    ∃ x ∈ F, M.flip x ∈ U.biUnion id ∧ ¬ orbit M.turn x ⊆ U.biUnion id := by
  classical
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (hu hf)).2
  have ex : ¬ ∀ x ∈ orbit (face M) z, M.flip x ∈ U.biUnion id :=
    fun ht => hout (Finset.mem_filter.mpr ⟨hf,ht⟩)
  push Not at ex
  obtain ⟨y,hy,by'⟩ := ex
  by_contra! ha
  apply hin
  intro x hx
  have hc := ((Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hx).2)
  obtain ⟨i,he⟩ := hc.exists_nat_pow_eq
  have go (k : ℕ) : (face M ^ k) y ∈ orbit (face M) z ∧
      M.flip ((face M ^ k) y) ∉ U.biUnion id := by
    induction k with
    | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using And.intro hy by'
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hh : face M ((face M ^ k) y) ∈ orbit (face M) z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Equiv.Perm.sameCycle_apply_right.mpr
          (Finset.mem_filter.mp ih.1).2⟩
      refine ⟨hh, fun hb => ih.2 (ha _ hh hb ?_)⟩
      change M.flip _ ∈ orbit M.turn (M.turn (M.flip ((face M ^ k) y)))
      simp [orbit, Equiv.Perm.SameCycle.rfl]
  exact he ▸ (go i).2

theorem transitions_proved : H2 := by
  intro n _ M h k
  let U := ((strip M)^[k]) (inside M)
  let W := strip M U
  let A := U.biUnion id
  let I := U.filter (fun F => ∀ x ∈ F, M.flip x ∉ A)
  let D := A.filter (fun x => M.flip x ∈ A)
  let T := (orbits M.turn).filter (fun V => V ⊆ A)
  let J := T.biUnion id
  have hu : U ⊆ inside M := by
    unfold U
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.Subset.trans (strip_le M _) ih
  have hdj : Disjoint W I := by
    rw [Finset.disjoint_left]
    intro F hw hi
    obtain ⟨hf,ho⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (hu hf)).2
    exact (Finset.mem_filter.mp hi).2 z (selfOrb _ _) (ho z (selfOrb _ _))
  have hs : W ∪ I ⊆ U := Finset.union_subset (strip_le M U) (Finset.filter_subset _ _)
  have ht : U \ (W ∪ I) ⊆ (D \ J).image (orbit (face M)) := by
    intro F hf
    obtain ⟨hf,he⟩ := Finset.mem_sdiff.mp hf
    have hw : F ∉ W := fun h' => he (Finset.mem_union_left _ h')
    have hi : ¬ ∀ x ∈ F, M.flip x ∉ A :=
      fun h' => he (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf,h'⟩))
    obtain ⟨x,hx,hb,hn⟩ := mixed_face h hu hf hw hi
    apply Finset.mem_image.mpr
    refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨F,hf,hx⟩,hb⟩, ?_⟩, ?_⟩
    · intro hj
      obtain ⟨V,hv,hxv⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨ho,hs⟩ := Finset.mem_filter.mp hv
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ho
      apply hn
      rw [inOrb M.turn x y hxv]
      exact hs
    · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (hu hf)).2
      exact inOrb _ _ _ hx
  have bound : (U \ (W ∪ I)).card ≤ (D \ J).card :=
    (Finset.card_le_card ht).trans Finset.card_image_le
  have j : J.card = 3*T.card ∧ J ⊆ D := turn_volume h hu
  have ds := Finset.card_sdiff_add_card_eq_card j.2
  have us := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_union_of_disjoint hdj] at us
  have es : ((strip M)^[k+1]) (inside M) = W := Function.iterate_succ_apply' _ _ _
  change 0 < (U.card : ℤ) →
    (((((strip M)^[k+1]) (inside M)).card) : ℤ) + I.card ≤ U.card ∧
      (U.card : ℤ) - (((((strip M)^[k+1]) (inside M)).card) : ℤ) - I.card + 3*T.card ≤ D.card
  rw [es]
  omega

private def node (M : MapData) (x : Fin M.size) := orbit M.turn x
private def sheet (M : MapData) (x : Fin M.size) := orbit (face M) x
private def net (M : MapData) (P : Finset (Finset (Fin M.size))) (D : Finset (Fin M.size)) :=
  ∀ C : Finset (Fin M.size) → Prop, (∀ x ∈ D, C (node M x) ↔ C (node M (M.flip x))) →
    ∀ V ∈ P, C V ↔ C (node M M.root)

private lemma move_vertex (x : Fin M.size) :
    node M (M.turn x) = node M x :=
  inOrb M.turn _ _ (by simp [orbit, Equiv.Perm.SameCycle.rfl])

private lemma move_face (x : Fin M.size) :
    sheet M (face M x) = sheet M x :=
  inOrb (face M) _ _ (by simp [orbit, Equiv.Perm.SameCycle.rfl])

private lemma face_of {U : Finset (Finset (Fin M.size))}
    (hu : U ⊆ orbits (face M)) (x : Fin M.size) :
    x ∈ U.biUnion id ↔ sheet M x ∈ U := by
  constructor
  · intro hx
    obtain ⟨F,hf,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (hu hf)
    change orbit (face M) x ∈ U
    rwa [inOrb (face M) x y hx]
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨sheet M x,hx,selfOrb _ _⟩

private lemma exit_dart (h : IsPatch w M)
    {L : Finset (Finset (Fin M.size))} (hl : L ⊆ orbits (face M))
    (hn : L.Nonempty) (ho : ∃ z, sheet M z ∉ L) :
    ∃ x, sheet M x ∈ L ∧ sheet M (M.flip x) ∉ L := by
  by_contra! no
  obtain ⟨F,hF⟩ := hn
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (hl hF)
  obtain ⟨z,hz⟩ := ho
  have step (y : Fin M.size) (hy : sheet M y ∈ L) : sheet M (M.turn y) ∈ L := by
    have e : face M (M.flip y) = M.turn y := by
      change M.turn (M.flip (M.flip y)) = _
      rw [(h.1 y).1]
    rw [← e, move_face]
    exact no _ hy
  apply hz
  have conn := h.2.2.2.1 x z
  clear hz
  induction conn with
  | refl => exact hF
  | @tail y z _ adj ih =>
    rcases adj with cyc | eq
    · obtain ⟨i,rfl⟩ := cyc.exists_nat_pow_eq
      clear cyc
      induction i with
      | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using ih
      | succ i iht =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact step _ iht
    · rw [← eq]
      exact no _ ih

private lemma paired_count (h : IsPatch w M)
    (P : Finset (Finset (Fin M.size))) (D : Finset (Fin M.size))
    (root : node M M.root ∈ P) (sym : ∀ x ∈ D, M.flip x ∈ D)
    (src : ∀ x ∈ D, node M x ∈ P) (co : net M P D) :
    2*P.card ≤ D.card + 2 := by
  classical
  let E := fun R : Finset (Finset (Fin M.size)) =>
    D.filter (fun x => node M x ∈ R ∧ node M (M.flip x) ∈ R)
  have grow (fuel : ℕ) (R : Finset (Finset (Fin M.size))) (hr : R ⊆ P)
      (hr0 : node M M.root ∈ R) (enough : P.card ≤ R.card + fuel)
      (good : 2*R.card ≤ (E R).card + 2) : 2*P.card ≤ D.card+2 := by
    induction fuel using Nat.strong_induction_on generalizing R with
    | h fuel ih =>
      by_cases done : P ⊆ R
      · have le := Finset.card_le_card done
        have led : (E R).card ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have cross : ∃ x ∈ D, node M x ∈ R ∧ node M (M.flip x) ∉ R := by
        by_contra! no
        have stable (x) (hx : x ∈ D) : node M x ∈ R ↔ node M (M.flip x) ∈ R := by
          refine ⟨no x hx, fun hb => ?_⟩
          have a := no _ (sym x hx) hb
          rwa [(h.1 x).1] at a
        exact done (fun V hv => (co (fun v => v ∈ R) stable V hv).mpr hr0)
      obtain ⟨x,hx,hv,hnew⟩ := cross
      let R' := insert (node M (M.flip x)) R
      have newin : R' ⊆ P := Finset.insert_subset (src _ (sym x hx)) hr
      have cr : R'.card = R.card + 1 := Finset.card_insert_of_notMem hnew
      have ne := (h.1 x).2
      have a : x ∉ E R := fun he => hnew (Finset.mem_filter.mp he).2.2
      have b : M.flip x ∉ insert x (E R) := by
        intro he
        rcases Finset.mem_insert.mp he with e | he
        · exact ne e
        · exact hnew (Finset.mem_filter.mp he).2.1
      have ge : insert (M.flip x) (insert x (E R)) ⊆ E R' := by
        have ix : node M x ∈ R' := Finset.mem_insert_of_mem hv
        have iy : node M (M.flip x) ∈ R' := Finset.mem_insert_self _ _
        apply Finset.insert_subset
        · exact Finset.mem_filter.mpr ⟨sym x hx,iy,by rw [(h.1 x).1]; exact ix⟩
        apply Finset.insert_subset
        · exact Finset.mem_filter.mpr ⟨hx,ix,iy⟩
        intro z hz
        obtain ⟨zd,za,zb⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨zd,Finset.mem_insert_of_mem za,Finset.mem_insert_of_mem zb⟩
      have ce := Finset.card_le_card ge
      rw [Finset.card_insert_of_notMem b, Finset.card_insert_of_notMem a] at ce
      have ple := Finset.card_le_card newin
      exact ih (fuel-1) (by omega) R' newin (Finset.mem_insert_of_mem hr0) (by omega) (by omega)
  exact grow P.card {node M M.root} (Finset.singleton_subset_iff.mpr root)
    (Finset.mem_singleton_self _) (by omega) (by simp)

private lemma restore (_h : IsPatch w M) (D : Finset (Fin M.size))
    (x : Fin M.size) (hx : sheet M x ⊆ D) (different : sheet M (M.flip x) ≠ sheet M x)
    (C : Finset (Fin M.size) → Prop)
    (stable : ∀ y ∈ D \ {x,M.flip x}, C (node M y) ↔ C (node M (M.flip y))) :
    C (node M x) ↔ C (node M (M.flip x)) := by
  by_contra bad
  have step (y : Fin M.size) (hy : sheet M y = sheet M x)
      (no : ¬ (C (node M x) ↔ C (node M y))) :
      ¬ (C (node M x) ↔ C (node M (face M y))) := by
    have ym : y ∈ sheet M x := by rw [← hy]; exact selfOrb _ _
    have yo : y ∉ ({x,M.flip x} : Finset _) := by
      intro he
      rcases Finset.mem_insert.mp he with e | e
      · subst y; exact no Iff.rfl
      · rw [Finset.mem_singleton.mp e] at hy
        exact different hy
    have a := stable y (Finset.mem_sdiff.mpr ⟨hx ym,yo⟩)
    change ¬ (C (node M x) ↔ C (node M (M.turn (M.flip y))))
    rw [move_vertex]
    exact fun eq => no (eq.trans a.symm)
  have cyc : (face M).SameCycle (face M x) x := by simp [Equiv.Perm.SameCycle.rfl]
  obtain ⟨i,hi⟩ := cyc.exists_nat_pow_eq
  have go (j : ℕ) : sheet M ((face M ^ j) (face M x)) = sheet M x ∧
      ¬ (C (node M x) ↔ C (node M ((face M ^ j) (face M x)))) := by
    induction j with
    | zero =>
      rw [pow_zero, Equiv.Perm.one_apply]
      refine ⟨move_face _,?_⟩
      change ¬ (C (node M x) ↔ C (node M (M.turn (M.flip x))))
      rwa [move_vertex]
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨(move_face _).trans ih.1,step _ ih.1 ih.2⟩
  have hh := (go i).2
  rw [hi] at hh
  exact hh Iff.rfl

private lemma delete_count (h : IsPatch w M)
    (P L : Finset (Finset (Fin M.size))) (D : Finset (Fin M.size))
    (root : node M M.root ∈ P) (sym : ∀ x ∈ D, M.flip x ∈ D)
    (src : ∀ x ∈ D, node M x ∈ P) (co : net M P D)
    (hl : L ⊆ orbits (face M)) (ho : ∃ z, sheet M z ∉ L) (all : L.biUnion id ⊆ D) :
    2*P.card + 2*L.card ≤ D.card + 2 := by
  classical
  induction L using Finset.strongInductionOn generalizing D with
  | _ L ih =>
    by_cases empty : L = ∅
    · rw [empty, Finset.card_empty, mul_zero, add_zero]
      exact paired_count h P D root sym src co
    obtain ⟨x,hx,hf⟩ := exit_dart h hl (Finset.nonempty_iff_ne_empty.mpr empty) ho
    let L' := L.erase (sheet M x)
    let D' := D \ {x,M.flip x}
    have hxD := all ((face_of hl x).mpr hx)
    have le : L' ⊆ L := Finset.erase_subset _ _
    have ld : D' ⊆ D := Finset.sdiff_subset
    have s' (y) (hy : y ∈ D') : M.flip y ∈ D' := by
      obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp hy
      refine Finset.mem_sdiff.mpr ⟨sym y hd,fun he => hn ?_⟩
      rcases Finset.mem_insert.mp he with e | e
      · have hyx : y = M.flip x := by rw [← e,(h.1 y).1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hyx)
      · exact Finset.mem_insert.mpr (.inl (M.flip.injective (Finset.mem_singleton.mp e)))
    have facesub : sheet M x ⊆ D := by
      intro z hz
      exact all (Finset.mem_biUnion.mpr ⟨sheet M x,hx,hz⟩)
    have co' : net M P D' := by
      intro C hc
      have eq := restore h D x facesub (fun he => hf (he.symm ▸ hx)) C hc
      apply co C
      intro y hy
      by_cases he : y ∈ ({x,M.flip x} : Finset _)
      · rcases Finset.mem_insert.mp he with a | a
        · rw [a]; exact eq
        · rw [Finset.mem_singleton.mp a,(h.1 x).1]; exact eq.symm
      exact hc y (Finset.mem_sdiff.mpr ⟨hy,he⟩)
    have hl' := Finset.Subset.trans le hl
    have all' : L'.biUnion id ⊆ D' := by
      intro y hy
      have hh := (face_of hl' y).mp hy
      refine Finset.mem_sdiff.mpr ⟨all ((face_of hl y).mpr (le hh)),fun he => ?_⟩
      rcases Finset.mem_insert.mp he with e | e
      · subst y; exact Finset.notMem_erase _ _ hh
      · rw [Finset.mem_singleton.mp e] at hh
        exact hf (le hh)
    have small := ih L' (Finset.erase_ssubset hx) D' s' (fun y hy => src y (ld hy))
      co' hl' ⟨x,Finset.notMem_erase _ _⟩ all'
    have dcard : D'.card + 2 = D.card := by
      have ss : ({x,M.flip x} : Finset _) ⊆ D :=
        Finset.insert_subset hxD (Finset.singleton_subset_iff.mpr (sym _ hxD))
      have eq := Finset.card_sdiff_add_card_eq_card ss
      have ne : x ∉ ({M.flip x} : Finset _) := by simpa using Ne.symm (h.1 x).2
      rwa [Finset.card_insert_of_notMem ne,Finset.card_singleton] at eq
    have lcard : L'.card + 1 = L.card := Finset.card_erase_add_one hx
    omega

private lemma mono_face (C : Finset (Fin M.size) → Prop)
    (x y : Fin M.size) (same : sheet M x = sheet M y)
    (stable : ∀ z, sheet M z = sheet M x → (C (node M z) ↔ C (node M (M.flip z)))) :
    C (node M x) ↔ C (node M y) := by
  have hy : y ∈ orbit (face M) x := by
    change y ∈ sheet M x
    rw [same]
    exact selfOrb _ _
  obtain ⟨i,eq⟩ := (Finset.mem_filter.mp hy).2.exists_nat_pow_eq
  have go (j : ℕ) : sheet M ((face M ^ j) x) = sheet M x ∧
      (C (node M x) ↔ C (node M ((face M ^ j) x))) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨(move_face _).trans ih.1,ih.2.trans ?_⟩
      change C _ ↔ C (node M (M.turn (M.flip ((face M ^ j) x))))
      rw [move_vertex]
      exact stable _ ih.1
  simpa only [eq] using (go i).2

private lemma unselected (M : MapData) (j : ℕ) :
    ((strip M)^[j]) (inside M) ⊆ inside M := by
  induction j with
  | zero => exact Finset.Subset.refl _
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans (strip_le M _) ih

private lemma reaches_root (M : MapData) (C : Finset (Fin M.size) → Prop)
    (j : ℕ)
    (stable : ∀ x, x ∉ (((strip M)^[j]) (inside M)).biUnion id →
      (C (node M x) ↔ C (node M (M.flip x)))) :
    ∀ y, y ∉ (((strip M)^[j]) (inside M)).biUnion id →
      (C (node M y) ↔ C (node M M.root)) := by
  have ho (x : Fin M.size) : sheet M x ∈ orbits (face M) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have out (j : ℕ) : ((strip M)^[j]) (inside M) ⊆ orbits (face M) :=
    Finset.Subset.trans (unselected M j) (Finset.erase_subset _ _)
  induction j with
  | zero =>
    intro y hy
    have eq : sheet M y = sheet M M.root := by
      by_contra ne
      exact hy ((face_of (out 0) _).mpr (Finset.mem_erase.mpr ⟨ne,ho y⟩))
    apply mono_face C y M.root eq
    intro z hz
    apply stable z
    intro hm
    exact (Finset.mem_erase.mp ((face_of (out 0) z).mp hm)).1 (hz.trans eq)
  | succ j ih =>
    let U := ((strip M)^[j]) (inside M)
    let W := strip M U
    have uo : U ⊆ orbits (face M) := out j
    have wo : W ⊆ orbits (face M) := Finset.Subset.trans (strip_le M U) uo
    rw [Function.iterate_succ_apply'] at stable ⊢
    have small (x) (hx : x ∉ U.biUnion id) : x ∉ W.biUnion id :=
      fun he => hx ((face_of uo x).mpr (strip_le M _ ((face_of wo x).mp he)))
    have past := ih (fun x hx => stable x (small x hx))
    intro y hy
    by_cases hyu : sheet M y ∈ U
    · have fail : ¬ ∀ z ∈ sheet M y, M.flip z ∈ U.biUnion id :=
        fun a => hy ((face_of wo y).mpr (Finset.mem_filter.mpr ⟨hyu,a⟩))
      push Not at fail
      obtain ⟨x,hx,hfx⟩ := fail
      have eq : sheet M x = sheet M y := inOrb _ _ _ hx
      have outy (z) (hz : sheet M z = sheet M y) : z ∉ W.biUnion id := by
        intro hm
        have zz := (face_of wo z).mp hm
        rw [hz] at zz
        exact hy ((face_of wo y).mpr zz)
      exact (mono_face C y x eq.symm (fun z hz => stable z (outy z hz))).trans
        ((stable x (outy x eq)).trans (past _ hfx))
    · exact past y (fun e => hyu ((face_of uo y).mp e))

private lemma even_size (h : IsPatch w M) : 2*(M.size/2) = M.size := by
  have aux (D : Finset (Fin M.size)) (sym : ∀ x ∈ D, M.flip x ∈ D) :
      2*(D.card/2) = D.card := by
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      by_cases hd : D = ∅
      · simp [hd]
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hd
      have ss : ({x,M.flip x} : Finset _) ⊆ D :=
        Finset.insert_subset hx (Finset.singleton_subset_iff.mpr (sym _ hx))
      have eq := Finset.card_sdiff_add_card_eq_card ss
      have ne : x ∉ ({M.flip x} : Finset _) := by simpa using Ne.symm (h.1 x).2
      rw [Finset.card_insert_of_notMem ne,Finset.card_singleton] at eq
      have proper : D \ {x,M.flip x} ⊂ D := by
        refine ⟨Finset.sdiff_subset,fun rev => ?_⟩
        exact (Finset.mem_sdiff.mp (rev hx)).2 (Finset.mem_insert_self _ _)
      have sm := ih _ proper (by
        intro y hy
        obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨sym y hy,fun he => hn ?_⟩
        rcases Finset.mem_insert.mp he with e | e
        · have hyx : y = M.flip x := by rw [← e,(h.1 y).1]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hyx)
        · exact Finset.mem_insert.mpr (.inl (M.flip.injective (Finset.mem_singleton.mp e))))
      omega
  simpa using aux Finset.univ (fun _ _ => Finset.mem_univ _)

theorem exterior_proved : H1 := by
  classical
  intro n _ M h k
  let U := ((strip M)^[k]) (inside M)
  let A := U.biUnion id
  let I := U.filter (fun F => ∀ x ∈ F, M.flip x ∉ A)
  let D := A.filter (fun x => M.flip x ∈ A)
  let T := (orbits M.turn).filter (fun V => V ⊆ A)
  let P := orbits M.turn \ T
  let L := orbits (face M) \ (U \ I)
  let B := Finset.univ \ D
  have hu : U ⊆ inside M := unselected M k
  have uo : U ⊆ orbits (face M) := Finset.Subset.trans hu (Finset.erase_subset _ _)
  have io : I ⊆ U := Finset.filter_subset _ _
  change 0 < (U.card : ℤ) →
    ((I.card : ℤ) = U.card ∧ (D.card : ℤ) = 0 ∧ (T.card : ℤ) = 0) ∨
    ((I.card : ℤ) < U.card ∧ 2 + 2*(I.card : ℤ) + D.card ≤ 2*U.card + 2*(T.card : ℤ))
  intro _
  by_cases all : U ⊆ I
  · have dc : D = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
      obtain ⟨G,hg,hx⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp (all hg)).2 x hx hb
    have tv := turn_volume h hu
    have lt : (T.biUnion id).card ≤ D.card := Finset.card_le_card tv.2
    have eq : (T.biUnion id).card = 3*T.card := tv.1
    have eqi := Finset.Subset.antisymm io all
    rw [dc, Finset.card_empty] at lt ⊢
    left
    rw [eqi]
    omega
  right
  have proper : I ⊂ U := ⟨io,all⟩
  have ci := Finset.card_lt_card proper
  refine ⟨by omega,?_⟩
  have lo : L ⊆ orbits (face M) := Finset.sdiff_subset
  have avoid : ∃ z, sheet M z ∉ L := by
    obtain ⟨G,hg,hgi⟩ := Finset.exists_of_ssubset proper
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (uo hg)
    exact ⟨z,fun hl => (Finset.mem_sdiff.mp hl).2 (Finset.mem_sdiff.mpr ⟨hg,hgi⟩)⟩
  have allD : L.biUnion id ⊆ B := by
    intro x hx
    have hf := (Finset.mem_sdiff.mp ((face_of lo x).mp hx)).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hd => hf ?_⟩
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_sdiff.mpr ⟨(face_of uo x).mp ha,
      fun hi => (Finset.mem_filter.mp hi).2 x (selfOrb _ _) hb⟩
  have sym (x) (hx : x ∈ B) : M.flip x ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he => (Finset.mem_sdiff.mp hx).2 ?_⟩
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp he
    rw [(h.1 x).1] at hb
    exact Finset.mem_filter.mpr ⟨hb,ha⟩
  have src (x) (hx : x ∈ B) : node M x ∈ P := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),fun hv => ?_⟩
    have sub : orbit M.turn x ⊆ A := (Finset.mem_filter.mp hv).2
    have tx : M.turn x ∈ orbit M.turn x := by simp [orbit,Equiv.Perm.SameCycle.rfl]
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
      ⟨sub (selfOrb _ _),(across hu h x).mp (sub tx)⟩)
  have outA (x) (hx : x ∉ A) : x ∈ B :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hd => hx (Finset.mem_filter.mp hd).1⟩
  have root : node M M.root ∈ P := src _ (outA _ (fun ha =>
    (Finset.mem_erase.mp (hu ((face_of uo _).mp ha))).1 rfl))
  have co : net M P B := by
    intro C hc V hv
    obtain ⟨ho,hn⟩ := Finset.mem_sdiff.mp hv
    have miss : ¬ V ⊆ A := fun ss => hn (Finset.mem_filter.mpr ⟨ho,ss⟩)
    obtain ⟨x,hx,ha⟩ := Finset.not_subset.mp miss
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ho
    rw [← inOrb M.turn x z hx]
    exact reaches_root M C k (fun y hy => hc y (outA y hy)) x ha
  have cnt := delete_count h P L B root sym src co lo avoid allD
  have cp : P.card + T.card = (orbits M.turn).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have cl : L.card + (U \ I).card = (orbits (face M)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.Subset.trans Finset.sdiff_subset uo)
  have cu := Finset.card_sdiff_add_card_eq_card io
  have cb : B.card + D.card = M.size := by
    unfold B
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have euler := h.2.2.2.2.2.2.1
  have parity := even_size h
  omega

theorem size_bound : OMA.R_oeis_a197988_R1_H1_R1_H1_R1.H1 :=
  main exterior_proved transitions_proved cut_proved

end
end A197988Peeling

theorem OMA.solution : OMA.R_oeis_a197988_R1_H1_R1_H1_R1.H1 :=
  A197988Peeling.size_bound

import OMAStatements.S_ren_forest_tail_reduction

/-!
Disproof of Ren's tail-reduction conjecture for forest Stanley–Wilf limits
(arXiv:2310.02499v1, Conjecture 4.6).

Counterexample: `S = {[1, 3, 2], [3, 1, 2]}`.
Both reductions `S_1 = {[3, 2], [3, 1, 2]}` and `S_2 = {[1, 2], [1, 3, 2]}` count
monotone rooted forests, so `forestCount S_i n = n!` and their growth limit is `1 / e > 0`.

For disjoint finite sets `A, B ⊆ ℕ`, call a rooted forest on `A ∪ B` *gap-good* if every
proper ancestor pair within `A` is decreasing and every proper ancestor pair within `B` is
increasing. When `A = {0, ..., a - 1}` and `B = {a, ..., a + b - 1}`, every gap-good forest
avoids both `[1, 3, 2]` and `[3, 1, 2]`. Letting `F(a, b)` (resp. `T(a, b)`) count gap-good
forests (resp. single rooted trees) with `|A| = a, |B| = b`, inserting `max A` or `min B`
as a new root gives `T(a, b) ≥ F(a - 1, b) + F(a, b - 1)` (for `a, b ≥ 1`), and choosing the
component of `max A` gives the exponential-formula lower bound on `f(a, b) = F(a, b) / (a! b!)`:
  `a * f(a, b) ≥ ∑_{k=1}^a ∑_{l=0}^b (f(k - 1, l) + [l ≥ 1] (k / l) f(k, l - 1)) f(a - k, b - l)`.

By strong induction using the elementary Delannoy inequality
  `(b + 1) * D(a, b) ≤ (a + 1) * D(a + 1, b)`,
we obtain `f(a, b) ≥ D(a, b)` for all `a, b`, where
  `D(a, b) = ∑_{j=0}^b C(b, j) C(a + b - j, b)`
are the Delannoy numbers. Evaluating at `a = b = 2m` and retaining the single term `j = m` gives
  `forestCount S (4m) ≥ F(2m, 2m) ≥ (4m)! * (3 / 2)^m / (2m + 1)^2`,
so along `n = 4m`, `growthSeq S (4m) ≥ ((3 / 2)^(1/4) / (2m + 1)^(1/(2m))) * growthSeq S_i (4m)`,
contradicting convergence of both to the same positive limit `L ≥ 1 / e`.
-/

namespace RenTailReductionDisproof

open Filter Topology OMA.S_ren_forest_tail_reduction
open scoped BigOperators Classical

/-! ### Counterexample set and its two reductions. -/

def S0 : Finset (List ℕ) := {[1, 3, 2], [3, 1, 2]}

lemma S0_isPattern : ∀ π ∈ S0, IsPattern π := by
  intro π hπ
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hπ
  rcases hπ with rfl | rfl
  · exact ⟨by decide, by show [1, 3, 2].Perm [1, 2, 3]; decide⟩
  · exact ⟨by decide, by show [3, 1, 2].Perm [1, 2, 3]; decide⟩

lemma S0_isCovered : IsCovered S0 :=
  ⟨⟨[1, 3, 2], by simp [S0], rfl⟩, ⟨[3, 1, 2], by simp [S0], rfl⟩⟩

lemma reductionSet_132 : reductionSet S0 [1, 3, 2] = {[3, 2], [3, 1, 2]} := by
  ext x; simp [reductionSet, S0]

lemma reductionSet_312 : reductionSet S0 [3, 1, 2] = {[1, 2], [1, 3, 2]} := by
  ext x; simp only [reductionSet, S0, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨hne, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨by decide, Or.inl rfl⟩

/-! ### Part 1: Exact counts `forestCount S_i n = n!`. -/

lemma isAncestor_irrefl {n : ℕ} {p : Fin n → Option (Fin n)} (hp : IsRootedForest p)
    (v : Fin n) : ¬ IsAncestor p v v := by
  intro hcyc
  have hstep : ∀ x : Fin n, Relation.TransGen (fun a b : Fin n => p b = some a) v x →
      ∃ y : Fin n, p x = some y ∧
        (y = v ∨ Relation.TransGen (fun a b : Fin n => p b = some a) v y) := by
    intro x hx
    cases hx with
    | single h => exact ⟨v, h, Or.inl rfl⟩
    | tail h' h => exact ⟨_, h, Or.inr h'⟩
  have hiter : ∀ k : ℕ, ∀ x : Fin n,
      (x = v ∨ Relation.TransGen (fun a b : Fin n => p b = some a) v x) →
      ∃ w : Fin n, (fun o : Option (Fin n) => o.bind p)^[k] (some x) = some w := by
    intro k
    induction k with
    | zero => intro x _; exact ⟨x, rfl⟩
    | succ k ihk =>
      intro x hx
      have hxr : Relation.TransGen (fun a b : Fin n => p b = some a) v x := by
        rcases hx with rfl | h
        · exact hcyc
        · exact h
      obtain ⟨y, hy, hyr⟩ := hstep x hxr
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some, hy]
      exact ihk y hyr
  obtain ⟨m, hm⟩ := hp v
  obtain ⟨w, hw⟩ := hiter m v (Or.inl rfl)
  rw [hm] at hw
  cases hw

lemma isAncestor_of_parent_lt {n : ℕ} {p : Fin n → Option (Fin n)}
    (h : ∀ v u : Fin n, p v = some u → u < v) {u v : Fin n} (huv : IsAncestor p u v) : u < v := by
  induction huv with
  | single hstep => exact h _ _ hstep
  | tail _ hstep ih => exact lt_trans ih (h _ _ hstep)

lemma isRootedForest_of_parent_lt {n : ℕ} {p : Fin n → Option (Fin n)}
    (h : ∀ v u : Fin n, p v = some u → u < v) : IsRootedForest p := by
  have aux : ∀ k : ℕ, ∀ w : Fin n, w.val < k →
      ∃ m : ℕ, (fun o : Option (Fin n) => o.bind p)^[m] (some w) = none := by
    intro k
    induction k with
    | zero => intro w hw; omega
    | succ k ih =>
      intro w hw
      cases hpw : p w with
      | none => exact ⟨1, by simp [hpw]⟩
      | some u =>
        have hlt : u < w := h w u hpw
        obtain ⟨m, hm⟩ := ih u (by omega)
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simp [hpw, hm]
  intro v
  exact aux (v.val + 1) v (Nat.lt_succ_self _)

lemma avoids_32_iff {n : ℕ} {p : Fin n → Option (Fin n)} (hp : IsRootedForest p) :
    ¬ ContainsPattern p [3, 2] ↔ ∀ v u : Fin n, p v = some u → u < v := by
  constructor
  · intro h v u hvu
    by_contra hnot
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hlt | heq
    · apply h
      refine ⟨fun i => if i.val = 0 then u else v, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [IsAncestor]
        exact Relation.TransGen.single hvu
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [show v < u from hlt, not_lt_of_gt (show v < u from hlt)]
    · have huv : u = v := Fin.ext heq.symm
      subst huv
      exact isAncestor_irrefl hp u (Relation.TransGen.single hvu)
  · intro h ⟨v, hanc, hord⟩
    have h01 : IsAncestor p (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) :=
      hanc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hlt : v ⟨0, by decide⟩ < v ⟨1, by decide⟩ := isAncestor_of_parent_lt h h01
    have hbad : (3 : ℕ) < 2 := (hord ⟨0, by decide⟩ ⟨1, by decide⟩).mp hlt
    omega

lemma contains_32_of_312 {n : ℕ} {p : Fin n → Option (Fin n)}
    (h : ContainsPattern p [3, 1, 2]) : ContainsPattern p [3, 2] := by
  obtain ⟨v, hanc, hord⟩ := h
  have h20 : v ⟨2, by decide⟩ < v ⟨0, by decide⟩ :=
    (hord ⟨2, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
  refine ⟨fun i => if i.val = 0 then v ⟨0, by decide⟩ else v ⟨2, by decide⟩, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    fin_cases i <;> fin_cases j
    · simp
    · dsimp; exact ⟨fun h => absurd h (not_lt_of_gt h20), fun h => absurd h (by decide)⟩
    · dsimp; exact ⟨fun _ => by decide, fun _ => h20⟩
    · simp

lemma prod_fin_succ (n : ℕ) : ∏ v : Fin n, (v.val + 1) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, mul_comm]

lemma forestCount_S1 (n : ℕ) : forestCount (reductionSet S0 [1, 3, 2]) n = n.factorial := by
  rw [reductionSet_132]
  unfold forestCount
  let toF {p : Fin n → Option (Fin n)} (hp : IsRootedForest p)
      (hav : ∀ π ∈ ({[3, 2], [3, 1, 2]} : Finset (List ℕ)), ¬ ContainsPattern p π)
      (v : Fin n) : Fin (v.val + 1) :=
    (p v).elim ⟨0, Nat.succ_pos _⟩ (fun u =>
      if hlt : u < v then ⟨u.val + 1, Nat.succ_lt_succ hlt⟩ else ⟨0, Nat.succ_pos _⟩)
  let toP (f : (v : Fin n) → Fin (v.val + 1)) (v : Fin n) : Option (Fin n) :=
    if h0 : (f v).val = 0 then none
    else some ⟨(f v).val - 1, by have := (f v).isLt; omega⟩
  have htoP_lt : ∀ f v u, toP f v = some u → u < v := by
    intro f v u hvu
    dsimp [toP] at hvu
    split_ifs at hvu with h0
    simp only [Option.some.injEq] at hvu
    subst hvu; show (f v).val - 1 < v.val; have := (f v).isLt; omega
  let e : {p : Fin n → Option (Fin n) //
      IsRootedForest p ∧ ∀ π ∈ ({[3, 2], [3, 1, 2]} : Finset (List ℕ)), ¬ ContainsPattern p π} ≃
      ((v : Fin n) → Fin (v.val + 1)) :=
    { toFun := fun ⟨p, hp, hav⟩ => toF hp hav
      invFun := fun f =>
        have hrf : IsRootedForest (toP f) := isRootedForest_of_parent_lt (htoP_lt f)
        ⟨toP f, hrf, by
          intro π hπ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hπ
          rcases hπ with rfl | rfl
          · exact (avoids_32_iff hrf).mpr (htoP_lt f)
          · exact fun h => (avoids_32_iff hrf).mpr (htoP_lt f) (contains_32_of_312 h)⟩
      left_inv := by
        intro ⟨p, hp, hav⟩
        apply Subtype.ext; funext v
        cases hpv : p v with
        | none => simp [toP, toF, hpv]
        | some u =>
          have hlt : u < v := (avoids_32_iff hp).mp (fun h => hav [3, 2] (by simp) h) v u hpv
          simp [toP, toF, hpv, hlt]
      right_inv := by
        intro f; funext v; apply Fin.ext
        by_cases h0 : (f v).val = 0
        · have hf0 : f v = 0 := Fin.ext h0
          simp [toF, toP, hf0]
        · have hf0 : f v ≠ 0 := fun h => h0 (congrArg Fin.val h)
          have hlt : (⟨(f v).val - 1, by have := (f v).isLt; omega⟩ : Fin n) < v := by
            show (f v).val - 1 < v.val; have := (f v).isLt; omega
          simp [toF, toP, hf0, hlt]; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact prod_fin_succ n

def revParent {n : ℕ} (p : Fin n → Option (Fin n)) : Fin n → Option (Fin n) :=
  fun v => (p v.rev).map Fin.rev

lemma revParent_involutive {n : ℕ} (p : Fin n → Option (Fin n)) :
    revParent (revParent p) = p := by
  funext v
  simp only [revParent, Fin.rev_rev, Option.map_map]
  cases p v <;> simp

lemma revParent_iter {n : ℕ} (p : Fin n → Option (Fin n)) (m : ℕ) (o : Option (Fin n)) :
    (fun x : Option (Fin n) => x.bind (revParent p))^[m] (o.map Fin.rev) =
    ((fun x : Option (Fin n) => x.bind p)^[m] o).map Fin.rev := by
  induction m generalizing o with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : (o.map Fin.rev).bind (revParent p) = (o.bind p).map Fin.rev := by
      cases o <;> simp [revParent]
    rw [hstep, ih]

lemma isRootedForest_revParent {n : ℕ} {p : Fin n → Option (Fin n)} :
    IsRootedForest (revParent p) ↔ IsRootedForest p := by
  constructor
  · intro h v
    obtain ⟨m, hm⟩ := h v.rev
    have := revParent_iter p m (some v)
    simp only [Option.map_some] at this
    rw [this] at hm
    cases ho : (fun x : Option (Fin n) => x.bind p)^[m] (some v) with
    | none => exact ⟨m, ho⟩
    | some w => simp [ho] at hm
  · intro h v
    obtain ⟨m, hm⟩ := h v.rev
    have := revParent_iter p m (some v.rev)
    simp only [Option.map_some, Fin.rev_rev, hm, Option.map_none] at this
    exact ⟨m, this⟩

lemma isAncestor_revParent {n : ℕ} {p : Fin n → Option (Fin n)} {u v : Fin n} :
    IsAncestor (revParent p) u v ↔ IsAncestor p u.rev v.rev := by
  constructor
  · intro h
    induction h with
    | single hs =>
      simp only [revParent, Option.map_eq_some_iff] at hs
      obtain ⟨a, ha, hrev⟩ := hs
      have hau : a = u.rev := by rw [← hrev, Fin.rev_rev]
      rw [← hau]; exact Relation.TransGen.single ha
    | @tail b c _ hs ih =>
      simp only [revParent, Option.map_eq_some_iff] at hs
      obtain ⟨a, ha, hrev⟩ := hs
      have hab : a = b.rev := by rw [← hrev, Fin.rev_rev]
      rw [hab] at ha; exact Relation.TransGen.tail ih ha
  · intro h
    have aux : ∀ x y : Fin n, IsAncestor p x y → IsAncestor (revParent p) x.rev y.rev := by
      intro x y hxy
      induction hxy with
      | single hs => apply Relation.TransGen.single; simp [revParent, hs]
      | tail _ hs ih => apply Relation.TransGen.tail ih; simp [revParent, hs]
    simpa only [Fin.rev_rev] using aux u.rev v.rev h

lemma contains_rev_12 {n : ℕ} {p : Fin n → Option (Fin n)} :
    ContainsPattern (revParent p) [3, 2] ↔ ContainsPattern p [1, 2] := by
  constructor
  · intro ⟨v, hanc, hord⟩
    refine ⟨fun i => (v i).rev, fun i j hij => isAncestor_revParent.mp (hanc i j hij), ?_⟩
    intro i j
    rw [Fin.rev_lt_rev]
    have := hord j i
    fin_cases i <;> fin_cases j <;> simp_all
  · intro ⟨v, hanc, hord⟩
    refine ⟨fun i => (v i).rev, fun i j hij => by
      rw [isAncestor_revParent, Fin.rev_rev, Fin.rev_rev]; exact hanc i j hij, ?_⟩
    intro i j
    rw [Fin.rev_lt_rev]
    have := hord j i
    fin_cases i <;> fin_cases j <;> simp_all

lemma contains_rev_132 {n : ℕ} {p : Fin n → Option (Fin n)} :
    ContainsPattern (revParent p) [3, 1, 2] ↔ ContainsPattern p [1, 3, 2] := by
  constructor
  · intro ⟨v, hanc, hord⟩
    refine ⟨fun i => (v i).rev, fun i j hij => isAncestor_revParent.mp (hanc i j hij), ?_⟩
    intro i j
    rw [Fin.rev_lt_rev]
    have := hord j i
    fin_cases i <;> fin_cases j <;> simp_all
  · intro ⟨v, hanc, hord⟩
    refine ⟨fun i => (v i).rev, fun i j hij => by
      rw [isAncestor_revParent, Fin.rev_rev, Fin.rev_rev]; exact hanc i j hij, ?_⟩
    intro i j
    rw [Fin.rev_lt_rev]
    have := hord j i
    fin_cases i <;> fin_cases j <;> simp_all

lemma forestCount_S2 (n : ℕ) : forestCount (reductionSet S0 [3, 1, 2]) n = n.factorial := by
  rw [← forestCount_S1 n, reductionSet_132, reductionSet_312]
  unfold forestCount
  let e : {p : Fin n → Option (Fin n) //
      IsRootedForest p ∧ ∀ π ∈ ({[1, 2], [1, 3, 2]} : Finset (List ℕ)), ¬ ContainsPattern p π} ≃
      {p : Fin n → Option (Fin n) //
      IsRootedForest p ∧ ∀ π ∈ ({[3, 2], [3, 1, 2]} : Finset (List ℕ)), ¬ ContainsPattern p π} :=
    { toFun := fun ⟨p, hrf, hav⟩ => ⟨revParent p, isRootedForest_revParent.mpr hrf, by
        intro π hπ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hπ
        rcases hπ with rfl | rfl
        · exact fun h => hav [1, 2] (by simp) (contains_rev_12.mp h)
        · exact fun h => hav [1, 3, 2] (by simp) (contains_rev_132.mp h)⟩
      invFun := fun ⟨p, hrf, hav⟩ => ⟨revParent p, isRootedForest_revParent.mpr hrf, by
        intro π hπ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hπ
        rcases hπ with rfl | rfl
        · exact fun h => hav [3, 2] (by simp)
            (by have := (contains_rev_12 (p := revParent p)).mpr h; rwa [revParent_involutive] at this)
        · exact fun h => hav [3, 1, 2] (by simp)
            (by have := (contains_rev_132 (p := revParent p)).mpr h; rwa [revParent_involutive] at this)⟩
      left_inv := by intro ⟨p, hrf, hav⟩; apply Subtype.ext; dsimp only; exact revParent_involutive p
      right_inv := by intro ⟨p, hrf, hav⟩; apply Subtype.ext; dsimp only; exact revParent_involutive p }
  exact Nat.card_congr e

/-! ### Part 2: Gap-good forests on arbitrary disjoint finite sets `A, B : Finset ℕ`. -/

abbrev Vtx (A B : Finset ℕ) := {x : ℕ // x ∈ A ∪ B}

def stepOpt {α : Type*} (p : α → Option α) : Option α → Option α :=
  fun o => o.bind p

def IsForest {α : Type*} (p : α → Option α) : Prop :=
  ∀ v : α, ∃ m : ℕ, (stepOpt p)^[m] (some v) = none

def IsAnc {α : Type*} (p : α → Option α) (u v : α) : Prop :=
  Relation.TransGen (fun a b : α => p b = some a) u v

def IsTree {α : Type*} (p : α → Option α) : Prop :=
  ∃ r : α, p r = none ∧ ∀ v : α, p v = none → v = r

def IsGapGood (A B : Finset ℕ) (p : Vtx A B → Option (Vtx A B)) : Prop :=
  IsForest p ∧
  ∀ u v : Vtx A B, IsAnc p u v →
    (u.val ∈ A → v.val ∈ A → v.val < u.val) ∧
    (u.val ∈ B → v.val ∈ B → u.val < v.val)

def GapForest (A B : Finset ℕ) :=
  {p : Vtx A B → Option (Vtx A B) // IsGapGood A B p}

def GapTree (A B : Finset ℕ) :=
  {p : Vtx A B → Option (Vtx A B) // IsGapGood A B p ∧ IsTree p}

noncomputable instance (A B : Finset ℕ) : Fintype (GapForest A B) := by
  unfold GapForest; infer_instance

noncomputable instance (A B : Finset ℕ) : Fintype (GapTree A B) := by
  unfold GapTree; infer_instance

lemma isForest_reach_root {α : Type*} {p : α → Option α} (hp : IsForest p) (v : α) :
    ∃ r : α, p r = none ∧ (r = v ∨ IsAnc p r v) := by
  obtain ⟨m, hm⟩ := hp v
  have aux : ∀ k : ℕ, ∀ x : α, (stepOpt p)^[k] (some x) = none →
      ∃ r : α, p r = none ∧ (r = x ∨ IsAnc p r x) := by
    intro k
    induction k with
    | zero => intro x hx; simp at hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply] at hx
      dsimp [stepOpt] at hx
      cases hpx : p x with
      | none => exact ⟨x, hpx, Or.inl rfl⟩
      | some u =>
        rw [hpx] at hx
        obtain ⟨r, hr, hrx⟩ := ih u hx
        refine ⟨r, hr, Or.inr ?_⟩
        rcases hrx with rfl | hanc
        · exact Relation.TransGen.single hpx
        · exact Relation.TransGen.tail hanc hpx
  exact aux m v hm

def gapEquiv {A B A' B' : Finset ℕ}
    (hdisj : Disjoint A B) (hdisj' : Disjoint A' B')
    (hA : A.card = A'.card) (hB : B.card = B'.card) : Vtx A B ≃ Vtx A' B' :=
  let fA : {x // x ∈ A} ≃o {x // x ∈ A'} := (A.orderIsoOfFin rfl).symm.trans (A'.orderIsoOfFin hA.symm)
  let fB : {x // x ∈ B} ≃o {x // x ∈ B'} := (B.orderIsoOfFin rfl).symm.trans (B'.orderIsoOfFin hB.symm)
  { toFun := fun ⟨x, hx⟩ =>
      if hxA : x ∈ A then ⟨(fA ⟨x, hxA⟩).val, Finset.mem_union_left _ (fA ⟨x, hxA⟩).prop⟩
      else ⟨(fB ⟨x, (Finset.mem_union.mp hx).resolve_left hxA⟩).val,
        Finset.mem_union_right _ (fB ⟨x, (Finset.mem_union.mp hx).resolve_left hxA⟩).prop⟩
    invFun := fun ⟨y, hy⟩ =>
      if hyA : y ∈ A' then ⟨(fA.symm ⟨y, hyA⟩).val, Finset.mem_union_left _ (fA.symm ⟨y, hyA⟩).prop⟩
      else ⟨(fB.symm ⟨y, (Finset.mem_union.mp hy).resolve_left hyA⟩).val,
        Finset.mem_union_right _ (fB.symm ⟨y, (Finset.mem_union.mp hy).resolve_left hyA⟩).prop⟩
    left_inv := by
      intro ⟨x, hx⟩; apply Subtype.ext; dsimp
      split_ifs with hxA h1 h2
      · simp
      · exact absurd (fA ⟨x, hxA⟩).prop h1
      · exact absurd (fB ⟨x, (Finset.mem_union.mp hx).resolve_left hxA⟩).prop
          (Finset.disjoint_left.mp hdisj' h2)
      · simp
    right_inv := by
      intro ⟨y, hy⟩; apply Subtype.ext; dsimp
      split_ifs with hyA h1 h2
      · simp
      · exact absurd (fA.symm ⟨y, hyA⟩).prop h1
      · exact absurd (fB.symm ⟨y, (Finset.mem_union.mp hy).resolve_left hyA⟩).prop
          (Finset.disjoint_left.mp hdisj h2)
      · simp }

lemma gapEquiv_spec {A B A' B' : Finset ℕ}
    (hdisj : Disjoint A B) (hdisj' : Disjoint A' B')
    (hA : A.card = A'.card) (hB : B.card = B'.card) :
    let e := gapEquiv hdisj hdisj' hA hB
    (∀ x : Vtx A B, (e x).val ∈ A' ↔ x.val ∈ A) ∧
    (∀ x : Vtx A B, (e x).val ∈ B' ↔ x.val ∈ B) ∧
    (∀ u v : Vtx A B, u.val ∈ A → v.val ∈ A → ((e u).val < (e v).val ↔ u.val < v.val)) ∧
    (∀ u v : Vtx A B, u.val ∈ B → v.val ∈ B → ((e u).val < (e v).val ↔ u.val < v.val)) := by
  let fA : {x // x ∈ A} ≃o {x // x ∈ A'} := (A.orderIsoOfFin rfl).symm.trans (A'.orderIsoOfFin hA.symm)
  let fB : {x // x ∈ B} ≃o {x // x ∈ B'} := (B.orderIsoOfFin rfl).symm.trans (B'.orderIsoOfFin hB.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨x, hx⟩; dsimp only [gapEquiv, Equiv.coe_fn_mk]
    split_ifs with hxA
    · exact ⟨fun _ => hxA, fun _ => (fA ⟨x, hxA⟩).prop⟩
    · exact ⟨fun h => absurd (fB ⟨x, (Finset.mem_union.mp hx).resolve_left hxA⟩).prop
        (Finset.disjoint_left.mp hdisj' h), fun h => absurd h hxA⟩
  · intro ⟨x, hx⟩; dsimp only [gapEquiv, Equiv.coe_fn_mk]
    split_ifs with hxA
    · exact ⟨fun h => absurd h (Finset.disjoint_left.mp hdisj' (fA ⟨x, hxA⟩).prop),
        fun h => absurd h (Finset.disjoint_left.mp hdisj hxA)⟩
    · have hxB : x ∈ B := (Finset.mem_union.mp hx).resolve_left hxA
      exact ⟨fun _ => hxB, fun _ => (fB ⟨x, hxB⟩).prop⟩
  · intro ⟨u, hu⟩ ⟨v, hv⟩ huA hvA
    dsimp only [gapEquiv, Equiv.coe_fn_mk]; rw [dif_pos huA, dif_pos hvA]
    exact fA.lt_iff_lt (x := ⟨u, huA⟩) (y := ⟨v, hvA⟩)
  · intro ⟨u, hu⟩ ⟨v, hv⟩ huB hvB
    have huA : u ∉ A := Finset.disjoint_right.mp hdisj huB
    have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
    dsimp only [gapEquiv, Equiv.coe_fn_mk]; rw [dif_neg huA, dif_neg hvA]
    exact fB.lt_iff_lt (x := ⟨u, huB⟩) (y := ⟨v, hvB⟩)

lemma transport_isForest {α β : Type*} (e : α ≃ β) {p : α → Option α} (hp : IsForest p) :
    IsForest (fun y => (p (e.symm y)).map e) := by
  have hiter : ∀ m o, (stepOpt (fun y => (p (e.symm y)).map e))^[m] (o.map e) =
      ((stepOpt p)^[m] o).map e := by
    intro m; induction m with
    | zero => intro o; rfl
    | succ m ih =>
      intro o; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 : stepOpt (fun y => (p (e.symm y)).map e) (o.map e) = (stepOpt p o).map e := by
        cases o <;> simp [stepOpt]
      rw [h1, ih]
  intro y
  obtain ⟨m, hm⟩ := hp (e.symm y)
  refine ⟨m, ?_⟩
  have := hiter m (some (e.symm y))
  simp only [Option.map_some, e.apply_symm_apply, hm, Option.map_none] at this
  exact this

lemma transport_isAnc_iff {α β : Type*} (e : α ≃ β) {p : α → Option α} {u v : α} :
    IsAnc (fun y => (p (e.symm y)).map e) (e u) (e v) ↔ IsAnc p u v := by
  constructor
  · intro h
    have aux : ∀ x y, IsAnc (fun y => (p (e.symm y)).map e) x y → IsAnc p (e.symm x) (e.symm y) := by
      intro x y hxy
      induction hxy with
      | single hs =>
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨a, ha, hrev⟩ := hs
        rw [← hrev, e.symm_apply_apply]; exact Relation.TransGen.single ha
      | @tail b c _ hs ih =>
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨a, ha, hrev⟩ := hs
        have hab : a = e.symm b := by rw [← hrev, e.symm_apply_apply]
        rw [hab] at ha; exact Relation.TransGen.tail ih ha
    simpa using aux (e u) (e v) h
  · intro h
    induction h with
    | single hs => apply Relation.TransGen.single; simp [hs]
    | tail _ hs ih => apply Relation.TransGen.tail ih; simp [hs]

lemma transport_isGapGood {A B A' B' : Finset ℕ} (e : Vtx A B ≃ Vtx A' B')
    (heA : ∀ x : Vtx A B, (e x).val ∈ A' ↔ x.val ∈ A)
    (heB : ∀ x : Vtx A B, (e x).val ∈ B' ↔ x.val ∈ B)
    (he_ltA : ∀ u v : Vtx A B, u.val ∈ A → v.val ∈ A → ((e u).val < (e v).val ↔ u.val < v.val))
    (he_ltB : ∀ u v : Vtx A B, u.val ∈ B → v.val ∈ B → ((e u).val < (e v).val ↔ u.val < v.val))
    {p : Vtx A B → Option (Vtx A B)} (hp : IsGapGood A B p) :
    IsGapGood A' B' (fun y => (p (e.symm y)).map e) := by
  refine ⟨transport_isForest e hp.1, fun u' v' huv' => ?_⟩
  have huv : IsAnc p (e.symm u') (e.symm v') := by
    apply (transport_isAnc_iff e).mp; simpa using huv'
  constructor
  · intro hu hv
    have huA : (e.symm u').val ∈ A := (heA _).mp (by simpa using hu)
    have hvA : (e.symm v').val ∈ A := (heA _).mp (by simpa using hv)
    simpa using (he_ltA (e.symm v') (e.symm u') hvA huA).mpr ((hp.2 _ _ huv).1 huA hvA)
  · intro hu hv
    have huB : (e.symm u').val ∈ B := (heB _).mp (by simpa using hu)
    have hvB : (e.symm v').val ∈ B := (heB _).mp (by simpa using hv)
    simpa using (he_ltB (e.symm u') (e.symm v') huB hvB).mpr ((hp.2 _ _ huv).2 huB hvB)

lemma card_gapForest_congr {A B A' B' : Finset ℕ}
    (hdisj : Disjoint A B) (hdisj' : Disjoint A' B')
    (hA : A.card = A'.card) (hB : B.card = B'.card) :
    Nat.card (GapForest A B) = Nat.card (GapForest A' B') := by
  let e := gapEquiv hdisj hdisj' hA hB
  obtain ⟨heA, heB, he_ltA, he_ltB⟩ := gapEquiv_spec hdisj hdisj' hA hB
  have hsymmA : ∀ y : Vtx A' B', (e.symm y).val ∈ A ↔ y.val ∈ A' := fun y => by
    simpa [e] using (heA (e.symm y)).symm
  have hsymmB : ∀ y : Vtx A' B', (e.symm y).val ∈ B ↔ y.val ∈ B' := fun y => by
    simpa [e] using (heB (e.symm y)).symm
  have hsymm_ltA : ∀ u v : Vtx A' B', u.val ∈ A' → v.val ∈ A' → ((e.symm u).val < (e.symm v).val ↔ u.val < v.val) :=
    fun u v hu hv => by
      have := he_ltA (e.symm u) (e.symm v) ((hsymmA u).mpr hu) ((hsymmA v).mpr hv)
      simpa [e] using this.symm
  have hsymm_ltB : ∀ u v : Vtx A' B', u.val ∈ B' → v.val ∈ B' → ((e.symm u).val < (e.symm v).val ↔ u.val < v.val) :=
    fun u v hu hv => by
      have := he_ltB (e.symm u) (e.symm v) ((hsymmB u).mpr hu) ((hsymmB v).mpr hv)
      simpa [e] using this.symm
  let E : GapForest A B ≃ GapForest A' B' :=
    { toFun := fun ⟨p, hp⟩ => ⟨fun y => (p (e.symm y)).map e,
        transport_isGapGood e heA heB he_ltA he_ltB hp⟩
      invFun := fun ⟨q, hq⟩ => ⟨fun x => (q (e.symm.symm x)).map e.symm,
        transport_isGapGood e.symm hsymmA hsymmB hsymm_ltA hsymm_ltB hq⟩
      left_inv := fun ⟨p, _⟩ => Subtype.ext (by funext x; dsimp only [e]; simp)
      right_inv := fun ⟨q, _⟩ => Subtype.ext (by funext y; dsimp only [e]; simp) }
  exact Nat.card_congr E

lemma card_gapTree_congr {A B A' B' : Finset ℕ}
    (hdisj : Disjoint A B) (hdisj' : Disjoint A' B')
    (hA : A.card = A'.card) (hB : B.card = B'.card) :
    Nat.card (GapTree A B) = Nat.card (GapTree A' B') := by
  let e := gapEquiv hdisj hdisj' hA hB
  obtain ⟨heA, heB, he_ltA, he_ltB⟩ := gapEquiv_spec hdisj hdisj' hA hB
  have hsymmA : ∀ y : Vtx A' B', (e.symm y).val ∈ A ↔ y.val ∈ A' := fun y => by
    simpa [e] using (heA (e.symm y)).symm
  have hsymmB : ∀ y : Vtx A' B', (e.symm y).val ∈ B ↔ y.val ∈ B' := fun y => by
    simpa [e] using (heB (e.symm y)).symm
  have hsymm_ltA : ∀ u v : Vtx A' B', u.val ∈ A' → v.val ∈ A' → ((e.symm u).val < (e.symm v).val ↔ u.val < v.val) :=
    fun u v hu hv => by
      have := he_ltA (e.symm u) (e.symm v) ((hsymmA u).mpr hu) ((hsymmA v).mpr hv)
      simpa [e] using this.symm
  have hsymm_ltB : ∀ u v : Vtx A' B', u.val ∈ B' → v.val ∈ B' → ((e.symm u).val < (e.symm v).val ↔ u.val < v.val) :=
    fun u v hu hv => by
      have := he_ltB (e.symm u) (e.symm v) ((hsymmB u).mpr hu) ((hsymmB v).mpr hv)
      simpa [e] using this.symm
  let E : GapTree A B ≃ GapTree A' B' :=
    { toFun := fun x => ⟨fun y => (x.val (e.symm y)).map e,
        transport_isGapGood e heA heB he_ltA he_ltB x.prop.1,
        let ⟨r, hr, huniq⟩ := x.prop.2
        ⟨e r, by simp [hr], fun y hy => by
          simp only [Option.map_eq_none_iff] at hy
          exact (e.symm_apply_eq.mp (huniq _ hy))⟩⟩
      invFun := fun x => ⟨fun y => (x.val (e y)).map e.symm,
        transport_isGapGood e.symm hsymmA hsymmB hsymm_ltA hsymm_ltB x.prop.1,
        let ⟨r, hr, huniq⟩ := x.prop.2
        ⟨e.symm r, by simp [hr], fun y hy => by
          simp only [Option.map_eq_none_iff] at hy
          exact e.eq_symm_apply.mpr (huniq _ hy)⟩⟩
      left_inv := fun ⟨p, _⟩ => Subtype.ext (by funext x; dsimp; simp [e])
      right_inv := fun ⟨q, _⟩ => Subtype.ext (by funext y; dsimp; simp [e]) }
  exact Nat.card_congr E

noncomputable def Fg (a b : ℕ) : ℕ :=
  Nat.card (GapForest (Finset.range a) (Finset.Ico a (a + b)))

noncomputable def Tg (a b : ℕ) : ℕ :=
  Nat.card (GapTree (Finset.range a) (Finset.Ico a (a + b)))

lemma disjoint_range_Ico (a b : ℕ) : Disjoint (Finset.range a) (Finset.Ico a (a + b)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
  omega

lemma Fg_eq_card {A B : Finset ℕ} (hdisj : Disjoint A B) :
    Nat.card (GapForest A B) = Fg A.card B.card :=
  card_gapForest_congr hdisj (disjoint_range_Ico _ _) (by simp) (by simp)

lemma Tg_eq_card {A B : Finset ℕ} (hdisj : Disjoint A B) :
    Nat.card (GapTree A B) = Tg A.card B.card :=
  card_gapTree_congr hdisj (disjoint_range_Ico _ _) (by simp) (by simp)

lemma Fg_le_forestCount (a b : ℕ) : Fg a b ≤ forestCount S0 (a + b) := by
  unfold Fg forestCount
  have hunion : Finset.range a ∪ Finset.Ico a (a + b) = Finset.range (a + b) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  let toFin : Vtx (Finset.range a) (Finset.Ico a (a + b)) ≃ Fin (a + b) :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, by rw [hunion, Finset.mem_range] at hx; exact hx⟩
      invFun := fun i => ⟨i.val, by rw [hunion, Finset.mem_range]; exact i.isLt⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  let toP (p : Vtx (Finset.range a) (Finset.Ico a (a + b)) →
      Option (Vtx (Finset.range a) (Finset.Ico a (a + b)))) :
      Fin (a + b) → Option (Fin (a + b)) :=
    fun v => (p (toFin.symm v)).map toFin
  refine Nat.card_le_card_of_injective
    (fun ⟨p, hrf, hg⟩ => ⟨toP p,
      transport_isForest toFin hrf,
      fun π hπ => by
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hπ
        rcases hπ with rfl | rfl
        · intro ⟨v, hanc, hord⟩
          have h02 : IsAnc p (toFin.symm (v ⟨0, by decide⟩)) (toFin.symm (v ⟨2, by decide⟩)) := by
            apply (transport_isAnc_iff toFin).mp; simpa [toP, IsAnc, IsAncestor] using hanc ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
          have h12 : IsAnc p (toFin.symm (v ⟨1, by decide⟩)) (toFin.symm (v ⟨2, by decide⟩)) := by
            apply (transport_isAnc_iff toFin).mp; simpa [toP, IsAnc, IsAncestor] using hanc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
          have h_02 : v ⟨0, by decide⟩ < v ⟨2, by decide⟩ :=
            (hord ⟨0, by decide⟩ ⟨2, by decide⟩).mpr (by decide)
          have h_21 : v ⟨2, by decide⟩ < v ⟨1, by decide⟩ :=
            (hord ⟨2, by decide⟩ ⟨1, by decide⟩).mpr (by decide)
          by_cases h2 : (v ⟨2, by decide⟩).val < a
          · have h2A : (toFin.symm (v ⟨2, by decide⟩)).val ∈ Finset.range a := by
              rw [Finset.mem_range]; exact h2
            have h0A : (toFin.symm (v ⟨0, by decide⟩)).val ∈ Finset.range a := by
              rw [Finset.mem_range]; exact lt_trans h_02 h2
            have := (hg _ _ h02).1 h0A h2A
            exact absurd this (by show ¬ (v ⟨2, by decide⟩).val < (v ⟨0, by decide⟩).val; exact not_lt_of_gt h_02)
          · have h2ge : a ≤ (v ⟨2, by decide⟩).val := Nat.le_of_not_lt h2
            have h2B : (toFin.symm (v ⟨2, by decide⟩)).val ∈ Finset.Ico a (a + b) := by
              rw [Finset.mem_Ico]; exact ⟨h2ge, (v ⟨2, by decide⟩).isLt⟩
            have h1B : (toFin.symm (v ⟨1, by decide⟩)).val ∈ Finset.Ico a (a + b) := by
              rw [Finset.mem_Ico]; exact ⟨le_trans h2ge (le_of_lt h_21), (v ⟨1, by decide⟩).isLt⟩
            have := (hg _ _ h12).2 h1B h2B
            exact absurd this (by show ¬ (v ⟨1, by decide⟩).val < (v ⟨2, by decide⟩).val; exact not_lt_of_gt h_21)
        · intro ⟨v, hanc, hord⟩
          have h02 : IsAnc p (toFin.symm (v ⟨0, by decide⟩)) (toFin.symm (v ⟨2, by decide⟩)) := by
            apply (transport_isAnc_iff toFin).mp; simpa [toP, IsAnc, IsAncestor] using hanc ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
          have h12 : IsAnc p (toFin.symm (v ⟨1, by decide⟩)) (toFin.symm (v ⟨2, by decide⟩)) := by
            apply (transport_isAnc_iff toFin).mp; simpa [toP, IsAnc, IsAncestor] using hanc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
          have h_12 : v ⟨1, by decide⟩ < v ⟨2, by decide⟩ :=
            (hord ⟨1, by decide⟩ ⟨2, by decide⟩).mpr (by decide)
          have h_20 : v ⟨2, by decide⟩ < v ⟨0, by decide⟩ :=
            (hord ⟨2, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
          by_cases h2 : (v ⟨2, by decide⟩).val < a
          · have h2A : (toFin.symm (v ⟨2, by decide⟩)).val ∈ Finset.range a := by
              rw [Finset.mem_range]; exact h2
            have h1A : (toFin.symm (v ⟨1, by decide⟩)).val ∈ Finset.range a := by
              rw [Finset.mem_range]; exact lt_trans h_12 h2
            have := (hg _ _ h12).1 h1A h2A
            exact absurd this (by show ¬ (v ⟨2, by decide⟩).val < (v ⟨1, by decide⟩).val; exact not_lt_of_gt h_12)
          · have h2ge : a ≤ (v ⟨2, by decide⟩).val := Nat.le_of_not_lt h2
            have h2B : (toFin.symm (v ⟨2, by decide⟩)).val ∈ Finset.Ico a (a + b) := by
              rw [Finset.mem_Ico]; exact ⟨h2ge, (v ⟨2, by decide⟩).isLt⟩
            have h0B : (toFin.symm (v ⟨0, by decide⟩)).val ∈ Finset.Ico a (a + b) := by
              rw [Finset.mem_Ico]; exact ⟨le_trans h2ge (le_of_lt h_20), (v ⟨0, by decide⟩).isLt⟩
            have := (hg _ _ h02).2 h0B h2B
            exact absurd this (by show ¬ (v ⟨0, by decide⟩).val < (v ⟨2, by decide⟩).val; exact not_lt_of_gt h_20)⟩)
    (by
      intro ⟨p, hrfp, hgp⟩ ⟨q, hrfq, hgq⟩ hpq
      apply Subtype.ext; funext u
      have hval : toP p = toP q := congrArg Subtype.val hpq
      have h := congrFun hval (toFin u)
      dsimp only [toP] at h
      rw [toFin.symm_apply_apply] at h
      cases hpu : p u with
      | none => cases hqu : q u <;> simp [hpu, hqu] at h ⊢
      | some w1 =>
        cases hqu : q u with
        | none => simp [hpu, hqu] at h
        | some w2 =>
          simp only [hpu, hqu, Option.map_some, Option.some.injEq] at h
          show p u = q u; rw [hpu, hqu]
          exact congrArg some (toFin.injective h))

lemma Fg_zero_b (b : ℕ) : Fg 0 b = b.factorial := by
  unfold Fg
  let A := Finset.range 0
  let B := Finset.Ico 0 (0 + b)
  let toF (p : Vtx A B → Option (Vtx A B)) (i : Fin b) : Fin (i.val + 1) :=
    (p ⟨i.val, by simp [A, B, i.isLt]⟩).elim ⟨0, Nat.succ_pos _⟩ (fun u =>
      if hlt : u.val < i.val then ⟨u.val + 1, Nat.succ_lt_succ hlt⟩ else ⟨0, Nat.succ_pos _⟩)
  let toP (f : (i : Fin b) → Fin (i.val + 1)) (v : Vtx A B) : Option (Vtx A B) :=
    have hvlt : v.val < b := by
      have := v.prop; simp only [A, B, Finset.range_zero, Finset.empty_union, Finset.mem_Ico] at this; omega
    let fv := f ⟨v.val, hvlt⟩
    if h0 : fv.val = 0 then none
    else some ⟨fv.val - 1, by simp only [A, B, Finset.range_zero, Finset.empty_union, Finset.mem_Ico]; have := fv.isLt; omega⟩
  have hlt : ∀ f (v u : Vtx A B), toP f v = some u → u.val < v.val := by
    intro f v u hvu
    dsimp [toP] at hvu
    split_ifs at hvu with h0
    simp only [Option.some.injEq] at hvu
    subst hvu; dsimp
    have hvlt : v.val < b := by have := v.prop; simp [A, B] at this; omega
    have hltf := (f ⟨v.val, hvlt⟩).isLt
    dsimp at hltf; omega
  let e : GapForest A B ≃ ((i : Fin b) → Fin (i.val + 1)) :=
    { toFun := fun ⟨p, _⟩ => toF p
      invFun := fun f =>
        have hanc_lt : ∀ u v : Vtx A B, IsAnc (toP f) u v → u.val < v.val := by
          intro u v huv; induction huv with
          | single hs => exact hlt f _ _ hs
          | tail _ hs ih => exact lt_trans ih (hlt f _ _ hs)
        have hrf : IsForest (toP f) := by
          have aux : ∀ k : ℕ, ∀ w : Vtx A B, w.val < k → ∃ m, (stepOpt (toP f))^[m] (some w) = none := by
            intro k; induction k with
            | zero => intro w hw; omega
            | succ k ih =>
              intro w hw
              cases hpw : toP f w with
              | none => exact ⟨1, by simp [stepOpt, hpw]⟩
              | some u =>
                obtain ⟨m, hm⟩ := ih u (by have := hlt f w u hpw; omega)
                refine ⟨m + 1, ?_⟩; rw [Function.iterate_succ_apply]; simp [stepOpt, hpw, hm]
          intro v; exact aux (v.val + 1) v (Nat.lt_succ_self _)
        ⟨toP f, hrf, fun u v huv => ⟨fun h => by simp [A] at h, fun _ _ => hanc_lt u v huv⟩⟩
      left_inv := by
        intro ⟨p, _, hg⟩
        apply Subtype.ext; funext ⟨x, hx⟩
        have hxlt : x < b := by simp [A, B] at hx; omega
        cases hpx : p ⟨x, hx⟩ with
        | none => simp [toP, toF, hpx]
        | some u =>
          have huB : u.val ∈ B := by
            have := u.prop; simp only [A, B, Finset.range_zero, Finset.empty_union] at this; exact this
          have hxB : x ∈ B := by simp [B, hxlt]
          have hlt' : u.val < x := (hg u ⟨x, hx⟩ (Relation.TransGen.single hpx)).2 huB hxB
          simp [toP, toF, hpx, hlt']
      right_inv := by
        intro f; funext i; apply Fin.ext
        by_cases h0 : (f i).val = 0
        · have hf0 : f i = 0 := Fin.ext h0
          simp [toF, toP, hf0]
        · have hf0 : f i ≠ 0 := fun h => h0 (congrArg Fin.val h)
          have hlt' : (f i).val - 1 < i.val := by have := (f i).isLt; omega
          simp [toF, toP, hf0, hlt']; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact prod_fin_succ b

/-- Insert a new root `r` into a gap-good forest on `A ∪ B`, yielding a gap-good tree. -/
def addRootMap {A B : Finset ℕ} (r : ℕ) (_hr : r ∉ A ∪ B)
    {A' B' : Finset ℕ} (hsub : A' ∪ B' = insert r (A ∪ B))
    (p : Vtx A B → Option (Vtx A B)) : Vtx A' B' → Option (Vtx A' B') :=
  fun ⟨x, hx⟩ =>
    if hxr : x = r then none
    else
      have hx' : x ∈ A ∪ B := by
        have := hx; rw [hsub, Finset.mem_insert] at this; exact this.resolve_left hxr
      match p ⟨x, hx'⟩ with
      | none => some ⟨r, by rw [hsub]; exact Finset.mem_insert_self _ _⟩
      | some ⟨u, hu⟩ => some ⟨u, by rw [hsub]; exact Finset.mem_insert_of_mem hu⟩

lemma addRootMap_self {A B A' B' : Finset ℕ} (r : ℕ) (hr : r ∉ A ∪ B)
    (hsub : A' ∪ B' = insert r (A ∪ B)) (p : Vtx A B → Option (Vtx A B)) :
    addRootMap r hr hsub p ⟨r, by rw [hsub]; exact Finset.mem_insert_self _ _⟩ = none := by
  simp [addRootMap]

lemma addRootMap_isTree {A B A' B' : Finset ℕ} (r : ℕ) (hr : r ∉ A ∪ B)
    (hsub : A' ∪ B' = insert r (A ∪ B)) (p : Vtx A B → Option (Vtx A B)) :
    IsTree (addRootMap r hr hsub p) := by
  refine ⟨⟨r, by rw [hsub]; exact Finset.mem_insert_self _ _⟩, addRootMap_self r hr hsub p, ?_⟩
  intro ⟨x, hx⟩ hxnone
  apply Subtype.ext; dsimp
  by_contra hne
  have hx' : x ∈ A ∪ B := (Finset.mem_insert.mp (Eq.mp (congrArg (x ∈ ·) hsub) hx)).resolve_left hne
  simp only [addRootMap, hne, ↓reduceDIte] at hxnone
  cases hpx : p ⟨x, hx'⟩ <;> simp [hpx] at hxnone

lemma addRootMap_isForest {A B A' B' : Finset ℕ} (r : ℕ) (hr : r ∉ A ∪ B)
    (hsub : A' ∪ B' = insert r (A ∪ B)) {p : Vtx A B → Option (Vtx A B)} (hp : IsForest p) :
    IsForest (addRootMap r hr hsub p) := by
  have hlift : ∀ m : ℕ, ∀ x : Vtx A B, (stepOpt p)^[m] (some x) = none →
      ∃ k : ℕ, (stepOpt (addRootMap r hr hsub p))^[k]
        (some ⟨x.val, by rw [hsub]; exact Finset.mem_insert_of_mem x.prop⟩) = none := by
    intro m
    induction m with
    | zero => intro x hx; simp at hx
    | succ m ih =>
      intro ⟨x, hx⟩ hxm
      have hxr : x ≠ r := fun h => hr (h ▸ hx)
      rw [Function.iterate_succ_apply] at hxm
      dsimp [stepOpt] at hxm
      cases hpx : p ⟨x, hx⟩ with
      | none =>
        refine ⟨2, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_one]
        simp [stepOpt, addRootMap, hxr, hpx]
      | some w =>
        rcases w with ⟨u, hu⟩
        rw [hpx] at hxm
        obtain ⟨k, hk⟩ := ih ⟨u, hu⟩ hxm
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simp only [stepOpt, Option.bind_some, addRootMap, hxr, ↓reduceDIte, hpx]
        exact hk
  intro ⟨x, hx⟩
  by_cases hxr : x = r
  · subst hxr; exact ⟨1, by simp [stepOpt, addRootMap_self]⟩
  · have hx' : x ∈ A ∪ B := by
      rw [hsub, Finset.mem_insert] at hx; exact hx.resolve_left hxr
    obtain ⟨m, hm⟩ := hp ⟨x, hx'⟩
    exact hlift m ⟨x, hx'⟩ hm

lemma addRootMap_ne_right {A B A' B' : Finset ℕ} (r : ℕ) (hr : r ∉ A ∪ B)
    (hsub : A' ∪ B' = insert r (A ∪ B)) {p : Vtx A B → Option (Vtx A B)}
    {u v : Vtx A' B'} (huv : IsAnc (addRootMap r hr hsub p) u v) : v.val ≠ r := by
  intro heq
  have hvr : v = ⟨r, by rw [hsub]; exact Finset.mem_insert_self _ _⟩ := Subtype.ext heq
  have hstep : ∃ w, addRootMap r hr hsub p v = some w := by
    cases huv with
    | single hs => exact ⟨_, hs⟩
    | tail _ hs => exact ⟨_, hs⟩
  obtain ⟨w, hw⟩ := hstep
  rw [hvr, addRootMap_self] at hw; cases hw

lemma addRootMap_isAnc {A B A' B' : Finset ℕ} (r : ℕ) (hr : r ∉ A ∪ B)
    (hsub : A' ∪ B' = insert r (A ∪ B)) {p : Vtx A B → Option (Vtx A B)}
    {u v : Vtx A' B'} (huv : IsAnc (addRootMap r hr hsub p) u v) :
    u.val = r ∨ (∃ (hu : u.val ∈ A ∪ B) (hv : v.val ∈ A ∪ B), IsAnc p ⟨u.val, hu⟩ ⟨v.val, hv⟩) := by
  refine Relation.TransGen.rec (motive := fun v _ =>
    u.val = r ∨ ∃ (hu : u.val ∈ A ∪ B) (hv : v.val ∈ A ∪ B), IsAnc p ⟨u.val, hu⟩ ⟨v.val, hv⟩) ?_ ?_ huv
  · intro b hs
    have hbr : b.val ≠ r := fun heq => by
      have : b = ⟨r, by rw [hsub]; exact Finset.mem_insert_self _ _⟩ := Subtype.ext heq
      rw [this, addRootMap_self] at hs; cases hs
    have hb_ins : b.val ∈ insert r (A ∪ B) := Eq.mp (congrArg (b.val ∈ ·) hsub) b.prop
    have hb' : b.val ∈ A ∪ B := (Finset.mem_insert.mp hb_ins).resolve_left hbr
    simp only [addRootMap, hbr, ↓reduceDIte] at hs
    cases hpb : p ⟨b.val, hb'⟩ with
    | none =>
      rw [hpb] at hs; simp only [Option.some.injEq] at hs
      exact Or.inl (congrArg Subtype.val hs).symm
    | some w =>
      rw [hpb] at hs; simp only [Option.some.injEq] at hs
      have hwa : w.val = u.val := congrArg Subtype.val hs
      have ha' : u.val ∈ A ∪ B := hwa ▸ w.prop
      rw [show w = ⟨u.val, ha'⟩ from Subtype.ext hwa] at hpb
      exact Or.inr ⟨ha', hb', Relation.TransGen.single hpb⟩
  · intro b c _ hs ih
    rcases ih with h | ⟨ha, hb, hab⟩
    · exact Or.inl h
    · have hcr : c.val ≠ r := fun heq => by
        have : c = ⟨r, by rw [hsub]; exact Finset.mem_insert_self _ _⟩ := Subtype.ext heq
        rw [this, addRootMap_self] at hs; cases hs
      have hc_ins : c.val ∈ insert r (A ∪ B) := Eq.mp (congrArg (c.val ∈ ·) hsub) c.prop
      have hc' : c.val ∈ A ∪ B := (Finset.mem_insert.mp hc_ins).resolve_left hcr
      simp only [addRootMap, hcr, ↓reduceDIte] at hs
      cases hpc : p ⟨c.val, hc'⟩ with
      | none =>
        rw [hpc] at hs; simp only [Option.some.injEq] at hs
        have hbr : b.val = r := (congrArg Subtype.val hs).symm
        exact absurd (hbr ▸ hb) hr
      | some w =>
        rw [hpc] at hs; simp only [Option.some.injEq] at hs
        have hwb : w.val = b.val := congrArg Subtype.val hs
        rw [show w = ⟨b.val, hb⟩ from Subtype.ext hwb] at hpc
        exact Or.inr ⟨ha, hc', Relation.TransGen.tail hab hpc⟩

lemma addRootMap_injective {A B A' B' : Finset ℕ} (r : ℕ) (hr : r ∉ A ∪ B)
    (hsub : A' ∪ B' = insert r (A ∪ B)) :
    Function.Injective (addRootMap r hr hsub) := by
  intro p q hpq
  funext ⟨x, hx⟩
  have hxr : x ≠ r := fun h => hr (h ▸ hx)
  have hx' : x ∈ A' ∪ B' := by rw [hsub]; exact Finset.mem_insert_of_mem hx
  have h := congrFun hpq ⟨x, hx'⟩
  simp only [addRootMap, hxr, ↓reduceDIte] at h
  cases hpx : p ⟨x, hx⟩ with
  | none =>
    cases hqx : q ⟨x, hx⟩ with
    | none => rfl
    | some w =>
      rw [hpx, hqx] at h; dsimp at h; simp only [Option.some.injEq] at h
      have hwr : w.val = r := (congrArg Subtype.val h).symm
      exact absurd (hwr ▸ w.prop) hr
  | some w1 =>
    cases hqx : q ⟨x, hx⟩ with
    | none =>
      rw [hpx, hqx] at h; dsimp at h; simp only [Option.some.injEq] at h
      have hwr : w1.val = r := congrArg (Subtype.val : Vtx A' B' → ℕ) h
      exact absurd (hwr ▸ w1.prop) hr
    | some w2 =>
      rw [hpx, hqx] at h; dsimp at h; simp only [Option.some.injEq] at h
      have heqw : w1.val = w2.val := congrArg (Subtype.val : Vtx A' B' → ℕ) h
      exact congrArg some (Subtype.ext heqw)

lemma Tg_ge_sum_Fg (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Fg (a - 1) b + Fg a (b - 1) ≤ Tg a b := by
  let A := Finset.range a
  let B := Finset.Ico a (a + b)
  let rA : ℕ := a - 1
  let rB : ℕ := a
  let A1 := Finset.range (a - 1)
  let B1 := B
  let A2 := A
  let B2 := Finset.Ico (a + 1) (a + b)
  have hrA_not : rA ∉ A1 ∪ B1 := by simp [A1, B1, B, rA]; omega
  have hrB_not : rB ∉ A2 ∪ B2 := by simp [A2, B2, A, rB]
  have hsub1 : A ∪ B = insert rA (A1 ∪ B1) := by
    ext x; simp only [A, B, A1, B1, rA, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_insert]; omega
  have hsub2 : A ∪ B = insert rB (A2 ∪ B2) := by
    ext x; simp only [A, B, A2, B2, rB, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_insert]; omega
  have hcard1 : Nat.card (GapForest A1 B1) = Fg (a - 1) b := by
    rw [Fg_eq_card (by rw [Finset.disjoint_left]; intro x h1 h2; simp [A1, B1, B] at h1 h2; omega)]
    simp [A1, B1, B]
  have hcard2 : Nat.card (GapForest A2 B2) = Fg a (b - 1) := by
    rw [Fg_eq_card (by rw [Finset.disjoint_left]; intro x h1 h2; simp [A2, B2, A] at h1 h2; omega)]
    have hb_eq : (Finset.Ico (a + 1) (a + b)).card = b - 1 := by simp; omega
    simp [A2, B2, A, hb_eq]
  let f : GapForest A1 B1 ⊕ GapForest A2 B2 → GapTree A B := fun
    | Sum.inl ⟨p, hrf, hg⟩ => ⟨addRootMap rA hrA_not hsub1 p,
        ⟨addRootMap_isForest rA hrA_not hsub1 hrf, fun u v huv => by
          have hvr := addRootMap_ne_right rA hrA_not hsub1 huv
          rcases addRootMap_isAnc rA hrA_not hsub1 huv with hur | ⟨hu, hv, hpuv⟩
          · constructor
            · intro _ hvA; rw [hur]; simp only [A, Finset.mem_range] at hvA; omega
            · intro huB _; rw [hur] at huB; simp [B, rA] at huB; omega
          · constructor
            · intro huA hvA
              have hu1 : u.val ∈ A1 := (Finset.mem_union.mp hu).resolve_right (by simp [B1, B]; simp [A] at huA; omega)
              have hv1 : v.val ∈ A1 := (Finset.mem_union.mp hv).resolve_right (by simp [B1, B]; simp [A] at hvA; omega)
              exact (hg _ _ hpuv).1 hu1 hv1
            · intro huB hvB
              exact (hg _ _ hpuv).2 huB hvB⟩,
        addRootMap_isTree rA hrA_not hsub1 p⟩
    | Sum.inr ⟨p, hrf, hg⟩ => ⟨addRootMap rB hrB_not hsub2 p,
        ⟨addRootMap_isForest rB hrB_not hsub2 hrf, fun u v huv => by
          have hvr := addRootMap_ne_right rB hrB_not hsub2 huv
          rcases addRootMap_isAnc rB hrB_not hsub2 huv with hur | ⟨hu, hv, hpuv⟩
          · constructor
            · intro huA _; rw [hur] at huA; simp [A, rB] at huA
            · intro _ hvB; rw [hur]; simp only [B, Finset.mem_Ico] at hvB; omega
          · constructor
            · intro huA hvA
              exact (hg _ _ hpuv).1 huA hvA
            · intro huB hvB
              have hu2 : u.val ∈ B2 := (Finset.mem_union.mp hu).resolve_left (by simp [A2, A]; simp [B] at huB; omega)
              have hv2 : v.val ∈ B2 := (Finset.mem_union.mp hv).resolve_left (by simp [A2, A]; simp [B] at hvB; omega)
              exact (hg _ _ hpuv).2 hu2 hv2⟩,
        addRootMap_isTree rB hrB_not hsub2 p⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl px =>
      cases y with
      | inl py =>
        rcases px with ⟨px, hrfx, hgx⟩; rcases py with ⟨py, hrfy, hgy⟩
        have hval : addRootMap rA hrA_not hsub1 px = addRootMap rA hrA_not hsub1 py :=
          congrArg (Subtype.val : GapTree A B → Vtx A B → Option (Vtx A B)) hxy
        exact congrArg Sum.inl (Subtype.ext (addRootMap_injective rA hrA_not hsub1 hval))
      | inr py =>
        rcases px with ⟨px, hrfx, hgx⟩; rcases py with ⟨py, hrfy, hgy⟩
        have hval : addRootMap rA hrA_not hsub1 px = addRootMap rB hrB_not hsub2 py :=
          congrArg (Subtype.val : GapTree A B → Vtx A B → Option (Vtx A B)) hxy
        have h1 := congrFun hval ⟨rA, by rw [hsub1]; exact Finset.mem_insert_self _ _⟩
        rw [addRootMap_self] at h1
        have hne : rA ≠ rB := by dsimp [rA, rB]; omega
        rw [addRootMap, dif_neg hne] at h1
        cases hpy' : py ⟨rA, by
          have : rA ∈ A ∪ B := by rw [hsub1]; exact Finset.mem_insert_self _ _
          rw [hsub2, Finset.mem_insert] at this; exact this.resolve_left hne⟩ <;> simp [hpy'] at h1
    | inr px =>
      cases y with
      | inl py =>
        rcases px with ⟨px, hrfx, hgx⟩; rcases py with ⟨py, hrfy, hgy⟩
        have hval : addRootMap rB hrB_not hsub2 px = addRootMap rA hrA_not hsub1 py :=
          congrArg (Subtype.val : GapTree A B → Vtx A B → Option (Vtx A B)) hxy
        have h1 := congrFun hval ⟨rB, by rw [hsub2]; exact Finset.mem_insert_self _ _⟩
        rw [addRootMap_self] at h1
        have hne : rB ≠ rA := by dsimp [rA, rB]; omega
        rw [addRootMap, dif_neg hne] at h1
        cases hpy' : py ⟨rB, by
          have : rB ∈ A ∪ B := by rw [hsub2]; exact Finset.mem_insert_self _ _
          rw [hsub1, Finset.mem_insert] at this; exact this.resolve_left hne⟩ <;> simp [hpy'] at h1
      | inr py =>
        rcases px with ⟨px, hrfx, hgx⟩; rcases py with ⟨py, hrfy, hgy⟩
        have hval : addRootMap rB hrB_not hsub2 px = addRootMap rB hrB_not hsub2 py :=
          congrArg (Subtype.val : GapTree A B → Vtx A B → Option (Vtx A B)) hxy
        exact congrArg Sum.inr (Subtype.ext (addRootMap_injective rB hrB_not hsub2 hval))
  have := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_sum, hcard1, hcard2] at this
  exact this

lemma Tg_ge_Fg_sub_left (a b : ℕ) (ha : 0 < a) : Fg (a - 1) b ≤ Tg a b := by
  let A := Finset.range a
  let B := Finset.Ico a (a + b)
  let rA : ℕ := a - 1
  let A1 := Finset.range (a - 1)
  have hrA_not : rA ∉ A1 ∪ B := by simp [A1, B, rA]; omega
  have hsub1 : A ∪ B = insert rA (A1 ∪ B) := by
    ext x; simp only [A, B, A1, rA, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_insert]; omega
  have hcard1 : Nat.card (GapForest A1 B) = Fg (a - 1) b := by
    rw [Fg_eq_card (by rw [Finset.disjoint_left]; intro x h1 h2; simp [A1, B] at h1 h2; omega)]
    simp [A1, B]
  let f : GapForest A1 B → GapTree A B := fun ⟨p, hrf, hg⟩ =>
    ⟨addRootMap rA hrA_not hsub1 p,
      ⟨addRootMap_isForest rA hrA_not hsub1 hrf, fun u v huv => by
        have hvr := addRootMap_ne_right rA hrA_not hsub1 huv
        rcases addRootMap_isAnc rA hrA_not hsub1 huv with hur | ⟨hu, hv, hpuv⟩
        · constructor
          · intro _ hvA; rw [hur]; simp only [A, Finset.mem_range] at hvA; omega
          · intro huB _; rw [hur] at huB; simp [B, rA] at huB; omega
        · constructor
          · intro huA hvA
            have hu1 : u.val ∈ A1 := (Finset.mem_union.mp hu).resolve_right (by simp [B]; simp [A] at huA; omega)
            have hv1 : v.val ∈ A1 := (Finset.mem_union.mp hv).resolve_right (by simp [B]; simp [A] at hvA; omega)
            exact (hg _ _ hpuv).1 hu1 hv1
          · intro huB hvB
            exact (hg _ _ hpuv).2 huB hvB⟩,
      addRootMap_isTree rA hrA_not hsub1 p⟩
  have hfinj : Function.Injective f := by
    intro ⟨p, hrfp, hgp⟩ ⟨q, hrfq, hgq⟩ h
    have hval : addRootMap rA hrA_not hsub1 p = addRootMap rA hrA_not hsub1 q :=
      congrArg (Subtype.val : GapTree A B → Vtx A B → Option (Vtx A B)) h
    exact Subtype.ext (addRootMap_injective rA hrA_not hsub1 hval)
  rw [← hcard1]
  exact Nat.card_le_card_of_injective f hfinj

/-- Combine a gap-good tree on `A1 ∪ B1` with a gap-good forest on `A2 ∪ B2`. -/
def unionParent {A1 B1 A2 B2 A B : Finset ℕ}
    (hsub : A ∪ B = (A1 ∪ B1) ∪ (A2 ∪ B2))
    (t : Vtx A1 B1 → Option (Vtx A1 B1))
    (q : Vtx A2 B2 → Option (Vtx A2 B2)) : Vtx A B → Option (Vtx A B) :=
  fun ⟨x, hx⟩ =>
    if h1 : x ∈ A1 ∪ B1 then
      (t ⟨x, h1⟩).map (fun ⟨u, hu⟩ => ⟨u, by rw [hsub]; exact Finset.mem_union_left _ hu⟩)
    else
      have h2 : x ∈ A2 ∪ B2 := by rw [hsub, Finset.mem_union] at hx; exact hx.resolve_left h1
      (q ⟨x, h2⟩).map (fun ⟨u, hu⟩ => ⟨u, by rw [hsub]; exact Finset.mem_union_right _ hu⟩)

lemma unionParent_isForest {A1 B1 A2 B2 A B : Finset ℕ}
    (hdisj : Disjoint (A1 ∪ B1) (A2 ∪ B2))
    (hsub : A ∪ B = (A1 ∪ B1) ∪ (A2 ∪ B2))
    {t : Vtx A1 B1 → Option (Vtx A1 B1)} {q : Vtx A2 B2 → Option (Vtx A2 B2)}
    (ht : IsForest t) (hq : IsForest q) : IsForest (unionParent hsub t q) := by
  let emb1 : Vtx A1 B1 → Vtx A B := fun x => ⟨x.val, by rw [hsub]; exact Finset.mem_union_left _ x.prop⟩
  let emb2 : Vtx A2 B2 → Vtx A B := fun x => ⟨x.val, by rw [hsub]; exact Finset.mem_union_right _ x.prop⟩
  have hiter1 : ∀ m o, (stepOpt (unionParent hsub t q))^[m] (o.map emb1) = ((stepOpt t)^[m] o).map emb1 := by
    intro m; induction m with
    | zero => intro o; rfl
    | succ m ih =>
      intro o; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 : stepOpt (unionParent hsub t q) (o.map emb1) = (stepOpt t o).map emb1 := by
        cases o with
        | none => rfl
        | some w => rcases w with ⟨x, hx⟩; simp [stepOpt, unionParent, emb1, hx]
      rw [h1, ih]
  have hiter2 : ∀ m o, (stepOpt (unionParent hsub t q))^[m] (o.map emb2) = ((stepOpt q)^[m] o).map emb2 := by
    intro m; induction m with
    | zero => intro o; rfl
    | succ m ih =>
      intro o; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 : stepOpt (unionParent hsub t q) (o.map emb2) = (stepOpt q o).map emb2 := by
        cases o with
        | none => rfl
        | some w =>
          rcases w with ⟨x, hx⟩
          have hnot1 : x ∉ A1 ∪ B1 := Finset.disjoint_right.mp hdisj hx
          simp [stepOpt, unionParent, emb2, hnot1]
      rw [h1, ih]
  intro ⟨x, hx⟩
  by_cases h1 : x ∈ A1 ∪ B1
  · obtain ⟨m, hm⟩ := ht ⟨x, h1⟩
    exact ⟨m, by simpa [emb1, hm] using hiter1 m (some ⟨x, h1⟩)⟩
  · have h2 : x ∈ A2 ∪ B2 := by rw [hsub, Finset.mem_union] at hx; exact hx.resolve_left h1
    obtain ⟨m, hm⟩ := hq ⟨x, h2⟩
    exact ⟨m, by simpa [emb2, hm] using hiter2 m (some ⟨x, h2⟩)⟩

lemma unionParent_isAnc {A1 B1 A2 B2 A B : Finset ℕ}
    (hdisj : Disjoint (A1 ∪ B1) (A2 ∪ B2))
    (hsub : A ∪ B = (A1 ∪ B1) ∪ (A2 ∪ B2))
    {t : Vtx A1 B1 → Option (Vtx A1 B1)} {q : Vtx A2 B2 → Option (Vtx A2 B2)}
    {u v : Vtx A B} (huv : IsAnc (unionParent hsub t q) u v) :
    (∃ (hu : u.val ∈ A1 ∪ B1) (hv : v.val ∈ A1 ∪ B1), IsAnc t ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (∃ (hu : u.val ∈ A2 ∪ B2) (hv : v.val ∈ A2 ∪ B2), IsAnc q ⟨u.val, hu⟩ ⟨v.val, hv⟩) := by
  refine Relation.TransGen.rec (motive := fun v _ =>
    (∃ (hu : u.val ∈ A1 ∪ B1) (hv : v.val ∈ A1 ∪ B1), IsAnc t ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (∃ (hu : u.val ∈ A2 ∪ B2) (hv : v.val ∈ A2 ∪ B2), IsAnc q ⟨u.val, hu⟩ ⟨v.val, hv⟩)) ?_ ?_ huv
  · intro b hs
    by_cases hb1 : b.val ∈ A1 ∪ B1
    · rw [unionParent, dif_pos hb1] at hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨w, hw, hrev⟩ := hs
      have hwa : w.val = u.val := congrArg Subtype.val hrev
      have ha1 : u.val ∈ A1 ∪ B1 := hwa ▸ w.prop
      rw [show w = ⟨u.val, ha1⟩ from Subtype.ext hwa] at hw
      exact Or.inl ⟨ha1, hb1, Relation.TransGen.single hw⟩
    · have hb_un : b.val ∈ (A1 ∪ B1) ∪ (A2 ∪ B2) := Eq.mp (congrArg (b.val ∈ ·) hsub) b.prop
      have hb2 : b.val ∈ A2 ∪ B2 := (Finset.mem_union.mp hb_un).resolve_left hb1
      rw [unionParent, dif_neg hb1] at hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨w, hw, hrev⟩ := hs
      have hwa : w.val = u.val := congrArg Subtype.val hrev
      have ha2 : u.val ∈ A2 ∪ B2 := hwa ▸ w.prop
      rw [show w = ⟨u.val, ha2⟩ from Subtype.ext hwa] at hw
      exact Or.inr ⟨ha2, hb2, Relation.TransGen.single hw⟩
  · intro b c _ hs ih
    rcases ih with ⟨ha1, hb1, hab⟩ | ⟨ha2, hb2, hab⟩
    · by_cases hc1 : c.val ∈ A1 ∪ B1
      · rw [unionParent, dif_pos hc1] at hs
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨w, hw, hrev⟩ := hs
        have hwb : w.val = b.val := congrArg Subtype.val hrev
        rw [show w = ⟨b.val, hb1⟩ from Subtype.ext hwb] at hw
        exact Or.inl ⟨ha1, hc1, Relation.TransGen.tail hab hw⟩
      · rw [unionParent, dif_neg hc1] at hs
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨w, _, hrev⟩ := hs
        have hwb : w.val = b.val := congrArg Subtype.val hrev
        exact absurd (hwb ▸ w.prop) (Finset.disjoint_left.mp hdisj hb1)
    · by_cases hc1 : c.val ∈ A1 ∪ B1
      · rw [unionParent, dif_pos hc1] at hs
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨w, _, hrev⟩ := hs
        have hwb : w.val = b.val := congrArg Subtype.val hrev
        exact absurd (hwb ▸ w.prop) (Finset.disjoint_right.mp hdisj hb2)
      · have hc_un : c.val ∈ (A1 ∪ B1) ∪ (A2 ∪ B2) := Eq.mp (congrArg (c.val ∈ ·) hsub) c.prop
        have hc2 : c.val ∈ A2 ∪ B2 := (Finset.mem_union.mp hc_un).resolve_left hc1
        rw [unionParent, dif_neg hc1] at hs
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨w, hw, hrev⟩ := hs
        have hwb : w.val = b.val := congrArg Subtype.val hrev
        rw [show w = ⟨b.val, hb2⟩ from Subtype.ext hwb] at hw
        exact Or.inr ⟨ha2, hc2, Relation.TransGen.tail hab hw⟩

lemma unionParent_same_root_iff {A1 B1 A2 B2 A B : Finset ℕ}
    (hdisj : Disjoint (A1 ∪ B1) (A2 ∪ B2))
    (hsub : A ∪ B = (A1 ∪ B1) ∪ (A2 ∪ B2))
    {t : Vtx A1 B1 → Option (Vtx A1 B1)} {q : Vtx A2 B2 → Option (Vtx A2 B2)}
    (ht_rf : IsForest t) (ht_tree : IsTree t)
    {r0 : Vtx A B} (hr0 : r0.val ∈ A1 ∪ B1) (x : Vtx A B) :
    (∃ r : Vtx A B, unionParent hsub t q r = none ∧
      (r = r0 ∨ IsAnc (unionParent hsub t q) r r0) ∧
      (r = x ∨ IsAnc (unionParent hsub t q) r x)) ↔
    x.val ∈ A1 ∪ B1 := by
  obtain ⟨rt, hrt_none, hrt_uniq⟩ := ht_tree
  let rt' : Vtx A B := ⟨rt.val, by rw [hsub]; exact Finset.mem_union_left _ rt.prop⟩
  have hrt'_none : unionParent hsub t q rt' = none := by
    simp [unionParent, rt', rt.prop, hrt_none]
  have hlift_anc : ∀ u v : Vtx A1 B1, IsAnc t u v →
      IsAnc (unionParent hsub t q)
        ⟨u.val, by rw [hsub]; exact Finset.mem_union_left _ u.prop⟩
        ⟨v.val, by rw [hsub]; exact Finset.mem_union_left _ v.prop⟩ := by
    intro u v huv
    refine Relation.TransGen.rec (motive := fun v _ =>
      IsAnc (unionParent hsub t q)
        ⟨u.val, by rw [hsub]; exact Finset.mem_union_left _ u.prop⟩
        ⟨v.val, by rw [hsub]; exact Finset.mem_union_left _ v.prop⟩) ?_ ?_ huv
    · intro b hs
      exact Relation.TransGen.single (by simp [unionParent, b.prop, hs])
    · intro b c _ hs ih
      exact Relation.TransGen.tail ih (by simp [unionParent, c.prop, hs])
  have hrt_reach : ∀ y : Vtx A B, ∀ hy : y.val ∈ A1 ∪ B1,
      rt' = y ∨ IsAnc (unionParent hsub t q) rt' y := by
    intro y hy
    obtain ⟨r, hrn, hry⟩ := isForest_reach_root ht_rf ⟨y.val, hy⟩
    rw [hrt_uniq r hrn] at hry
    rcases hry with heq | hanc
    · exact Or.inl (Subtype.ext (congrArg (Subtype.val : Vtx A1 B1 → ℕ) heq))
    · exact Or.inr (hlift_anc rt ⟨y.val, hy⟩ hanc)
  constructor
  · intro ⟨r, hrn, hrr0, hrx⟩
    have hrr : r = rt' := by
      rcases hrr0 with rfl | hanc
      · simp only [unionParent, hr0, ↓reduceDIte, Option.map_eq_none_iff] at hrn
        exact Subtype.ext (congrArg (Subtype.val : Vtx A1 B1 → ℕ) (hrt_uniq ⟨r.val, hr0⟩ hrn))
      · rcases unionParent_isAnc hdisj hsub hanc with ⟨hr1, _, _⟩ | ⟨_, h2, _⟩
        · simp only [unionParent, hr1, ↓reduceDIte, Option.map_eq_none_iff] at hrn
          exact Subtype.ext (congrArg (Subtype.val : Vtx A1 B1 → ℕ) (hrt_uniq ⟨r.val, hr1⟩ hrn))
        · exact absurd hr0 (Finset.disjoint_right.mp hdisj h2)
    rw [hrr] at hrx
    rcases hrx with rfl | hanc
    · exact rt.prop
    · rcases unionParent_isAnc hdisj hsub hanc with ⟨_, hx1, _⟩ | ⟨hr2, _, _⟩
      · exact hx1
      · exact absurd rt.prop (Finset.disjoint_right.mp hdisj hr2)
  · intro hx1
    exact ⟨rt', hrt'_none, hrt_reach r0 hr0, hrt_reach x hx1⟩

/-- Exponential-formula lower bound on `Fg a b`. -/
lemma Fg_rec (a b : ℕ) (ha : 0 < a) :
    ∑ k ∈ Finset.range a, ∑ l ∈ Finset.range (b + 1),
      (a - 1).choose k * b.choose l * Tg (k + 1) l * Fg (a - 1 - k) (b - l) ≤ Fg a b := by
  let A := Finset.range a
  let B := Finset.Ico a (a + b)
  let r0_nat : ℕ := a - 1
  let A_rest := Finset.range (a - 1)
  have hr0_memA : r0_nat ∈ A := by simp [A, r0_nat]; omega
  have hr0_not_rest : r0_nat ∉ A_rest := by simp [A_rest, r0_nat]
  have hA_eq : A = insert r0_nat A_rest := by
    ext x; simp only [A, A_rest, r0_nat, Finset.mem_range, Finset.mem_insert]; omega
  let r0 : Vtx A B := ⟨r0_nat, Finset.mem_union_left _ hr0_memA⟩
  let Dom := Σ (kl : Fin a × Fin (b + 1)),
    Σ (A' : {s : Finset ℕ // s ∈ A_rest.powersetCard kl.1.val}),
    Σ (B' : {s : Finset ℕ // s ∈ B.powersetCard kl.2.val}),
    GapTree (insert r0_nat A'.val) B'.val × GapForest (A_rest \ A'.val) (B \ B'.val)
  have hcomp_props : ∀ (A' B' : Finset ℕ), A' ⊆ A_rest → B' ⊆ B →
      Disjoint (insert r0_nat A' ∪ B') ((A_rest \ A') ∪ (B \ B')) ∧
      A ∪ B = (insert r0_nat A' ∪ B') ∪ ((A_rest \ A') ∪ (B \ B')) := by
    intro A' B' hA' hB'
    have hAB := disjoint_range_Ico a b
    constructor
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff] at hx1 hx2
      rcases hx1 with (rfl | hxA') | hxB'
      · rcases hx2 with ⟨hxR, _⟩ | ⟨hxB, _⟩
        · exact hr0_not_rest hxR
        · exact Finset.disjoint_left.mp hAB hr0_memA hxB
      · rcases hx2 with ⟨_, hnot⟩ | ⟨hxB, _⟩
        · exact hnot hxA'
        · exact Finset.disjoint_left.mp hAB (show x ∈ A by rw [hA_eq]; exact Finset.mem_insert_of_mem (hA' hxA')) hxB
      · rcases hx2 with ⟨hxR, _⟩ | ⟨_, hnot⟩
        · exact Finset.disjoint_right.mp hAB (hB' hxB') (show x ∈ A by rw [hA_eq]; exact Finset.mem_insert_of_mem hxR)
        · exact hnot hxB'
    · ext x
      simp only [hA_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · intro hx
        rcases hx with (rfl | hxR) | hxB
        · exact Or.inl (Or.inl (Or.inl rfl))
        · by_cases h : x ∈ A'
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr (Or.inl ⟨hxR, h⟩)
        · by_cases h : x ∈ B'
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr ⟨hxB, h⟩)
      · intro hx
        rcases hx with ((rfl | hxA') | hxB') | (⟨hxR, _⟩ | ⟨hxB, _⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (hA' hxA'))
        · exact Or.inr (hB' hxB')
        · exact Or.inl (Or.inr hxR)
        · exact Or.inr hxB
  let Φ : Dom → GapForest A B := fun ⟨⟨_, _⟩, ⟨A', hA'⟩, ⟨B', hB'⟩, ⟨t, ⟨ht_rf, ht_g⟩, _⟩, ⟨q, hq_rf, hq_g⟩⟩ =>
    let hAsub : A' ⊆ A_rest := (Finset.mem_powersetCard.mp hA').1
    let hBsub : B' ⊆ B := (Finset.mem_powersetCard.mp hB').1
    let hd := (hcomp_props A' B' hAsub hBsub).1
    let hs := (hcomp_props A' B' hAsub hBsub).2
    ⟨unionParent hs t q, unionParent_isForest hd hs ht_rf hq_rf, fun u v huv => by
      rcases unionParent_isAnc hd hs huv with ⟨hu1, hv1, htuv⟩ | ⟨hu2, hv2, hquv⟩
      · constructor
        · intro huA hvA
          have huA1 : u.val ∈ insert r0_nat A' := (Finset.mem_union.mp hu1).resolve_right
            (fun h => Finset.disjoint_left.mp (disjoint_range_Ico a b) huA (hBsub h))
          have hvA1 : v.val ∈ insert r0_nat A' := (Finset.mem_union.mp hv1).resolve_right
            (fun h => Finset.disjoint_left.mp (disjoint_range_Ico a b) hvA (hBsub h))
          exact (ht_g _ _ htuv).1 huA1 hvA1
        · intro huB hvB
          have huB1 : u.val ∈ B' := (Finset.mem_union.mp hu1).resolve_left
            (fun h => Finset.disjoint_right.mp (disjoint_range_Ico a b) huB (Eq.mpr (congrArg (u.val ∈ ·) hA_eq) (by
              rcases Finset.mem_insert.mp h with heq | h'
              · exact heq ▸ Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hAsub h'))))
          have hvB1 : v.val ∈ B' := (Finset.mem_union.mp hv1).resolve_left
            (fun h => Finset.disjoint_right.mp (disjoint_range_Ico a b) hvB (Eq.mpr (congrArg (v.val ∈ ·) hA_eq) (by
              rcases Finset.mem_insert.mp h with heq | h'
              · exact heq ▸ Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hAsub h'))))
          exact (ht_g _ _ htuv).2 huB1 hvB1
      · constructor
        · intro huA hvA
          have huA2 : u.val ∈ A_rest \ A' := (Finset.mem_union.mp hu2).resolve_right
            (fun h => Finset.disjoint_left.mp (disjoint_range_Ico a b) huA (Finset.sdiff_subset h))
          have hvA2 : v.val ∈ A_rest \ A' := (Finset.mem_union.mp hv2).resolve_right
            (fun h => Finset.disjoint_left.mp (disjoint_range_Ico a b) hvA (Finset.sdiff_subset h))
          exact (hq_g _ _ hquv).1 huA2 hvA2
        · intro huB hvB
          have huB2 : u.val ∈ B \ B' := (Finset.mem_union.mp hu2).resolve_left
            (fun h => Finset.disjoint_right.mp (disjoint_range_Ico a b) huB (Eq.mpr (congrArg (u.val ∈ ·) hA_eq)
              (Finset.mem_insert_of_mem (Finset.sdiff_subset h))))
          have hvB2 : v.val ∈ B \ B' := (Finset.mem_union.mp hv2).resolve_left
            (fun h => Finset.disjoint_right.mp (disjoint_range_Ico a b) hvB (Eq.mpr (congrArg (v.val ∈ ·) hA_eq)
              (Finset.mem_insert_of_mem (Finset.sdiff_subset h))))
          exact (hq_g _ _ hquv).2 huB2 hvB2⟩
  have hΦ_inj : Function.Injective Φ := by
    intro d1 d2 hd
    rcases d1 with ⟨⟨k1, l1⟩, ⟨A1', hA1'⟩, ⟨B1', hB1'⟩, ⟨t1, ⟨ht1_rf, ht1_g⟩, ht1_tr⟩, ⟨q1, hq1_rf, hq1_g⟩⟩
    rcases d2 with ⟨⟨k2, l2⟩, ⟨A2', hA2'⟩, ⟨B2', hB2'⟩, ⟨t2, ⟨ht2_rf, ht2_g⟩, ht2_tr⟩, ⟨q2, hq2_rf, hq2_g⟩⟩
    have hval := congrArg Subtype.val hd
    dsimp only [Φ] at hval
    have hA1s := (Finset.mem_powersetCard.mp hA1').1
    have hB1s := (Finset.mem_powersetCard.mp hB1').1
    have hA2s := (Finset.mem_powersetCard.mp hA2').1
    have hB2s := (Finset.mem_powersetCard.mp hB2').1
    have hUeq : insert r0_nat A1' ∪ B1' = insert r0_nat A2' ∪ B2' := by
      ext x
      by_cases hx : x ∈ A ∪ B
      · have h1 := unionParent_same_root_iff (q := q1)
          (hcomp_props A1' B1' hA1s hB1s).1 (hcomp_props A1' B1' hA1s hB1s).2
          ht1_rf ht1_tr (r0 := r0) (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) ⟨x, hx⟩
        have h2 := unionParent_same_root_iff (q := q2)
          (hcomp_props A2' B2' hA2s hB2s).1 (hcomp_props A2' B2' hA2s hB2s).2
          ht2_rf ht2_tr (r0 := r0) (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) ⟨x, hx⟩
        rw [hval] at h1
        exact h1.symm.trans h2
      · constructor <;> intro hmem
        · exact absurd (by rw [(hcomp_props A1' B1' hA1s hB1s).2]; exact Finset.mem_union_left _ hmem) hx
        · exact absurd (by rw [(hcomp_props A2' B2' hA2s hB2s).2]; exact Finset.mem_union_left _ hmem) hx
    have hAeq : A1' = A2' := by
      ext x
      have hx_iff := Finset.ext_iff.mp hUeq x
      constructor
      · intro hx1
        have hxR : x ∈ A_rest := hA1s hx1
        have hxr : x ≠ r0_nat := fun h => hr0_not_rest (h ▸ hxR)
        have hxA : x ∈ Finset.range a := show x ∈ A by rw [hA_eq]; exact Finset.mem_insert_of_mem hxR
        have hx2 := hx_iff.mp (Finset.mem_union_left _ (Finset.mem_insert_of_mem hx1))
        rcases Finset.mem_union.mp hx2 with h | h
        · exact (Finset.mem_insert.mp h).resolve_left hxr
        · exact absurd (hB2s h) (Finset.disjoint_left.mp (disjoint_range_Ico a b) hxA)
      · intro hx2
        have hxR : x ∈ A_rest := hA2s hx2
        have hxr : x ≠ r0_nat := fun h => hr0_not_rest (h ▸ hxR)
        have hxA : x ∈ Finset.range a := show x ∈ A by rw [hA_eq]; exact Finset.mem_insert_of_mem hxR
        have hx1 := hx_iff.mpr (Finset.mem_union_left _ (Finset.mem_insert_of_mem hx2))
        rcases Finset.mem_union.mp hx1 with h | h
        · exact (Finset.mem_insert.mp h).resolve_left hxr
        · exact absurd (hB1s h) (Finset.disjoint_left.mp (disjoint_range_Ico a b) hxA)
    have hBeq : B1' = B2' := by
      ext x
      have hx_iff := Finset.ext_iff.mp hUeq x
      constructor
      · intro hx1
        have hxB : x ∈ B := hB1s hx1
        have hx2 := hx_iff.mp (Finset.mem_union_right _ hx1)
        rcases Finset.mem_union.mp hx2 with h | h
        · exfalso; apply Finset.disjoint_right.mp (disjoint_range_Ico a b) hxB
          show x ∈ A; rw [hA_eq]; rcases Finset.mem_insert.mp h with rfl | h'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hA2s h')
        · exact h
      · intro hx2
        have hxB : x ∈ B := hB2s hx2
        have hx1 := hx_iff.mpr (Finset.mem_union_right _ hx2)
        rcases Finset.mem_union.mp hx1 with h | h
        · exfalso; apply Finset.disjoint_right.mp (disjoint_range_Ico a b) hxB
          show x ∈ A; rw [hA_eq]; rcases Finset.mem_insert.mp h with rfl | h'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hA1s h')
        · exact h
    have hk_eq : k1 = k2 := by
      apply Fin.ext
      have := congrArg Finset.card hAeq
      rw [(Finset.mem_powersetCard.mp hA1').2, (Finset.mem_powersetCard.mp hA2').2] at this
      exact this
    have hl_eq : l1 = l2 := by
      apply Fin.ext
      have := congrArg Finset.card hBeq
      rw [(Finset.mem_powersetCard.mp hB1').2, (Finset.mem_powersetCard.mp hB2').2] at this
      exact this
    subst hk_eq; subst hl_eq; subst hAeq; subst hBeq
    have ht_eq : t1 = t2 := by
      funext ⟨x, hx⟩
      have hxAB : x ∈ A ∪ B := by rw [(hcomp_props A1' B1' hA1s hB1s).2]; exact Finset.mem_union_left _ hx
      have h := congrFun hval ⟨x, hxAB⟩
      simp only [unionParent, hx, ↓reduceDIte] at h
      cases ht1x : t1 ⟨x, hx⟩ <;> cases ht2x : t2 ⟨x, hx⟩ <;> simp [ht1x, ht2x] at h ⊢
      exact Subtype.ext (congrArg Subtype.val h)
    have hq_eq : q1 = q2 := by
      funext ⟨x, hx⟩
      have hxAB : x ∈ A ∪ B := by rw [(hcomp_props A1' B1' hA1s hB1s).2]; exact Finset.mem_union_right _ hx
      have hx1 : x ∉ insert r0_nat A1' ∪ B1' := Finset.disjoint_right.mp (hcomp_props A1' B1' hA1s hB1s).1 hx
      have h := congrFun hval ⟨x, hxAB⟩
      simp only [unionParent, hx1, ↓reduceDIte] at h
      cases hq1x : q1 ⟨x, hx⟩ <;> cases hq2x : q2 ⟨x, hx⟩ <;> simp [hq1x, hq2x] at h ⊢
      exact Subtype.ext (congrArg Subtype.val h)
    subst ht_eq; subst hq_eq; rfl
  have hle := Nat.card_le_card_of_injective Φ hΦ_inj
  have hcard_dom : Nat.card Dom = ∑ k ∈ Finset.range a, ∑ l ∈ Finset.range (b + 1),
      (a - 1).choose k * b.choose l * Tg (k + 1) l * Fg (a - 1 - k) (b - l) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_sigma, Fintype.card_prod]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (k : Fin a) (l : Fin (b + 1)),
        ∑ A' : {s : Finset ℕ // s ∈ A_rest.powersetCard k.val},
        ∑ B' : {s : Finset ℕ // s ∈ B.powersetCard l.val},
          Fintype.card (GapTree (insert r0_nat A'.val) B'.val) *
          Fintype.card (GapForest (A_rest \ A'.val) (B \ B'.val)) =
        (a - 1).choose k.val * b.choose l.val * Tg (k.val + 1) l.val * Fg (a - 1 - k.val) (b - l.val) := by
      intro k l
      have hinner : ∀ (A' : {s : Finset ℕ // s ∈ A_rest.powersetCard k.val})
          (B' : {s : Finset ℕ // s ∈ B.powersetCard l.val}),
          Fintype.card (GapTree (insert r0_nat A'.val) B'.val) *
          Fintype.card (GapForest (A_rest \ A'.val) (B \ B'.val)) =
          Tg (k.val + 1) l.val * Fg (a - 1 - k.val) (b - l.val) := by
        intro ⟨A', hA'⟩ ⟨B', hB'⟩
        have hAsub := (Finset.mem_powersetCard.mp hA').1
        have hAcard := (Finset.mem_powersetCard.mp hA').2
        have hBsub := (Finset.mem_powersetCard.mp hB').1
        have hBcard := (Finset.mem_powersetCard.mp hB').2
        have hd1 : Disjoint (insert r0_nat A') B' := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          apply Finset.disjoint_left.mp (disjoint_range_Ico a b) _ (hBsub hx2)
          show x ∈ A
          rw [hA_eq]; rcases Finset.mem_insert.mp hx1 with rfl | h'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hAsub h')
        have hd2 : Disjoint (A_rest \ A') (B \ B') := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact Finset.disjoint_left.mp (disjoint_range_Ico a b)
            (show x ∈ A by rw [hA_eq]; exact Finset.mem_insert_of_mem (Finset.sdiff_subset hx1))
            (Finset.sdiff_subset hx2)
        have hr0_notA' : r0_nat ∉ A' := fun h => hr0_not_rest (hAsub h)
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Tg_eq_card hd1, Fg_eq_card hd2]
        rw [Finset.card_insert_of_notMem hr0_notA', hAcard, hBcard,
          Finset.card_sdiff_of_subset hAsub, Finset.card_sdiff_of_subset hBsub, hAcard, hBcard]
        simp [A_rest, B]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, smul_eq_mul]
      simp [A_rest, B]; ring
    rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hterm k l))]
    rw [Fin.sum_univ_eq_sum_range (fun k => ∑ l : Fin (b + 1),
      (a - 1).choose k * b.choose l.val * Tg (k + 1) l.val * Fg (a - 1 - k) (b - l.val))]
    exact Finset.sum_congr rfl (fun k _ => Fin.sum_univ_eq_sum_range
      (fun l => (a - 1).choose k * b.choose l * Tg (k + 1) l * Fg (a - 1 - k) (b - l)) (b + 1))
  rw [← hcard_dom]
  exact hle

/-! ### Part 3: Delannoy numbers and the miracle inequality. -/

def Del (a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (b + 1), b.choose j * (a + b - j).choose b

lemma Del_zero_left (b : ℕ) : Del 0 b = 1 := by
  unfold Del
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [Nat.choose_eq_zero_of_lt (show b - j < b by omega)]
  · intro h; simp at h

lemma Del_zero_right (a : ℕ) : Del a 0 = 1 := by
  simp [Del]

lemma Del_succ_succ (a b : ℕ) : Del (a + 1) (b + 1) = Del a (b + 1) + Del (a + 1) b + Del a b := by
  unfold Del
  have hsplit1 : ∀ j ∈ Finset.range (b + 2),
      (b + 1).choose j * (a + 1 + (b + 1) - j).choose (b + 1) =
      (b + 1).choose j * (a + (b + 1) - j).choose (b + 1) +
      (b + 1).choose j * (a + (b + 1) - j).choose b := by
    intro j hj
    have hjb : j ≤ b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : a + 1 + (b + 1) - j = (a + (b + 1) - j) + 1 := by omega
    rw [h1, Nat.choose_succ_succ, mul_add, add_comm]
  have hS : ∑ j ∈ Finset.range (b + 2), (b + 1).choose j * (a + (b + 1) - j).choose b =
      (∑ j ∈ Finset.range (b + 1), b.choose j * (a + 1 + b - j).choose b) +
      (∑ j ∈ Finset.range (b + 1), b.choose j * (a + b - j).choose b) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
    have hstep : ∑ j ∈ Finset.range (b + 1), (b + 1).choose (j + 1) * (a + (b + 1) - (j + 1)).choose b =
        ∑ j ∈ Finset.range (b + 1), b.choose j * (a + b - j).choose b +
        ∑ j ∈ Finset.range (b + 1), b.choose (j + 1) * (a + b - j).choose b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : a + (b + 1) - (j + 1) = a + b - j := by omega
      rw [h1, Nat.choose_succ_succ, add_mul]
    rw [hstep]
    have hdel1 : ∑ j ∈ Finset.range (b + 1), b.choose j * (a + 1 + b - j).choose b =
        (a + (b + 1)).choose b + ∑ j ∈ Finset.range b, b.choose (j + 1) * (a + b - j).choose b := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
      have : a + 1 + b = a + (b + 1) := by omega
      rw [this, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j < b := Finset.mem_range.mp hj
      congr 2; omega
    have hlast : ∑ j ∈ Finset.range (b + 1), b.choose (j + 1) * (a + b - j).choose b =
        ∑ j ∈ Finset.range b, b.choose (j + 1) * (a + b - j).choose b := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b), zero_mul, add_zero]
    rw [hlast, hdel1]
    omega
  have := Finset.sum_congr rfl hsplit1
  rw [Finset.sum_add_distrib, hS] at this
  rw [this, show b + 1 + 1 = b + 2 by omega]; omega

/-- Miracle inequality: `(b + 1) * Del a b ≤ (a + 1) * Del (a + 1) b`. -/
lemma Del_step_ineq (a b : ℕ) : (b + 1) * Del a b ≤ (a + 1) * Del (a + 1) b := by
  unfold Del
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hja : j ≤ a
  · have hmul : (a + 1 - j) * (a + 1 + b - j).choose b = (a + 1 + b - j) * (a + b - j).choose b := by
      have h1 : a + 1 + b - j = (a + b - j) + 1 := by omega
      rw [h1]
      have h2 := Nat.add_one_mul_choose_eq (a + b - j) b
      have h3 := Nat.choose_succ_right_eq (a + b - j + 1) b
      have h4 : (a + b - j + 1) - b = a + 1 - j := by omega
      rw [h4] at h3
      linarith
    have hpos : 0 < a + 1 - j := by omega
    have hbase : (b + 1) * (a + 1 - j) ≤ (a + 1) * (a + 1 + b - j) := by
      have hja' : (j : ℤ) ≤ a := by exact_mod_cast hja
      have hjb' : (j : ℤ) ≤ b := by exact_mod_cast hjb
      have h_int : ((b + 1 : ℤ) * (a + 1 - j : ℤ)) ≤ (a + 1 : ℤ) * (a + 1 + b - j : ℤ) := by
        nlinarith [sq_nonneg (2 * (a : ℤ) - b)]
      have hcast : (((b + 1) * (a + 1 - j) : ℕ) : ℤ) ≤ (((a + 1) * (a + 1 + b - j) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : j ≤ a + 1), Nat.cast_sub (by omega : j ≤ a + 1 + b)]
        exact h_int
      exact_mod_cast hcast
    have hle : (b + 1) * (a + b - j).choose b ≤ (a + 1) * (a + 1 + b - j).choose b := by
      have := Nat.mul_le_mul_right ((a + b - j).choose b) hbase
      have hl : (a + 1 - j) * ((b + 1) * (a + b - j).choose b) ≤
          (a + 1 - j) * ((a + 1) * (a + 1 + b - j).choose b) := by
        calc (a + 1 - j) * ((b + 1) * (a + b - j).choose b)
            = (b + 1) * (a + 1 - j) * (a + b - j).choose b := by ring
          _ ≤ (a + 1) * (a + 1 + b - j) * (a + b - j).choose b := this
          _ = (a + 1) * ((a + 1 + b - j) * (a + b - j).choose b) := by ring
          _ = (a + 1) * ((a + 1 - j) * (a + 1 + b - j).choose b) := by rw [hmul]
          _ = (a + 1 - j) * ((a + 1) * (a + 1 + b - j).choose b) := by ring
      exact Nat.le_of_mul_le_mul_left hl hpos
    calc (b + 1) * (b.choose j * (a + b - j).choose b)
        = b.choose j * ((b + 1) * (a + b - j).choose b) := by ring
      _ ≤ b.choose j * ((a + 1) * (a + 1 + b - j).choose b) := Nat.mul_le_mul_left _ hle
      _ = (a + 1) * (b.choose j * (a + 1 + b - j).choose b) := by ring
  · have hlt : a + b - j < b := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, mul_zero]
    exact Nat.zero_le _

/-- Self-convolution `DelConv a b = ∑_{k≤a} ∑_{l≤b} Del k l * Del (a - k) (b - l)`. -/
def DelConv (a b : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1), Del k l * Del (a - k) (b - l)

lemma DelConv_zero_left (b : ℕ) : DelConv 0 b = b + 1 := by
  unfold DelConv; simp [Del_zero_left]

lemma DelConv_zero_right (a : ℕ) : DelConv a 0 = a + 1 := by
  unfold DelConv; simp [Del_zero_right]

lemma DelConv_succ_succ (a b : ℕ) :
    DelConv (a + 1) (b + 1) =
    DelConv a (b + 1) + DelConv (a + 1) b + DelConv a b + Del (a + 1) (b + 1) := by
  unfold DelConv
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Del_zero_left, one_mul]
  rw [Finset.sum_range_succ' (fun l => Del (a + 1) (b + 1 - l))]
  simp only [Nat.sub_zero]
  have hcol : ∀ k ∈ Finset.range (a + 1),
      ∑ l ∈ Finset.range (b + 2), Del (k + 1) l * Del (a + 1 - (k + 1)) (b + 1 - l) =
      Del (a - k) (b + 1) +
      ∑ l ∈ Finset.range (b + 1), Del k (l + 1) * Del (a - k) (b - l) +
      ∑ l ∈ Finset.range (b + 1), Del (k + 1) l * Del (a - k) (b - l) +
      ∑ l ∈ Finset.range (b + 1), Del k l * Del (a - k) (b - l) := by
    intro k _
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Del_zero_right, one_mul, Nat.succ_sub_succ]
    have hinner : ∑ l ∈ Finset.range (b + 1), Del (k + 1) (l + 1) * Del (a - k) (b - l) =
        ∑ l ∈ Finset.range (b + 1), Del k (l + 1) * Del (a - k) (b - l) +
        ∑ l ∈ Finset.range (b + 1), Del (k + 1) l * Del (a - k) (b - l) +
        ∑ l ∈ Finset.range (b + 1), Del k l * Del (a - k) (b - l) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Del_succ_succ, add_mul, add_mul]
    rw [hinner]; ring
  rw [Finset.sum_congr rfl hcol, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ k ∈ Finset.range (a + 1), Del (a - k) (b + 1) +
      ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1), Del k (l + 1) * Del (a - k) (b - l) =
      ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 2), Del k l * Del (a - k) (b + 1 - l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_range_succ' (fun l => Del k l * Del (a - k) (b + 1 - l))]
    simp only [Nat.sub_zero, Del_zero_right, one_mul, Nat.succ_sub_succ]
    ring
  have hB : ∑ l ∈ Finset.range (b + 1), Del (a + 1) (b - l) +
      ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1), Del (k + 1) l * Del (a - k) (b - l) =
      ∑ k ∈ Finset.range (a + 2), ∑ l ∈ Finset.range (b + 1), Del k l * Del (a + 1 - k) (b - l) := by
    rw [Finset.sum_range_succ' (fun k => ∑ l ∈ Finset.range (b + 1), Del k l * Del (a + 1 - k) (b - l))]
    simp only [Nat.sub_zero, Del_zero_left, one_mul, Nat.succ_sub_succ]
    ring
  simp only [Nat.succ_sub_succ] at hA hB ⊢
  linarith

/-- Convolution identity: `(a + 1) * Del (a + 1) b = DelConv a b + [0 < b] DelConv a (b - 1)`. -/
lemma Del_conv_eq (a b : ℕ) :
    (a + 1) * Del (a + 1) b = DelConv a b + (if 0 < b then DelConv a (b - 1) else 0) := by
  have aux : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      (a + 1) * Del (a + 1) b = DelConv a b + (if 0 < b then DelConv a (b - 1) else 0) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro a b h
      cases a with
      | zero =>
        cases b with
        | zero => simp [Del_zero_right, DelConv_zero_right]
        | succ b =>
          simp only [zero_add, one_mul, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
          rw [Del_succ_succ 0 b, Del_zero_left (b + 1), Del_zero_left b,
            DelConv_zero_left (b + 1), DelConv_zero_left b]
          have ih' := ih (0 + b) (by omega) 0 b rfl
          simp only [zero_add, one_mul] at ih'
          cases b with
          | zero =>
            simp only [lt_self_iff_false, ↓reduceIte, add_zero, DelConv_zero_left, Del_zero_right] at ih' ⊢
          | succ b' =>
            simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at ih'
            rw [DelConv_zero_left (b' + 1), DelConv_zero_left b'] at ih'
            rw [ih']; omega
      | succ a =>
        cases b with
        | zero =>
          simp only [lt_self_iff_false, ↓reduceIte, add_zero, Del_zero_right, mul_one,
            DelConv_zero_right]
        | succ b =>
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
          have h1 := ih (a + (b + 1)) (by omega) a (b + 1) rfl
          have h2 := ih (a + 1 + b) (by omega) (a + 1) b rfl
          have h3 := ih (a + b) (by omega) a b rfl
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at h1
          have hD := Del_succ_succ (a + 1) b
          have hC := DelConv_succ_succ a b
          cases hb : b with
          | zero =>
            subst hb
            simp only [lt_self_iff_false, ↓reduceIte, add_zero] at h2 h3
            rw [DelConv_zero_right (a + 1)] at h2 hC ⊢
            rw [DelConv_zero_right a] at h1 h3 hC
            have hD0 := Del_zero_right (a + 1)
            have hD1 := Del_zero_right (a + 2)
            linarith [congrArg ((a + 2) * ·) hD]
          | succ b' =>
            subst hb
            simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at h2 h3
            have hC' := DelConv_succ_succ a b'
            linarith [congrArg ((a + 2) * ·) hD]
  exact aux (a + b) a b rfl

/-! ### Part 4: Strong induction `Del a b ≤ Fg a b / (a! * b!)`. -/

noncomputable def fg (a b : ℕ) : ℝ :=
  (Fg a b : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ))

noncomputable def tg (a b : ℕ) : ℝ :=
  (Tg a b : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ))

lemma fg_nonneg (a b : ℕ) : 0 ≤ fg a b := by
  unfold fg; positivity

lemma tg_ge_add {k l : ℕ} (hk : 0 < k) :
    fg (k - 1) l / (k : ℝ) + (if 0 < l then fg k (l - 1) / (l : ℝ) else 0) ≤ tg k l := by
  unfold fg tg
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hk.ne').symm
  by_cases hl : 0 < l
  · simp only [hl, ↓reduceIte]
    have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
    have hlf : (l.factorial : ℝ) = (l : ℝ) * ((l - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred hl.ne').symm
    have hT : (Fg (k - 1) l : ℝ) + (Fg k (l - 1) : ℝ) ≤ (Tg k l : ℝ) := by
      exact_mod_cast Tg_ge_sum_Fg k l hk hl
    rw [hkf, hlf]
    have : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
    have : (0 : ℝ) < ((l - 1).factorial : ℝ) := by positivity
    field_simp
    linarith
  · simp only [hl, ↓reduceIte, add_zero]
    have hT : (Fg (k - 1) l : ℝ) ≤ (Tg k l : ℝ) := by
      exact_mod_cast Tg_ge_Fg_sub_left k l hk
    rw [hkf]
    have : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
    have : (0 : ℝ) < (l.factorial : ℝ) := by positivity
    field_simp
    exact hT

lemma Del_le_fg (a b : ℕ) : (Del a b : ℝ) ≤ fg a b := by
  have aux : ∀ s : ℕ, ∀ a b : ℕ, a + b = s → (Del a b : ℝ) ≤ fg a b := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro a b hab
      cases a with
      | zero =>
        rw [Del_zero_left]
        unfold fg
        rw [Fg_zero_b]
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
        rw [div_self (by positivity : (b.factorial : ℝ) ≠ 0)]
      | succ a =>
        have ha1pos : (0 : ℝ) < (a + 1 : ℕ) := by positivity
        suffices h : ((a + 1 : ℕ) : ℝ) * (Del (a + 1) b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * fg (a + 1) b by
          exact le_of_mul_le_mul_left h ha1pos
        have hfg_rec :
            ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
              ((k + 1 : ℕ) : ℝ) * tg (k + 1) l * fg (a - k) (b - l) ≤
            ((a + 1 : ℕ) : ℝ) * fg (a + 1) b := by
          have hnat : ((∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
              a.choose k * b.choose l * Tg (k + 1) l * Fg (a - k) (b - l) : ℕ) : ℝ) ≤
              (Fg (a + 1) b : ℝ) := by
            have := Fg_rec (a + 1) b (Nat.succ_pos a)
            simp only [Nat.add_sub_cancel] at this
            exact_mod_cast this
          have hdiv := div_le_div_of_nonneg_right hnat
            (by positivity : (0 : ℝ) ≤ (a.factorial : ℝ) * (b.factorial : ℝ))
          have hrhs : (Fg (a + 1) b : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ)) =
              ((a + 1 : ℕ) : ℝ) * fg (a + 1) b := by
            unfold fg
            rw [Nat.factorial_succ, Nat.cast_mul]
            have : (a.factorial : ℝ) ≠ 0 := by positivity
            have : (b.factorial : ℝ) ≠ 0 := by positivity
            have : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          rw [hrhs] at hdiv
          refine le_trans ?_ hdiv
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun l hl => ?_
          have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hlb : l ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hca : (a.choose k : ℝ) = (a.factorial : ℝ) / ((k.factorial : ℝ) * ((a - k).factorial : ℝ)) := by
            have hnat' : a.choose k * k.factorial * (a - k).factorial = a.factorial :=
              Nat.choose_mul_factorial_mul_factorial hka
            have h' : (a.choose k : ℝ) * ((k.factorial : ℝ) * ((a - k).factorial : ℝ)) = (a.factorial : ℝ) := by
              have hcast : ((a.choose k * k.factorial * (a - k).factorial : ℕ) : ℝ) = (a.factorial : ℝ) :=
                congrArg (Nat.cast (R := ℝ)) hnat'
              push_cast at hcast; linarith
            exact eq_div_of_mul_eq (by positivity) h'
          have hcb : (b.choose l : ℝ) = (b.factorial : ℝ) / ((l.factorial : ℝ) * ((b - l).factorial : ℝ)) := by
            have hnat' : b.choose l * l.factorial * (b - l).factorial = b.factorial :=
              Nat.choose_mul_factorial_mul_factorial hlb
            have h' : (b.choose l : ℝ) * ((l.factorial : ℝ) * ((b - l).factorial : ℝ)) = (b.factorial : ℝ) := by
              have hcast : ((b.choose l * l.factorial * (b - l).factorial : ℕ) : ℝ) = (b.factorial : ℝ) :=
                congrArg (Nat.cast (R := ℝ)) hnat'
              push_cast at hcast; linarith
            exact eq_div_of_mul_eq (by positivity) h'
          unfold tg fg
          rw [hca, hcb, Nat.factorial_succ, Nat.cast_mul]
          have : (k.factorial : ℝ) ≠ 0 := by positivity
          have : (l.factorial : ℝ) ≠ 0 := by positivity
          have : ((a - k).factorial : ℝ) ≠ 0 := by positivity
          have : ((b - l).factorial : ℝ) ≠ 0 := by positivity
          have : (a.factorial : ℝ) ≠ 0 := by positivity
          have : (b.factorial : ℝ) ≠ 0 := by positivity
          have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
          exact le_trans le_rfl (le_of_eq (by push_cast; ring))
        refine le_trans ?_ hfg_rec
        have hconv : ((a + 1 : ℕ) : ℝ) * (Del (a + 1) b : ℝ) =
            ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
              ((Del k l : ℝ) + (if 0 < l then (Del k (l - 1) : ℝ) else 0)) * (Del (a - k) (b - l) : ℝ) := by
          have hc := congrArg (Nat.cast (R := ℝ)) (Del_conv_eq a b)
          push_cast at hc
          rw [show ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 by push_cast; rfl, hc]
          unfold DelConv
          by_cases hb : 0 < b
          · simp only [hb, ↓reduceIte]
            push_cast
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hshift : ∑ l ∈ Finset.range (b + 1),
                (if 0 < l then (Del k (l - 1) : ℝ) else 0) * (Del (a - k) (b - l) : ℝ) =
                ∑ l ∈ Finset.range (b - 1 + 1),
                (Del k l : ℝ) * (Del (a - k) (b - 1 - l) : ℝ) := by
              rw [Finset.sum_range_succ']
              simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
              have hbm : b - 1 + 1 = b := by omega
              rw [hbm]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
              rw [show b - 1 - l = b - (l + 1) by omega]
            have hdist : ∑ l ∈ Finset.range (b + 1),
                ((Del k l : ℝ) + (if 0 < l then (Del k (l - 1) : ℝ) else 0)) * (Del (a - k) (b - l) : ℝ) =
                ∑ l ∈ Finset.range (b + 1), (Del k l : ℝ) * (Del (a - k) (b - l) : ℝ) +
                ∑ l ∈ Finset.range (b + 1),
                  (if 0 < l then (Del k (l - 1) : ℝ) else 0) * (Del (a - k) (b - l) : ℝ) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun l _ => add_mul _ _ _
            rw [hdist, hshift]
          · have hb0 : b = 0 := by omega
            subst hb0
            simp
        rw [hconv]
        refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
        have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hlb : l ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have ih1 : (Del k l : ℝ) ≤ fg k l := ih (k + l) (by omega) k l rfl
        have ih2 : (Del (a - k) (b - l) : ℝ) ≤ fg (a - k) (b - l) :=
          ih (a - k + (b - l)) (by omega) (a - k) (b - l) rfl
        have hfactor : (Del k l : ℝ) + (if 0 < l then (Del k (l - 1) : ℝ) else 0) ≤
            ((k + 1 : ℕ) : ℝ) * tg (k + 1) l := by
          have ht := tg_ge_add (k := k + 1) (l := l) (Nat.succ_pos k)
          have hmul := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))
          have hsimp : ((k + 1 : ℕ) : ℝ) * (fg k l / ((k + 1 : ℕ) : ℝ) +
              (if 0 < l then fg (k + 1) (l - 1) / (l : ℝ) else 0)) =
              fg k l + (if 0 < l then ((k + 1 : ℕ) : ℝ) / (l : ℝ) * fg (k + 1) (l - 1) else 0) := by
            by_cases hlpos : 0 < l <;> simp [hlpos] <;> field_simp
          simp only [Nat.add_sub_cancel] at hmul
          rw [hsimp] at hmul
          refine le_trans ?_ hmul
          refine add_le_add ih1 ?_
          by_cases hlpos : 0 < l
          · simp only [hlpos, ↓reduceIte]
            have hstep : (l : ℝ) * (Del k (l - 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Del (k + 1) (l - 1) : ℝ) := by
              have h := Del_step_ineq k (l - 1)
              have hlm : l - 1 + 1 = l := by omega
              rw [hlm] at h
              exact_mod_cast h
            have hlR : (0 : ℝ) < l := by exact_mod_cast hlpos
            have hdiv : (Del k (l - 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (l : ℝ) * (Del (k + 1) (l - 1) : ℝ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hlR]
              linarith
            have ih3 : (Del (k + 1) (l - 1) : ℝ) ≤ fg (k + 1) (l - 1) :=
              ih (k + 1 + (l - 1)) (by omega) (k + 1) (l - 1) rfl
            exact le_trans hdiv (mul_le_mul_of_nonneg_left ih3 (by positivity))
          · simp [hlpos]
        exact mul_le_mul hfactor ih2 (by positivity) (by
          have : 0 ≤ tg (k + 1) l := by unfold tg; positivity
          positivity)
  exact aux (a + b) a b rfl

/-! ### Part 5: Delannoy lower bound at `(2m, 2m)` and contradiction. -/

lemma Del_diag_lower (m : ℕ) :
    (2 * m).choose m ^ 2 * 3 ^ m ≤ 2 ^ m * Del (2 * m) (2 * m) := by
  have hsingle : (2 * m).choose m * (3 * m).choose (2 * m) ≤ Del (2 * m) (2 * m) := by
    unfold Del
    have hmem : m ∈ Finset.range (2 * m + 1) := by simp; omega
    have h := Finset.single_le_sum (f := fun j => (2 * m).choose j * (2 * m + 2 * m - j).choose (2 * m))
      (fun _ _ => Nat.zero_le _) hmem
    have hidx : 2 * m + 2 * m - m = 3 * m := by omega
    rw [hidx] at h
    exact h
  have hratio : 3 ^ m * (2 * m).choose m ≤ 2 ^ m * (3 * m).choose (2 * m) := by
    have hsym : (3 * m).choose (2 * m) = (3 * m).choose m := by
      have := Nat.choose_symm (n := 3 * m) (k := 2 * m) (by omega)
      have hidx : 3 * m - 2 * m = m := by omega
      rw [hidx] at this
      exact this.symm
    rw [hsym]
    have hprod : ∀ k : ℕ, 3 ^ k * (2 * m).descFactorial k ≤ 2 ^ k * (3 * m).descFactorial k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        by_cases hk : k ≤ 2 * m
        · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
          have hstep : 3 * (2 * m - k) ≤ 2 * (3 * m - k) := by omega
          calc 3 ^ k * 3 * ((2 * m - k) * (2 * m).descFactorial k)
              = (3 * (2 * m - k)) * (3 ^ k * (2 * m).descFactorial k) := by ring
            _ ≤ (2 * (3 * m - k)) * (2 ^ k * (3 * m).descFactorial k) := Nat.mul_le_mul hstep ih
            _ = 2 ^ k * 2 * ((3 * m - k) * (3 * m).descFactorial k) := by ring
        · have h0 : (2 * m).descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0, mul_zero]; exact Nat.zero_le _
    have hm := hprod m
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hm
    have hm' : m.factorial * (3 ^ m * (2 * m).choose m) ≤ m.factorial * (2 ^ m * (3 * m).choose m) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hm' (Nat.factorial_pos m)
  calc (2 * m).choose m ^ 2 * 3 ^ m
      = (2 * m).choose m * (3 ^ m * (2 * m).choose m) := by ring
    _ ≤ (2 * m).choose m * (2 ^ m * (3 * m).choose (2 * m)) := Nat.mul_le_mul_left _ hratio
    _ = 2 ^ m * ((2 * m).choose m * (3 * m).choose (2 * m)) := by ring
    _ ≤ 2 ^ m * Del (2 * m) (2 * m) := Nat.mul_le_mul_left _ hsingle

lemma central_choose_lower (m : ℕ) : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hpow : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [hpow] at hsum
  rw [← hsum]
  calc ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j
      ≤ ∑ _j ∈ Finset.range (2 * m + 1), (2 * m).choose m :=
        Finset.sum_le_sum fun j _ => by
          simpa [Nat.mul_div_right m (by norm_num : 0 < 2)] using Nat.choose_le_middle j (2 * m)
    _ = (2 * m + 1) * (2 * m).choose m := by simp

lemma central_choose_upper (m : ℕ) : (4 * m).choose (2 * m) ≤ 4 ^ (2 * m) := by
  have hsum : ∑ j ∈ Finset.range (4 * m + 1), (4 * m).choose j = 2 ^ (4 * m) :=
    Nat.sum_range_choose (4 * m)
  have hpow : 2 ^ (4 * m) = 4 ^ (2 * m) := by
    rw [show 4 * m = 2 * (2 * m) by omega, pow_mul]; norm_num
  rw [hpow] at hsum
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp; omega)

lemma forestCount_S0_lower (m : ℕ) :
    (3 : ℝ) ^ m * ((4 * m).factorial : ℝ) ≤
    (2 : ℝ) ^ m * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * (forestCount S0 (4 * m) : ℝ) := by
  have hF : ((2 * m).factorial : ℝ) ^ 2 * (Del (2 * m) (2 * m) : ℝ) ≤ (Fg (2 * m) (2 * m) : ℝ) := by
    have h := Del_le_fg (2 * m) (2 * m)
    unfold fg at h
    have hpos : (0 : ℝ) < ((2 * m).factorial : ℝ) * ((2 * m).factorial : ℝ) := by positivity
    rw [le_div_iff₀ hpos] at h
    linarith
  have hFC : (Fg (2 * m) (2 * m) : ℝ) ≤ (forestCount S0 (4 * m) : ℝ) := by
    have := Fg_le_forestCount (2 * m) (2 * m)
    have h4 : 2 * m + 2 * m = 4 * m := by omega
    rw [h4] at this
    exact_mod_cast this
  have hnat : 3 ^ m * (4 * m).factorial ≤
      2 ^ m * (2 * m + 1) ^ 2 * ((2 * m).factorial ^ 2 * Del (2 * m) (2 * m)) := by
    have h1 : (4 * m).factorial = (4 * m).choose (2 * m) * (2 * m).factorial ^ 2 := by
      have := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
      have hidx : 4 * m - 2 * m = 2 * m := by omega
      rw [hidx] at this
      linarith
    have h2 : (4 * m).choose (2 * m) ≤ (4 ^ m) ^ 2 := by
      calc (4 * m).choose (2 * m) ≤ 4 ^ (2 * m) := central_choose_upper m
        _ = (4 ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3 : (4 ^ m) ^ 2 ≤ (2 * m + 1) ^ 2 * (2 * m).choose m ^ 2 := by
      calc (4 ^ m) ^ 2 ≤ ((2 * m + 1) * (2 * m).choose m) ^ 2 :=
            Nat.pow_le_pow_left (central_choose_lower m) 2
        _ = (2 * m + 1) ^ 2 * (2 * m).choose m ^ 2 := by ring
    have h4 := Del_diag_lower m
    calc 3 ^ m * (4 * m).factorial
        = 3 ^ m * ((4 * m).choose (2 * m) * (2 * m).factorial ^ 2) := by rw [h1]
      _ ≤ 3 ^ m * ((4 ^ m) ^ 2 * (2 * m).factorial ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ ≤ 3 ^ m * (((2 * m + 1) ^ 2 * (2 * m).choose m ^ 2) * (2 * m).factorial ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (2 * m + 1) ^ 2 * (2 * m).factorial ^ 2 * ((2 * m).choose m ^ 2 * 3 ^ m) := by ring
      _ ≤ (2 * m + 1) ^ 2 * (2 * m).factorial ^ 2 * (2 ^ m * Del (2 * m) (2 * m)) :=
          Nat.mul_le_mul_left _ h4
      _ = 2 ^ m * (2 * m + 1) ^ 2 * ((2 * m).factorial ^ 2 * Del (2 * m) (2 * m)) := by ring
  have hreal : (3 : ℝ) ^ m * ((4 * m).factorial : ℝ) ≤
      (2 : ℝ) ^ m * ((2 * m + 1 : ℕ) : ℝ) ^ 2 *
        (((2 * m).factorial : ℝ) ^ 2 * (Del (2 * m) (2 * m) : ℝ)) := by
    exact_mod_cast hnat
  exact le_trans hreal (mul_le_mul_of_nonneg_left (le_trans hF hFC) (by positivity))

/-! ### Part 6: Limit contradiction. -/

lemma factorial_growth_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-1) ≤ ((n.factorial : ℝ) ^ ((1 : ℝ) / n)) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) (le_of_lt hnR) n
  have hfac : ((n : ℝ) * Real.exp (-1)) ^ n ≤ (n.factorial : ℝ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    simp only [mul_neg, mul_one, Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos n)]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)] at hexp
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hfac (by positivity : (0 : ℝ) ≤ 1 / n)
  rw [← Real.rpow_natCast ((n : ℝ) * Real.exp (-1)) n, ← Real.rpow_mul (by positivity)] at hrpow
  have hcancel : (n : ℝ) * ((1 : ℝ) / n) = 1 := by field_simp
  rw [hcancel, Real.rpow_one] at hrpow
  rw [le_div_iff₀ hnR]
  linarith

lemma tendsto_poly_root :
    Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun m : ℕ => Real.log ((2 * m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))) atTop (𝓝 0) := by
    have hsq : ∀ᶠ m : ℕ in atTop,
        Real.log ((2 * m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ (2 : ℝ) / Real.sqrt (m : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ Real.log (4 * (m : ℝ)) := by
        apply Real.log_le_log (by positivity)
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast; linarith
      have h2 : Real.log (4 * (m : ℝ)) = 2 * Real.log (2 * Real.sqrt m) := by
        have hsq' : (2 * Real.sqrt m) ^ 2 = 4 * (m : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hmR)]; ring
        rw [← hsq', Real.log_pow]; simp only [Nat.cast_ofNat]
      have h3 : Real.log (2 * Real.sqrt m) ≤ 2 * Real.sqrt m := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt m)]
      have h4 : Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt m := by linarith
      calc Real.log ((2 * m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
          ≤ (4 * Real.sqrt m) / (2 * (m : ℝ)) := div_le_div_of_nonneg_right h4 (by positivity)
        _ = 2 / Real.sqrt m := by
          have hs : Real.sqrt m ≠ 0 := by positivity
          have hm_sq : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt (le_of_lt hmR)).symm
          have hden : (2 : ℝ) * (m : ℝ) = 2 * (Real.sqrt m * Real.sqrt m) := congrArg (2 * ·) hm_sq
          rw [hden]; field_simp; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hsq
    · simpa using tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with m _
      exact div_nonneg (Real.log_nonneg (by norm_cast; omega)) (by positivity)
  have hexp : Tendsto (fun m : ℕ => Real.exp (Real.log ((2 * m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))))
      atTop (𝓝 (Real.exp 0)) := Real.continuous_exp.tendsto 0 |>.comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ))]
  congr 1; ring

lemma disproof_core (hmain : type_of% @OMA.S_ren_forest_tail_reduction.main) : False := by
  obtain ⟨L, hLS, _, π, hπ, hLπ⟩ := hmain S0 S0_isPattern S0_isCovered
  have hfac_eq : ∀ n, forestCount (reductionSet S0 π) n = n.factorial := by
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hπ
    rcases hπ with rfl | rfl
    · exact forestCount_S1
    · exact forestCount_S2
  have hLfac : Tendsto (fun n : ℕ => ((n.factorial : ℝ) ^ ((1 : ℝ) / n)) / n) atTop (𝓝 L) := by
    refine hLπ.congr fun n => ?_
    simp [growthSeq, hfac_eq n]
  have hLpos : 0 < L := by
    have hge : Real.exp (-1) ≤ L :=
      ge_of_tendsto hLfac (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact factorial_growth_lower n hn)
    exact lt_of_lt_of_le (Real.exp_pos (-1)) hge
  have hmul4 : Tendsto (fun m : ℕ => 4 * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
  have hLS4 : Tendsto (fun m : ℕ => growthSeq S0 (4 * m)) atTop (𝓝 L) := hLS.comp hmul4
  have hLfac4 : Tendsto (fun m : ℕ => (((4 * m).factorial : ℝ) ^ ((1 : ℝ) / (4 * m))) / (4 * m))
      atTop (𝓝 L) := by
    exact (hLfac.comp hmul4).congr (fun m => by simp [Function.comp])
  let c : ℝ := (3 / 2 : ℝ) ^ ((1 : ℝ) / 4)
  have hc_gt : 1 < c := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hcoeff : Tendsto (fun m : ℕ => c / ((2 * m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))))
      atTop (𝓝 c) := by
    have hdiv : Tendsto (fun m : ℕ => c / ((2 * m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))))
        atTop (𝓝 (c / 1)) := tendsto_const_nhds.div tendsto_poly_root one_ne_zero
    rwa [div_one] at hdiv
  have hrhs_tend : Tendsto (fun m : ℕ =>
      (c / ((2 * m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) *
        ((((4 * m).factorial : ℝ) ^ ((1 : ℝ) / (4 * m))) / (4 * m))) atTop (𝓝 (c * L)) :=
    hcoeff.mul hLfac4
  have hle : ∀ᶠ m : ℕ in atTop,
      (c / ((2 * m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) *
        ((((4 * m).factorial : ℝ) ^ ((1 : ℝ) / (4 * m))) / (4 * m)) ≤
      growthSeq S0 (4 * m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hlow := forestCount_S0_lower m
    have hdiv : ((3 / 2 : ℝ) ^ m / ((2 * m + 1 : ℕ) : ℝ) ^ 2) * ((4 * m).factorial : ℝ) ≤
        (forestCount S0 (4 * m) : ℝ) := by
      have hden : (0 : ℝ) < (2 : ℝ) ^ m * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [div_pow, show (3 : ℝ) ^ m / (2 : ℝ) ^ m / ((2 * m + 1 : ℕ) : ℝ) ^ 2 * ((4 * m).factorial : ℝ) =
        ((3 : ℝ) ^ m * ((4 * m).factorial : ℝ)) / ((2 : ℝ) ^ m * ((2 * m + 1 : ℕ) : ℝ) ^ 2) by ring]
      rw [div_le_iff₀ hden]
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ 1 / (4 * m : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity)] at hrpow
    have hfactor_eq : ((3 / 2 : ℝ) ^ m / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / (4 * m : ℝ)) =
        c / ((2 * m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
      rw [Real.div_rpow (by positivity) (by positivity)]
      congr 1
      · rw [← Real.rpow_natCast (3 / 2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
        congr 1; field_simp
      · rw [← Real.rpow_natCast ((2 * m + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; field_simp; ring
    rw [hfactor_eq] at hrpow
    unfold growthSeq
    calc (c / ((2 * m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) *
            ((((4 * m).factorial : ℝ) ^ ((1 : ℝ) / (4 * m))) / (4 * m))
        = (c / ((2 * m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) *
            ((4 * m).factorial : ℝ) ^ ((1 : ℝ) / (4 * m)) / (4 * m) := by ring
      _ ≤ (forestCount S0 (4 * m) : ℝ) ^ ((1 : ℝ) / (4 * m : ℝ)) / (4 * m) :=
          div_le_div_of_nonneg_right hrpow (by positivity)
      _ = (forestCount S0 (4 * m) : ℝ) ^ ((1 : ℝ) / ((4 * m : ℕ) : ℝ)) / ((4 * m : ℕ) : ℝ) := by
          push_cast; rfl
  have hcL_le : c * L ≤ L := le_of_tendsto_of_tendsto hrhs_tend hLS4 hle
  have hc_le : c ≤ 1 := le_of_mul_le_mul_right (by simpa using hcL_le) hLpos
  linarith

end RenTailReductionDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_ren_forest_tail_reduction.main) := by
  intro hmain
  exact RenTailReductionDisproof.disproof_core hmain

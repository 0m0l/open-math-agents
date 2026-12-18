import OMAReductions.R_arxiv_2509_13432_R1
import Mathlib

-- Reduction target: https://lefttosolve.com/p/arxiv-2509.13432.R1.H2

/-!
# A block construction for Faber's directed graph factorization problem

For two permutation factors, put U = F₀⁻¹ F₁. Two-step moves in an
alternating component on the source side are applications of U or U⁻¹.
When the successive U-cycles have compatible cyclic coordinates, the
products F₀ⁱ Uʲ reach each destination exactly once from every source.
Representative words retain the empty word and both one-letter words.

The first residual asks for coordinates from the equality of the source
and target component relations. The second keeps the unaligned case,
with vertex transitivity and a free choice of the factorization.
Source: Vance Faber, arXiv:2509.13432v2, Problem 6.6.
Credit: @TheBeems. Earlier LTS lemmas are credited where used.
-/

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

open OMA.S_arxiv_2509_13432

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/arxiv-2509.13432.R1.lean#L9-L35 (via LTS Wiki)
private theorem positive_word {V : Type} [Fintype V] (F : Fin 2 → Equiv.Perm V)
    {p : Equiv.Perm V} (hp : p ∈ Subgroup.closure (Set.range F)) :
    ∃ w : List (Fin 2), (w.map F).prod = p := by
  classical
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hp
  · intro g hg
    obtain ⟨i,rfl⟩ := hg
    exact ⟨[i], by simp⟩
  · exact ⟨[], rfl⟩
  · intro g h _ _ hg hh
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := hh
    exact ⟨a++b, by simp [ha,hb]⟩
  · intro g _ hg
    obtain ⟨a,ha⟩ := hg
    have hpow (j : ℕ) : ∃ b : List (Fin 2), (b.map F).prod = g^j := by
      induction j with
      | zero => exact ⟨[], by simp⟩
      | succ j hj =>
        obtain ⟨b,hb⟩ := hj
        exact ⟨b++a, by simp [hb,ha,pow_succ]⟩
    have hfinite : IsOfFinOrder g := isOfFinOrder_of_finite g
    have hInv : g^(orderOf g-1) = g⁻¹ := by
      have h := hfinite.unit.inv_val
      change g^(orderOf g-1)*g=1 at h
      exact eq_inv_of_mul_eq_one_left h
    simpa only [hInv] using hpow (orderOf g-1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/arxiv-2509.13432.R3.lean#L90-L96 (via LTS Wiki)
private theorem endpoint_eq_prod_map {n : ℕ}
    (F : Fin 2 → Equiv.Perm (Fin n)) (w : List (Fin 2)) (v : Fin n) :
    endpoint F w v = (w.map F).prod v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show F i (endpoint F w v) = (F i * (w.map F).prod) v
    rw [Equiv.Perm.mul_apply, ih]

-- Word representatives adapted from @MBimrose's free_words.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/arxiv-2509.13432.R3.lean#L98-L179 (via LTS Wiki)
/-- Realize a sharply transitive permutation family by positive words containing the prescribed
empty and one-letter words. -/
theorem words_of_sharp_family {n : ℕ} {I : Type*} [Fintype I] [Nonempty (Fin n)]
    (F : Fin 2 → Equiv.Perm (Fin n)) (P : I → Equiv.Perm (Fin n))
    (hp : ∀ i, P i ∈ Subgroup.closure (Set.range F))
    (hsharp : ∀ v u : Fin n, ∃! i, P i v = u)
    (hone : ∃ i, P i = 1) (hgen : ∀ j, ∃ i, P i = F j)
    (hnonid : ∀ j, F j ≠ 1) (hdiff : Function.Injective F) :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u := by
  classical
  let word (i : I) : List (Fin 2) :=
    if P i = 1 then []
    else if P i = F 0 then [0]
    else if P i = F 1 then [1]
    else Classical.choose (positive_word F (hp i))
  have hproduct (i : I) : ((word i).map F).prod = P i := by
    unfold word
    by_cases h1 : P i = 1
    · rw [if_pos h1]
      simp [h1]
    · rw [if_neg h1]
      by_cases h0 : P i = F 0
      · rw [if_pos h0]
        simp [h0]
      · rw [if_neg h0]
        by_cases hgen1 : P i = F 1
        · rw [if_pos hgen1]
          simp [hgen1]
        · rw [if_neg hgen1]
          exact Classical.choose_spec (positive_word F (hp i))
  have heval (i : I) (v : Fin n) : endpoint F (word i) v = P i v := by
    rw [endpoint_eq_prod_map, hproduct]
  have hinj : Function.Injective word := by
    intro i j hij
    obtain ⟨v⟩ := ‹Nonempty (Fin n)›
    obtain ⟨q, _, hq⟩ := hsharp v (P i v)
    have hj : P j v = P i v := by rw [← heval i v, hij, heval]
    exact (hq i rfl).trans (hq j hj).symm
  let e : I ↪ List (Fin 2) := ⟨word, hinj⟩
  let W : Finset (List (Fin 2)) := (Finset.univ : Finset I).map e
  refine ⟨W, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hone
    refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
    change word i = []
    simp [word, hi]
  · intro j
    obtain ⟨i, hi⟩ := hgen j
    refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
    change word i = [j]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · simp [word, hi, hnonid 0]
    · have h10 : F 1 ≠ F 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (hdiff h)
      simp [word, hi, hnonid 1, h10]
  · intro v u
    obtain ⟨i, hi, hui⟩ := hsharp v u
    refine ⟨word i, ⟨Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, (heval i v).trans hi⟩, ?_⟩
    rintro w ⟨hw, hwu⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hw
    change word j = w at hj
    have hju : P j v = u := by rw [← heval j v, hj]; exact hwu
    rw [← hj, hui j hju]

/-- The products `F 0 ^ i.val * ((F 0)⁻¹ * F 1) ^ j.val` act sharply
transitively when the relative factor moves around each block and the first
factor moves around the set of blocks. -/
theorem block_family {V : Type*} {d m : ℕ} (F : Fin 2 → Equiv.Perm V)
    (hd : 2 ≤ d) (hm : 2 ≤ m)
    (e : V ≃ ZMod d × ZMod m)
    (hU : ∀ v, e (((F 0)⁻¹ * F 1) v) = ((e v).1, (e v).2 + 1))
    (hA : ∀ v, (e (F 0 v)).1 = (e v).1 + 1) :
    ∃ P : ZMod d × ZMod m → Equiv.Perm V,
      (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
      (∀ v u, ∃! i, P i v = u) ∧
      (1 : Equiv.Perm V) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  let U : Equiv.Perm V := (F 0)⁻¹ * F 1
  change ∀ v, e (U v) = ((e v).1, (e v).2 + 1) at hU
  let P (p : ZMod d × ZMod m) : Equiv.Perm V := F 0 ^ p.1.val * U ^ p.2.val
  have powA (k : ℕ) (x : V) :
      (e ((F 0 ^ k) x)).1 = (e x).1 + (k : ZMod d) := by
    induction k with
    | zero =>
        rw [pow_zero]
        change (e x).1 = (e x).1 + ((0 : ℕ) : ZMod d)
        simp
    | succ k ih =>
        rw [pow_succ']
        change (e (F 0 ((F 0 ^ k) x))).1 = (e x).1 + ((k + 1 : ℕ) : ZMod d)
        rw [hA, ih]
        simp only [Nat.cast_succ, add_assoc]
  have powU (k : ℕ) (x : V) :
      e ((U ^ k) x) = ((e x).1, (e x).2 + (k : ZMod m)) := by
    induction k with
    | zero =>
        rw [pow_zero]
        change e x = ((e x).1, (e x).2 + ((0 : ℕ) : ZMod m))
        simp
    | succ k ih =>
        rw [pow_succ']
        change e (U ((U ^ k) x)) = ((e x).1, (e x).2 + ((k + 1 : ℕ) : ZMod m))
        rw [hU, ih]
        simp only [Nat.cast_succ, add_assoc]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    let S := Subgroup.closure (Set.range F)
    have hA_mem : F 0 ∈ S := Subgroup.subset_closure ⟨0, rfl⟩
    have hB_mem : F 1 ∈ S := Subgroup.subset_closure ⟨1, rfl⟩
    have hU_mem : U ∈ S := S.mul_mem (S.inv_mem hA_mem) hB_mem
    exact S.mul_mem (S.pow_mem hA_mem p.1.val) (S.pow_mem hU_mem p.2.val)
  · intro v u
    let i : ZMod d := (e u).1 - (e v).1
    let x := (F 0 ^ i.val).symm u
    let j : ZMod m := (e x).2 - (e v).2
    have hx_image : (F 0 ^ i.val) x = u := (F 0 ^ i.val).apply_symm_apply u
    have hfirst_target : (e u).1 = (e v).1 + i := by
      dsimp [i]
      abel
    have hsecond_target : (e x).2 = (e v).2 + j := by
      dsimp [j]
      abel
    have hx_first : (e x).1 = (e v).1 := by
      have h := powA i.val x
      rw [hx_image, ZMod.natCast_zmod_val] at h
      exact add_right_cancel (h.symm.trans hfirst_target)
    have hx_reach : (U ^ j.val) v = x := by
      apply e.injective
      rw [powU, ZMod.natCast_zmod_val]
      exact Prod.ext hx_first.symm hsecond_target.symm
    refine ⟨(i, j), ?_, ?_⟩
    · change (F 0 ^ i.val) ((U ^ j.val) v) = u
      rw [hx_reach, hx_image]
    · intro p hp
      change (F 0 ^ p.1.val) ((U ^ p.2.val) v) = u at hp
      have hp_first : p.1 = i := by
        have h := powA p.1.val ((U ^ p.2.val) v)
        rw [hp, powU] at h
        simp only [ZMod.natCast_zmod_val] at h
        exact add_left_cancel (h.symm.trans hfirst_target)
      have hp_reach : (U ^ p.2.val) v = x := by
        apply (F 0 ^ i.val).injective
        simpa only [hp_first] using hp.trans hx_image.symm
      have hp_second : p.2 = j := by
        have h := congrArg (fun y => (e y).2) hp_reach
        change (e ((U ^ p.2.val) v)).2 = (e x).2 at h
        rw [powU, ZMod.natCast_zmod_val] at h
        exact add_left_cancel (h.trans hsecond_target)
      exact Prod.ext hp_first hp_second
  · refine ⟨(0, 0), ?_⟩
    change F 0 ^ (0 : ZMod d).val * U ^ (0 : ZMod m).val = 1
    simp
  · refine ⟨(1, 0), ?_⟩
    change F 0 ^ (1 : ZMod d).val * U ^ (0 : ZMod m).val = F 0
    have hd_val := ZMod.val_one'' (show d ≠ 1 by omega)
    simp [hd_val]
  · refine ⟨(1, 1), ?_⟩
    change F 0 ^ (1 : ZMod d).val * U ^ (1 : ZMod m).val = F 1
    have hd_val := ZMod.val_one'' (show d ≠ 1 by omega)
    have hm_val := ZMod.val_one'' (show m ≠ 1 by omega)
    rw [hd_val, hm_val, pow_one, pow_one]
    dsimp [U]
    group

/-- In cyclic coordinates, the powers of `(F 0)⁻¹ * F 1` give one permutation
sending each vertex to each specified target. They include both generators when
`F 0` itself is a power. -/
theorem cyclic_sharp_family {n m : ℕ} [NeZero m]
    (F : Fin 2 → Equiv.Perm (Fin n)) (e : Fin n ≃ ZMod m)
    (hstep : ∀ v, e (((F 0)⁻¹ * F 1) v) = e v + 1)
    (k : ℕ) (hzero : F 0 = ((F 0)⁻¹ * F 1) ^ k) :
    ∃ P : ZMod m → Equiv.Perm (Fin n),
      (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
      (∀ v u : Fin n, ∃! i, P i v = u) ∧
      1 ∈ Set.range P ∧ ∀ j, F j ∈ Set.range P := by
  let U : Equiv.Perm (Fin n) := (F 0)⁻¹ * F 1
  have hU (v : Fin n) : e (U v) = e v + 1 := hstep v
  have hzero' : F 0 = U ^ k := hzero
  have hpow (j : ℕ) (v : Fin n) : e ((U ^ j) v) = e v + (j : ZMod m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hU, ih, Nat.cast_succ, add_assoc]
  let P (i : ZMod m) : Equiv.Perm (Fin n) := U ^ i.val
  have hact (i : ZMod m) (v : Fin n) : e (P i v) = e v + i := by
    simpa only [P, ZMod.natCast_zmod_val] using hpow i.val v
  have hrepr (t : ℕ) : P (t : ZMod m) = U ^ t := by
    apply Equiv.ext
    intro v
    exact e.injective ((hact (t : ZMod m) v).trans (hpow t v).symm)
  let C := Subgroup.closure (Set.range F)
  have hgen (j : Fin 2) : F j ∈ C := Subgroup.subset_closure ⟨j, rfl⟩
  have hmem : U ∈ C := C.mul_mem (C.inv_mem (hgen 0)) (hgen 1)
  refine ⟨P, (fun i => C.pow_mem hmem i.val), ?_, ?_, ?_⟩
  · intro v u
    refine ⟨e u - e v, ?_, ?_⟩
    · apply e.injective
      rw [hact]
      abel
    · intro i hi
      have h : e v + i = e u := (hact i v).symm.trans (congrArg e hi)
      rw [← h]
      abel
  · exact ⟨0, by simpa using hrepr 0⟩
  · intro j
    fin_cases j
    · exact ⟨(k : ZMod m), (hrepr k).trans hzero'.symm⟩
    · refine ⟨((k + 1 : ℕ) : ZMod m), ?_⟩
      calc
        P ((k + 1 : ℕ) : ZMod m) = U ^ (k + 1) := hrepr (k + 1)
        _ = F 0 * U := by rw [pow_succ, ← hzero']
        _ = F 1 := by simp [U]

open OMA.S_arxiv_2509_13432

private theorem realize_family {n : ℕ} (hn : 0 < n) {E : Fin n → Fin n → Prop}
    (hloop : ∀ v, ¬ E v v) (F : Fin 2 → Equiv.Perm (Fin n))
    (valid : ∀ v i, E v (F i v)) (cover : ∀ v u, E v u → ∃! i, F i v = u)
    {I : Type*} [Fintype I] (P : I → Equiv.Perm (Fin n))
    (hP : ∀ i, P i ∈ Subgroup.closure (Set.range F))
    (sharp : ∀ v u, ∃! i, P i v = u) (one : (1 : Equiv.Perm (Fin n)) ∈ Set.range P)
    (first : F 0 ∈ Set.range P) (second : F 1 ∈ Set.range P) :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u := by
  let v : Fin n := ⟨0, hn⟩
  letI : Nonempty (Fin n) := ⟨v⟩
  have hnonid (i : Fin 2) : F i ≠ 1 := by
    intro he
    exact hloop v (by simpa [he] using valid v i)
  have hinj : Function.Injective F := by
    intro i j h
    obtain ⟨k, _, hk⟩ := cover v (F i v) (valid v i)
    exact (hk i rfl).trans (hk j (by rw [h])).symm
  apply words_of_sharp_family F P hP sharp one _ hnonid hinj
  intro i
  fin_cases i
  · exact first
  · exact second

/-- In the aligned case, find coordinates for the alternating cycles. The first
alternative describes one cycle, the second several fibres cyclically permuted
by the first matching. Neither alternative asks for words or an evaluation set. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ v u, Relation.ReflTransGen E v u) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      (let U := (F 0)⁻¹ * F 1
       (∃ m : ℕ, 2 ≤ m ∧ ∃ e : Fin n ≃ ZMod m,
         (∀ v, e (U v) = e v + 1) ∧ ∃ k : ℕ, F 0 = U ^ k) ∨
       (∃ d m : ℕ, 2 ≤ d ∧ 2 ≤ m ∧ ∃ e : Fin n ≃ ZMod d × ZMod m,
         (∀ v, e (U v) = ((e v).1, (e v).2 + 1)) ∧
         ∀ v, (e (F 0 v)).1 = (e v).1 + 1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/arxiv-2509.13432.R1.lean#L298-L314 (via LTS Wiki)
/-- For different source and target partitions, choose compatible factors
and a sharply transitive family in their group containing the three prescribed
permutations. The hypotheses keep the graph conditions of the parent step. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ m k : ℕ, 2 ≤ m ∧ 0 < k ∧ ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
      ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ P : Fin n → Equiv.Perm (Fin n),
        (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
        (∀ v u, ∃! i, P i v = u) ∧ (1 : Equiv.Perm (Fin n)) ∈ Set.range P ∧
        F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1.H2 := by
  classical
  intro aligned unaligned n hn E hloop hconn hvt hdeg hshift hasym
  by_cases same : ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y
  · obtain ⟨F, valid, cover, charts⟩ := aligned n hn E hloop hconn hvt hdeg same
    refine ⟨F, valid, cover, ?_⟩
    rcases charts with ⟨m, hm, e, hU, k, hk⟩ | ⟨d, m, hd, hm, e, hU, hF⟩
    · letI : NeZero m := ⟨by omega⟩
      obtain ⟨P, hp, sharp, hone, hgen⟩ := cyclic_sharp_family F e hU k hk
      exact realize_family hn hloop F valid cover P hp sharp hone (hgen 0) (hgen 1)
    · letI : NeZero d := ⟨by omega⟩
      letI : NeZero m := ⟨by omega⟩
      obtain ⟨P, hp, sharp, hone, h0, h1⟩ := block_family F hd hm e hU hF
      exact realize_family hn hloop F valid cover P hp sharp hone h0 h1
  · obtain ⟨F, valid, cover, P, hp, sharp, hone, h0, h1⟩ :=
      unaligned n hn E hloop hconn hvt hdeg hshift hasym same
    exact ⟨F, valid, cover, realize_family hn hloop F valid cover P hp sharp hone h0 h1⟩

end OMA.R_arxiv_2509_13432_R1_H2_R1

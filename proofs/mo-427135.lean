import OMAStatements.S_mo_427135
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Denumerable
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

namespace OMA.S_mo_427135

private theorem mem_beta {α : Type} (op : α → α → α) (p q : Ultrafilter α) (A : Set α) :
    A ∈ beta op p q ↔ {b | {a | op a b ∈ A} ∈ p} ∈ q := by
  change A ∈ Filter.bind (↑q : Filter α) (fun b => ↑(p.map (fun a => op a b))) ↔ _
  rw [Filter.mem_bind']
  rfl

private theorem countable_transfer_eval {α β : Type}
    (op : α → α → α) (op' : β → β → β) (f : α → β)
    (hf : ∀ x y, f (op x y) = op' (f x) (f y))
    (a : ℕ → α) (u : BTerm ℕ) :
    f (BTerm.eval op a u) = BTerm.eval op' (f ∘ a) u := by
  induction u with
  | var x => rfl
  | mul l r ihl ihr => simp only [BTerm.eval, hf, ihl, ihr]

private theorem preserved_countable {α : Type} [Countable α] [Infinite α] {s t : BTerm ℕ}
    (h : Preserved s t) (op : α → α → α) :
    Holds op s t → Holds (beta op) s t := by
  intro base a
  let e : α ≃ ℕ := Classical.choice (inferInstance : Nonempty (α ≃ ℕ))
  let natOp (x y : ℕ) : ℕ := e (op (e.symm x) (e.symm y))
  have carryOp (x y : α) : e (op x y) = natOp (e x) (e y) := by
    simp [natOp]
  have baseNat : Holds natOp s t := by
    intro b
    have hb : e ∘ (e.symm ∘ b) = b := by
      funext i
      simp
    have he := congrArg e (base (e.symm ∘ b))
    rw [countable_transfer_eval op natOp e carryOp,
      countable_transfer_eval op natOp e carryOp, hb] at he
    exact he
  let f : Ultrafilter α → Ultrafilter ℕ := Ultrafilter.map e
  have finj : Function.Injective f := by
    intro x y hxy
    have cancel (z : Ultrafilter α) : (f z).map e.symm = z := by
      simp [f, Function.comp_def]
    simpa only [cancel] using congrArg (Ultrafilter.map e.symm) hxy
  have carryBeta (p q : Ultrafilter α) : f (beta op p q) = beta natOp (f p) (f q) := by
    apply Ultrafilter.ext
    intro A
    simp only [f, Ultrafilter.mem_map, mem_beta, Set.preimage_ofPred_eq, natOp,
      e.symm_apply_apply, Set.mem_preimage]
  apply finj
  rw [countable_transfer_eval (beta op) (beta natOp) f carryBeta,
    countable_transfer_eval (beta op) (beta natOp) f carryBeta]
  exact h natOp baseNat (f ∘ a)

private def semSetoid (s t : BTerm ℕ) : Setoid (BTerm (ℕ × ℕ)) where
  r u v := ∀ (op : ℕ → ℕ → ℕ), Holds op s t → Holds op u v
  iseqv := ⟨fun _ _ _ _ => rfl,
    fun h op hop a => (h op hop a).symm,
    fun h₁ h₂ op hop a => (h₁ op hop a).trans (h₂ op hop a)⟩

private abbrev SemMagma (s t : BTerm ℕ) := Quotient (semSetoid s t)

private def semMul {s t : BTerm ℕ} : SemMagma s t → SemMagma s t → SemMagma s t :=
  Quotient.map₂ BTerm.mul fun _ _ h₁ _ _ h₂ op hop a =>
    congrArg₂ op (h₁ op hop a) (h₂ op hop a)

private def quotGen {s t : BTerm ℕ} (g : ℕ × ℕ) : SemMagma s t :=
  Quotient.mk _ (.var g)

private theorem semEval_mk {s t : BTerm ℕ} {α : Type} (a : α → BTerm (ℕ × ℕ))
    (u : BTerm α) : BTerm.eval (semMul (s := s) (t := t)) (fun x => Quotient.mk _ (a x)) u =
      Quotient.mk _ (BTerm.eval BTerm.mul a u) := by
  induction u with
  | var x => rfl
  | mul l r ihl ihr =>
    change semMul (BTerm.eval semMul (fun x => Quotient.mk _ (a x)) l)
        (BTerm.eval semMul (fun x => Quotient.mk _ (a x)) r) = _
    rw [ihl, ihr]
    rfl

private theorem semEval_subst {α β : Type} (op : β → β → β) (b : (ℕ × ℕ) → β)
    (a : α → BTerm (ℕ × ℕ)) (u : BTerm α) :
    BTerm.eval op b (BTerm.eval BTerm.mul a u) =
      BTerm.eval op (fun x => BTerm.eval op b (a x)) u := by
  induction u with
  | var x => rfl
  | mul l r ihl ihr =>
    change op _ _ = op _ _
    rw [ihl, ihr]

private theorem semHolds (s t : BTerm ℕ) : Holds (semMul (s := s) (t := t)) s t := by
  classical
  intro a
  let b : ℕ → BTerm (ℕ × ℕ) := fun x => Classical.choose (Quotient.exists_rep (a x))
  have hb : (fun x => Quotient.mk (semSetoid s t) (b x)) = a :=
    funext fun x => Classical.choose_spec (Quotient.exists_rep (a x))
  rw [← hb, semEval_mk, semEval_mk]
  apply Quotient.sound
  intro op hop val
  rw [semEval_subst, semEval_subst]
  exact hop _

private theorem semEval_generators (s t : BTerm ℕ) (u : BTerm (ℕ × ℕ)) :
    BTerm.eval (semMul (s := s) (t := t)) quotGen u = Quotient.mk (semSetoid s t) u := by
  induction u with
  | var g => rfl
  | mul l r ihl ihr =>
    change semMul (BTerm.eval semMul quotGen l) (BTerm.eval semMul quotGen r) = _
    rw [ihl, ihr]
    rfl

private theorem semInfinite {s t : BTerm ℕ} (op : ℕ → ℕ → ℕ) (hop : Holds op s t) :
    Infinite (SemMagma s t) := by
  refine Infinite.of_injective (fun n : ℕ => quotGen (n, 0)) ?_
  intro i j hij
  have h := Quotient.exact hij op hop Prod.fst
  exact h

private def reps {α : Type} (op : α → α → α) (g : (ℕ × ℕ) → α)
    (u : BTerm ℕ) (bound : ℕ) : Set α :=
  {y | ∃ v : BTerm (ℕ × ℕ), v.relabel Prod.snd = u ∧
    v.leaves.Pairwise (fun a b => a.1 > b.1) ∧
    (∀ a ∈ v.leaves, bound < a.1) ∧ BTerm.eval op g v = y}

private theorem reps_mem {α : Type} (op : α → α → α) (g : (ℕ × ℕ) → α)
    (u : BTerm ℕ) (bound : ℕ) : reps op g u bound ∈
      BTerm.eval (beta op) (fun i => (Filter.hyperfilter ℕ).map (fun n => g (n, i))) u := by
  classical
  induction u generalizing bound with
  | var i =>
    change reps op g (.var i) bound ∈ (Filter.hyperfilter ℕ).map (fun n => g (n, i))
    rw [Ultrafilter.mem_map]
    exact Filter.mem_of_superset (Nat.hyperfilter_le_atTop (Filter.Ioi_mem_atTop bound))
      (fun n hn => ⟨.var (n, i), rfl, by simp [BTerm.leaves],
        by simpa [BTerm.leaves] using hn, rfl⟩)
  | mul l r ihl ihr =>
    let val := BTerm.eval (beta op) (fun i => (Filter.hyperfilter ℕ).map (fun n => g (n, i)))
    change reps op g (.mul l r) bound ∈ beta op (val l) (val r)
    rw [mem_beta]
    refine Filter.mem_of_superset (ihr bound) ?_
    intro b hb
    obtain ⟨v, hv, hvord, hvlo, hve⟩ := hb
    let boundL := max bound (v.leaves.toFinset.sup Prod.fst)
    refine Filter.mem_of_superset (ihl boundL) ?_
    intro a ha
    obtain ⟨w, hw, hword, hwlo, hwe⟩ := ha
    refine ⟨.mul w v, ?_, ?_, ?_, ?_⟩
    · change BTerm.mul (w.relabel Prod.snd) (v.relabel Prod.snd) = _
      rw [hw, hv]
    · change (w.leaves ++ v.leaves).Pairwise _
      refine List.pairwise_append.mpr ⟨hword, hvord, ?_⟩
      intro x hx y hy
      have hy' : y.1 ≤ v.leaves.toFinset.sup Prod.fst :=
        Finset.le_sup (List.mem_toFinset.mpr hy)
      exact lt_of_le_of_lt (hy'.trans (le_max_right _ _)) (hwlo x hx)
    · intro x hx
      change x ∈ w.leaves ++ v.leaves at hx
      exact (List.mem_append.mp hx).elim
        (fun hx' => lt_of_le_of_lt (le_max_left _ _) (hwlo x hx')) (hvlo x)
    · change op (BTerm.eval op g w) (BTerm.eval op g v) = op a b
      rw [hwe, hve]

private theorem necessary (s t : BTerm ℕ) : Preserved s t → Criterion s t := by
  classical
  intro hp
  by_cases hm : ∃ op : ℕ → ℕ → ℕ, Holds op s t
  · obtain ⟨op, hop⟩ := hm
    let infiniteModel : Infinite (SemMagma s t) := semInfinite op hop
    let uval : ℕ → Ultrafilter (SemMagma s t) :=
      fun i => (Filter.hyperfilter ℕ).map (fun n => quotGen (n, i))
    have heq := preserved_countable hp semMul (semHolds s t) uval
    have hs := reps_mem (semMul (s := s) (t := t)) quotGen s 0
    have ht := reps_mem (semMul (s := s) (t := t)) quotGen t 0
    change reps semMul quotGen s 0 ∈ BTerm.eval (beta semMul) uval s at hs
    change reps semMul quotGen t 0 ∈ BTerm.eval (beta semMul) uval t at ht
    rw [heq] at hs
    obtain ⟨_, ⟨u, hu, huo, _, hue⟩, ⟨v, hv, hvo, _, hve⟩⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem hs ht)
    rw [semEval_generators] at hue hve
    exact ⟨u, v, hu, hv, huo, hvo, Quotient.exact (hue.trans hve.symm)⟩
  · let op : Unit → Unit → Unit := fun _ _ => ()
    let g : ℕ × ℕ → Unit := fun _ => ()
    obtain ⟨_, u, hu, huo, _, _⟩ := Filter.nonempty_of_mem (reps_mem op g s 0)
    obtain ⟨_, v, hv, hvo, _, _⟩ := Filter.nonempty_of_mem (reps_mem op g t 0)
    exact ⟨u, v, hu, hv, huo, hvo, fun op hop => (hm ⟨op, hop⟩).elim⟩

open Function

/-- Integrate the valuation of an expression in a prescribed order of independent coordinates. -/
private def draw {X A B : Type} [DecidableEq X] (μ : X → Ultrafilter A)
    (f : (X → A) → B) (c : X → A) : List X → Ultrafilter B
  | [] => pure (f c)
  | k :: ks => μ k >>= fun a => draw μ f (update c k a) ks

private theorem draw_append {X A B : Type} [DecidableEq X] (μ : X → Ultrafilter A)
    (f : (X → A) → B) (c : X → A) (xs ys : List X) :
    draw μ f c (xs ++ ys) =
      draw μ id c xs >>= fun d => draw μ f d ys := by
  induction xs generalizing c with
  | nil => simp [draw]
  | cons x xs ih =>
    simp only [List.cons_append, draw, bind_assoc, ih]

private theorem draw_map {X A B C : Type} [DecidableEq X] (μ : X → Ultrafilter A)
    (f : (X → A) → B) (g : B → C) (c : X → A) (xs : List X) :
    draw μ (fun d => g (f d)) c xs = g <$> draw μ f c xs := by
  induction xs generalizing c with
  | nil => simp [draw]
  | cons x xs ih => simp only [draw, ih, map_bind]

private theorem draw_invariant {X A B : Type} [DecidableEq X] (μ : X → Ultrafilter A)
    (f g : (X → A) → B) (c : X → A) (xs : List X)
    (h : ∀ d, (∀ x, x ∉ xs → d x = c x) → f d = g d) :
    draw μ f c xs = draw μ g c xs := by
  induction xs generalizing c with
  | nil => simp [draw, h c (fun _ _ => rfl)]
  | cons k ks ih =>
    simp only [draw]
    congr 1
    funext a
    apply ih
    intro d hd
    apply h
    intro x hx
    have h' : x ≠ k ∧ x ∉ ks := by simpa using hx
    rw [hd x h'.2, update_of_ne h'.1]

private theorem draw_project {X A B : Type} [DecidableEq X] [BEq X] [LawfulBEq X]
    (μ : X → Ultrafilter A)
    (f g : (X → A) → B) (c d : X → A) (xs support : List X)
    (h : ∀ a b, (∀ x ∈ support, a x = b x) → f a = g b)
    (hcd : ∀ x ∈ support, c x = d x) :
    draw μ f c xs = draw μ g d (xs.filter (fun k => decide (k ∈ support))) := by
  induction xs generalizing c d with
  | nil => simp [draw, h c d hcd]
  | cons k ks ih =>
    by_cases hk : k ∈ support
    · simp only [List.filter_cons, hk, decide_true, if_true, draw]
      congr 1
      funext a
      apply ih
      intro x hx
      by_cases he : x = k
      · subst x
        simp
      · simp [update_of_ne he, hcd x hx]
    · simp only [List.filter_cons, hk, decide_false, draw]
      have hconst : (fun a => draw μ f (update c k a) ks) =
          fun _ => draw μ g d (ks.filter (fun x => decide (x ∈ support))) := by
        funext a
        apply ih
        intro x hx
        have hne : x ≠ k := fun he => hk (he ▸ hx)
        rw [update_of_ne hne, hcd x hx]
      rw [hconst]
      apply Ultrafilter.coe_injective
      apply Filter.ext
      intro s
      let result := draw μ g d (ks.filter (fun x => decide (x ∈ support)))
      change s ∈ Filter.bind (↑(μ k) : Filter A) (fun _ => (↑result : Filter B)) ↔
        s ∈ (↑result : Filter B)
      rw [Filter.mem_bind']
      by_cases hs : s ∈ (↑result : Filter B) <;> simp [hs]

private theorem eval_agree {X A : Type} (op : A → A → A) (p : BTerm X) (c d : X → A)
    (h : ∀ x ∈ p.leaves, c x = d x) :
    p.eval op c = p.eval op d := by
  induction p with
  | var x => exact h x (by simp [BTerm.leaves])
  | mul l r ihl ihr =>
    have hl := ihl (fun x hx => h x (by simp [BTerm.leaves, hx]))
    have hr := ihr (fun x hx => h x (by simp [BTerm.leaves, hx]))
    simp only [BTerm.eval, hl, hr]

private theorem draw_eval {X A : Type} [DecidableEq X] (op : A → A → A)
    (μ : X → Ultrafilter A) (p : BTerm X) (c : X → A) (h : p.leaves.Nodup) :
    draw μ (p.eval op) c p.leaves.reverse = p.eval (beta op) μ := by
  induction p generalizing c with
  | var x =>
    simp [BTerm.leaves, BTerm.eval, draw]
  | mul l r ihl ihr =>
    have h' := List.nodup_append.mp h
    have hdis : ∀ x ∈ r.leaves, x ∉ l.leaves.reverse := by
      intro x hr hl
      exact h'.2.2 x (by simpa using hl) x hr rfl
    have hinner (d : X → A) :
        draw μ (fun e => op (l.eval op e) (r.eval op e)) d l.leaves.reverse =
          (fun a => op a (r.eval op d)) <$> l.eval (beta op) μ := by
      calc
        _ = draw μ (fun e => op (l.eval op e) (r.eval op d)) d l.leaves.reverse := by
          apply draw_invariant
          intro e he
          rw [eval_agree op r e d (fun x hx => he x (hdis x hx))]
        _ = _ := by
          have hm := draw_map μ (l.eval op) (fun a => op a (r.eval op d)) d l.leaves.reverse
          rw [ihl d h'.1] at hm
          exact hm
    change draw μ (fun e => op (l.eval op e) (r.eval op e)) c
      (l.leaves ++ r.leaves).reverse = beta op (l.eval (beta op) μ) (r.eval (beta op) μ)
    simp only [List.reverse_append, draw_append, hinner]
    have hrmap : r.eval (beta op) μ = r.eval op <$> draw μ id c r.leaves.reverse :=
      (ihr c h'.2.1).symm.trans (draw_map μ id (r.eval op) c r.leaves.reverse)
    change _ = (r.eval (beta op) μ >>= fun b => (fun a => op a b) <$> l.eval (beta op) μ)
    rw [hrmap, bind_map_left]

private theorem eval_relabel {X Y A : Type} (op : A → A → A)
    (f : X → Y) (a : Y → A) (p : BTerm X) :
    (p.relabel f).eval op a = p.eval op (a ∘ f) := by
  induction p <;> simp_all only [BTerm.relabel, BTerm.eval, Function.comp_apply]

private abbrev drawOrder (x y : ℕ × ℕ) : Prop :=
  (toLex x : ℕ ×ₗ ℕ) ≤ toLex y

private theorem matching_draw_order (u : BTerm (ℕ × ℕ)) (keys : List (ℕ × ℕ))
    (hu : u.leaves.Pairwise (fun a b => a.1 > b.1)) (hcover : u.leaves ⊆ keys) :
    let merged := keys.dedup.mergeSort (fun x y => decide (drawOrder x y))
    merged.filter (fun k => decide (k ∈ u.leaves)) = u.leaves.reverse := by
  classical
  dsimp
  let xs := keys.dedup
  let ys := xs.mergeSort (fun x y => decide (drawOrder x y))
  change ys.filter _ = _
  have hp : ys.Perm xs := List.mergeSort_perm _ _
  have hy : ys.Pairwise drawOrder := by
    have hs := List.pairwise_mergeSort (le := fun a b => decide (drawOrder a b))
      (fun _ _ _ hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by simpa using le_total (toLex a : ℕ ×ₗ ℕ) (toLex b)) xs
    simpa only [decide_eq_true_eq] using hs
  have hy' : (ys.filter (fun k => decide (k ∈ u.leaves))).Pairwise drawOrder :=
    hy.filter _
  have huz : u.leaves.reverse.Pairwise (fun a b => a.1 < b.1) := by
    rwa [List.pairwise_reverse]
  have hu' : u.leaves.reverse.Pairwise drawOrder :=
    huz.imp (fun h => Prod.Lex.le_iff.mpr (Or.inl h))
  have hun : u.leaves.reverse.Nodup := huz.imp (fun h he => (Nat.ne_of_lt h) (congrArg Prod.fst he))
  have hyn : (ys.filter (fun k => decide (k ∈ u.leaves))).Nodup :=
    (hp.nodup_iff.mpr (List.nodup_dedup _)).filter _
  have hperm := (List.perm_ext_iff_of_nodup hyn hun).mpr (fun k => by
    rw [List.mem_filter, List.mem_reverse, decide_eq_true_eq, hp.mem_iff, List.mem_dedup]
    exact ⟨And.right, fun h => ⟨hcover h, h⟩⟩)
  exact List.Perm.eq_of_pairwise
    (fun _ _ a b hab hba => toLex.injective (le_antisymm hab hba)) hy' hu' hperm

private theorem sufficient (s t : BTerm ℕ) : Criterion s t → Preserved s t := by
  rintro ⟨u, v, hus, hvt, hu, hv, hc⟩ op hop μ
  let μ' : ℕ × ℕ → Ultrafilter ℕ := μ ∘ Prod.snd
  let c : ℕ × ℕ → ℕ := fun _ => 0
  let merged := (u.leaves ++ v.leaves).dedup
      |>.mergeSort (fun x y => decide (drawOrder x y))
  have hu' : u.leaves.Nodup :=
    hu.imp (fun h he => (Nat.ne_of_gt h) (congrArg Prod.fst he))
  have hv' : v.leaves.Nodup :=
    hv.imp (fun h he => (Nat.ne_of_gt h) (congrArg Prod.fst he))
  have hmu : merged.filter (fun k => decide (k ∈ u.leaves)) = u.leaves.reverse :=
    matching_draw_order u _ hu (fun _ hx => List.mem_append_left _ hx)
  have hmv : merged.filter (fun k => decide (k ∈ v.leaves)) = v.leaves.reverse :=
    matching_draw_order v _ hv (fun _ hx => List.mem_append_right _ hx)
  have hup := draw_project μ' (u.eval op) (u.eval op) c c merged u.leaves
    (eval_agree op u) (fun _ _ => rfl)
  have hvp := draw_project μ' (v.eval op) (v.eval op) c c merged v.leaves
    (eval_agree op v) (fun _ _ => rfl)
  have heu : draw μ' (u.eval op) c merged = u.eval (beta op) μ' :=
    hup.trans ((congrArg (draw μ' (u.eval op) c) hmu).trans (draw_eval op μ' u c hu'))
  have hev : draw μ' (v.eval op) c merged = v.eval (beta op) μ' :=
    hvp.trans ((congrArg (draw μ' (v.eval op) c) hmv).trans (draw_eval op μ' v c hv'))
  rw [← hus, ← hvt, eval_relabel, eval_relabel]
  change u.eval (beta op) μ' = v.eval (beta op) μ'
  rw [← heu, ← hev]
  exact congrArg (fun f => draw μ' f c merged) (funext (hc op hop))

open Set Filter

private def modFree {X : Type} (p : Ultrafilter X) : Prop :=
  ∀ s : Set X, s.Finite → s ∉ p

private theorem modPure_not_free {X : Type} (x : X) :
    ¬ modFree (pure x : Ultrafilter X) := by
  intro h
  exact h {x} (Set.finite_singleton x) (Ultrafilter.mem_pure.mpr (by simp))

private theorem modPure_of_not_free {X : Type} {p : Ultrafilter X}
    (h : ¬ modFree p) : ∃ x, p = pure x := by
  classical
  by_contra hn
  apply h
  intro s hs hm
  obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs hm
  exact hn ⟨x, hx⟩

private theorem modFree_map {X Y : Type} {p : Ultrafilter X} {g : X → Y}
    (hp : modFree p) (hg : Function.Injective g) : modFree (p.map g) := by
  intro s hs hm
  exact hp _ (hs.preimage hg.injOn) (Ultrafilter.mem_map.mp hm)

private def modSupport {X : Type} (f : X → ℤ) (i : Fin 4) (t : ℤ) : Set X :=
  {x | ∃ n : ℕ, f x = (2 : ℤ) ^ (4 * n + i.val) + t}

private theorem modPow_gap {a b : ℕ} (h : a < b) :
    (2 : ℤ) ^ a + 2 ^ a ≤ 2 ^ b := by
  rw [← two_mul, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) h

private theorem modSupport_finite {X : Type} (f : X → ℤ) (hf : Function.Injective f)
    {i j : Fin 4} {t u : ℤ} (h : i ≠ j ∨ t ≠ u) :
    (modSupport f i t ∩ modSupport f j u).Finite := by
  refine ((Set.finite_Icc (a := t) (b := 2 * |t - u| + t)).preimage hf.injOn).subset ?_
  intro x hx
  rcases hx with ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
  let a := 4 * n + i.val
  let b := 4 * m + j.val
  change f x = (2 : ℤ) ^ a + t at hn
  change f x = (2 : ℤ) ^ b + u at hm
  change t ≤ f x ∧ f x ≤ 2 * |t - u| + t
  have hp : (0 : ℤ) ≤ (2 : ℤ) ^ a := by positivity
  refine ⟨by omega, ?_⟩
  have habs : t - u ≤ |t - u| := le_abs_self _
  have habs' : -(t - u) ≤ |t - u| := neg_le_abs _
  rcases lt_trichotomy a b with hab | hab | hab
  · have hg := modPow_gap hab
    omega
  · have ht : t = u := by rw [hab] at hn; omega
    have hi : i = j := by
      apply Fin.ext
      dsimp [a, b] at hab
      have hi := i.isLt
      have hj := j.isLt
      omega
    exact (h.elim (fun h' => h' hi) (fun h' => h' ht)).elim
  · have hg := modPow_gap hab
    omega

private theorem modSupport_shift {X : Type} [Add X] (f : X → ℤ)
    (hadd : ∀ a b, f (a + b) = f a + f b) (i : Fin 4) (t : ℤ) (b : X) :
    (fun a => a + b) ⁻¹' modSupport f i t = modSupport f i (t - f b) := by
  ext a
  change (∃ n : ℕ, f (a + b) = (2 : ℤ) ^ (4 * n + i.val) + t) ↔
    (∃ n : ℕ, f a = (2 : ℤ) ^ (4 * n + i.val) + (t - f b))
  rw [hadd]
  exact exists_congr fun _ => by omega

private theorem modBeta_pure_right {X : Type} [Add X] (p : Ultrafilter X) (b : X) :
    beta (· + ·) p (pure b) = p.map (fun a => a + b) := by
  apply Ultrafilter.ext
  intro s
  rw [mem_beta, Ultrafilter.mem_pure, Ultrafilter.mem_map]
  rfl

private theorem modBeta_pure_left {X : Type} [AddCommSemigroup X]
    (p : Ultrafilter X) (b : X) :
    beta (· + ·) (pure b) p = p.map (fun a => a + b) := by
  apply Ultrafilter.ext
  intro s
  rw [mem_beta, Ultrafilter.mem_map]
  have hset : {a | {d | d + a ∈ s} ∈ (pure b : Ultrafilter X)} =
      (fun a => a + b) ⁻¹' s := by
    ext a
    simp [Ultrafilter.mem_pure, add_comm]
  rw [hset]

private def modTag {X : Type} (f : X → ℤ) (p : Ultrafilter X) (i : Fin 4) : Prop :=
  ∃ t, modSupport f i t ∈ p

private theorem modTag_unique {X : Type} (f : X → ℤ) (hf : Function.Injective f)
    {p : Ultrafilter X} (hp : modFree p) {i j : Fin 4}
    (hi : modTag f p i) (hj : modTag f p j) : i = j := by
  by_contra h
  obtain ⟨t, ht⟩ := hi
  obtain ⟨u, hu⟩ := hj
  exact hp _ (modSupport_finite f hf (Or.inl h)) (Filter.inter_mem ht hu)

private theorem modTag_shift {X : Type} [Add X] (f : X → ℤ)
    (hadd : ∀ a b, f (a + b) = f a + f b) (p : Ultrafilter X) (i : Fin 4) (b : X) :
    modTag f (p.map (fun a => a + b)) i ↔ modTag f p i := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t - f b, ?_⟩
    have hm := Ultrafilter.mem_map.mp ht
    rwa [modSupport_shift f hadd] at hm
  · rintro ⟨t, ht⟩
    refine ⟨t + f b, Ultrafilter.mem_map.mpr ?_⟩
    rwa [modSupport_shift f hadd, add_sub_cancel_right]

private theorem modTranslate_injective {X : Type} [Add X] (f : X → ℤ)
    (hf : Function.Injective f) (hadd : ∀ a b, f (a + b) = f a + f b) (b : X) :
    Function.Injective (fun a => a + b) := by
  intro x y h
  apply hf
  have hh := congrArg f h
  rw [hadd, hadd] at hh
  omega

private theorem modBeta_free {X : Type} [Add X] (f : X → ℤ)
    (hf : Function.Injective f) (hadd : ∀ a b, f (a + b) = f a + f b)
    {p q : Ultrafilter X} (hp : modFree p) : modFree (beta (· + ·) p q) := by
  intro s hs hm
  have hempty : {b | {a | a + b ∈ s} ∈ p} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hp _ (hs.preimage (modTranslate_injective f hf hadd b).injOn) hb
  have hq := (mem_beta (· + ·) p q s).mp hm
  rw [hempty] at hq
  exact (Filter.empty_notMem (f := (q : Filter X))) hq

private theorem modBeta_not_tag {X : Type} [Add X] (f : X → ℤ)
    (hf : Function.Injective f) (hadd : ∀ a b, f (a + b) = f a + f b)
    {p q : Ultrafilter X} (hp : modFree p) (hq : modFree q) (i : Fin 4) :
    ¬ modTag f (beta (· + ·) p q) i := by
  rintro ⟨t, ht⟩
  let S := {b | {a | a + b ∈ modSupport f i t} ∈ p}
  have hs : S.Subsingleton := by
    intro x hx y hy
    by_contra hne
    have hx' : modSupport f i (t - f x) ∈ p := by
      change (fun a => a + x) ⁻¹' modSupport f i t ∈ p at hx
      rwa [modSupport_shift f hadd] at hx
    have hy' : modSupport f i (t - f y) ∈ p := by
      change (fun a => a + y) ⁻¹' modSupport f i t ∈ p at hy
      rwa [modSupport_shift f hadd] at hy
    have htne : t - f x ≠ t - f y := by
      intro h
      apply hne
      apply hf
      omega
    exact hp _ (modSupport_finite f hf (Or.inr htne)) (Filter.inter_mem hx' hy')
  exact hq S hs.finite ((mem_beta (· + ·) p q (modSupport f i t)).mp ht)

private noncomputable def modColor {X : Type} (f : X → ℤ) (p : Ultrafilter X) :
    Fin 6 := by
  classical
  exact if modFree p then
    if modTag f p 0 then 2 else if modTag f p 1 then 3 else
      if modTag f p 2 then 4 else if modTag f p 3 then 5 else 0
    else 1

private def modColorMul (x y : Fin 6) : Fin 6 :=
  if x = 1 then y else if y = 1 then x else 0

private theorem modColor_mul {X : Type} [AddCommSemigroup X] (f : X → ℤ)
    (hf : Function.Injective f) (hadd : ∀ a b, f (a + b) = f a + f b)
    (p q : Ultrafilter X) :
    modColor f (beta (· + ·) p q) = modColorMul (modColor f p) (modColor f q) := by
  classical
  by_cases hp : modFree p
  · by_cases hq : modFree q
    · have h := modBeta_free f hf hadd (q := q) hp
      have hp' : modColor f p ≠ 1 := by
        simp only [modColor, if_pos hp]
        split_ifs <;> decide
      have hq' : modColor f q ≠ 1 := by
        simp only [modColor, if_pos hq]
        split_ifs <;> decide
      rw [modColorMul, if_neg hp', if_neg hq']
      simp [modColor, h, modBeta_not_tag f hf hadd hp hq]
    · obtain ⟨b, rfl⟩ := modPure_of_not_free hq
      have h := modFree_map hp (modTranslate_injective f hf hadd b)
      have hc : modColor f (p.map (fun a => a + b)) = modColor f p := by
        simp [modColor, h, hp, modTag_shift f hadd]
      rw [modBeta_pure_right, hc]
      simp [modColorMul, show modColor f (pure b) = 1 by simp [modColor, hq]]
  · obtain ⟨b, rfl⟩ := modPure_of_not_free hp
    rw [modColorMul, show modColor f (pure b) = 1 by simp [modColor, hp], if_pos rfl,
      modBeta_pure_left]
    by_cases hq : modFree q
    · have h := modFree_map hq (modTranslate_injective f hf hadd b)
      simp [modColor, h, hq, modTag_shift f hadd]
    · obtain ⟨a, rfl⟩ := modPure_of_not_free hq
      rw [Ultrafilter.map_pure]
      simp [modColor, modPure_not_free]

private theorem modColor_exists {X : Type} (f : X → ℤ)
    (hexp : ∀ n : ℕ, ∃ a, f a = (2 : ℤ) ^ n) (hf : Function.Injective f) (i : Fin 4) :
    ∃ p : Ultrafilter X, modColor f p = ⟨i.val + 2, by omega⟩ := by
  classical
  choose a ha using hexp
  let g : ℕ → X := fun n => a (4 * n + i.val)
  have hg : Function.Injective g := by
    intro n m h
    have he := congrArg f h
    change f (a (4 * n + i.val)) = f (a (4 * m + i.val)) at he
    rw [ha, ha] at he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hnm | hmn
    · exact (pow_lt_pow_right₀ (a := (2 : ℤ)) (by norm_num)
        (show 4 * n + i.val < 4 * m + i.val by omega)).ne he
    · exact (pow_lt_pow_right₀ (a := (2 : ℤ)) (by norm_num)
        (show 4 * m + i.val < 4 * n + i.val by omega)).ne he.symm
  have hh : modFree (hyperfilter ℕ) := fun _ hs => hs.notMem_hyperfilter
  let p := (hyperfilter ℕ).map g
  have hp : modFree p := modFree_map hh hg
  have hi : modTag f p i := by
    refine ⟨0, Ultrafilter.mem_map.mpr ?_⟩
    have hU : g ⁻¹' modSupport f i 0 = Set.univ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact ⟨n, by simp [g, ha]⟩
    rw [hU]
    exact Filter.univ_mem
  have hne (j : Fin 4) (h : i ≠ j) : ¬ modTag f p j :=
    fun hj => h (modTag_unique f hf hp hi hj)
  refine ⟨p, ?_⟩
  fin_cases i
  · change modColor f p = 2
    change modTag f p 0 at hi
    simp [modColor, hp, hi]
  · change modColor f p = 3
    change modTag f p 1 at hi
    simp [modColor, hp, hi, hne 0 (by decide)]
  · change modColor f p = 4
    change modTag f p 2 at hi
    simp [modColor, hp, hi, hne 0 (by decide), hne 1 (by decide)]
  · change modColor f p = 5
    change modTag f p 3 at hi
    simp [modColor, hp, hi, hne 0 (by decide), hne 1 (by decide), hne 2 (by decide)]

private def modA (x : Fin 6) : Fin 6 := ![0, 1, 2, 2, 4, 5] x
private def modB (x : Fin 6) : Fin 6 := ![0, 1, 2, 3, 2, 3] x
private def modC (x : Fin 6) : Fin 6 := ![0, 1, 2, 2, 4, 4] x

private def modCong {Y : Type} [Mul Y] (g : Y → Fin 6)
    (hg : ∀ x y, g (x * y) = modColorMul (g x) (g y)) : Con Y where
  r x y := g x = g y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  mul' := by intro w x y z h₁ h₂; rw [hg, hg, h₁, h₂]

private theorem modFromColor {Y : Type} [Mul Y] (g : Y → Fin 6)
    (hg : ∀ x y, g (x * y) = modColorMul (g x) (g y))
    (x₂ x₃ x₄ x₅ : Y) (h₂ : g x₂ = 2) (h₃ : g x₃ = 3)
    (h₄ : g x₄ = 4) (h₅ : g x₅ = 5) : ¬ IsModularLattice (Con Y) := by
  have ha : ∀ x y, modA (modColorMul x y) = modColorMul (modA x) (modA y) := by decide
  have hb : ∀ x y, modB (modColorMul x y) = modColorMul (modB x) (modB y) := by decide
  have hc : ∀ x y, modC (modColorMul x y) = modColorMul (modC x) (modC y) := by decide
  let A := modCong (modA ∘ g) (fun x y => by simp only [Function.comp_apply, hg, ha])
  let B := modCong (modB ∘ g) (fun x y => by simp only [Function.comp_apply, hg, hb])
  let C := modCong (modC ∘ g) (fun x y => by simp only [Function.comp_apply, hg, hc])
  have hAC' : ∀ x y, modA x = modA y → modC x = modC y := by decide
  have hAC : A ≤ C := fun {x y} h => hAC' (g x) (g y) h
  have hBC' : ∀ x y, modB x = modB y → modC x = modC y → modA x = modA y := by decide
  have hBC : B ⊓ C ≤ A := fun {x y} h => hBC' (g x) (g y) h.1 h.2
  have h₂₃ : A x₂ x₃ := by change modA (g x₂) = modA (g x₃); rw [h₂, h₃]; decide
  have h₂₄ : B x₂ x₄ := by change modB (g x₂) = modB (g x₄); rw [h₂, h₄]; decide
  have h₃₅ : B x₃ x₅ := by change modB (g x₃) = modB (g x₅); rw [h₃, h₅]; decide
  have h₄₅ : C x₄ x₅ := by change modC (g x₄) = modC (g x₅); rw [h₄, h₅]; decide
  have hnot : ¬ A x₄ x₅ := by change modA (g x₄) ≠ modA (g x₅); rw [h₄, h₅]; decide
  intro hmod
  have hjoin : (A ⊔ B) x₄ x₅ :=
    (A ⊔ B).trans ((A ⊔ B).symm ((le_sup_right : B ≤ A ⊔ B) h₂₄))
      ((A ⊔ B).trans ((le_sup_left : A ≤ A ⊔ B) h₂₃)
        ((le_sup_right : B ≤ A ⊔ B) h₃₅))
  have hw : ((A ⊔ B) ⊓ C) x₄ x₅ := ⟨hjoin, h₄₅⟩
  rw [@sup_inf_assoc_of_le _ _ hmod A B C hAC, sup_eq_left.mpr hBC] at hw
  exact hnot hw

private theorem beta_add_not_modular {X : Type} [AddCommSemigroup X]
    (f : X → ℤ) (hf : Function.Injective f)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hexp : ∀ n : ℕ, ∃ a, f a = (2 : ℤ) ^ n) :
    letI : Mul (Ultrafilter X) := ⟨beta (· + ·)⟩
    ¬ IsModularLattice (Con (Ultrafilter X)) := by
  let _ : Mul (Ultrafilter X) := ⟨beta (· + ·)⟩
  obtain ⟨x₂, h₂⟩ := modColor_exists f hexp hf 0
  obtain ⟨x₃, h₃⟩ := modColor_exists f hexp hf 1
  obtain ⟨x₄, h₄⟩ := modColor_exists f hexp hf 2
  obtain ⟨x₅, h₅⟩ := modColor_exists f hexp hf 3
  exact modFromColor (modColor f) (modColor_mul f hf hadd) x₂ x₃ x₄ x₅ h₂ h₃ h₄ h₅

private theorem beta_nat_not_modular :
    letI : Mul (Ultrafilter ℕ) := ⟨beta (· + ·)⟩
    ¬ IsModularLattice (Con (Ultrafilter ℕ)) :=
  beta_add_not_modular (fun n => (n : ℤ)) Int.ofNat_injective
    (fun _ _ => Int.natCast_add ..) (fun n => ⟨2 ^ n, by norm_cast⟩)

private theorem beta_int_not_modular :
    letI : Mul (Ultrafilter ℤ) := ⟨beta (· + ·)⟩
    ¬ IsModularLattice (Con (Ultrafilter ℤ)) :=
  beta_add_not_modular id Function.injective_id (fun _ _ => rfl) (fun n => ⟨2 ^ n, rfl⟩)

end OMA.S_mo_427135

open OMA.S_mo_427135 in
theorem OMA.solution : type_of% @OMA.S_mo_427135.main := by
  exact ⟨fun s t => ⟨necessary s t, sufficient s t⟩, beta_nat_not_modular, beta_int_not_modular⟩

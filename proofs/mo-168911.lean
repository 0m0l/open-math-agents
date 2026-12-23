import OMAStatements.S_mo_168911

/-!
# A well-order criterion for the poset of inner models
Source: https://mathoverflow.net/questions/168911/question-about-the-poset-of-inner-models
Credit: @Cameron-Lyons

Here is one answer for all countable orders, including realizations
by ill-founded models. It is a test on finite words and two countable
matrices of allowed pairs. It uses infinite parameters. There is no
assumption that checking for those parameters is decidable.

Number the sites of the two matrices by arbitrary bijections p,q.
For a square of side n label the first n primary sites by integers
in the boxes [0,b(i)]. Check each ordered pair against the primary
matrix. Also try every nonempty word v of length at most n with
letters at most n as a secondary labelling. Check the secondary
matrix and agreement of repeated input bits, both on the square
of side length(v). Whenever this succeeds, v must precede its
one-letter deletion in W. Then the answer is yes exactly when
there exist one well-order W of the finite words and one sequence
of finite bounds b such that every square admits a labelling.
There is no coherence requirement between different squares.

To produce the matrices expand the axioms as countable Boolean
tests. In a formula context the parameters follow the displayed
free variables. Out-of-range atoms stand for false, so allowing
all context lengths gives precisely the usual schemes. Every
formula and parameter list occurs by all_schemes. Choice is the
selector axiom for pairwise disjoint families of nonempty sets,
and ordinals are transitive sets of transitive sets by Foundation.
All quantifiers in model are restricted to its domain. The test
for containing the ordinals uses the whole ambient structure.

The first matrix enforces a list of distinct inner models with
the prescribed order. Distinctness follows from antisymmetry.
The second attempts to add an inner model different from every
listed one. Zeros stand for true. Positive labels allow a failed
countable conjunction to point at an explicit false conjunct.
Thus all compatibility checks use just pairs. A successful infinite
second labelling would descend in W forever. Conversely, when none
exists the surviving finite words can be ranked. The bounds b
make Rado selection applicable to the finite primary labellings.
Lean proves this exact characterization below.

A more structural consequence is worth recording. If the desired
order has no infinite ascending chain, it must be a complete lattice.
Use the suborder of models L[A] for sets of ordinals A. It contains
the least model and is closed under joins of pairs by coding both
sets in one. It separates noninclusions because every set in an
inner model of ZFC is coded there by a set of ordinals. L[A] has
the same levels in the two models when A is in the inner one.
This uses the standard absolute recursion for the relativized L
hierarchy, or the upward absolute certificates for its levels
and their uniqueness. It needs no external induction over the
possibly ill-founded ordinals. See basis_under_acc for the
formal order argument from these facts.

In particular, assuming a countable transitive model of ZFC exists,
a countably infinite, countably categorical poset of finite height
occurs iff it is a bounded lattice. To see sufficiency, every finite
part of its theory has a countable model inside the constructible
universe of that transitive model, by arithmetic absoluteness of
consistency for a finite theory and completeness. Include the
bounded lattice and height axioms. Compactness gives a countable
model of ZFC + V=L with an internal lattice satisfying every
standard sentence of the given order's theory. Force there to
realize it as the degrees of constructibility of sets of ordinals.
Use the dual lattice in F. Dorais, Souslin Trees and Degrees of
Constructibility, Theorem 1.1.7, since a bounded lattice of finite
height and its dual are complete and algebraic. A generic exists
externally by countability. The degree order has the standard
finite height bound so every inner model is principal by the same
basis argument. Countable categoricity identifies its order.
This corollary uses external set theory and is separate from the
general finite tests, which use no forcing results.

Reference: https://pi.math.cornell.edu/~dorais/docs/thesis.pdf
-/

namespace OMA.S_mo_168911

open Set Function
open scoped Classical

noncomputable section

/-! ## Truth and substitution -/

section

variable {A B : Type}

lemma enumerate_sites (A : Type) [Countable A] : Nonempty (ℕ ≃ Site A) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Site A)
  exact Function.Embedding.antisymm ⟨fun i => Sum.inr [i], by
    intro i j h
    simpa using h⟩ ⟨f, hf⟩

lemma all_schemes : Surjective schemes :=
  Classical.choose_spec (exists_surjective_nat (Formula × List ℕ))

@[simp] lemma eval_both (v : A → Prop) (a b : Test A) :
    eval v (both a b) ↔ eval v a ∧ eval v b := by
  simp only [both, eval]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨ha,hb⟩ i
    split
    · exact ha
    · exact hb

@[simp] lemma eval_implies (v : A → Prop) (a b : Test A) :
    eval v (impliesT a b) ↔ (eval v a → eval v b) := by
  simp only [impliesT, eval, eval_both]
  tauto

@[simp] lemma eval_equiv (v : A → Prop) (a b : Test A) :
    eval v (equivT a b) ↔ (eval v a ↔ eval v b) := by
  simp only [equivT, eval_both, eval_implies, iff_iff_implies_and_implies]

lemma substitution (v : B → Prop) (f : A → Test B) (e : Test A) :
    eval v (substTest f e) ↔ eval (fun a => eval v (f a)) e := by
  induction e with
  | atom a => rfl
  | lit p => rfl
  | neg e ih => exact not_congr ih
  | all e ih => exact forall_congr' ih

lemma instance_iff (v : A → Prop) (E : ℕ → ℕ → Test A) (D : ℕ → Test A) (t : Sentence) :
    eval v (instanceT E D t) ↔
      eval (valuation (fun i j => eval v (E i j)) {i | eval v (D i)}) t := by
  unfold instanceT
  rw [substitution]
  have eq : (fun a : Symbol => eval v (Sum.elim (fun x => E x.1 x.2) D a)) =
      valuation (fun i j => eval v (E i j)) {i | eval v (D i)} := by
    funext a
    cases a <;> rfl
  rw [eq]

lemma eval_inner (v : A → Prop) (E : ℕ → ℕ → Test A) (D : ℕ → Test A) :
    eval v (innerT E D) ↔ inner (fun i j => eval v (E i j)) {i | eval v (D i)} := by
  simp only [innerT, eval_both, instance_iff, eval, eval_implies, inner, model, internalOrdinal,
    Set.mem_ofPred_eq, Set.ofPred_true]

end

/-! ## A model and its proposed list of inner models -/

def edges (v : Bits → Prop) : Relation := fun i j => v (.inl (i,j))
def rows (v : Bits → Prop) (i : ℕ) : Set ℕ := {k | v (.inr (i,k))}

lemma eval_required (v : Bits → Prop) (P : Relation) :
    eval v (required P) ↔ model (edges v) univ ∧ (∀ i, inner (edges v) (rows v i)) ∧
      ∀ i j, P i j ↔ rows v i ⊆ rows v j := by
  simp only [required, eval_both, eval_inner, instance_iff, eval, eval_implies, eval_equiv,
    edgeT, rowT, rows, model, Set.ofPred_true, Set.subset_def, Set.mem_ofPred_eq]
  rfl

def extendBits (v : Bits → Prop) (D : Set ℕ) : More → Prop := Sum.elim v fun i => i ∈ D

lemma eval_extra (v : Bits → Prop) (D : Set ℕ) :
    eval (extendBits v D) extra ↔ inner (edges v) D ∧ ∀ i, D ≠ rows v i := by
  simp only [extra, eval_both, eval_inner, eval, extendBits, Sum.elim_inl, Sum.elim_inr,
    eval_equiv, rows, Set.ext_iff, ne_eq, Set.mem_ofPred_eq, Set.ofPred_mem_eq]
  rfl

lemma semantic (P : Relation) : occurs P ↔
    ∃ v : Bits → Prop, eval v (required P) ∧ ∀ D, ¬ eval (extendBits v D) extra := by
  constructor
  · rintro ⟨E, he, S, hs, hp, hd⟩
    let v : Bits → Prop := Sum.elim (fun a => E a.1 a.2) (fun a => a.2 ∈ S a.1)
    refine ⟨v, (eval_required v P).mpr ⟨he, hs, hp⟩, fun D ht => ?_⟩
    obtain ⟨hi, hne⟩ := (eval_extra v D).mp ht
    obtain ⟨i, heq⟩ := hd D hi
    exact hne i heq
  · rintro ⟨v, h, hd⟩
    obtain ⟨he, hs, hp⟩ := (eval_required v P).mp h
    refine ⟨edges v, he, rows v, hs, hp, fun D hD => ?_⟩
    by_contra! bad
    exact hd D ((eval_extra v D).mpr ⟨hD, bad⟩)

/-! ## Soundness of the pair constraints -/

section

variable {A : Type}

def proper (e : Test A) (x : Site A → ℕ) :=
  ∀ a b, pairOK e a (x a) b (x b)

def inputs (x : Site A → ℕ) (a : A) := x (.inl a) = 0

lemma node_truth (e : Test A) (x : Site A → ℕ) (hx : proper e x) (u : Test A)
    (s : List ℕ) (hs : node e s = u) :
    x (.inr s) = 0 ↔ eval (inputs x) u := by
  have rule (b : Site A) : ruleAt s (x (.inr s)) b (x b) (node e s) :=
    (hx (.inr s) b).2
  induction u generalizing s with
  | lit p =>
    have h := rule (.inr s)
    rw [hs] at h
    exact h
  | atom a =>
    have h := rule (.inl a)
    rw [hs] at h
    exact h rfl
  | neg t ih =>
    have h := rule (.inr (0 :: s))
    rw [hs, ruleAt] at h
    exact (h rfl).trans (not_congr (ih (0 :: s) (by simp [node, hs, child]) (fun b => (hx (.inr (0 :: s)) b).2)))
  | all f ih =>
    have hh (i : ℕ) : x (.inr (i :: s)) = 0 ↔ eval (inputs x) (f i) :=
      ih i (i :: s) (by simp [node, hs, child]) (fun b => (hx (.inr (i :: s)) b).2)
    cases hk : x (.inr s) with
    | zero =>
      refine iff_of_true rfl (fun i => (hh i).mp ?_)
      have h := rule (.inr (i :: s))
      rw [hs, hk] at h
      exact h rfl
    | succ n =>
      refine iff_of_false (Nat.succ_ne_zero n) ?_
      intro htrue
      have h := rule (.inr (n :: s))
      rw [hs, hk] at h
      exact h rfl ((hh n).mpr (htrue n))

lemma sound (e : Test A) (x : Site A → ℕ) (hx : proper e x) : eval (inputs x) e :=
  (node_truth e x hx e [] rfl).mp ((hx (.inr []) (.inr [])).1 rfl)

end

/-! ## Choosing labels from truth values -/

section

variable {A : Type}

def label (v : A → Prop) (e : Test A) : ℕ :=
  match e with
  | .all f => if h : ∃ i, ¬ eval v (f i) then Nat.find h + 1 else 0
  | _ => if eval v e then 0 else 1

lemma label_true (v : A → Prop) (e : Test A) : label v e = 0 ↔ eval v e := by
  cases e with
  | all f =>
    simp only [label, eval]
    split
    · rename_i h
      exact iff_of_false (Nat.succ_ne_zero _) (not_forall.mpr h)
    · rename_i h
      exact iff_of_true rfl (not_not.mp (mt not_forall.mp h))
  | _ => simp [label]

lemma label_witness (v : A → Prop) {f : ℕ → Test A} {n : ℕ}
    (h : label v (.all f) = n+1) : ¬ eval v (f n) := by
  simp only [label] at h
  split at h
  · rename_i hf
    rw [← Nat.succ.inj h]
    exact Nat.find_spec hf
  · exact False.elim (Nat.succ_ne_zero _ h.symm)

def drawing (v : A → Prop) (e : Test A) : Site A → ℕ :=
  Sum.elim (fun a => if v a then 0 else 1) (fun s => label v (node e s))

@[simp] lemma drawing_bits (v : A → Prop) (e : Test A) : inputs (drawing v e) = v := by
  funext a
  simp [inputs, drawing]

lemma complete (v : A → Prop) (e : Test A) (he : eval v e) : proper e (drawing v e) := by
  rintro (a | s) b
  · trivial
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact (label_true v e).mpr he
  change ruleAt s (label v (node e s)) b (drawing v e b) (node e s)
  cases hu : node e s with
  | lit p => exact label_true v (.lit p)
  | atom a =>
    intro hb
    subst b
    exact (label_true v (.atom a)).trans (by simp [eval, drawing])
  | neg u =>
    intro hb
    subst b
    exact (label_true v (.neg u)).trans (by simp [eval, drawing, node, hu, child, label_true])
  | all f =>
    cases hk : label v (.all f) with
    | zero =>
      have htrue := (label_true v (.all f)).mp hk
      rcases b with a | (_ | ⟨i, t⟩)
      · trivial
      · trivial
      · intro ht
        subst t
        change label v (node e (i :: s)) = 0
        rw [label_true, node, hu, child]
        exact htrue i
    | succ n =>
      intro hb
      subst b
      change label v (node e (n :: s)) ≠ 0
      rw [node, hu, child]
      exact mt (label_true v (f n)).mp (label_witness v hk)

end

/-! ## Agreement on the ambient relation and all listed domains -/

def together (x : Site Bits → ℕ) (y : Site More → ℕ) :=
  ∀ a b, shared a b → y a = x b

def aligned (p : Primary) (q : Secondary) (x y : ℕ → ℕ) :=
  ∀ i j, pairOK extra (q i) (y i) (q j) (y j) ∧
    (shared (q i) (p j) → y i = x j)

lemma together_inputs {x : Site Bits → ℕ} {y : Site More → ℕ} (h : together x y) :
    inputs y = extendBits (inputs x) {i | y (.inl (.inr i)) = 0} := by
  funext a
  rcases a with a | i
  · change (y (.inl (.inl a)) = 0) = (x (.inl a) = 0)
    rw [h _ _ (show shared (.inl (.inl a)) (.inl a) from rfl)]
  · rfl

lemma repaint {A : Type} {e : Test A} {x y : Site A → ℕ} (hx : proper e x)
    (haux : ∀ s, y (.inr s) = x (.inr s)) (hb : inputs y = inputs x) : proper e y := by
  rintro (a | s) b
  · trivial
  simp only [pairOK, haux]
  refine ⟨(hx (.inr s) b).1, ?_⟩
  rcases b with a | t
  · have hr := (hx (.inr s) (.inl a)).2
    cases hu : node e s with
    | lit p => rw [hu] at hr; exact hr
    | atom i =>
      rw [hu, ruleAt] at hr
      intro he
      exact (hr he).trans (show inputs x a ↔ inputs y a by rw [hb])
    | neg u => intro he; cases he
    | all f =>
      cases hk : x (.inr s) with
      | zero => trivial
      | succ n => intro he; cases he
  · rw [haux]
    exact (hx (.inr s) (.inr t)).2

lemma other_iff (x : Site Bits → ℕ) :
    (∃ y, proper extra y ∧ together x y) ↔ ∃ D, eval (extendBits (inputs x) D) extra := by
  constructor
  · rintro ⟨y, hy, ht⟩
    exact ⟨_, (together_inputs ht) ▸ sound extra y hy⟩
  · rintro ⟨D, hD⟩
    let v := extendBits (inputs x) D
    let old := drawing v extra
    let y : Site More → ℕ := fun a => match a with
      | .inl (.inl b) => x (.inl b)
      | _ => old a
    refine ⟨y, repaint (complete v extra hD) (fun _ => rfl) ?_, ?_⟩
    · rw [drawing_bits]
      funext a
      rcases a with a | i
      · rfl
      · exact congrFun (drawing_bits v extra) (.inr i)
    · rintro ((a | i) | s) (b | t) h <;> try cases h
      rfl

/-! ## Number the two matrices -/

lemma first_graph (P : Relation) : occurs P ↔
    ∃ x, proper (required P) x ∧ ¬ ∃ y, proper extra y ∧ together x y := by
  rw [semantic]
  constructor
  · rintro ⟨v, he, hd⟩
    refine ⟨drawing v (required P), complete v _ he, ?_⟩
    rw [other_iff, drawing_bits, not_exists]
    exact hd
  · rintro ⟨x, hx, hn⟩
    rw [other_iff, not_exists] at hn
    exact ⟨_, sound _ x hx, hn⟩

def baseOK (P : Relation) (p : Primary) (x : ℕ → ℕ) :=
  ∀ i j, pairOK (required P) (p i) (x i) (p j) (x j)

lemma numbered (P : Relation) (p : Primary) (q : Secondary) : occurs P ↔
    ∃ x, baseOK P p x ∧ ¬ ∃ y, aligned p q x y := by
  rw [first_graph]
  constructor
  · rintro ⟨x, hx, hn⟩
    refine ⟨fun i => x (p i), fun i j => hx (p i) (p j), ?_⟩
    rintro ⟨y, hy⟩
    apply hn
    refine ⟨fun a => y (q.symm a), ?_, ?_⟩
    · intro a b
      simpa using (hy (q.symm a) (q.symm b)).1
    · intro a b
      simpa using (hy (q.symm a) (p.symm b)).2
  · rintro ⟨x, hx, hn⟩
    refine ⟨fun a => x (p.symm a), ?_, ?_⟩
    · intro a b
      simpa using hx (p.symm a) (p.symm b)
    · rintro ⟨y, hy, ht⟩
      apply hn
      refine ⟨fun i => y (q i), fun i j => ⟨hy (q i) (q j), ?_⟩⟩
      simpa using ht (q i) (p j)

/-! ## A well-order excludes any additional inner model -/

section

variable {p : Primary} {q : Secondary} {x : ℕ → ℕ}

def longer (p : Primary) (q : Secondary) (x : ℕ → ℕ) (v u : List ℕ) :=
  (∃ i : ℕ, v = u ++ [i]) ∧ clear p q x v

lemma from_chain (f : ℕ → List ℕ) (hf : ∀ n, longer p q x (f (n+1)) (f n)) :
    ∃ y, aligned p q x y := by
  have pref (i j : ℕ) (h : i ≤ j) : List.IsPrefix (f i) (f j) := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨[], by simp⟩
    | succ j _ ih =>
      obtain ⟨a, ha⟩ := (hf j).1
      rw [ha]
      exact ih.trans (List.prefix_append _ _)
  have hlen (i : ℕ) : i ≤ (f i).length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨a, ha⟩ := (hf i).1
      rw [ha]
      simpa using ih
  let y := fun i : ℕ => (f (i+1))[i]'(hlen (i+1))
  have agree (i n : ℕ) (h : i < n) :
      y i = (f n)[i]'(h.trans_le (hlen n)) := (pref (i+1) n h).getElem (hlen (i+1))
  refine ⟨y, fun i j => ?_⟩
  have hi := Nat.lt_succ_of_le (le_max_left i j)
  have hj := Nat.lt_succ_of_le (le_max_right i j)
  have h := (hf (max i j)).2 i j (hi.trans_le (hlen _)) (hj.trans_le (hlen _))
  rw [← agree i _ hi, ← agree j _ hj] at h
  exact h

lemma ranked (p : Primary) (q : Secondary) (x : ℕ → ℕ) :
    (¬ ∃ y, aligned p q x y) ↔
      ∃ W, IsWellOrder (List ℕ) W ∧ longer p q x ≤ W := by
  constructor
  · intro hn
    have hwf : WellFounded (longer p q x) :=
      wellFounded_iff_isEmpty_descending_chain.mpr
        ⟨fun f => hn (from_chain f.val f.property)⟩
    let _ : IsWellFounded (List ℕ) (longer p q x) := ⟨hwf⟩
    obtain ⟨W, he, hw⟩ := IsWellFounded.exists_well_order_ge (longer p q x)
    exact ⟨W, hw, he⟩
  · rintro ⟨W, hw, he⟩ ⟨y, hy⟩
    let f := fun n : ℕ => List.ofFn fun i : Fin n => y i
    apply (wellFounded_iff_isEmpty_descending_chain.mp hw.wf).false
    refine ⟨f, fun n => he _ _ ⟨⟨y n, ?_⟩, ?_⟩⟩
    · unfold f
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    · intro i j hi hj
      simpa only [f, List.getElem_ofFn] using hy i j

end

/-! ## Removing the need for coherent choices between finite squares -/

section

lemma compact_labels (b : ℕ → ℕ) (F : ℕ → (ℕ → ℕ) → Prop)
    (hf : ∀ n, ∃ f : Fin n → ℕ, (∀ i, f i ≤ b i) ∧ F n (pad f)) :
    ∃ x : ℕ → ℕ, ∀ k, ∃ n ≥ k, ∃ y, F n y ∧ ∀ i < k, x i = y i := by
  choose f fb hF using hf
  have hpad (n i : ℕ) : pad (f n) i < b i + 1 := by
    apply Nat.lt_succ_of_le
    unfold pad
    split
    · rename_i h
      exact fb n ⟨i, h⟩
    · exact Nat.zero_le _
  let w := fun s : Finset ℕ => s.sup id + 1
  let g (s : Finset ℕ) (i : ℕ) : Fin (b i + 1) := ⟨pad (f (w s)) i, hpad _ _⟩
  obtain ⟨u, hu⟩ := Finset.rado_selection (β := fun i => Fin (b i + 1)) g
  refine ⟨fun i => (u i).val, fun k => ?_⟩
  obtain ⟨s, hs, he⟩ := hu (Finset.range (k+1))
  have hle : k ≤ s.sup id :=
    Finset.le_sup (f := id) (hs (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  refine ⟨w s, hle.trans (Nat.le_succ _), _, hF (w s), fun i hi => ?_⟩
  exact congrArg Fin.val (he i (Finset.mem_range.mpr (hi.trans (Nat.lt_succ_self k))))

variable {p : Primary} {q : Secondary} {x y : ℕ → ℕ} {s : List ℕ}

lemma clear_agree (h : clear p q x s) (he : ∀ i < s.length, x i = y i) :
    clear p q y s := by
  intro i j hi hj
  rw [← he j hj]
  exact h i j hi hj

lemma local_test (P : Relation) (p : Primary) (q : Secondary) (W : List ℕ → List ℕ → Prop) :
    (∃ x, baseOK P p x ∧ longer p q x ≤ W) ↔
      ∃ b, ∀ n, checkBox P p q W b n := by
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨x, fun n => ⟨fun i => x i, fun _ => le_rfl, fun i j => hx _ _, ?_⟩⟩
    intro s m hlen _ hc
    apply hw _ _ ⟨⟨m, rfl⟩, ?_⟩
    exact clear_agree hc fun i hi => by simp only [pad, dif_pos (hi.trans_le hlen)]
  · rintro ⟨b, h⟩
    let F (n : ℕ) (x : ℕ → ℕ) :=
      (∀ i j, i < n → j < n → pairOK (required P) (p i) (x i) (p j) (x j)) ∧
      (∀ s : List ℕ, ∀ m, (s ++ [m]).length ≤ n → (∀ i ∈ s ++ [m], i ≤ n) →
        clear p q x (s ++ [m]) → W (s ++ [m]) s)
    have hF : ∀ n, ∃ f : Fin n → ℕ, (∀ i, f i ≤ b i) ∧ F n (pad f) := by
      intro n
      obtain ⟨f, hf, ha, hr⟩ := h n
      refine ⟨f, hf, ?_, hr⟩
      intro i j hi hj
      simp only [pad, dif_pos hi, dif_pos hj]
      exact ha ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨x, hx⟩ := compact_labels b F hF
    refine ⟨x, ?_, ?_⟩
    · intro i j
      obtain ⟨n, hn, y, hy, he⟩ := hx (max i j + 1)
      have hi := Nat.lt_succ_of_le (le_max_left i j)
      have hj := Nat.lt_succ_of_le (le_max_right i j)
      rw [he i hi, he j hj]
      exact hy.1 _ _ (hi.trans_le hn) (hj.trans_le hn)
    · rintro t s ⟨⟨m, rfl⟩, hc⟩
      let k := max (s ++ [m]).length ((s ++ [m]).toFinset.sup id)
      obtain ⟨n, hn, y, hy, he⟩ := hx k
      have hlen : (s ++ [m]).length ≤ k := le_max_left _ _
      refine hy.2 s m (hlen.trans hn) (fun i hi => ?_) (clear_agree hc ?_)
      · have hs := Finset.le_sup (f := id) (List.mem_toFinset.mpr hi)
        exact hs.trans ((le_max_right _ _).trans hn)
      · exact fun i hi => he i (hi.trans_le hlen)

end

/-! ## Order lemma for the structural consequence -/

lemma basis_under_acc {A : Type} [PartialOrder A] (D : Set A)
    (bot : ∃ d ∈ D, ∀ a, d ≤ a)
    (join : ∀ d ∈ D, ∀ e ∈ D, ∃ f ∈ D, IsLUB ({d, e} : Set A) f)
    (separate : ∀ a b : A, (∀ d ∈ D, d ≤ a → d ≤ b) → a ≤ b)
    (acc : WellFounded ((· > ·) : A → A → Prop)) :
    D = univ ∧ (∀ S : Set A, ∃ a, IsGLB S a) ∧ (∀ S : Set A, ∃ a, IsLUB S a) := by
  have meet (S : Set A) : ∃ a ∈ D, IsGLB S a := by
    obtain ⟨d, hd, hbot⟩ := bot
    have hne : (D ∩ lowerBounds S).Nonempty := ⟨d, hd, fun {b} _ => hbot b⟩
    obtain ⟨m, hm, hmax⟩ := acc.has_min _ hne
    refine ⟨m, hm.1, hm.2, ?_⟩
    intro a ha
    refine separate a m (fun e he hea => ?_)
    obtain ⟨f, hf, hsup⟩ := join m hm.1 e he
    have hl : f ∈ lowerBounds S := by
      intro b hb
      apply hsup.2
      rintro u (rfl | hu)
      · exact hm.2 hb
      · obtain rfl : u = e := hu
        exact hea.trans (ha hb)
    have hmf := hsup.1 (show m ∈ ({m, e} : Set A) by simp)
    have hfm : f ≤ m := by
      by_contra h
      exact hmax f ⟨hf, hl⟩ (lt_of_le_not_ge hmf h)
    exact (hsup.1 (show e ∈ ({m, e} : Set A) by simp)).trans hfm
  refine ⟨?_, fun S => ?_, fun S => ?_⟩
  · apply Set.eq_univ_of_forall
    intro a
    obtain ⟨d, hd, hglb⟩ := meet {a}
    have hda := hglb.1 (show a ∈ ({a} : Set A) by simp)
    have had : a ≤ d := hglb.2 (by simp [lowerBounds])
    exact le_antisymm hda had ▸ hd
  · obtain ⟨a, _, ha⟩ := meet S
    exact ⟨a, ha⟩
  · obtain ⟨a, _, ha⟩ := meet (upperBounds S)
    refine ⟨a, ?_, ha.1⟩
    intro b hb
    exact ha.2 (fun _ hu => hu hb)

end

end OMA.S_mo_168911

open OMA.S_mo_168911

theorem OMA.solution : type_of% @OMA.S_mo_168911.main := by
  intro P _
  refine ⟨⟨enumerate_sites Bits, enumerate_sites More⟩, fun p q => ?_⟩
  rw [numbered P p q]
  constructor
  · rintro ⟨x, hx, hn⟩
    obtain ⟨W, hw, he⟩ := (ranked p q x).mp hn
    exact ⟨W, hw, (local_test P p q W).mp ⟨x, hx, he⟩⟩
  · rintro ⟨W, hw, h⟩
    obtain ⟨x, hx, he⟩ := (local_test P p q W).mpr h
    exact ⟨x, hx, (ranked p q x).mpr ⟨W, hw, he⟩⟩

import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R3
import Mathlib

-- Credit: @longvvy

open Finset OMA.S_opg_strong_5_cycle_double_cover_conjecture

namespace CircuitCover

private abbrev F := ZMod 2

/-!
Split the two binary circulations into pieces, one per component outside C,
closing each piece on C. We can rotate the three nonzero Klein labels on
each piece independently. We want the edges of C with label (1,1) to extend
to an even set. The parity obstructions on the components are sums of
pairwise interactions. A forest cancellation argument makes them all zero
simultaneously. The last circulation chooses between complementary
four-bit patterns in the double cover.
-/

private lemma bit (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma twice {M : Type} [AddCommMonoid M] [Module F M] (x : M) : x + x = 0 := by
  have h : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero _
  simpa only [add_smul, one_smul, zero_smul] using congrArg (fun a : F => a • x) h

section Parity

variable {I : Type} [DecidableEq I]

private def pin (i : I) : I → F := fun j => if j = i then 1 else 0
private def dir (e : I × I) := pin e.1 + pin e.2
private def touches (e : I × I) (i : I) := e.1 = i ∨ e.2 = i

/-- Every edge has a cut separating just its two endpoints among all the edges. -/
private def Forest (t : Finset (I × I)) : Prop :=
  ∀ e ∈ t, ∃ p : I → F, p e.1 ≠ p e.2 ∧ ∀ f ∈ t, f ≠ e → p f.1 = p f.2

private lemma leaf (t : Finset (I × I)) (ht : Forest t) (hne : t.Nonempty) (r : I) :
    ∃ i, i ≠ r ∧ ∃ e ∈ t, touches e i ∧ ∀ f ∈ t, touches f i → f = e := by
  induction t using Finset.strongInductionOn generalizing r with
  | _ t ih =>
    obtain ⟨e, he⟩ := hne
    obtain ⟨p, hp, hcut⟩ := ht e he
    obtain ⟨a, ha, hap, only⟩ :
        ∃ a, touches e a ∧ p a ≠ p r ∧ ∀ i, touches e i → p i ≠ p r → i = a := by
      have two : ∀ x y z : F, x ≠ y → x ≠ z → y = z := by decide
      by_cases h : p e.1 = p r
      · refine ⟨e.2, Or.inr rfl, by rw [← h]; exact hp.symm, ?_⟩
        rintro i (h'|h') hi
        · exact (hi (h' ▸ h)).elim
        · exact h'.symm
      · refine ⟨e.1, Or.inl rfl, h, ?_⟩
        rintro i (h'|h') hi
        · exact h'.symm
        · exact (hi (h' ▸ two _ _ _ hp h)).elim
    let s := t.filter fun f => f ≠ e ∧ p f.1 ≠ p r
    have sub : s ⊆ t := filter_subset _ _
    have face (f) (hf : f ∈ t) (hne : f ≠ e) (i) (hi : touches f i) :
        f ∈ s ↔ p i ≠ p r := by
      have h : p f.1 = p i := hi.elim (fun h => congrArg p h)
        (fun h => (hcut f hf hne).trans (congrArg p h))
      simp [s, hf, hne, h]
    by_cases hs : s.Nonempty
    · have lt : s ⊂ t := ⟨sub, fun h => by simpa [s] using h he⟩
      have fs : Forest s := by
        intro f hf
        obtain ⟨q,hq,h⟩ := ht f (sub hf)
        exact ⟨q,hq,fun g hg => h g (sub hg)⟩
      obtain ⟨i,hia,f,hf,hfi,uniq⟩ := ih s lt fs hs a
      have hi := (face f (sub hf) (mem_filter.mp hf).2.1 i hfi).mp hf
      refine ⟨i, fun h => hi (congrArg p h), f, sub hf, hfi, ?_⟩
      intro g hg hgi
      by_cases h : g = e
      · subst g
        exact (hia (only i hgi hi)).elim
      exact uniq g ((face g hg h i hgi).mpr hi) hgi
    · refine ⟨a, fun h => hap (congrArg p h), e, he, ha, ?_⟩
      intro f hf hfa
      by_contra h
      exact hs ⟨f, (face f hf h a hfa).mpr hap⟩

private def Flat (t : Finset (I × I)) (g : (I → F) → F) :=
  ∀ e ∈ t, ∀ x, g (x + dir e) = g x

private lemma grow {t : Finset (I × I)} {g : (I → F) → F} (ht : Forest t)
    (hg : Flat t g) {e : I × I} (h : ∃ x, g (x + dir e) ≠ g x) :
    Forest (insert e t) := by
  obtain ⟨x,hx⟩ := h
  let p (i : I) := g (x + pin e.1 + pin i)
  have hp : p e.1 ≠ p e.2 := by
    simpa only [p, add_assoc, twice, add_zero, dir] using hx.symm
  have ht' (f) (hf : f ∈ t) : p f.1 = p f.2 := by
    have eq := hg f hf (x + pin e.1 + pin f.1)
    rw [dir, ← add_assoc, add_assoc _ (pin f.1) (pin f.1), twice, add_zero] at eq
    exact eq.symm
  intro f hf
  rcases mem_insert.mp hf with rfl|hf
  · exact ⟨p,hp,fun u hu hne => ht' u ((mem_insert.mp hu).resolve_left hne)⟩
  obtain ⟨q,hq,hq'⟩ := ht f hf
  let a := q e.1 + q e.2
  have h1 : a + p e.1 * a = p e.2 * a := by
    have aux : ∀ x y a : F, x ≠ y → a + x*a = y*a := by decide
    exact aux _ _ _ hp
  refine ⟨fun i => q i + p i * a, by simp [ht' f hf, hq], ?_⟩
  intro u hu hne
  rcases mem_insert.mp hu with rfl|hu
  · dsimp only
    rw [← h1, ← add_assoc, show q u.2 + a = q u.1 from by
      unfold a
      rw [add_left_comm, twice, add_zero]]
  · dsimp only
    rw [hq' u hu hne, ht' u hu]

variable [Fintype I]

private abbrev Table (I : Type) := I × I → Fin 3 → Fin 3 → F

private def Centered (b : Table I) :=
  ∀ e, (∀ a, ∑ c, b e a c = 0) ∧ (∀ c, ∑ a, b e a c = 0)

private def term (b : Table I) (x : I → Fin 3) (e : I × I) := b e (x e.1) (x e.2)

private lemma cancel_leaf (b : Table I) (hb : Centered b)
    (t : Finset (I × I)) (ht : Forest t) (hne : t.Nonempty) :
    (∑ x : I → Fin 3, ∏ e ∈ t, term b x e) = 0 := by
  let d := hne.choose
  obtain ⟨i,_,e,he,hi,hu⟩ := leaf t ht hne d.1
  obtain ⟨p,hp,_⟩ := ht e he
  have ne : e.1 ≠ e.2 := fun h => hp (congrArg p h)
  let split := Equiv.piSplitAt i (fun _ => Fin 3)
  rw [← split.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro y _
  let x (a : Fin 3) := split.symm (a,y)
  have same (a : Fin 3) (j : I) (h : j ≠ i) : x a j = x 0 j := by
    simp [x,split,Equiv.piSplitAt_symm_apply,h]
  have at_i (a : Fin 3) : x a i = a := by simp [x,split,Equiv.piSplitAt_symm_apply]
  have rest (a : Fin 3) : (∏ f ∈ t.erase e, term b (x a) f) =
      ∏ f ∈ t.erase e, term b (x 0) f := by
    apply prod_congr rfl
    intro f hf
    obtain ⟨hfe,hft⟩ := mem_erase.mp hf
    have h : ¬ touches f i := fun u => hfe (hu f hft u)
    unfold term
    rw [same a f.1 (fun k => h (.inl k)), same a f.2 (fun k => h (.inr k))]
  change (∑ a, ∏ f ∈ t, term b (x a) f) = 0
  simp_rw [← prod_erase_mul _ _ he, rest]
  rw [← mul_sum]
  suffices (∑ a, term b (x a) e) = 0 by rw [this, mul_zero]
  rcases hi with h|h
  · have h' : e.2 ≠ i := h ▸ ne.symm
    simpa only [term, h, at_i, same _ e.2 h'] using (hb e).2 (x 0 e.2)
  · have h' : e.1 ≠ i := h ▸ ne
    simpa only [term, h, at_i, same _ e.1 h'] using (hb e).1 (x 0 e.1)

private def inc (b : Table I) (x : I → Fin 3) (e : I × I) : I → F :=
  if term b x e = 0 then 0 else dir e

/-- Expand one interaction at a time. Taking a difference along its
direction makes the new test invariant under that direction. A redundant
direction costs nothing, so every surviving nonconstant term is a forest. -/
private lemma average (b : Table I) (hb : Centered b) (s t : Finset (I × I))
    (g : (I → F) → F) (ht : Forest t) (hg : Flat t g) :
    (∑ x : I → Fin 3, (∏ e ∈ t, term b x e) * g (∑ e ∈ s, inc b x e)) =
      (∑ x : I → Fin 3, ∏ e ∈ t, term b x e) * g 0 := by
  induction s using Finset.induction_on generalizing t g with
  | empty => simp only [sum_empty, sum_mul]
  | @insert e s he ih =>
    let dg (z : I → F) := g (z + dir e) + g z
    have hd : Flat (insert e t) dg := by
      intro f hf z
      unfold dg
      rcases mem_insert.mp hf with rfl|hf
      · rw [add_assoc, twice, add_zero, add_comm (g z)]
      · rw [add_right_comm z, hg f hf, hg f hf]
    by_cases h : ∃ z, g (z + dir e) ≠ g z
    · have he' : e ∉ t := by
        obtain ⟨z,hz⟩ := h
        exact fun ht' => hz (hg _ ht' _)
      have ht' := grow ht hg h
      have hz := ih (insert e t) dg ht' hd
      rw [cancel_leaf b hb _ ht' (insert_nonempty _ _), zero_mul] at hz
      rw [← ih t g ht hg, ← add_zero (∑ x : I → Fin 3,
        (∏ u ∈ t, term b x u) * g (∑ u ∈ s, inc b x u)), ← hz, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [sum_insert he, prod_insert he']
      rcases bit (term b x e) with h0|h1
      · simp [inc, h0]
      · simp only [inc, h1, one_ne_zero, ↓reduceIte, one_mul, dg]
        rw [add_comm (dir e), ← mul_add, add_left_comm, twice, add_zero]
    · push Not at h
      rw [← ih t g ht hg]
      apply sum_congr rfl
      intro x _
      rw [sum_insert he, add_comm]
      unfold inc
      split <;> simp only [add_zero, h]

private lemma balance (b : Table I) (hb : Centered b) :
    ∃ x : I → Fin 3, ∑ e, inc b x e = 0 := by
  let g (y : I → F) : F := if y = 0 then 1 else 0
  have eq := average b hb univ ∅ g (by simp [Forest]) (by simp [Flat])
  by_contra! h
  have odd : (3 : F) = 1 := by decide
  simp [g, h, odd] at eq

end Parity

section Flows

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V)

private def bd (f : E → F) (v : V) : F :=
  ∑ e ∈ univ.filter (fun e => v ∈ ends e), f e

private def cut (p : V → F) (f : E → F) : F :=
  ∑ e, (p (l e) + p (r e)) * f e

private def Flow (f : E → F) : Prop := ∀ p, cut l r p f = 0

private def flag (C : Finset E) : E → F := fun e => if e ∈ C then 1 else 0

private def edges (f : E → F) : Finset E := univ.filter fun e => f e = 1

private lemma flag_edges (f : E → F) : flag (edges f) = f := by
  funext e
  rcases bit (f e) with h|h <;> simp [flag, edges, h]

private lemma edges_flag (C : Finset E) : edges (flag C) = C := by
  ext e
  by_cases h : e ∈ C <;> simp [edges, flag, h]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma cut_add (p : V → F) (x y : E → F) :
    cut l r p (x + y) = cut l r p x + cut l r p y := by
  simp only [cut, Pi.add_apply, mul_add, sum_add_distrib]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma cut_sum {I : Type} [Fintype I] (p : V → F) (x : I → E → F) :
    cut l r p (∑ i, x i) = ∑ i, cut l r p (x i) := by
  simp only [cut, Fintype.sum_apply, mul_sum]
  rw [sum_comm]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma flow_add {x y : E → F} (hx : Flow l r x) (hy : Flow l r y) :
    Flow l r (x + y) := by
  intro p
  rw [cut_add, hx p, hy p, add_zero]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma flow_sum {I : Type} [Fintype I] {x : I → E → F}
    (hx : ∀ i, Flow l r (x i)) : Flow l r (∑ i, x i) := by
  intro p
  rw [cut_sum]
  exact sum_eq_zero fun i _ => hx i p

variable (hend : ∀ e, ends e = s(l e, r e)) (hl : ∀ e, l e ≠ r e)

omit [DecidableEq E] in
include hend hl in
private lemma cut_eq (p : V → F) (f : E → F) :
    cut l r p f = ∑ v, p v * bd ends f v := by
  simp only [bd, sum_filter, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have split (v : V) :
      p v * (if v ∈ ends e then f e else 0) =
      (if v = l e then p v * f e else 0) + (if v = r e then p v * f e else 0) := by
    simp only [hend, Sym2.mem_iff]
    by_cases h : v = l e
    · simp [h, hl e]
    · by_cases h' : v = r e <;> simp [h, h', (hl e).symm]
  simp only [split, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, add_mul]

omit [DecidableEq E] in
include hend hl in
private lemma flow_iff (f : E → F) :
    Flow l r f ↔ ∀ v, bd ends f v = 0 := by
  constructor
  · intro h v
    have hv := h (pin v)
    rw [cut_eq ends l r hend hl] at hv
    simpa [pin] using hv
  · intro h p
    rw [cut_eq ends l r hend hl]
    simp [h]

include hend hl in
private lemma flow_flag (C : Finset E) : Flow l r (flag C) ↔ IsEven ends C := by
  rw [flow_iff ends l r hend hl]
  apply forall_congr'
  intro v
  have h : (univ.filter fun e => v ∈ ends e).filter (fun e => e ∈ C) =
      C.filter fun e => v ∈ ends e := by ext; simp [and_comm]
  unfold bd flag
  rw [sum_boole, h, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

omit [Fintype V] [DecidableEq V] in
/-- Extend a partial circulation through the free edges S. If a smaller
free set leaves an obstruction p, the new edge must cross p. Its value is
then forced. Adding p clears every other cut using that edge. -/
private lemma extend (S : Finset E) (f : E → F)
    (good : ∀ p : V → F, (∀ e ∈ S, p (l e) = p (r e)) → cut l r p f = 0) :
    ∃ z : E → F, Flow l r z ∧ ∀ e ∉ S, z e = f e := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, fun p => good p (by simp), fun _ _ => rfl⟩
  | @insert e S he ih =>
    by_cases h : ∀ p : V → F, (∀ u ∈ S, p (l u) = p (r u)) → cut l r p f = 0
    · obtain ⟨z,hz,heq⟩ := ih f h
      exact ⟨z,hz,fun u hu => heq u (fun a => hu (mem_insert_of_mem a))⟩
    push Not at h
    obtain ⟨p,hp,hpf⟩ := h
    have diff : p (l e) ≠ p (r e) := by
      intro eq
      exact hpf (good p (by simpa only [forall_mem_insert] using And.intro eq hp))
    have one := (bit _).resolve_left hpf
    have cross {x y : F} (h : x ≠ y) : x + y = 1 :=
      (bit _).resolve_left (mt CharTwo.add_eq_zero.mp h)
    have test (q : V → F) (hq : ∀ u ∈ S, q (l u) = q (r u)) :
        cut l r q (f + pin e) = 0 := by
      rw [cut_add]
      have pa : cut l r q (pin e) = q (l e) + q (r e) := by simp [cut, pin]
      rw [pa]
      by_cases eq : q (l e) = q (r e)
      · rw [good q (by simpa only [forall_mem_insert] using And.intro eq hq), eq, twice, add_zero]
      have hpq : cut l r (q + p) f = 0 := by
        apply good
        intro u hu
        rcases mem_insert.mp hu with h|h
        · subst u
          exact CharTwo.add_eq_zero.mp (by
            simp only [Pi.add_apply]
            rw [add_add_add_comm, cross eq, cross diff, twice])
        · simp only [Pi.add_apply, hq u h, hp u h]
      have add : cut l r (q + p) f = cut l r q f + cut l r p f := by
        simp only [cut, Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
      rwa [add, one, ← cross eq] at hpq
    obtain ⟨z,hz,heq⟩ := ih _ test
    refine ⟨z,hz,fun u hu => ?_⟩
    simp only [mem_insert, not_or] at hu
    simp [heq u hu.2, pin, hu.1]

variable {C : Finset E}

include hend hl in
private lemma constant_on (hc : IsCircuit ends C) (p : V → F)
    (hp : ∀ e ∈ C, p (l e) = p (r e)) :
    ∃ a, ∀ e ∈ C, p (l e) = a := by
  obtain ⟨e, he⟩ := hc.1
  let a := p (l e)
  let T := C.filter fun u => p (l u) = a
  have hT : IsEven ends T := by
    rw [← flow_flag ends l r hend hl]
    intro q
    have h := (flow_flag ends l r hend hl C).mpr hc.2.1
    rw [← h (fun v => if p v = a then q v else 0)]
    apply sum_congr rfl
    intro u _
    by_cases hu : u ∈ C
    · by_cases ha : p (l u) = a <;> simp [flag, T, hu, ← hp u hu, ha]
    · simp [flag, T, hu]
  have eq := hc.2.2 T (filter_subset _ _) ⟨e, mem_filter.mpr ⟨he,rfl⟩⟩ hT
  exact ⟨a,fun u hu => (mem_filter.mp (show u ∈ T from eq.symm ▸ hu)).2⟩

variable {I : Type} [DecidableEq I] (k : V → I)
    (hk : ∀ e ∉ C, k (l e) = k (r e))

include hend hl hk in
/-- Restrict a circulation to one component of the complement of C,
then close it along C. Minimality of the circuit is used here. -/
private lemma piece (hc : IsCircuit ends C) (f : E → F) (hf : Flow l r f) (i : I) :
    ∃ z : E → F, Flow l r z ∧ ∀ e ∉ C, z e = if k (l e) = i then f e else 0 := by
  apply extend l r C (fun e => if k (l e) = i then f e else 0)
  intro p hp
  obtain ⟨a,ha⟩ := constant_on ends l r hend hl hc p hp
  refine Eq.trans ?_ (hf (fun v => if k v = i then p v + a else 0))
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ C
  · simp [← hp e he, ha e he, twice]
  · by_cases hi : k (l e) = i
    · simp only [← hk e he, hi, ↓reduceIte]
      rw [add_add_add_comm, twice, add_zero]
    · simp [← hk e he, hi]

private def obstruction (f : E → F) : I → F :=
  fun i => cut l r (fun v => pin i (k v)) f

variable [Fintype I]

omit [DecidableEq E] in
include hend hl in
private lemma total_zero (f : E → F) : (∑ i, obstruction l r k f i) = 0 := by
  simp only [obstruction, cut_eq ends l r hend hl]
  rw [sum_comm]
  simp only [← sum_mul, pin, sum_ite_eq, mem_univ, ↓reduceIte, one_mul]
  have h := cut_eq ends l r hend hl (fun _ => 1) f
  simpa [cut, twice] using h.symm

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype I] in
private lemma obstruction_sum {J : Type} [Fintype J] (x : J → E → F) :
    obstruction l r k (∑ j, x j) = ∑ j, obstruction l r k (x j) := by
  funext i
  rw [Fintype.sum_apply]
  exact cut_sum l r _ _

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype I] in
private lemma rotate_sum {J : Type} [Fintype J] (x : J → E → F)
    (hx : ∑ j, x j = 0) (i : I) :
    (∑ j, obstruction l r k (x j) i) = 0 := by
  rw [← Fintype.sum_apply, ← obstruction_sum, hx]
  simp [obstruction, cut]

private def LocalAt (i : I) (f : E → F) (C : Finset E) :=
  Flow l r f ∧ ∀ e ∉ C, k (l e) ≠ i → f e = 0

variable (cub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)

omit [DecidableEq I] [Fintype I] in
include hend hl hk cub in
private lemma local_product (hc : IsEven ends C) {i j : I} {a b : E → F}
    (ha : LocalAt l r k i a C) (hb : LocalAt l r k j b C)
    (v : V) (hi : k v ≠ i) (hj : k v ≠ j) :
    bd ends (a * b) v = 0 := by
  let S := univ.filter fun e => v ∈ ends e
  have off (e) (he : e ∈ S) (h : e ∉ C) : k (l e) = k v := by
    have hmem := (mem_filter.mp he).2
    rw [hend, Sym2.mem_iff] at hmem
    rcases hmem with h'|h'
    · rw [h']
    · rw [h', hk e h]
  have trim (f : E → F) (hf : ∀ e ∈ S, e ∉ C → f e = 0) :
      bd ends f v = ∑ e ∈ S.filter (fun e => e ∈ C), f e := by
    rw [sum_filter]
    exact sum_congr rfl fun e he => by
      by_cases h : e ∈ C
      · rw [if_pos h]
      · rw [if_neg h, hf e he h]
  have za (e) (he : e ∈ S) (h : e ∉ C) := ha.2 e h (by rwa [off e he h])
  have zb (e) (he : e ∈ S) (h : e ∉ C) := hb.2 e h (by rwa [off e he h])
  have ea := (flow_iff ends l r hend hl a).mp ha.1 v
  have eb := (flow_iff ends l r hend hl b).mp hb.1 v
  rw [trim a za] at ea
  rw [trim b zb] at eb
  rw [trim (a * b) (fun e he h => by simp [za e he h])]
  have eq : S.filter (fun e => e ∈ C) = C.filter (fun e => v ∈ ends e) := by
    ext
    simp [S, and_comm]
  have ev : Even (S.filter (fun e => e ∈ C)).card := eq.symm ▸ hc v
  have le : (S.filter (fun e => e ∈ C)).card ≤ 3 := (card_filter_le _ _).trans_eq (cub v)
  obtain ⟨n,hn⟩ := ev
  rcases show (S.filter (fun e => e ∈ C)).card = 0 ∨
      (S.filter (fun e => e ∈ C)).card = 2 by omega with h|h
  · rw [card_eq_zero.mp h, sum_empty]
  obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp h
  simp only [h, sum_pair hxy, CharTwo.add_eq_zero, Pi.mul_apply] at ea eb ⊢
  rw [ea, eb]

private lemma pair_only (i j : I) (g : I → F) (hs : ∑ u, g u = 0)
    (ho : ∀ u, u ≠ i → u ≠ j → g u = 0) :
    g = if g i = 0 then 0 else dir (i,j) := by
  by_cases h : i = j
  · subst j
    have h0 : g i = 0 := (sum_eq_single i
      (fun u _ hu => ho u hu hu) (by simp) : (∑ u, g u) = g i).symm.trans hs
    rw [if_pos h0]
    funext u
    by_cases hu : u = i
    · exact hu.symm ▸ h0
    exact ho u hu hu
  have rep (u : I) : g u = (if u = i then g i else 0) + (if u = j then g j else 0) := by
    by_cases hi : u = i
    · simp [hi,h]
    by_cases hj : u = j
    · simp [hj,Ne.symm h]
    simp [hi,hj,ho u hi hj]
  have eq := sum_congr (s₁ := (univ : Finset I)) rfl (fun u _ => rep u)
  simp only [hs, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at eq
  have heq := CharTwo.add_eq_zero.mp eq.symm
  funext u
  rw [rep u, ← heq]
  rcases bit (g i) with h0|h1
  · simp [h0]
  · simp [h1, dir, pin]

include hend hl hk cub in
private lemma pair_obstruction (hc : IsEven ends C) {i j : I} {a b : E → F}
    (ha : LocalAt l r k i a C) (hb : LocalAt l r k j b C) :
    obstruction l r k (a * b) =
      if obstruction l r k (a * b) i = 0 then 0 else dir (i,j) := by
  apply pair_only i j _ (total_zero ends l r hend hl k _)
  intro u hui huj
  rw [obstruction, cut_eq ends l r hend hl]
  apply sum_eq_zero
  intro v _
  by_cases h : k v = u
  · rw [local_product ends l r hend hl k hk cub hc ha hb v (h ▸ hui) (h ▸ huj), mul_zero]
  simp [pin,h]

/-- The three possible first coordinates of a rotation of a Klein label. -/
private def rot (f g : E → F) : Fin 3 → E → F := ![f, g, f + g]

omit [Fintype E] [DecidableEq E] in
private lemma rot_sum (f g : E → F) : ∑ t, rot f g t = 0 := by
  rw [Fin.sum_univ_three]
  exact twice (f + g)

omit [Fintype E] [DecidableEq E] in
private lemma rot_preserves (f g : E → F) (t : Fin 3) (e : E)
    (h : f e ≠ 0 ∨ g e ≠ 0) : rot f g t e ≠ 0 ∨ rot g (f + g) t e ≠ 0 := by
  fin_cases t <;> simp [rot, CharTwo.add_eq_zero] at * <;> grind

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq E] in
private lemma local_rot {i : I} {f g : E → F}
    (hf : LocalAt l r k i f C) (hg : LocalAt l r k i g C) (t : Fin 3) :
    LocalAt l r k i (rot f g t) C := by
  fin_cases t
  · exact hf
  · exact hg
  · exact ⟨flow_add l r hf.1 hg.1, fun e he hi => by simp [rot, hf.2 e he hi, hg.2 e he hi]⟩

include hend hl hk cub in
private lemma compatible (hc : IsEven ends C)
    (a b : I → Fin 3 → E → F)
    (ha : ∀ i t, LocalAt l r k i (a i t) C) (hb : ∀ i t, LocalAt l r k i (b i t) C)
    (sa : ∀ i, ∑ t, a i t = 0) (sb : ∀ i, ∑ t, b i t = 0) :
    ∃ x : I → Fin 3, obstruction l r k ((∑ i, a i (x i)) * (∑ j, b j (x j))) = 0 := by
  let t : Table I := fun e u v => obstruction l r k (a e.1 u * b e.2 v) e.1
  have centered : Centered t := by
    rintro ⟨i,j⟩
    constructor
    · intro u
      exact rotate_sum l r k (fun v => a i u * b j v) (by rw [← mul_sum, sb, mul_zero]) i
    · intro v
      exact rotate_sum l r k (fun u => a i u * b j v) (by rw [← sum_mul, sa, zero_mul]) i
  obtain ⟨x,hx⟩ := balance t centered
  refine ⟨x, ?_⟩
  rw [Fintype.sum_prod_type] at hx
  refine Eq.trans ?_ hx
  rw [sum_mul, obstruction_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, obstruction_sum]
  apply sum_congr rfl
  intro j _
  exact pair_obstruction ends l r hend hl k hk cub hc (ha i (x i)) (hb j (x j))

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq E] in
private lemma off_sum (a : I → E → F) (ha : ∀ i, LocalAt l r k i (a i) C)
    (e : E) (he : e ∉ C) : (∑ i, a i) e = a (k (l e)) e := by
  rw [Fintype.sum_apply]
  exact sum_eq_single _ (fun i _ h => (ha i).2 e he h.symm) (by simp)

include hend hl hk cub in
private lemma choose_flows (hc : IsCircuit ends C) (f g : E → F)
    (hf : Flow l r f) (hg : Flow l r g) (cov : ∀ e ∉ C, f e ≠ 0 ∨ g e ≠ 0) :
    ∃ a b : E → F, Flow l r a ∧ Flow l r b ∧ (∀ e ∉ C, a e ≠ 0 ∨ b e ≠ 0) ∧
      obstruction l r k (a * b) = 0 := by
  choose u hu eu using piece ends l r hend hl k hk hc f hf
  choose v hv ev using piece ends l r hend hl k hk hc g hg
  have lu (i) : LocalAt l r k i (u i) C :=
    ⟨hu i, fun e he hi => (eu i e he).trans (if_neg hi)⟩
  have lv (i) : LocalAt l r k i (v i) C :=
    ⟨hv i, fun e he hi => (ev i e he).trans (if_neg hi)⟩
  let a (i) := rot (u i) (v i)
  let b (i) := rot (v i) (u i + v i)
  have ha (i t) : LocalAt l r k i (a i t) C := local_rot l r k (lu i) (lv i) t
  have hb (i t) : LocalAt l r k i (b i t) C := local_rot l r k (lv i) (ha i 2) t
  obtain ⟨x,hx⟩ := compatible ends l r hend hl k hk cub hc.2.1 a b ha hb
    (fun _ => rot_sum _ _) (fun _ => rot_sum _ _)
  refine ⟨∑ i, a i (x i), ∑ i, b i (x i), flow_sum l r (fun i => (ha i _).1),
    flow_sum l r (fun i => (hb i _).1), ?_, hx⟩
  intro e he
  rw [off_sum l r k _ (fun i => ha i (x i)) e he, off_sum l r k _ (fun i => hb i (x i)) e he]
  apply rot_preserves
  rw [eu _ e he, ev _ e he, if_pos rfl, if_pos rfl]
  exact cov e he

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma test_components (f : E → F) (h : obstruction l r k f = 0) (q : I → F) :
    cut l r (fun v => q (k v)) f = 0 := by
  have hz : (∑ i, q i * obstruction l r k f i) = 0 := by simp [h]
  simp only [obstruction, cut, mul_sum] at hz
  rw [sum_comm] at hz
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro e _
  simp only [← mul_assoc, ← sum_mul, mul_add, sum_add_distrib, pin]
  simp

include hend hl cub in
/-- Two vertices get the same index precisely when no cut avoiding the
outside edges separates them. Evaluation then recovers every such cut. -/
private lemma complete (hc : IsCircuit ends C) (f g : E → F)
    (hf : Flow l r f) (hg : Flow l r g) (cov : ∀ e ∉ C, f e ≠ 0 ∨ g e ≠ 0) :
    ∃ a b z : E → F, Flow l r a ∧ Flow l r b ∧ Flow l r z ∧
      (∀ e ∉ C, a e ≠ 0 ∨ b e ≠ 0) ∧ ∀ e ∈ C, z e = a e * b e := by
  classical
  let Cuts := {p : V → F // ∀ e ∉ C, p (l e) = p (r e)}
  let idx (v : V) : Cuts → F := fun p => p.val v
  have same (e) (he : e ∉ C) : idx (l e) = idx (r e) := funext fun p => p.property e he
  obtain ⟨a,b,ha,hb,hab,hzero⟩ := choose_flows ends l r hend hl idx same cub hc f g hf hg cov
  have ok (p : V → F) (hp : ∀ e ∈ Cᶜ, p (l e) = p (r e)) : cut l r p (a * b) = 0 := by
    let q : Cuts := ⟨p, fun e he => hp e (mem_compl.mpr he)⟩
    exact test_components l r idx _ hzero (fun i => i q)
  obtain ⟨z,hz,ez⟩ := extend l r Cᶜ _ ok
  exact ⟨a,b,z,ha,hb,hz,hab,fun e he => ez e (by simpa using he)⟩

private def pattern (c a b z : F) : Fin 5 → F :=
  ![c, z, a + z, b + z, c + a + b + z]

private lemma weight : ∀ c a b z : F, (c = 0 → a ≠ 0 ∨ b ≠ 0) → (c = 1 → z = a*b) →
    (univ.filter fun i => pattern c a b z i = 1).card = 2 := by
  decide

include hend hl cub in
private lemma cover (hc : IsCircuit ends C) (A B : Finset E)
    (hA : IsEven ends A) (hB : IsEven ends B) (hab : ∀ e ∉ C, e ∈ A ∨ e ∈ B) :
    ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
      (∀ e, (univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i := by
  have fc := (flow_flag ends l r hend hl C).mpr hc.2.1
  have fa := (flow_flag ends l r hend hl A).mpr hA
  have fb := (flow_flag ends l r hend hl B).mpr hB
  have hcov (e) (he : e ∉ C) : flag A e ≠ 0 ∨ flag B e ≠ 0 := by
    rcases hab e he with h|h <;> simp [flag,h]
  obtain ⟨a,b,z,ha,hb,hz,off,onC⟩ := complete ends l r hend hl cub hc _ _ fa fb hcov
  let d : Fin 5 → E → F := ![flag C, z, a + z, b + z, flag C + a + b + z]
  refine ⟨fun i => edges (d i), ?_, ?_, 0, ?_⟩
  · intro i
    rw [← flow_flag ends l r hend hl, flag_edges]
    fin_cases i
    · exact fc
    · exact hz
    · exact flow_add l r ha hz
    · exact flow_add l r hb hz
    · exact flow_add l r (flow_add l r (flow_add l r fc ha) hb) hz
  · intro e
    have eq (i : Fin 5) : e ∈ edges (d i) ↔ pattern (flag C e) (a e) (b e) (z e) i = 1 := by
      simp only [edges, mem_filter, mem_univ, true_and]
      fin_cases i <;> rfl
    rw [filter_congr (fun i _ => eq i)]
    exact weight _ _ _ _ (fun h => off e (by simpa [flag] using h))
      (fun h => onC e (by simpa [flag] using h))
  · change C ⊆ edges (flag C)
    rw [edges_flag]

end Flows

end CircuitCover

theorem OMA.solution : OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3.H1 := by
  rintro V E _ _ _ _ ends hloop cub _ _ C hc ⟨A,B,hA,hB,hab⟩
  have rep (e : E) : ∃ u v, ends e = s(u,v) := by
    induction ends e using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,rfl⟩
  choose l r hend using rep
  have hl (e : E) : l e ≠ r e := by
    simpa only [hend, Sym2.mk_isDiag_iff] using hloop e
  exact CircuitCover.cover ends l r hend hl cub hc A B hA hB hab

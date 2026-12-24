import OMAReductions.R_opg_chords_of_longest_cycles_R2_H2_R2

-- Credit: @longvvy

open Finset SimpleGraph OMA.S_opg_chords_of_longest_cycles
open scoped Classical
noncomputable section
namespace Astra

-- Independent representatives via parity. Delete one rim vertex to get a path.
-- On independent sets of a given size, d sums over all one-vertex deletions.
-- Evaluating d twice counts each unordered pair of deletions twice.
abbrev F := ZMod 2
variable {V : Type} [DecidableEq V]

lemma twice (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

def d (f : Finset V → F) (s : Finset V) := ∑ x ∈ s, f (s.erase x)

lemma dd (f : Finset V → F) (s : Finset V) : d (d f) s = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [d]
  | @insert x s hx ih =>
    have ins (g : Finset V → F) (a : Finset V) (ha : x ∉ a) :
        d g (insert x a) = g a + d (fun b => g (insert x b)) a := by
      unfold d
      rw [sum_insert ha, erase_insert ha]
      exact congrArg (g a + ·) (sum_congr rfl fun y hy => by
        rw [erase_insert_of_ne (show x ≠ y from (ne_of_mem_of_not_mem hy ha).symm)])
    rw [ins _ _ hx]
    have he : d (fun b => d f (insert x b)) s =
        d f s + d (d (fun b => f (insert x b))) s := by
      unfold d
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => ins f _ (fun h => hx (mem_of_mem_erase h))
    rw [he, ih, add_zero, twice]

def Stable (E : V → V → Prop) (s : Finset V) := ∀ x ∈ s, ∀ y ∈ s, ¬ E x y

omit [DecidableEq V] in
lemma Stable.sub {E : V → V → Prop} {s t : Finset V} (h : Stable E s) (h' : t ⊆ s) :
    Stable E t := fun x hx y hy => h x (h' hx) y (h' hy)

def cone (x : V) (f : Finset V → F) (s : Finset V) :=
  if x ∈ s then 0 else f (insert x s)

lemma cone_eq (x : V) (f : Finset V → F) (s : Finset V)
    (h : x ∉ s → d f (insert x s) = 0) : d (cone x f) s = f s := by
  by_cases hx : x ∈ s
  · unfold d
    rw [sum_eq_single_of_mem x hx]
    · simp [cone, insert_erase hx]
    · intro y _ hy
      simp [cone, hy.symm, hx]
  · specialize h hx
    unfold d at *
    rw [sum_insert hx, erase_insert hx] at h
    have he : (∑ y ∈ s, cone x f (s.erase y)) = ∑ y ∈ s, f ((insert x s).erase y) := by
      refine sum_congr rfl fun y hy => ?_
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hy hx).symm]
      simp [cone, hx]
    rw [he, ← zero_add (∑ y ∈ s, f ((insert x s).erase y)), ← twice (f s), add_assoc, h, add_zero]

def Forest (E : V → V → Prop) (U : Finset V) : Prop :=
  ∀ s ⊆ U, s.Nonempty → ∃ a ∈ s, ∃ b : V, ∀ x ∈ s, E a x → x = b

lemma dins (f : Finset V → F) {x : V} {s : Finset V} (hx : x ∉ s) :
    d f (insert x s) = f s + d (fun b => f (insert x b)) s := by
  unfold d
  rw [sum_insert hx, erase_insert hx]
  exact congrArg (f s + ·) (sum_congr rfl fun y hy => by
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hy hx).symm])

-- Every cocycle on the independent k-sets of this forest is a coboundary
-- if there are more than 3k vertices. Cone from a leaf a. The error lives
-- only on sets containing its neighbor x. Removing x and its neighbors
-- costs at most three vertices, so induction applies to the link of x.
lemma fill {E : V → V → Prop} (sym : ∀ {x y}, E x y → E y x)
    (irr : ∀ x, ¬ E x x) (deg : ∀ x, ∃ a b, ∀ y, E x y → y = a ∨ y = b)
    (k : ℕ) (U : Finset V) (forst : Forest E U) (size : 3*k < U.card)
    (f : Finset V → F)
    (hf : ∀ s ⊆ U, Stable E s → s.card = k+1 → d f s = 0) :
    ∃ g : Finset V → F, ∀ s ⊆ U, Stable E s → s.card = k → d g s = f s := by
  induction k generalizing U f with
  | zero =>
    obtain ⟨a, ha⟩ := card_pos.mp size
    refine ⟨fun _ => 0, fun s _ _ hs => ?_⟩
    have h := hf {a} (singleton_subset_iff.mpr ha) (by simpa [Stable] using irr a) (by simp)
    simpa [card_eq_zero.mp hs, d] using h.symm
  | succ k ih =>
    obtain ⟨a, ha, x, hx⟩ := forst U (by exact Subset.refl _) (card_pos.mp (by omega))
    let r := fun s => f s + d (cone a f) s
    have dr (s : Finset V) (hs : s ⊆ U) (hi : Stable E s) (hc : s.card = k+1+1) :
        d r s = 0 := by
      have e : d r s = d f s + d (d (cone a f)) s := sum_add_distrib
      rw [e, hf s hs hi hc, dd, add_zero]
    have hr (s : Finset V) (hs : s ⊆ U) (hi : Stable E s) (hc : s.card = k+1)
        (h : x ∉ s) : r s = 0 := by
      have hh (b) (hb : b ∈ s) : ¬ E a b := fun e => h ((hx b (hs hb) e) ▸ hb)
      unfold r
      rw [cone_eq, twice]
      intro hn
      apply hf _ (insert_subset ha hs) _ (by rw [card_insert_of_notMem hn, hc])
      intro b hb c hcc
      rcases mem_insert.mp hb with rfl | hbb <;> rcases mem_insert.mp hcc with rfl | hcc
      · exact irr _
      · exact hh _ hcc
      · exact fun e => hh _ hbb (sym e)
      · exact hi b hbb c hcc
    by_cases hxu : x ∈ U
    · obtain ⟨b,c,hbc⟩ := deg x
      let W := U.filter fun y => y ≠ x ∧ ¬ E x y
      have sub : W ⊆ U := filter_subset _ _
      have sz : 3*k < W.card := by
        have h : U.card ≤ (U \ {x,b,c}).card + ({x,b,c} : Finset V).card := card_le_card_sdiff_add_card
        have h' : ({x,b,c} : Finset V).card ≤ 3 := card_le_three
        have h'' : U \ {x,b,c} ⊆ W := by
          intro y hy
          obtain ⟨hm,hn⟩ := mem_sdiff.mp hy
          simp only [mem_insert, mem_singleton, not_or] at hn
          exact mem_filter.mpr ⟨hm,hn.1,fun e => (hbc _ e).elim hn.2.1 hn.2.2⟩
        have := card_le_card h''
        omega
      have out : x ∉ W := by simp [W]
      have st (s : Finset V) (hs : s ⊆ W) (hi : Stable E s) : Stable E (insert x s) := by
        have no (y) (hy : y ∈ s) : ¬ E x y := by
          intro e
          exact (mem_filter.mp (hs hy)).2.2 e
        intro u hu v hv
        rcases mem_insert.mp hu with rfl | huu <;> rcases mem_insert.mp hv with rfl | hv
        · exact irr _
        · exact no _ hv
        · exact fun e => no _ huu (sym e)
        · exact hi u huu v hv
      have link (s : Finset V) (hs : s ⊆ W) (hi : Stable E s) (hc : s.card = k+1) :
          d (fun t => r (insert x t)) s = 0 := by
        have h := fun h => out (hs h)
        have hz := dr _ (insert_subset hxu (hs.trans sub)) (st s hs hi)
          (by rw [card_insert_of_notMem h, hc])
        rwa [dins _ h, hr s (hs.trans sub) hi hc h, zero_add] at hz
      obtain ⟨g,hg⟩ := ih W (fun s hs => forst s (hs.trans sub)) sz _ link
      let l := fun s : Finset V => if x ∈ s then g (s.erase x) else 0
      refine ⟨fun t => cone a f t + l t, fun s hs hi hc => ?_⟩
      have hl : d l s = r s := by
        by_cases h : x ∈ s
        · rw [← insert_erase h, dins _ (notMem_erase _ _)]
          have he : (fun t => l (insert x t)) = fun t => g (t.erase x) := by
            funext t
            simp [l]
          rw [he, show l (s.erase x) = 0 by simp [l], zero_add]
          have hsub : s.erase x ⊆ W := by
            intro y hy
            obtain ⟨hne, hm⟩ := mem_erase.mp hy
            exact mem_filter.mpr ⟨hs hm, hne, hi _ h _ hm⟩
          have heq : d (fun t => g (t.erase x)) (s.erase x) = d g (s.erase x) := by
            exact sum_congr rfl fun y _ => by simp
          rw [heq, hg _ hsub (hi.sub (erase_subset _ _)) (by rw [card_erase_of_mem h, hc]; omega)]
        · rw [hr s hs hi hc h]
          exact sum_eq_zero fun y _ => if_neg (fun he => h (mem_of_mem_erase he))
      change (∑ y ∈ s, (cone a f (s.erase y) + l (s.erase y))) = _
      rw [sum_add_distrib]
      change d (cone a f) s + d l s = _
      rw [hl]
      unfold r
      rw [add_left_comm, twice, add_zero]
    · refine ⟨cone a f, fun s hs hi hc => ?_⟩
      have h := hr s hs hi hc (fun e => hxu (hs e))
      unfold r at h
      exact by rw [← zero_add (d (cone a f) s), ← twice (f s), add_assoc, h, add_zero]

end Astra
namespace Astra
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def higher (A : Finset I) (f : Finset I → Finset V → F) (J : Finset I) (s : Finset V) :=
  ∑ i ∈ A \ J, f (insert i J) s

omit [DecidableEq V] in
lemma higher_sq (A : Finset I) (f : Finset I → Finset V → F) (J : Finset I) (s : Finset V) :
    higher A (higher A f) J s = 0 := by
  have aux (t : Finset I) (ht : J ⊆ t) (hu : t ⊆ A ∪ J) :
      higher A f t s = d (fun b => f ((A \ b) ∪ J) s) (A \ t) := by
    refine sum_congr rfl fun i hi => ?_
    congr 2
    ext j
    have hj := @ht j
    have ha := @hu j
    simp only [mem_union, mem_insert, mem_sdiff, mem_erase] at *
    grind
  rw [← dd (fun b => f ((A \ b) ∪ J) s) (A \ J)]
  refine sum_congr rfl fun i hi => ?_
  have h : A \ insert i J = (A \ J).erase i := by ext; simp; tauto
  rw [aux _ (subset_insert _ _) (insert_subset
    (mem_union_left _ (mem_sdiff.mp hi).1) subset_union_right), h]

def hits (p : V → I) (J : Finset I) (s : Finset V) := s.image p ⊆ J

-- The second differential runs over missing colors. Build cochains along
-- a nested sequence of color sets. Their top obstruction vanishes on
-- every face missing a color, while the empty color set contributes one.
lemma seeds (p : V → I) (A : Finset I) :
    ∃ f : Finset I → Finset V → F,
    (∀ J ⊂ A, ∀ s, hits p J s → s.card = J.card →
      higher A f J s = d (f J) s + if J = ∅ then 1 else 0) ∧
    (∀ s, hits p A s → s.card = A.card → ¬ A ⊆ s.image p →
      d (f A) s + (if A = ∅ then 1 else 0) = 0) := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0, fun _ h => (h.2 (empty_subset _)).elim,
      fun _ _ _ h => (h (empty_subset _)).elim⟩
  | @insert a A ha ih =>
    obtain ⟨f,hf,hz⟩ := ih
    let g (s : Finset V) := if hits p A s then d (f A) s + (if A = ∅ then 1 else 0) else 0
    let r := fun J : Finset I => if J = insert a A then g else
      if a ∈ J then fun _ => (0 : F) else f J
    have vanish (s : Finset V) (hc : s.card = A.card) (hn : ¬ A ⊆ s.image p) :
        g s = 0 := by
      unfold g
      split
      · exact hz s ‹_› hc hn
      · rfl
    refine ⟨r, ?_, ?_⟩
    · intro J hJ s hs hc
      have ne : J ≠ insert a A := ne_of_ssubset hJ
      by_cases h : a ∈ J
      · have e : r J = fun _ => 0 := by simp [r,ne,h]
        rw [e, if_neg (show J ≠ ∅ from nonempty_iff_ne_empty.mp ⟨_,h⟩)]
        simp only [d, sum_const_zero, add_zero]
        apply sum_eq_zero
        intro i hi
        have ni := (mem_sdiff.mp hi).2
        by_cases he : insert i J = insert a A
        · have hia : i ≠ a := ne_of_mem_of_not_mem h ni |>.symm
          have hiA := (mem_insert.mp (mem_sdiff.mp hi).1).resolve_left hia
          have hc' := congrArg card he
          rw [card_insert_of_notMem ni, card_insert_of_notMem ha] at hc'
          simp only [r, if_pos he]
          exact vanish s (by omega) (fun hh => ni (hs (hh hiA)))
        · simp [r,he,h]
      · have hj : J ⊆ A := fun i hi => (mem_insert.mp (hJ.1 hi)).resolve_left
          (ne_of_mem_of_not_mem hi h)
        have e : r J = f J := by simp [r,ne,h]
        rw [e]
        by_cases hj' : J = A
        · subst J
          have e' : insert a A \ A = {a} := by ext; simp; grind
          simp [higher,e',r,g,hs]
        · have ne' : insert a J ≠ insert a A := by
            intro he
            apply hj'
            simpa [ha,h] using congrArg (fun T : Finset I => T.erase a) he
          rw [← hf J (Finset.ssubset_iff_subset_ne.mpr ⟨hj,hj'⟩) s hs hc]
          have e' : insert a A \ J = insert a (A \ J) := by ext; simp; grind
          unfold higher
          rw [e', sum_insert (by simp [ha]), show r (insert a J) s = 0 by simp [r,ne'], zero_add]
          refine sum_congr rfl fun i hi => ?_
          have nia := ne_of_mem_of_not_mem (mem_sdiff.mp hi).1 ha
          have hn : a ∉ insert i J := by simp [nia.symm,h]
          have hne : insert a A ≠ insert i J := fun h => hn (h ▸ mem_insert_self a A)
          simp [r,hn,hne.symm]
    · intro s hs hc hn
      rw [show r (insert a A) = g by simp [r], if_neg (insert_ne_empty _ _), add_zero]
      rw [card_insert_of_notMem ha] at hc
      by_cases hh : A ⊆ s.image p
      · have hna : a ∉ s.image p := fun h => hn (insert_subset h hh)
        have hsub : hits p A s := fun i hi => (mem_insert.mp (hs hi)).resolve_left
          (ne_of_mem_of_not_mem hi hna)
        have hA : A ≠ ∅ := by
          intro he
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
          exact notMem_empty _ (he ▸ hsub (mem_image_of_mem p hx))
        rw [← dd (f A) s]
        refine sum_congr rfl fun x _ => ?_
        have sub : hits p A (s.erase x) := (image_mono p (erase_subset x s)).trans hsub
        simp [g,sub,hA]
      · exact sum_eq_zero fun x hx => vanish _
          (by rw [card_erase_of_mem hx]; omega)
          (fun he => hh (he.trans (image_mono p (erase_subset _ _))))

-- If no independent set hits every color, the top obstruction is zero.
-- Descending in the number of colors, use fill to cancel one level at
-- a time. At the bottom this would cancel the contribution of one.
lemma transversal {E : V → V → Prop} (sym : ∀ {x y}, E x y → E y x)
    (irr : ∀ x, ¬ E x x) (deg : ∀ x, ∃ a b, ∀ y, E x y → y = a ∨ y = b)
    (U : Finset V) (forst : Forest E U) (p : V → I) (A : Finset I)
    (size : ∀ J ⊆ A, 3 * J.card ≤ (U.filter fun x => p x ∈ J).card + 1) :
    ∃ s ⊆ U, Stable E s ∧ A ⊆ s.image p := by
  obtain ⟨f, hf, hz⟩ := seeds p A
  by_contra! hn
  have coc (J : Finset I) (hj : J ⊆ A) (s : Finset V) (hs : s ⊆ U) (hi : Stable E s)
      (ht : hits p J s) (hc : s.card = J.card) :
      higher A f J s = d (f J) s + if J = ∅ then 1 else 0 := by
    by_cases he : J = A
    · subst J
      rw [hz s ht hc (hn s hs hi)]
      simp [higher]
    · exact hf J (Finset.ssubset_iff_subset_ne.mpr ⟨hj,he⟩) s ht hc
  have sub (J : Finset I) (s : Finset V) :
      s ⊆ U.filter (fun x => p x ∈ J) ↔ s ⊆ U ∧ hits p J s := by
    simp [hits, subset_iff]
    grind
  let ok (n : ℕ) (g : Finset I → Finset V → F) :=
    ∀ J ⊆ A, n ≤ J.card → ∀ s ⊆ U, Stable E s → hits p J s → s.card + 1 = J.card →
      d (g J) s = f J s + higher A g J s
  have step (n : ℕ) (g : Finset I → Finset V → F) (hg : ok (n+1) g) :
      ∃ b, ok n b := by
    let r := fun J s => f J s + higher A g J s
    have build (J : Finset I) :
        ∃ l : Finset V → F, J ⊆ A → J.card = n →
        ∀ s ⊆ U, Stable E s → hits p J s → s.card + 1 = J.card → d l s = r J s := by
      by_cases hj : J ⊆ A ∧ J.card = n ∧ 0 < J.card
      · obtain ⟨hj,hc,hp⟩ := hj
        let W := U.filter fun x => p x ∈ J
        have fw : Forest E W := fun t h => forst t (h.trans (filter_subset _ _))
        have sz : 3 * (J.card-1) < W.card := by
          have := size J hj
          unfold W
          omega
        have cycle (s : Finset V) (h : s ⊆ W) (hi : Stable E s)
            (he : s.card = J.card-1+1) : d (r J) s = 0 := by
          obtain ⟨hs,ht⟩ := (sub J s).mp h
          have ce : s.card = J.card := by omega
          have eq := coc J hj s hs hi ht ce
          rw [if_neg (nonempty_iff_ne_empty.mp (card_pos.mp hp)), add_zero] at eq
          have e : d (r J) s = d (f J) s + d (higher A g J) s := sum_add_distrib
          rw [e, ← eq]
          have e' : d (higher A g J) s = higher A f J s + higher A (higher A g) J s := by
            unfold d higher
            rw [sum_comm, ← sum_add_distrib]
            refine sum_congr rfl fun i hi' => ?_
            obtain ⟨him,hin⟩ := mem_sdiff.mp hi'
            exact hg _ (insert_subset him hj) (by rw [card_insert_of_notMem hin,hc]) s hs hi
              (show hits p (insert i J) s from Finset.Subset.trans ht (subset_insert _ _))
              (by rw [card_insert_of_notMem hin, ce])
          rw [e', higher_sq, add_zero, twice]
        obtain ⟨l,hl⟩ := fill (E := E) sym irr deg _ W fw sz (r J) cycle
        exact ⟨l, fun _ _ s hs hi ht he =>
          hl s ((sub _ _).mpr ⟨hs,ht⟩) hi (by omega)⟩
      · refine ⟨fun _ => 0, fun h1 h2 _ _ _ _ h3 => ?_⟩
        exact (hj ⟨h1,h2,by omega⟩).elim
    choose l hl using build
    let b := fun J : Finset I => if J.card = n then l J else g J
    refine ⟨b, fun J hj h s hs hi ht he => ?_⟩
    have same : higher A b J s = higher A g J s := by
      refine sum_congr rfl fun i hi' => ?_
      have hne : (insert i J).card ≠ n := by
        rw [card_insert_of_notMem (mem_sdiff.mp hi').2]
        omega
      simp [b,hne]
    rw [same]
    by_cases h' : J.card = n
    · rw [show b J = l J from if_pos h']
      exact hl J hj h' s hs hi ht he
    · rw [show b J = g J from if_neg h']
      exact hg J hj (by omega) s hs hi ht he
  have all (m : ℕ) : ∃ g, ok (A.card+1-m) g := by
    induction m with
    | zero =>
      refine ⟨fun _ _ => 0, fun J hj h => ?_⟩
      have := card_le_card hj
      omega
    | succ m ih =>
      obtain ⟨g,hg⟩ := ih
      by_cases h : m ≤ A.card
      · apply step _ g
        rwa [show A.card + 1 - (m + 1) + 1 = A.card + 1 - m by omega]
      · rw [show A.card + 1 - (m+1) = A.card + 1 - m by omega]
        exact ⟨g,hg⟩
  obtain ⟨g,hg⟩ := all (A.card+1)
  have hi : Stable E ∅ := by simp [Stable]
  have eq := coc ∅ (empty_subset _) ∅ (empty_subset _) hi (by simp [hits]) rfl
  have z : higher A f ∅ ∅ = higher A (higher A g) ∅ ∅ := by
    refine sum_congr rfl fun i hh => ?_
    have h := hg {i} (singleton_subset_iff.mpr (mem_sdiff.mp hh).1) (by simp)
      ∅ (empty_subset _) hi (by simp [hits]) (by simp)
    have e : f {i} ∅ + higher A g {i} ∅ = 0 := h.symm.trans (by simp [d])
    change f (insert i ∅) ∅ = higher A g (insert i ∅) ∅
    rw [← add_zero (f _ _), ← twice (higher A g (insert i ∅) ∅), ← add_assoc,
      show f (insert i ∅) ∅ + higher A g (insert i ∅) ∅ = 0 from e, zero_add]
  rw [z,higher_sq] at eq
  simp [d] at eq

variable {G : SimpleGraph V} {u : V} {c : G.Walk u u}

omit [DecidableEq V] in
lemma rimTwo (hc : c.IsCycle) (x : V) (hx : x ∈ c.support) :
    ∃ a b, a ≠ b ∧ ∀ y, c.toSubgraph.Adj x y ↔ y = a ∨ y = b := by
  obtain ⟨a,b,h,he⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hx)
  refine ⟨a,b,h,fun y => ?_⟩
  change y ∈ c.toSubgraph.neighborSet x ↔ _
  rw [he]
  simp

lemma rimForest (hc : c.IsCycle) : Forest c.toSubgraph.Adj (c.support.toFinset.erase u) := by
  intro s hs hn
  by_contra! h
  have closed (x : V) (hx : x ∈ s) (y : V) (he : c.toSubgraph.Adj x y) : y ∈ s := by
    obtain ⟨a,b,_,hab⟩ := rimTwo hc x (List.mem_toFinset.mp (mem_of_mem_erase (hs hx)))
    obtain ⟨z,hz,hxz,hza⟩ := h x hx a
    obtain ⟨w,hw,hxw,hwb⟩ := h x hx b
    have ez := ((hab z).mp hxz).resolve_left hza
    have ew := ((hab w).mp hxw).resolve_right hwb
    rcases (hab y).mp he with rfl | rfl
    · exact ew ▸ hw
    · exact ez ▸ hz
  obtain ⟨x,hx⟩ := hn
  let X : c.toSubgraph.verts := ⟨x,c.mem_verts_toSubgraph.mpr
    (List.mem_toFinset.mp (mem_of_mem_erase (hs hx)))⟩
  let Y : c.toSubgraph.verts := ⟨u,c.start_mem_verts_toSubgraph⟩
  have prop {a b : c.toSubgraph.verts} (q : c.toSubgraph.coe.Walk a b)
      (ha : a.val ∈ s) : b.val ∈ s := by
    induction q with
    | nil => exact ha
    | cons e _ ih => exact ih (closed _ ha _ e)
  obtain ⟨q⟩ := c.toSubgraph_connected.preconnected X Y
  exact notMem_erase u _ (hs (show u ∈ s from prop q hx))



omit [DecidableEq V] in
lemma mass (R : Finset V) (p : V → I) (h : ∀ x ∈ R, 3 ≤ (R.filter fun y => p y = p x).card)
    (J : Finset I) (hj : J ⊆ R.image p) :
    3 * J.card ≤ (R.filter fun x => p x ∈ J).card := by
  let S := R.filter fun x => p x ∈ J
  have ht : ∀ x ∈ S, p x ∈ J := fun _ hx => (mem_filter.mp hx).2
  have e : (∑ i ∈ J, (S.filter fun x => p x = i).card) = S.card := by
    simpa using sum_fiberwise_of_maps_to ht (fun _ => (1 : ℕ))
  change _ ≤ S.card
  rw [← e, Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hj hi)
  apply le_trans (h x hx)
  apply card_le_card
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,he.symm ▸ hi⟩,he⟩

def Closed (R : Finset V) (E : V → V → Prop) (p : V → I) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ R, E x y → p y ∈ S.image p

-- First thin an independent hitting set to one site per component.
-- Then minimize among nonempty sets closed under the operation of going
-- to a rim neighbor and taking the representative of its component.
theorem selection (hc : c.IsCycle) (p : V → I)
    (h : ∀ x ∈ c.support.toFinset, 3 ≤ (c.support.toFinset.filter fun y => p y = p x).card) :
    let R := c.support.toFinset
    ∃ S ⊆ R, S.Nonempty ∧ Stable c.toSubgraph.Adj S ∧ Set.InjOn p S ∧
      Closed R c.toSubgraph.Adj p S ∧
      ∀ T ⊆ S, T.Nonempty → Closed R c.toSubgraph.Adj p T → S ⊆ T := by
  intro R
  let E := c.toSubgraph.Adj
  have deg (x : V) : ∃ a b, ∀ y, E x y → y = a ∨ y = b := by
    by_cases hx : x ∈ c.support
    · obtain ⟨a,b,_,he⟩ := rimTwo hc x hx
      exact ⟨a,b,fun y => (he y).mp⟩
    · exact ⟨x,x,fun _ e => (hx (c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert e))).elim⟩
  have size (J : Finset I) (hj : J ⊆ R.image p) :
      3 * J.card ≤ ((R.erase u).filter fun x => p x ∈ J).card + 1 := by
    have he : (R.erase u).filter (fun x => p x ∈ J) =
        (R.filter fun x => p x ∈ J).erase u := by ext; simp; tauto
    rw [he]
    apply (mass R p h J hj).trans
    by_cases hu : u ∈ R.filter fun x => p x ∈ J
    · rw [card_erase_of_mem hu]; omega
    · rw [erase_eq_of_notMem hu]; omega
  obtain ⟨s,hs,hi,hp⟩ := transversal (E := E) (fun {_ _} e => c.toSubgraph.symm.symm _ _ e)
    (fun x e => (c.toSubgraph.adj_sub e).ne rfl) deg _ (rimForest hc) p _ size
  let good := s.powerset.filter fun T => R.image p ⊆ T.image p
  obtain ⟨T,ht,hmin⟩ := exists_min_image good card
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hp⟩⟩
  obtain ⟨ht,htp⟩ := mem_filter.mp ht
  have ts := mem_powerset.mp ht
  have tr : T ⊆ R := ts.trans (hs.trans (erase_subset _ _))
  have inj : Set.InjOn p T := by
    intro x hx y hy he
    by_contra hn
    have sub : R.image p ⊆ (T.erase x).image p := by
      intro i hi'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (htp hi')
      by_cases ez : z = x
      · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨Ne.symm hn,hy⟩,by rw [ez,he]⟩
      · exact mem_image_of_mem p (mem_erase.mpr ⟨ez,hz⟩)
    exact (card_lt_card (erase_ssubset hx)).not_ge (hmin _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ts),sub⟩))
  obtain ⟨z,hz,_⟩ := mem_image.mp (htp (mem_image_of_mem p
    (show u ∈ R from List.mem_toFinset.mpr c.start_mem_support)))
  let D := T.powerset.filter fun B => B.Nonempty ∧ Closed R E p B
  have mem : T ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ⟨z,hz⟩,
    fun _ _ _ hy _ => htp (mem_image_of_mem p hy)⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image D card ⟨T,mem⟩
  obtain ⟨hst,hne,hcl⟩ := mem_filter.mp hS
  have st := mem_powerset.mp hst
  refine ⟨S,st.trans tr,hne,hi.sub (st.trans ts),inj.mono (by exact_mod_cast st),hcl,?_⟩
  intro B hb hn hc'
  exact (eq_of_subset_of_card_le hb (hm _ (mem_filter.mpr
    ⟨mem_powerset.mpr (hb.trans st),hn,hc'⟩))).ge

end Astra
namespace Astra
variable {V I : Type}

def Uses (l : List V) (a b : V) := ¬ l.IsChain
  (fun x y => ¬ (x = a ∧ y = b ∨ x = b ∧ y = a))

lemma uses_cons (x y : V) (l : List V) (a b : V) :
    Uses (x :: y :: l) a b ↔ (x = a ∧ y = b ∨ x = b ∧ y = a) ∨ Uses (y :: l) a b := by
  simp only [Uses, List.isChain_cons_cons]
  tauto

lemma uses_mem {l : List V} {x y : V} (h : Uses l x y) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [Uses] at h
  | cons a l ih =>
    cases l with
    | nil => simp [Uses] at h
    | cons b l =>
      rw [uses_cons] at h
      simp only [List.mem_cons] at *
      grind

lemma uses_head {x y z : V} {l : List V} (hn : (x::y::l).Nodup)
    (h : Uses (x::y::l) x z) : z = y := by
  rcases (uses_cons ..).mp h with (⟨_,rfl⟩|⟨rfl,he⟩)|h
  · rfl
  · exact he.symm
  · exact ((List.nodup_cons.mp hn).1 (uses_mem h).1).elim

lemma chain_join {R : V → V → Prop} (x y : V) (l t : List V) :
    List.IsChain R (l ++ x::y::t) ↔ (l ++ [x]).IsChain R ∧ R x y ∧ (y::t).IsChain R :=
  List.isChain_append_cons_cons

lemma uses_join (x y : V) (l t : List V) (a b : V) :
    Uses (l ++ x::y::t) a b ↔ Uses (l ++ [x]) a b ∨
      (x = a ∧ y = b ∨ x = b ∧ y = a) ∨ Uses (y::t) a b := by
  unfold Uses
  rw [chain_join]
  tauto

lemma uses_rev (l : List V) (a b : V) : Uses l.reverse a b ↔ Uses l a b := by
  unfold Uses
  rw [List.isChain_reverse]
  have h : (fun x y => ¬ (y = a ∧ x = b ∨ y = b ∧ x = a)) =
      (fun x y => ¬ (x = a ∧ y = b ∨ x = b ∧ y = a)) := by funext x y; apply propext; tauto
  rw [h]

-- The auxiliary graph retains all rim vertices. E is rim adjacency.
-- The extra edges of A join representatives in S to their own class.
-- Paths are stored with the moving endpoint first and fixed endpoint a last.
-- The edge ab and the rim edges disjoint from S must stay on the path.
structure Frame (V I : Type) where
  R : Finset V
  E : V → V → Prop
  p : V → I
  S : Finset V
  a : V
  b : V
  asel : a ∈ S
  bn : b ∉ S
  sub : S ⊆ R
  sy : ∀ {x y}, E x y → E y x
  mem : ∀ {x y}, E x y → y ∈ R
  diff : ∀ {x y}, E x y → p x ≠ p y
  two : ∀ x ∈ R, ∃ y z, y ≠ z ∧ ∀ v, E x v ↔ v = y ∨ v = z
  st : Stable E S
  inj : Set.InjOn p S
  cl : Closed R E p S

namespace Frame
variable (D : Frame V I)

def A (x y : V) := D.E x y ∨ ((x ∈ D.S ∨ y ∈ D.S) ∧ D.p x = D.p y ∧ x ≠ y)

lemma syA {x y : V} (h : D.A x y) : D.A y x := by
  rcases h with h | ⟨h,e,n⟩
  · exact Or.inl (D.sy h)
  · exact Or.inr ⟨h.symm,e.symm,n.symm⟩

lemma nA {x y : V} (h : D.A x y) : x ≠ y := by
  rcases h with h|h
  · exact fun e => D.diff h (congrArg _ e)
  · exact h.2.2

lemma stA {x y : V} (hx : x ∈ D.S) (hy : y ∈ D.S) : ¬ D.A x y := by
  rintro (h|⟨_,e,n⟩)
  · exact D.st _ hx _ hy h
  · exact n (D.inj hx hy e)

def lock (x y : V) := (x ∉ D.S ∧ y ∉ D.S ∧ D.E x y) ∨ (x = D.a ∧ y = D.b)

structure Good (l : List V) : Prop where
  nd : l.Nodup
  all : ∀ x, x ∈ l ↔ x ∈ D.R
  chain : l.IsChain D.A
  last : l.getLast? = some D.a
  mandatory : ∀ x y, D.lock x y → Uses l x y
  first : ∃ x y t, l = x::y::t ∧ x ∉ D.S

def Vote (l : List V) (z : V) := ∃ x y t, l = x::y::t ∧ D.A x z ∧ z ≠ y

lemma possibilities {l : List V} (h : D.Good l) :
    ∃ v w, v ≠ w ∧ v ∈ D.S ∧ w ∈ D.S ∧ ∀ z, D.Vote l z ↔ z = v ∨ z = w := by
  obtain ⟨x,y,t,rfl,hx⟩ := h.first
  have hr := (h.all x).mp (by simp)
  obtain ⟨v,w,n,he⟩ := D.two x hr
  have free (z : V) (ha : D.A x z) (hn : z ≠ y) : z ∈ D.S := by
    rcases ha with ha | ha
    · by_contra hz
      exact hn (uses_head h.nd (h.mandatory x z (Or.inl ⟨hx,hz,ha⟩)))
    · exact ha.1.resolve_left hx
  obtain ⟨z,hz,hs⟩ : ∃ z, D.E x z ∧ z ∈ D.S := by
    by_cases e : v = y
    · have hh := (he w).mpr (Or.inr rfl)
      exact ⟨w,hh,free _ (Or.inl hh) (by grind)⟩
    · have hh := (he v).mpr (Or.inl rfl)
      exact ⟨v,hh,free _ (Or.inl hh) e⟩
  obtain ⟨s,hss,ep⟩ := mem_image.mp (D.cl z hs x hr (D.sy hz))
  have vs : v ≠ s := fun e => D.diff ((he v).mpr (Or.inl rfl)) (by rw [e,ep])
  have ws : w ≠ s := fun e => D.diff ((he w).mpr (Or.inr rfl)) (by rw [e,ep])
  have iffA (u : V) : D.A x u ↔ u = v ∨ u = w ∨ u = s := by
    constructor
    · rintro (h'|⟨hh,eq,_⟩)
      · exact ((he u).mp h').elim Or.inl (fun e => Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (D.inj (hh.resolve_left hx) hss (eq.symm.trans ep.symm)))
    · rintro (e|e|rfl)
      · exact Or.inl ((he u).mpr (.inl e))
      · exact Or.inl ((he u).mpr (.inr e))
      · exact Or.inr ⟨.inr hss,ep.symm,ne_of_mem_of_not_mem hss hx |>.symm⟩
  have vote (u : V) : D.Vote (x::y::t) u ↔ D.A x u ∧ u ≠ y := by simp [Vote]
  have yy := (iffA y).mp (List.isChain_cons_cons.mp h.chain).1
  suffices ∃ i j, i ≠ j ∧ ∀ u, D.Vote (x::y::t) u ↔ u = i ∨ u = j by
    obtain ⟨i,j,hij,hh⟩ := this
    exact ⟨i,j,hij,(vote _ |>.mp ((hh i).mpr (.inl rfl))).elim (free i),
      (vote _ |>.mp ((hh j).mpr (.inr rfl))).elim (free j),hh⟩
  rcases yy with rfl|rfl|rfl
  · exact ⟨w,s,ws,fun u => by rw [vote,iffA]; grind⟩
  · exact ⟨v,s,vs,fun u => by rw [vote,iffA]; grind⟩
  · exact ⟨v,w,n,fun u => by rw [vote,iffA]; grind⟩

def Flip (z : V) (l m : List V) := ∃ r t : List V, l = r ++ z::t ∧ m = r.reverse ++ z::t

lemma flip_unique {l m k : List V} {z : V} (h : l.Nodup) (hm : Flip z l m) (hk : Flip z l k) :
    m = k := by
  obtain ⟨r,t,rfl,rfl⟩ := hm
  obtain ⟨a,b,e,rfl⟩ := hk
  have hn : z ∉ r := fun he => List.disjoint_of_nodup_append h he (by simp)
  have ht := (List.nodup_cons.mp h.of_append_right).1
  obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem hn ht).mp e
  rfl

lemma flip_symm {l m : List V} {z : V} (h : Flip z l m) : Flip z m l := by
  obtain ⟨r,t,rfl,rfl⟩ := h
  exact ⟨r.reverse,t,rfl,by simp⟩

end Frame
namespace Frame
variable (D : Frame V I)

lemma rotate {l : List V} {z : V} (h : D.Good l) (hv : D.Vote l z) (hne : z ≠ D.a) :
    ∃ m, Flip z l m ∧ D.Good m ∧ D.Vote m z ∧ l ≠ m := by
  obtain ⟨v,w,_,hs,ht,hvw⟩ := D.possibilities h
  have hz : z ∈ D.S := ((hvw _).mp hv).elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ ht)
  obtain ⟨x,y,t,rfl,ha,hny⟩ := hv
  have nx := D.nA ha
  have hm : z ∈ t := by
    have hh := (h.all z).mpr (D.sub hz)
    simp [Ne.symm nx,hny] at hh
    exact hh
  obtain ⟨r,k,rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨q,u,eq⟩ : ∃ q : List V, ∃ u, y::r = q ++ [u] := by
    cases he : (y::r).reverse with
    | nil => simp at he
    | cons a b => exact ⟨b.reverse,a,by simpa using congrArg List.reverse he⟩
  have en : x::y::(r ++ z::k) = (x::q) ++ u::z::k := by
    rw [show y::(r ++ z::k) = (y::r) ++ z::k from rfl,eq]
    simp
  rw [en] at h ⊢
  let m := (u::q.reverse) ++ x::z::k
  have pm : m.Perm ((x::q) ++ u::z::k) := by
    simpa [m] using (List.reverse_perm ((x::q) ++ [u])).append_right (z::k)
  have hch := (chain_join _ _ _ _).mp h.chain
  have nu := D.nA hch.2.1
  have ne : x ≠ u := fun e => (List.nodup_cons.mp h.nd).1 (by simp [e])
  have hrev : ((u::q.reverse) ++ [x]).IsChain D.A := by
    have h' := (List.isChain_reverse (R := D.A)).mpr (hch.1.imp (fun _ _ e => D.syA e))
    simpa using h'
  have hx : u ∉ D.S := fun hu => D.stA hu hz hch.2.1
  refine ⟨m,⟨(x::q) ++ [u],k,by simp,by simp [m]⟩,
    ⟨pm.nodup_iff.mpr h.nd,fun i => pm.mem_iff.trans (h.all i),
      (chain_join _ _ _ _).mpr ⟨hrev,ha,hch.2.2⟩,?_,?_,?_⟩,?_,?_⟩
  · have hh := h.last
    rw [List.getLast?_append] at hh
    change ((u::q.reverse) ++ x::z::k).getLast? = some D.a
    rw [List.getLast?_append]
    simpa [List.getLast?_cons] using hh
  · intro i j hij
    have old := (uses_join ..).mp (h.mandatory _ _ hij)
    apply (uses_join ..).mpr
    rcases old with ho | ho | ho
    · left
      simpa using (uses_rev _ _ _).mpr ho
    · have hb := D.bn
      have ha' := D.asel
      unfold lock at hij
      have hun : u ∉ D.S := hx
      grind
    · exact .inr (.inr ho)
  · cases he : q.reverse with
    | nil => exact ⟨u,x,z::k,by simp [m,he],hx⟩
    | cons b c => exact ⟨u,b,c ++ x::z::k,by simp [m,he],hx⟩
  · cases he : q.reverse with
    | nil => exact ⟨u,x,z::k,by simp [m,he],hch.2.1,nx.symm⟩
    | cons b c =>
      have nn : z ∉ q := fun he' => List.disjoint_of_nodup_append h.nd
        (show z ∈ x::q by simp [he']) (by simp)
      have nb : z ≠ b := fun e => nn (List.mem_reverse.mp (by rw [he]; simp [e]))
      exact ⟨u,b,c ++ x::z::k,by simp [m,he],hch.2.1,nb⟩
  · simp [m,ne]

end Frame
namespace Frame
variable (D : Frame V I)

-- Each path has two unused choices at the moving endpoint. For a fixed
-- pivot other than a, reversing the initial segment pairs these choices.
-- Hence the number of paths that can close at a is even.
theorem second {l : List V} (h : D.Good l) (hv : D.Vote l D.a) :
    ∃ m, D.Good m ∧ D.Vote m D.a ∧ l ≠ m := by
  classical
  let P := l.permutations.toFinset.filter D.Good
  have hp (m : List V) : m ∈ P ↔ D.Good m := by
    refine ⟨fun e => (mem_filter.mp e).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr
      ((List.perm_ext_iff_of_nodup e.nd h.nd).mpr fun i => (e.all i).trans (h.all i).symm))
  let val := fun m i => if D.Vote m i then (1 : F) else 0
  have total : ∑ i ∈ D.S, ∑ m ∈ P, val m i = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro m hm
    obtain ⟨v,w,n,hs,ht,hw⟩ := D.possibilities ((hp m).mp hm)
    have eq : D.S.filter (D.Vote m) = {v,w} := by ext; simp [hw]; grind
    unfold val
    rw [← sum_filter, eq, sum_pair n, twice]
  have cancel (z : V) (hn : z ≠ D.a) : ∑ m ∈ P, val m z = 0 := by
    unfold val
    rw [← sum_filter]
    let Q := P.filter fun m => D.Vote m z
    have rot (m : List V) (hm : m ∈ Q) : ∃ r, Flip z m r ∧ r ∈ Q ∧ m ≠ r := by
      obtain ⟨hm,hz⟩ := mem_filter.mp hm
      obtain ⟨r,e,hr,hrz,n⟩ := D.rotate ((hp m).mp hm) hz hn
      exact ⟨r,e,mem_filter.mpr ⟨(hp _).mpr hr,hrz⟩,n⟩
    let g := fun m h' => (rot m h').choose
    have spec (m) (h' : m ∈ Q) : Flip z m (g m h') ∧ g m h' ∈ Q ∧ m ≠ g m h' :=
      (rot m h').choose_spec
    refine sum_involution g (fun _ _ => twice _) (fun m hm _ => (spec m hm).2.2.symm)
      (fun m hm => (spec m hm).2.1) ?_
    intro m hm
    have hh := (spec m hm).2.1
    exact flip_unique ((hp _).mp (mem_filter.mp hh).1).nd (spec _ hh).1
      (flip_symm (spec _ hm).1)
  rw [sum_eq_single_of_mem D.a D.asel (fun z _ hn => cancel z hn)] at total
  by_contra! hall
  rw [sum_eq_single_of_mem l ((hp _).mpr h)] at total
  · simp [val,hv] at total
  · intro m hm ne
    exact if_neg (fun e => ne (hall _ ((hp _).mp hm) e).symm)

end Frame

end Astra
namespace Astra
variable {V : Type} {G K : SimpleGraph V} {x y : V}

lemma walkList (x : V) (m : List V) (y : V) (h : (x :: (m ++ [y])).IsChain G.Adj) :
    ∃ q : G.Walk x y, q.support = x :: (m ++ [y]) := by
  induction m generalizing x with
  | nil => exact ⟨(List.isChain_cons_cons.mp h).1.toWalk,by simp⟩
  | cons a m ih =>
    obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp h
    obtain ⟨q,hq⟩ := ih a hb
    exact ⟨.cons ha q,by simp [hq]⟩

lemma cycleBound {u : V} {c : G.Walk u u} (h : IsLongestCycle c)
    (x : V) (m : List V) (hch : (x :: (m ++ [x])).IsChain G.Adj)
    (nd : m.Nodup) (hn : x ∉ m) : m.length + 1 ≤ c.length := by
  by_contra! lt
  obtain ⟨q,hq⟩ := walkList _ _ _ hch
  have l := q.length_support
  rw [hq] at l
  simp at l
  have hh := h.1.three_le_length
  apply lt.not_ge
  have eq : q.length = m.length+1 := by omega
  rw [← eq]
  apply h.2
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_,by omega⟩
  have nn : ¬q.Nil := by intro e; cases e; simp at eq
  rw [Walk.isPath_def]
  have e := congrArg List.tail (Walk.cons_support_tail nn)
  rw [hq] at e
  simp only [List.tail_cons] at e
  rw [e]
  simp [List.nodup_append,nd]
  exact fun a ha e => hn (e ▸ ha)

lemma middle {R : V → V → Prop} {l : List V} {x y z : V} (h : (x::(l ++ [y])).IsChain R)
    (nd : (x::(l ++ [y])).Nodup) (hz : z ∈ l) :
    ∃ a b, a ≠ b ∧ R a z ∧ R z b := by
  obtain ⟨r,t,rfl⟩ := List.mem_iff_append.mp hz
  obtain ⟨s,a,hs⟩ : ∃ s : List V, ∃ a, x::r = s ++ [a] := by
    cases he : (x::r).reverse with
    | nil => simp at he
    | cons a b => exact ⟨b.reverse,a,by simpa using congrArg List.reverse he⟩
  obtain ⟨b,u,hu⟩ : ∃ b u, t ++ [y] = b :: u := by
    cases t with
    | nil => exact ⟨y,[],rfl⟩
    | cons b t => exact ⟨b,_,rfl⟩
  have e : x :: ((r ++ z::t) ++ [y]) = s ++ a::z::b::u := by
    rw [List.append_assoc, List.cons_append,hu]
    simpa using congrArg (· ++ z::b::u) hs
  rw [e] at h nd
  obtain ⟨_,ha,hb⟩ := List.isChain_append_cons_cons.mp h
  exact ⟨a,b,fun he => (List.nodup_cons.mp nd.of_append_right).1 (by simp [he]),
    ha,(List.isChain_cons_cons.mp hb).1⟩

lemma compChain {l : List V} (h : (x::l).IsChain K.Adj) (z : V) (hz : z ∈ x::l) :
    K.connectedComponentMk x = K.connectedComponentMk z := by
  induction l generalizing x with
  | nil => simp at hz; rw [hz]
  | cons y l ih =>
    obtain ⟨e,h⟩ := List.isChain_cons_cons.mp h
    rcases List.mem_cons.mp hz with rfl|hz
    · rfl
    · exact (ConnectedComponent.sound e.reachable).trans (ih h hz)

variable [Fintype V] [DecidableEq V]

structure Leaves (G K : SimpleGraph V) (R : Finset V) : Prop where
  inc : ∀ ⦃x y⦄, K.Adj x y → G.Adj x y ∧ ¬(x ∈ R ∧ y ∈ R)
  leaf : ∀ x ∈ R, (K.neighborSet x).ncard ≤ 1

omit [DecidableEq V] in
lemma route {R : Finset V} (H : Leaves G K R) (hx : x ∈ R) (hy : y ∈ R) (hn : x ≠ y)
    (he : K.connectedComponentMk x = K.connectedComponentMk y) :
    ∃ l : List V, 1 ≤ l.length ∧ l.Nodup ∧ (x::(l ++ [y])).IsChain G.Adj ∧
      ∀ z ∈ l, z ∉ R ∧ K.connectedComponentMk x = K.connectedComponentMk z := by
  obtain ⟨q,hq⟩ := (ConnectedComponent.exact he).exists_isPath
  cases q with
  | nil => exact (hn rfl).elim
  | @cons _ b _ e q =>
    let l := q.support.dropLast
    have hh : q.support = l ++ [y] := q.dropLast_support_concat.symm
    have nd := hq.support_nodup
    have hc := (Walk.cons e q).isChain_adj_support
    rw [Walk.support_cons, hh] at nd hc
    have len : 1 ≤ l.length := by
      by_contra! h
      have hnil : l = [] := List.length_eq_zero_iff.mp (by omega)
      have he' := q.start_mem_support
      rw [hh,hnil] at he'
      have eq : b = y := by simpa using he'
      exact (H.inc e).2 ⟨hx,eq.symm ▸ hy⟩
    refine ⟨l,len,(List.nodup_cons.mp nd).2.of_append_left,hc.imp (fun _ _ e => (H.inc e).1),?_⟩
    intro z hz
    obtain ⟨i,j,ne,hi,hj⟩ := middle hc nd hz
    refine ⟨fun h => ne ((Set.ncard_le_one_iff (Set.toFinite _)).mp (H.leaf _ h)
      hi.symm hj),compChain hc z (by simp [hz])⟩
omit [DecidableEq V] in
-- Replace one visit x,s,y to a representative. With two rim edges keep s.
-- With two class edges use an exterior path from x to y. With one of each
-- retain s and use an exterior path on the other side, gaining a vertex.
lemma segment {R : Finset V} (H : Leaves G K R) {s : V} (hs : s ∈ R)
    (hx : x ∈ R) (hy : y ∈ R) (n : x ≠ y)
    (E : V → V → Prop) (inc : ∀ {a b}, E a b → G.Adj a b)
    (ax : E s x ∨ (K.connectedComponentMk s = K.connectedComponentMk x ∧ s ≠ x))
    (ay : E s y ∨ (K.connectedComponentMk s = K.connectedComponentMk y ∧ s ≠ y)) :
    ∃ t : List V, 1 ≤ t.length ∧ t.Nodup ∧ (x::(t ++ [y])).IsChain G.Adj ∧
      (∀ z ∈ t, z = s ∨ z ∉ R ∧ K.connectedComponentMk s = K.connectedComponentMk z) ∧
      (t.length = 1 → (E s x ↔ E s y)) := by
  by_cases ex : E s x
  · by_cases ey : E s y
    · exact ⟨[s],by simp,by simp,by simp [List.isChain_cons_cons,(inc ex).symm,inc ey],
        by simp,by simp [ex,ey]⟩
    · obtain ⟨e,ne⟩ := ay.resolve_left ey
      obtain ⟨l,hl,nd,ch,hh⟩ := route H hs hy ne e
      have out : s ∉ l := fun h => (hh s h).1 hs
      refine ⟨s::l,by simp,by simp [nd,out],?_,?_,by intro h; simp only [List.length_cons] at h; omega⟩
      · exact List.isChain_cons_cons.mpr ⟨(inc ex).symm,ch⟩
      · intro z hz
        exact (List.mem_cons.mp hz).imp id (hh z)
  · obtain ⟨e,ne⟩ := ax.resolve_left ex
    by_cases ey : E s y
    · obtain ⟨l,hl,nd,ch,hh⟩ := route H hx hs ne.symm e.symm
      have out : s ∉ l := fun h => (hh s h).1 hs
      refine ⟨l ++ [s],by simp,List.nodup_append'.mpr ⟨nd,by simp,?_⟩,?_,?_,by intro h; simp only [List.length_append,List.length_cons] at h; omega⟩
      · intro a ha hb
        exact (hh _ ha).1 (by rw [show a = s by simpa using hb]; exact hs)
      · have h' := (List.isChain_append_cons_cons (l₁ := x::l) (l₂ := [])).mpr
          (show ((x::l) ++ [s]).IsChain G.Adj ∧ G.Adj s y ∧ [y].IsChain G.Adj from
            ⟨ch,inc ey,by simp⟩)
        simpa using h'
      · intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact .inr ⟨(hh z hz).1,e.trans (hh z hz).2⟩
        · exact .inl (by simpa using hz)
    · obtain ⟨f,_⟩ := ay.resolve_left ey
      obtain ⟨l,hl,nd,ch,hh⟩ := route H hx hy n (e.symm.trans f)
      exact ⟨l,hl,nd,ch,fun z hz => .inr ⟨(hh z hz).1,e.trans (hh z hz).2⟩,by simp [ex,ey]⟩

omit [DecidableEq V] [Fintype V] in
lemma listBound {u : V} {c : G.Walk u u} (h : IsLongestCycle c)
    (x : V) (l : List V) (hch : (x :: l).IsChain G.Adj)
    (nd : l.Nodup) (last : l.getLast? = some x) : l.length ≤ c.length := by
  obtain ⟨m,rfl⟩ := List.getLast?_eq_some_iff.mp last
  have hn : x ∉ m := fun he => List.disjoint_of_nodup_append nd he (by simp)
  simpa using cycleBound h x m hch nd.of_append_left hn
namespace Frame
variable {I : Type} (D : Frame V I)

def Uniform (B : V → Prop) (x y : V) :=
  (x ∈ D.S → (B x ↔ D.E x y)) ∧ (y ∈ D.S → (B y ↔ D.E y x))

omit [Fintype V] in
lemma modifyUniform {s : V} {l : List V} (hn : s ∉ l) {B : V → Prop}
    (hc : l.IsChain (D.Uniform B)) (b : Prop) :
    l.IsChain (D.Uniform (Function.update B s b)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y t =>
      obtain ⟨h,hc⟩ := List.isChain_cons_cons.mp hc
      have nx : x ≠ s := by grind
      have ny : y ≠ s := by grind
      exact List.isChain_cons_cons.mpr ⟨by simpa [Uniform,nx,ny] using h,ih (by grind) hc⟩

variable (D : Frame V K.ConnectedComponent)
-- Distinct representatives have disjoint exterior components. In a tie,
-- Uniform records that each representative uses either two rim edges
-- or two class edges. B is true for the former.
set_option maxHeartbeats 1400000 in
lemma liftPath (H : Leaves G K D.R) (ep : D.p = K.connectedComponentMk)
    (inc : ∀ {a b}, D.E a b → G.Adj a b)
    (l : List V) (x : V) (hx : x ∈ D.R) (nx : x ∉ D.S)
    (hr : ∀ y ∈ l, y ∈ D.R) (nd : l.Nodup)
    (hl : ∀ y, l.getLast? = some y → y ∉ D.S)
    (lo : ∀ z r, l = z::x::r → False)
    (ch : (x::l).IsChain D.A) :
    ∃ m : List V, l.length ≤ m.length ∧ m.Nodup ∧ m.getLast? = l.getLast? ∧
      (x::m).IsChain G.Adj ∧
      (∀ z ∈ m, z ∈ l ∨ (z ∉ D.R ∧ ∃ s ∈ l, s ∈ D.S ∧ D.p s = D.p z)) ∧
      (l.length = m.length → ∃ B, (x::l).IsChain (D.Uniform B)) := by
  induction l using List.twoStepInduction generalizing x with
  | nil => exact ⟨[],le_rfl,by simp,rfl,by simp,by simp,fun _ => ⟨fun _ => False,by simp⟩⟩
  | singleton y =>
    have ny := hl y rfl
    have h := (List.isChain_cons_cons.mp ch).1
    have e := h.resolve_right (fun h => h.1.elim nx ny)
    exact ⟨[y],le_rfl,nd,rfl,List.isChain_cons_cons.mpr ⟨inc e,by simp⟩,
      fun _ h => .inl h,fun _ => ⟨fun _ => False,by simp [List.isChain_cons_cons,Uniform,nx,ny]⟩⟩
  | cons_cons s y l ih ih' =>
    obtain ⟨hs,ht⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨hsy,hy⟩ := List.isChain_cons_cons.mp ht
    obtain ⟨ns,nd'⟩ := List.nodup_cons.mp nd
    have sr := hr s (by simp)
    have yr := hr y (by simp)
    by_cases sel : s ∈ D.S
    · have ny : y ∉ D.S := fun h => D.stA sel h hsy
      have ne : x ≠ y := by
        intro e
        subst y
        exact lo s l rfl
      have ax : D.E s x ∨ (K.connectedComponentMk s = K.connectedComponentMk x ∧ s ≠ x) := by
        rw [← ep]
        exact (D.syA hs).imp_right And.right
      have ay : D.E s y ∨ (K.connectedComponentMk s = K.connectedComponentMk y ∧ s ≠ y) := by
        rw [← ep]
        exact hsy.imp_right And.right
      obtain ⟨t,lt,nt,ct,mt,et⟩ := segment H sr hx yr ne D.E inc ax ay
      have hlast : ∀ z, l.getLast? = some z → z ∉ D.S := by
        intro z hz
        apply hl z
        rw [List.getLast?_cons_cons,List.getLast?_cons,hz]; simp
      obtain ⟨m,lm,nm,em,cm,mm,eq⟩ := ih y yr ny
        (fun z hz => hr z (by simp [hz])) (List.nodup_cons.mp nd').2 hlast
        (fun z r h => (List.nodup_cons.mp nd').1 (by rw [h]; simp)) hy
      have dj : t.Disjoint m := by
        intro z hz hm
        rcases mt z hz with rfl | ⟨out,e⟩
        · exact (mm _ hm).elim (fun h => ns (List.mem_cons_of_mem _ h)) (fun h => h.1 sr)
        rcases mm _ hm with h | ⟨_,w,hw,sw,ew⟩
        · exact out (hr _ (by simp [h]))
        rw [← ep] at e
        have ee := D.inj sel sw (e.trans ew.symm)
        exact ns (by simp [ee,hw])
      refine ⟨t ++ y::m,by simp; omega,List.nodup_append'.mpr ⟨nt,List.nodup_cons.mpr ⟨?_,nm⟩,?_⟩,
        ?_,?_,?_,?_⟩
      · intro h
        exact (mm _ h).elim (List.nodup_cons.mp nd').1 (fun h => h.1 yr)
      · intro z hz h
        rcases List.mem_cons.mp h with rfl|hm
        · exact (mt _ hz).elim (fun e => ns (by simp [e])) (fun h => h.1 yr)
        · exact dj hz hm
      · rw [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_cons, em]
        simp [List.getLast?_cons]
      · have cc := List.IsChain.append_overlap (l₁ := x::t) (l₂ := [y]) (l₃ := m)
          ct cm (by simp)
        simpa using cc
      · intro z hz
        rcases List.mem_append.mp hz with h|h
        · rcases mt z h with rfl|⟨out,e⟩
          · exact Or.inl (by simp)
          · exact Or.inr ⟨out,s,by simp,sel,by rw [ep,e]⟩
        rcases List.mem_cons.mp h with rfl|h
        · exact Or.inl (by simp)
        rcases mm _ h with h|⟨out,w,hw,sw,e⟩
        · exact Or.inl (by simp [h])
        · exact Or.inr ⟨out,w,by simp [hw],sw,e⟩
      · intro e
        simp at e
        obtain ⟨B,hb⟩ := eq (by omega)
        refine ⟨Function.update B s (D.E s x),List.isChain_cons_cons.mpr
          ⟨by simp [Uniform,nx],List.isChain_cons_cons.mpr ⟨?_,D.modifyUniform ns hb _⟩⟩⟩
        simp [Uniform,ny,et (by omega)]
    · have e := hs.resolve_right (fun h => h.1.elim nx sel)
      obtain ⟨m,lm,nm,em,cm,mm,eq⟩ := ih' y s sr sel (fun z hz => hr _ (List.mem_cons_of_mem _ hz))
        nd' (fun z hz => hl z (by simpa using hz))
        (fun z r h => ns (by rw [h]; simp)) ht
      refine ⟨s::m,by simpa using lm,List.nodup_cons.mpr ⟨fun h => (mm _ h).elim ns (fun h => h.1 sr),nm⟩,
        ?_,List.isChain_cons_cons.mpr ⟨inc e,cm⟩,?_,?_⟩
      · simp [List.getLast?_cons,em]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact .inl (by simp)
        rcases mm _ h with h|⟨out,w,hw,sw,e⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr ⟨out,w,List.mem_cons_of_mem _ hw,sw,e⟩
      · intro he
        obtain ⟨B,hb⟩ := eq (by simpa using he)
        exact ⟨B,List.isChain_cons_cons.mpr ⟨by simp [Uniform,nx,sel],hb⟩⟩

end Frame
end Astra
namespace Astra
namespace Frame
variable {V I : Type} (D : Frame V I)

def Minimal := ∀ T ⊆ D.S, T.Nonempty → Closed D.R D.E D.p T → D.S ⊆ T

-- In a tie the switched representatives form a closed set. Each of their
-- rim neighbors has lost a rim edge, so it must connect to a switched
-- representative of its own class. Minimality and the fixed edge ab
-- exclude a nonempty switched set.
theorem allRim (min : D.Minimal) (B : V → Prop) (ha : B D.a)
    (deg : ∀ x ∈ D.R, ∃ i j, i ≠ j ∧ D.A x i ∧ D.Uniform B x i ∧ D.A x j ∧ D.Uniform B x j)
    (x y : V) (h : D.A x y) (u : D.Uniform B x y) : D.E x y := by
  classical
  let T := D.S.filter fun s => ¬ B s
  have cl : Closed D.R D.E D.p T := by
    intro s hs z hz he
    obtain ⟨ss,bs⟩ := mem_filter.mp hs
    have nz : z ∉ D.S := fun e => D.st _ ss _ e he
    obtain ⟨i,j,n,ai,ui,aj,uj⟩ := deg z hz
    have ni : i ≠ s := by
      intro e
      subst i
      exact bs ((ui.2 ss).mpr he)
    have nj : j ≠ s := by
      intro e
      subst j
      exact bs ((uj.2 ss).mpr he)
    have claim (v : V) (av : D.A z v) (uv : D.Uniform B z v) (nv : ¬ D.E z v) :
        D.p z ∈ T.image D.p := by
      obtain ⟨f,e,_⟩ := av.resolve_left nv
      have sv := f.resolve_left nz
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨sv,fun bv => nv (D.sy ((uv.2 sv).mp bv))⟩,e.symm⟩
    by_cases hi : D.E z i
    · by_cases hj : D.E z j
      · obtain ⟨a,b,_,e⟩ := D.two z hz
        have := (e i).mp hi
        have := (e j).mp hj
        have := (e s).mp (D.sy he)
        grind
      · exact claim _ aj uj hj
    · exact claim _ ai ui hi
  have bound (v : V) (hv : v ∈ D.S) : B v := by
    by_contra hb
    exact (mem_filter.mp (min T (filter_subset _ _) ⟨v,mem_filter.mpr ⟨hv,hb⟩⟩ cl D.asel)).2 ha
  rcases h with h|⟨h|h,_⟩
  · exact h
  · exact (u.1 h).mp (bound x h)
  · exact D.sy ((u.2 h).mp (bound y h))

end Frame

end Astra
namespace Astra
variable {V I : Type}
lemma use_rel {P : V → V → Prop} (sy : ∀ {x y}, P x y → P y x)
    {l : List V} (ch : l.IsChain P) {i j : V} (hu : Uses l i j) : P i j := by
  induction l with
  | nil => simp [Uses] at hu
  | cons x l ih =>
    cases l with
    | nil => simp [Uses] at hu
    | cons y t =>
      obtain ⟨h,ch⟩ := List.isChain_cons_cons.mp ch
      rcases (uses_cons ..).mp hu with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|h'
      · exact h
      · exact sy h
      · exact ih ch h'

namespace Frame
variable [DecidableEq V] (D : Frame V I)

omit [DecidableEq V] in
lemma pureRim (min : D.Minimal) (ab : D.E D.a D.b)
    {l : List V} {x : V} (good : D.Good (x::l)) (len : 3 ≤ l.length + 1)
    (chain : (x::(l ++ [x])).IsChain D.A) (B : V → Prop)
    (unif : (x::(l ++ [x])).IsChain (D.Uniform B)) :
    (x::(l ++ [x])).IsChain D.E := by
  classical
  let J : SimpleGraph V := {
    Adj i j := D.A i j ∧ D.Uniform B i j
    symm := ⟨fun _ _ h => ⟨D.syA h.1,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => D.nA h.1 rfl⟩ }
  have comb : (x::(l ++ [x])).IsChain J.Adj := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at chain unif ⊢
    intro i j p q e
    exact ⟨chain e,unif e⟩
  have ea : J.Adj D.a D.b :=
    use_rel (P := J.Adj) (fun {_ _} h => h.symm)
      (show ((x::l) ++ [x]).IsChain J.Adj from comb).left_of_append
      (good.mandatory _ _ (Or.inr ⟨rfl,rfl⟩))
  have ba : B D.a := (show D.Uniform B D.a D.b from ea.2).1 D.asel |>.mpr ab
  obtain ⟨q,hq⟩ := walkList (G := J) x l x comb
  have hcy : q.IsCycle := by
    have hh := q.length_support
    rw [hq] at hh
    simp at hh
    have hn : ¬q.Nil := by intro e; cases e; simp at hh
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    have e := congrArg List.tail (Walk.cons_support_tail hn)
    rw [hq] at e
    simp only [List.tail_cons] at e
    rw [e]
    exact ⟨List.nodup_append_comm.mp (show ([x] ++ l).Nodup from good.nd),by omega⟩
  apply comb.imp
  intro i j h
  apply D.allRim min B ba _ i j h.1 h.2
  intro z hz
  have mem : z ∈ q.support := by
    rw [hq]
    exact List.mem_append_left [x] ((good.all _).mpr hz)
  obtain ⟨a,b,n,e⟩ := rimTwo hcy z mem
  have a1 : J.Adj z a := q.toSubgraph.adj_sub ((e _).mpr (.inl rfl))
  have a2 : J.Adj z b := q.toSubgraph.adj_sub ((e _).mpr (.inr rfl))
  exact ⟨a,b,n,a1.1,a1.2,a2.1,a2.2⟩

omit [DecidableEq V] in
lemma uniquePath {x y : V} {l m : List V}
    (n : (x::y::l).Nodup) (n' : (x::y::m).Nodup)
    (c : (x::y::l).IsChain D.E) (c' : (x::y::m).IsChain D.E)
    (len : l.length = m.length) : l = m := by
  induction l generalizing x y m with
  | nil => simpa using len.symm
  | cons z l ih =>
    cases m with
    | nil => simp at len
    | cons w m =>
      obtain ⟨e,h⟩ := List.isChain_cons_cons.mp c
      obtain ⟨_,h'⟩ := List.isChain_cons_cons.mp c'
      have nz : x ≠ z := fun e => (List.nodup_cons.mp n).1 (by simp [e])
      have nw : x ≠ w := fun e => (List.nodup_cons.mp n').1 (by simp [e])
      obtain ⟨a,b,_,eq⟩ := D.two _ (D.mem e)
      have ex := (eq _).mp (D.sy e)
      have ez := (eq _).mp (List.isChain_cons_cons.mp h).1
      have ew := (eq _).mp (List.isChain_cons_cons.mp h').1
      have zw : z = w := by grind
      subst w
      rw [ih (List.nodup_cons.mp n).2 (List.nodup_cons.mp n').2 h h' (by simpa using len)]

end Frame

end Astra
namespace Astra
namespace Frame
variable (D : Frame V I)

lemma same {l m : List V} (h : D.Good l) (h' : D.Good m)
    (c : l.IsChain D.E) (c' : m.IsChain D.E) : l = m := by
  have head (r : List V) (hr : D.Good r) : ∃ t, r.reverse = D.a::D.b::t := by
    obtain ⟨q,eq⟩ := List.getLast?_eq_some_iff.mp hr.last
    have e : r.reverse = D.a::q.reverse := by simp [eq]
    have u := (uses_rev r _ _).mpr (hr.mandatory _ _ (Or.inr ⟨rfl,rfl⟩))
    have n : r.reverse.Nodup := by simpa using hr.nd
    rw [e] at u n
    cases he : q.reverse with
    | nil => rw [he] at u; simp [Uses] at u
    | cons y t =>
      rw [he] at u n
      exact ⟨t,by rw [e,he,uses_head n u]⟩
  obtain ⟨p,hp⟩ := head l h
  obtain ⟨q,hq⟩ := head m h'
  have a : l.reverse.Nodup := by simpa using h.nd
  have b : m.reverse.Nodup := by simpa using h'.nd
  have e : l.reverse.IsChain D.E := List.isChain_reverse.mpr (c.imp (fun _ _ z => D.sy z))
  have f : m.reverse.IsChain D.E := List.isChain_reverse.mpr (c'.imp (fun _ _ z => D.sy z))
  have len := ((List.perm_ext_iff_of_nodup h.nd h'.nd).mpr
    fun i => (h.all i).trans (h'.all i).symm).length_eq
  have eq : l.reverse.length = m.reverse.length := by simpa using len
  rw [hp] at a e eq
  rw [hq] at b f eq
  exact List.reverse_injective (by rw [hp,hq,D.uniquePath a b e f (by simpa using eq)])

end Frame

variable {G K : SimpleGraph V} [Fintype V] [DecidableEq V]

-- A second closing path lifts to a cycle at least as long as the rim.
-- Equality would force it to follow the rim from the same fixed edge,
-- which determines the entire path.
theorem contradiction {u : V} {c : G.Walk u u} (hc : IsLongestCycle c)
    (D : Frame V K.ConnectedComponent) (min : D.Minimal)
    (H : Leaves G K D.R) (ep : D.p = K.connectedComponentMk)
    (inc : ∀ {a b}, D.E a b → G.Adj a b)
    (ab : D.E D.a D.b) (r : List V) (h : D.Good r) (hv : D.Vote r D.a)
    (hr : r.IsChain D.E) (len : r.length = c.length) : False := by
  obtain ⟨m,good,vote,ne⟩ := D.second h hv
  obtain ⟨x,y,t,rfl,nx⟩ := good.first
  let l := y::t
  have sz : l.length+1 = c.length := (((List.perm_ext_iff_of_nodup good.nd h.nd).mpr
    fun i => (good.all i).trans (h.all i).symm).length_eq).trans len
  have ge := hc.1.three_le_length
  have le : 2 ≤ l.length := by omega
  obtain ⟨x',y',t',he,hxa,_⟩ := vote
  simp only [List.cons.injEq] at he
  obtain ⟨e1,e2,e3⟩ := he
  subst x' y' t'
  have ca : (x::(l ++ [x])).IsChain D.A := by
    change ((x::y::t) ++ [x]).IsChain D.A
    apply List.IsChain.append good.chain (List.isChain_singleton _)
    simp [good.last,D.syA hxa]
  have nd : (l ++ [x]).Nodup := List.nodup_append_comm.mp (show ([x] ++ l).Nodup from good.nd)
  have lo : ∀ z r, l ++ [x] = z::x::r → False := by
    intro z r e
    have out : x ∉ l := (List.nodup_cons.mp good.nd).1
    cases hl : l with
    | nil => simp [hl] at le
    | cons a l' =>
      cases l' with
      | nil => simp [hl] at le
      | cons b l' =>
        rw [hl] at e out
        simp at e out
        grind
  have all (z : V) (hz : z ∈ l ++ [x]) : z ∈ D.R := by
    apply (good.all z).mp
    change z ∈ x::l
    simpa [or_comm] using hz
  obtain ⟨q,hq,nq,eq,cq,_,tie⟩ := D.liftPath H ep inc (l ++ [x]) x
    ((good.all x).mp (by simp)) nx all nd
    (fun z hz => by simp at hz; exact hz ▸ nx) lo ca
  have upper := listBound hc x q cq nq (by simp [eq])
  have sameLen : (l ++ [x]).length = q.length := by simp at hq ⊢; omega
  obtain ⟨B,hB⟩ := tie sameLen
  have ch := D.pureRim min ab good (by change 3 ≤ l.length+1; omega) ca B hB
  exact ne (D.same h good hr (show ((x::l) ++ [x]).IsChain D.E from ch).left_of_append)

end Astra
namespace Astra
variable {V : Type} [Fintype V] [DecidableEq V] {G K : SimpleGraph V} {u : V}

omit [Fintype V] [DecidableEq V] in
lemma edgeUses {a b x y : V} (q : G.Walk a b) (e : q.toSubgraph.Adj x y) :
    Uses q.support x y := by
  rw [Walk.adj_toSubgraph_iff_mem_edges] at e
  induction q with
  | nil => simp at e
  | @cons a b c ha q ih =>
    rw [Walk.edges_cons,List.mem_cons] at e
    rw [Walk.support_cons,← q.cons_tail_support,uses_cons]
    rcases e with e|e
    · rw [Sym2.eq_iff] at e
      grind
    · exact .inr (by rw [q.cons_tail_support]; exact ih e)

omit [Fintype V] [DecidableEq V] in
lemma chainRim {a b : V} (q : G.Walk a b) : q.support.IsChain q.toSubgraph.Adj := by
  induction q with
  | nil => simp
  | cons h q ih =>
    rw [Walk.support_cons,← q.cons_tail_support,List.isChain_cons_cons]
    constructor
    · rw [Walk.adj_toSubgraph_iff_mem_edges]; simp
    · rw [q.cons_tail_support]
      exact ih.imp fun _ _ e => Walk.adj_toSubgraph_iff_mem_edges.mpr
        (List.mem_cons_of_mem _ (Walk.adj_toSubgraph_iff_mem_edges.mp e))

lemma diffSnd {c : G.Walk u u} (hc : IsLongestCycle c)
    (H : Leaves G K c.support.toFinset) :
    K.connectedComponentMk u ≠ K.connectedComponentMk c.snd := by
  intro e
  have h := hc.1
  have nn := h.ne_nil
  cases c with
  | nil => exact nn rfl
  | @cons _ b _ ha q =>
    have es : (Walk.cons ha q).snd = b := by simp [Walk.snd]
    rw [es] at e
    have nd : q.support.Nodup := by simpa using h.support_nodup
    have hx : u ∈ (Walk.cons ha q).support.toFinset := by simp
    have hy : b ∈ (Walk.cons ha q).support.toFinset :=
      List.mem_toFinset.mpr (List.mem_cons_of_mem _ q.start_mem_support)
    obtain ⟨l,hl,nl,ch,hh⟩ := route H hx hy ha.ne e
    let t := q.support.tail
    have eq : b::t = q.support := q.cons_tail_support
    have cc : (u::(l ++ q.support)).IsChain G.Adj := by
      have hq : (b::t).IsChain G.Adj := eq.symm ▸ q.isChain_adj_support
      have w := List.IsChain.append_overlap (l₁ := u::l) (l₂ := [b]) (l₃ := t) ch hq (by simp)
      rw [← eq]
      simpa using w
    have dis : l.Disjoint q.support := fun z hz hq =>
      (hh z hz).1 (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hq))
    have last : q.support.getLast? = some u :=
      List.getLast?_eq_some_iff.mpr ⟨_,q.dropLast_support_concat.symm⟩
    have hle := listBound hc u _ cc (List.nodup_append'.mpr ⟨nl,nd,dis⟩)
      (by rw [List.getLast?_append,last]; rfl)
    rw [List.length_append,Walk.length_support,Walk.length_cons] at hle
    omega

lemma diffRim {c : G.Walk u u} (hc : IsLongestCycle c)
    (H : Leaves G K c.support.toFinset) {x y : V} (h : c.toSubgraph.Adj x y) :
    K.connectedComponentMk x ≠ K.connectedComponentMk y := by
  have hx := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert h)
  let q := c.rotate x hx
  have hq : IsLongestCycle q := ⟨hc.1.rotate hx,fun a w hw => by
    simpa [q] using hc.2 a w hw⟩
  have eq : q.support.toFinset = c.support.toFinset := by
    ext z
    simp only [List.mem_toFinset,q,Walk.mem_support_rotate_iff]
  have hy : y ∈ q.toSubgraph.neighborSet x := by
    change q.toSubgraph.Adj x y
    simpa [q,Walk.toSubgraph_rotate] using h
  rw [hq.1.neighborSet_toSubgraph_endpoint] at hy
  rcases Set.mem_insert_iff.mp hy with e|e
  · rw [e]
    exact diffSnd hq (by rw [eq];exact H)
  · have he : y = q.penultimate := e
    rw [he,← Walk.snd_reverse]
    apply diffSnd (c := q.reverse)
    · exact ⟨by simpa using hq.1,fun a w hw => by simpa using hq.2 a w hw⟩
    · simpa [eq] using H

end Astra

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R2_H2_R2.H1 := by
  classical
  intro V _ _ G u c hc K hi hl ht
  have H : Astra.Leaves G K c.support.toFinset :=
    ⟨hi, fun x hx => hl x (List.mem_toFinset.mp hx)⟩
  let p := K.connectedComponentMk
  have size (x : V) (hx : x ∈ c.support.toFinset) :
      3 ≤ (c.support.toFinset.filter fun y => p y = p x).card := by
    apply (ht x (List.mem_toFinset.mp hx)).trans
    apply card_le_card
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,ConnectedComponent.sound he.symm⟩
  obtain ⟨S,sub,⟨a,ha⟩,st,inj,cl,min⟩ := Astra.selection hc.1 p size
  have hma := List.mem_toFinset.mp (sub ha)
  let q := c.rotate a hma
  have hq : q.IsCycle := hc.1.rotate hma
  have eq : q.toSubgraph = c.toSubgraph := c.toSubgraph_rotate hma
  have len : q.support.tail.length = c.length := by simp [q]
  have mem (i : V) : i ∈ q.support.tail ↔ i ∈ c.support.toFinset := by
    rw [List.mem_toFinset, ← c.mem_support_rotate_iff a hma]
    change _ ↔ i ∈ q.support
    rw [q.mem_support_iff]
    exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ q.end_mem_tail_support hq.not_nil) id⟩
  have last : q.support.tail.getLast? = some a := by
    have e : q.support.getLast? = some a :=
      List.getLast?_eq_some_iff.mpr ⟨_,q.dropLast_support_concat.symm⟩
    have nd : q.support.tail ≠ [] := fun he => by
      rw [he] at len
      have := hc.1.three_le_length
      simp at len; omega
    exact (List.getLast?_cons_of_ne_nil (x := a) nd).symm.trans (by rw [q.cons_tail_support]; exact e)
  obtain ⟨x,y,t,et⟩ : ∃ x y t, q.support.tail = x::y::t := by
    have := hc.1.three_le_length
    match he : q.support.tail with
    | [] => rw [he] at len; simp at len; omega
    | [_] => rw [he] at len; simp at len; omega
    | x::y::t => exact ⟨x,y,t,rfl⟩
  have ec := Astra.chainRim q
  rw [eq, ← q.cons_tail_support,et] at ec
  obtain ⟨ex,chain⟩ := List.isChain_cons_cons.mp ec
  obtain ⟨i,j,n,e⟩ := Astra.rimTwo hc.1 a hma
  obtain ⟨b,hb,bx⟩ : ∃ b, c.toSubgraph.Adj a b ∧ b ≠ x := by
    rcases (e x).mp ex with rfl|rfl
    · exact ⟨j,(e _).mpr (.inr rfl),n.symm⟩
    · exact ⟨i,(e _).mpr (.inl rfl),n⟩
  let D : Astra.Frame V K.ConnectedComponent :=
    ⟨c.support.toFinset,c.toSubgraph.Adj,p,S,a,b,ha,fun h => st _ ha _ h hb,sub,
      fun {_ _} h => c.toSubgraph.symm.symm _ _ h,
      fun {_ _} h => List.mem_toFinset.mpr (c.mem_verts_toSubgraph.mp
        (c.toSubgraph.edge_vert (c.toSubgraph.symm.symm _ _ h))),
      fun {_ _} h => Astra.diffRim hc H h,
      fun z hz => Astra.rimTwo hc.1 z (List.mem_toFinset.mp hz),st,inj,cl⟩
  have nd := hq.support_nodup
  rw [et] at nd len last
  have nx : x ∉ S := fun h => st _ ha _ h ex
  have good : D.Good (x::y::t) := by
    refine ⟨nd,fun z => by rw [← et]; exact mem z,chain.imp (fun _ _ h => Or.inl h),
      last,?_,⟨x,y,t,rfl,nx⟩⟩
    intro v w h
    have adj : q.toSubgraph.Adj v w := by
      rw [eq]
      rcases h with h|⟨rfl,rfl⟩
      · exact h.2.2
      · exact hb
    have hh := Astra.edgeUses q adj
    rw [← q.cons_tail_support,et,Astra.uses_cons] at hh
    refine hh.resolve_left ?_
    change (v ∉ S ∧ w ∉ S ∧ c.toSubgraph.Adj v w) ∨ (v = a ∧ w = b) at h
    grind
  have vote : D.Vote (x::y::t) a := by
    refine ⟨x,y,t,rfl,Or.inl (c.toSubgraph.symm.symm _ _ ex),?_⟩
    intro h
    subst y
    have nt := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    cases t with
    | nil => have := hc.1.three_le_length; simp at len; omega
    | cons z t =>
      rw [List.getLast?_cons_cons,List.getLast?_cons_cons] at last
      obtain ⟨q',eq'⟩ := List.getLast?_eq_some_iff.mp last
      exact nt (by rw [eq'];simp)
  exact (Astra.contradiction hc D min H rfl
    (fun {_ _} h => c.toSubgraph.adj_sub h) hb _ good vote chain len).elim

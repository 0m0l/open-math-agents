import OMAReductions.R_oeis_a259782_R1

namespace Frontier
open scoped BigOperators

private abbrev Coord := Fin 18
private abbrev State := Coord → Bool
private def blank : State := fun _ => false

private def left (i : Fin 9) : Coord := Fin.castLE (by decide) i
private def right (i : Fin 9) : Coord := Fin.natAdd 9 i
private def side (i : Coord) := i + 9

-- Read a new state backwards through the shift and the two forced boundary matches.
private def roll (b : State) : State := fun i =>
  if i = 8 ∨ i = 17 then !(b (i+1)) else b (i+1)
private def unroll (b : State) : State := fun i =>
  if i = 0 ∨ i = 9 then !(b (i-1)) else b (i-1)
private def trans (b : State) : State := b ∘ side

private theorem roll_unroll (b : State) : roll (unroll b) = b := by
  funext i
  fin_cases i <;> simp [roll, unroll, Fin.reduceAdd, Fin.reduceSub, show (-1 : Coord) = 17 by decide]

private theorem unroll_roll (b : State) : unroll (roll b) = b := by
  funext i
  fin_cases i <;> simp [roll, unroll, Fin.reduceAdd, Fin.reduceSub, show (-1 : Coord) = 17 by decide]

private theorem trans_trans (b : State) : trans (trans b) = b := by
  funext i
  change b (i+9+9) = b i
  rw [add_assoc, show (9+9 : Coord) = 0 by decide, add_zero]

private theorem roll_trans (b : State) : roll (trans b) = trans (roll b) := by
  funext i
  fin_cases i <;> simp [roll, trans, side, Fin.reduceAdd]

private def set (b : State) (i : Coord) : State := Function.update b i true

private theorem set_comm (b : State) (i j : Coord) : set (set b i) j = set (set b j) i := by
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [set, Function.update, hki, hkj]

private def east (i : Fin 8) : Coord × Coord := (left i.succ, 9)
private def west (i : Fin 8) : Coord × Coord := (0, right i.succ)
private def eastList := (List.finRange 8).map east
private def westList := (List.finRange 8).map west

-- An edge can be added only when both endpoints were free.
private def raise {R : Type*} [Zero R] (i : Coord) (f : State → R) (b : State) : R :=
  if b i then 0 else f (set b i)

private def addEdge {R : Type*} [AddZeroClass R] (p : Coord × Coord) (f : State → R) : State → R :=
  f + raise p.1 (raise p.2 f)

private def step {R : Type*} [AddZeroClass R] (f : State → R) : State → R :=
  (eastList ++ westList).foldl (fun f p => addEdge p f) (f ∘ roll)

private theorem raise_comm {R : Type*} [Zero R] (i j : Coord) (f : State → R) :
    raise i (raise j f) = raise j (raise i f) := by
  by_cases h : i = j
  · subst j
    rfl
  funext b
  simp only [raise]
  have h1 : set b i j = b j := Function.update_of_ne (Ne.symm h) _ _
  have h2 : set b j i = b i := Function.update_of_ne h _ _
  by_cases hi : b i = true <;> by_cases hj : b j = true <;>
    simp [hi, hj, h1, h2, set_comm b i j]

private theorem raise_self {R : Type*} [Zero R] (i : Coord) (f : State → R) :
    raise i (raise i f) = 0 := by
  funext b
  simp [raise, set]

private theorem raise_add {R : Type*} [AddZeroClass R] (i : Coord) (f g : State → R) :
    raise i (f+g) = raise i f + raise i g := by
  funext b
  by_cases h : b i = true <;> simp [raise, h]

private theorem addEdge_comm {R : Type*} [AddCommMonoid R] (p q : Coord × Coord)
    (f : State → R) : addEdge p (addEdge q f) = addEdge q (addEdge p f) := by
  simp only [addEdge, raise_add]
  have h : raise p.1 (raise p.2 (raise q.1 (raise q.2 f))) =
      raise q.1 (raise q.2 (raise p.1 (raise p.2 f))) := by
    rw [raise_comm p.2 q.1, raise_comm p.1 q.1, raise_comm p.2 q.2, raise_comm p.1 q.2]
  rw [h]
  ac_rfl

private def initial {R : Type*} [Zero R] [One R] (b : State) : R := if b = blank then 1 else 0

private def balance (b : State) : Prop :=
    (∑ i : Fin 9, (b (left i)).toNat) = ∑ i : Fin 9, (b (right i)).toNat

private theorem balance_blank : balance blank := by simp [balance, blank]

private theorem balance_roll (b : State) : balance (roll b) ↔ balance b := by
  simp only [balance, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((b 1).toNat + ((b 2).toNat + ((b 3).toNat + ((b 4).toNat + ((b 5).toNat + ((b 6).toNat + ((b 7).toNat + ((b 8).toNat + ((!(b 9)).toNat)))))))) =
    (b 10).toNat + ((b 11).toNat + ((b 12).toNat + ((b 13).toNat + ((b 14).toNat + ((b 15).toNat + ((b 16).toNat + ((b 17).toNat + ((!(b 0)).toNat))))))))) ↔
    ((b 0).toNat + ((b 1).toNat + ((b 2).toNat + ((b 3).toNat + ((b 4).toNat + ((b 5).toNat + ((b 6).toNat + ((b 7).toNat + ((b 8).toNat)))))))) = (b 9).toNat + ((b 10).toNat + ((b 11).toNat + ((b 12).toNat + ((b 13).toNat + ((b 14).toNat + ((b 15).toNat + ((b 16).toNat + ((b 17).toNat)))))))))
  cases h0 : b 0 <;> cases h9 : b 9 <;> simp only [Bool.not_true, Bool.not_false,
    Bool.toNat_true, Bool.toNat_false] <;> omega

private theorem balance_trans (b : State) : balance (trans b) ↔ balance b := by
  have h1 (i : Fin 9) : side (left i) = right i := by
    apply Fin.ext
    simp [side, left, right, Fin.val_add, Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val+9 < 18)]
  have h2 (i : Fin 9) : side (right i) = left i := by
    rw [← h1 i]
    change left i + 9 + 9 = left i
    rw [add_assoc, show (9+9 : Coord) = 0 by decide, add_zero]
  simp only [balance, trans, Function.comp_apply, h1, h2]
  exact ⟨Eq.symm, Eq.symm⟩

private theorem sum_set {n : ℕ} (b : State) (f : Fin n ↪ Coord) (i : Fin n) :
    (∑ j : Fin n, (set b (f i) (f j)).toNat) + (b (f i)).toNat =
      (∑ j : Fin n, (b (f j)).toNat) + 1 := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [set, Function.update_self, Bool.toNat_true]
  have he : ∑ j ∈ Finset.univ.erase i, (Function.update b (f i) true (f j)).toNat =
      ∑ j ∈ Finset.univ.erase i, (b (f j)).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (fun h => (Finset.mem_erase.mp hj).1 (f.injective h))]
  rw [he]
  omega

private def leftEmb : Fin 9 ↪ Coord := ⟨left, Fin.castLE_injective (by decide)⟩
private def rightEmb : Fin 9 ↪ Coord := ⟨right, Fin.natAdd_injective 9 9⟩

private theorem left_ne_right (i j : Fin 9) : left i ≠ right j := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.isLt
  change i.val = 9+j.val at he
  omega

private theorem balance_set (b : State) (i j : Fin 9)
    (hi : b (left i) = false) (hj : b (right j) = false) :
    balance (set (set b (left i)) (right j)) ↔ balance b := by
  have hleft (k : Fin 9) : set (set b (left i)) (right j) (left k) = set b (left i) (left k) :=
    Function.update_of_ne (left_ne_right k j) _ _
  have hright (k : Fin 9) : set b (left i) (right k) = b (right k) :=
    Function.update_of_ne (Ne.symm (left_ne_right i k)) _ _
  have hl := sum_set b leftEmb i
  have hr := sum_set (set b (left i)) rightEmb j
  change (∑ k : Fin 9, (set b (left i) (left k)).toNat) + (b (left i)).toNat =
    (∑ k : Fin 9, (b (left k)).toNat) + 1 at hl
  change (∑ k : Fin 9, (set (set b (left i)) (right j) (right k)).toNat) +
      (set b (left i) (right j)).toNat = (∑ k : Fin 9, (set b (left i) (right k)).toNat) + 1 at hr
  simp only [hright, hi, hj, Bool.toNat_false, add_zero] at hl hr
  simp only [balance, hleft]
  omega


private abbrev Edge := ℕ × ℕ
private abbrev ESet := Finset Edge

private def rowFree (E : ESet) (i : ℕ) := ∀ j, (i,j) ∉ E
private def colFree (E : ESet) (j : ℕ) := ∀ i, (i,j) ∉ E

private def noClash (E : ESet) : Prop :=
  ∀ r c r' c', (r,c) ∈ E → (r',c') ∈ E →
    (r = r' → c = c') ∧ (c = c' → r = r')

-- Every vertex that has left the frontier already has a partner.
private structure Good (n : ℕ) (A : Set Edge) (E : ESet) : Prop where
  inside : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e ∈ A
  clash : noClash E
  closed : ∀ i, i + 9 < n → (∃ j, (i,j) ∈ E) ∧ (∃ j, (j,i) ∈ E)

private noncomputable def avail (n : ℕ) (E : ESet) : State := by
  classical
  exact fun k => Fin.addCases (motive := fun _ => Bool) (fun i : Fin 9 => decide (i.val < n ∧ rowFree E (n-1-i.val)))
    (fun i : Fin 9 => decide (i.val < n ∧ colFree E (n-1-i.val))) k

private theorem avail_left (n : ℕ) (E : ESet) (i : Fin 9) :
    avail n E (left i) = true ↔ i.val < n ∧ rowFree E (n-1-i.val) := by
  classical
  change Fin.addCases _ _ (Fin.castAdd 9 i) = true ↔ _
  rw [Fin.addCases_left, decide_eq_true_eq]

private theorem avail_right (n : ℕ) (E : ESet) (i : Fin 9) :
    avail n E (right i) = true ↔ i.val < n ∧ colFree E (n-1-i.val) := by
  classical
  change Fin.addCases _ _ (Fin.natAdd 9 i) = true ↔ _
  rw [Fin.addCases_right, decide_eq_true_eq]

private theorem state_ext (a b : State) (hl : ∀ i, a (left i) = b (left i))
    (hr : ∀ i, a (right i) = b (right i)) : a = b := by
  funext i
  exact Fin.addCases (m := 9) (n := 9) (motive := fun i => a i = b i) hl hr i

private abbrev Family (n : ℕ) (A : Set Edge) (b : State) :=
  {E : ESet // Good n A E ∧ avail n E = b}

private instance finiteFamily (n : ℕ) (A : Set Edge) (b : State) : Finite (Family n A b) := by
  classical
  let box : ESet := (Finset.range n).product (Finset.range n)
  let emb : Family n A b → ↥box.powerset := fun E =>
    ⟨E.val, Finset.mem_powerset.mpr (by
      intro e he
      have h := E.prop.1.inside e he
      simp [box, h.1, h.2.1])⟩
  exact Finite.of_injective emb (fun a b h => Subtype.ext (congrArg (fun x : ↥box.powerset => x.val) h))

private noncomputable def count (n : ℕ) (A : Set Edge) (b : State) : ℕ :=
  Nat.card (Family n A b)

private def legal : Set Edge := {e | e.1 ≠ e.2 ∧ Nat.dist e.1 e.2 ≤ 9}

private def forcedAllowed (n : ℕ) : Set Edge :=
  {e | e ∈ legal ∧ ((e.1 < n ∧ e.2 < n) ∨ Nat.dist e.1 e.2 = 9)}

private def strip (n : ℕ) (E : ESet) := E.filter (fun e => e.1 < n ∧ e.2 < n)

private theorem mem_strip {n : ℕ} {E : ESet} {e : Edge} :
    e ∈ strip n E ↔ e ∈ E ∧ e.1 < n ∧ e.2 < n := Finset.mem_filter

-- A free departing vertex has only the opposite new vertex available.
private noncomputable def extend (n : ℕ) (E : ESet) : ESet := by
  classical
  exact E ∪ (({(n-9,n),(n,n-9)} : ESet).filter fun e =>
    9 ≤ n ∧ rowFree E e.1 ∧ colFree E e.2)

private theorem rowFree_far {n : ℕ} {A : Set Edge} {E : ESet} (h : Good n A E) :
    rowFree E n := fun j hj => Nat.lt_irrefl _ (h.inside _ hj).1

private theorem colFree_far {n : ℕ} {A : Set Edge} {E : ESet} (h : Good n A E) :
    colFree E n := fun j hj => Nat.lt_irrefl _ (h.inside _ hj).2.1

private theorem mem_extend {n : ℕ} {A : Set Edge} {E : ESet} (h : Good n A E) (e : Edge) :
    e ∈ extend n E ↔ e ∈ E ∨
      (9 ≤ n ∧ e = (n-9,n) ∧ rowFree E (n-9)) ∨
      (9 ≤ n ∧ e = (n,n-9) ∧ colFree E (n-9)) := by
  classical
  simp only [extend, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨he | he, hn, hr, hc⟩)
    · exact Or.inl he
    · subst e
      exact Or.inr (Or.inl ⟨hn,rfl,hr⟩)
    · subst e
      exact Or.inr (Or.inr ⟨hn,rfl,hc⟩)
  · rintro (he | ⟨hn,rfl,hr⟩ | ⟨hn,rfl,hc⟩)
    · exact Or.inl he
    · exact Or.inr ⟨Or.inl rfl, hn, hr, colFree_far h⟩
    · exact Or.inr ⟨Or.inr rfl, hn, rowFree_far h, hc⟩

private theorem extend_rowFree {n : ℕ} {A : Set Edge} {E : ESet} (h : Good n A E) (i : ℕ) :
    rowFree (extend n E) i ↔ rowFree E i ∧
      ¬(9 ≤ n ∧ ((i = n-9 ∧ rowFree E (n-9)) ∨ (i = n ∧ colFree E (n-9)))) := by
  change (∀ j, (i,j) ∉ extend n E) ↔ _
  simp only [mem_extend h, Prod.mk.injEq, not_or]
  constructor
  · intro H
    refine ⟨fun j => (H j).1, ?_⟩
    rintro ⟨hn, ⟨hi,hf⟩ | ⟨hi,hf⟩⟩
    · exact (H n).2.1 ⟨hn,⟨hi,rfl⟩,hf⟩
    · exact (H (n-9)).2.2 ⟨hn,⟨hi,rfl⟩,hf⟩
  · rintro ⟨H, K⟩ j
    exact ⟨H j, fun ⟨hn,⟨hi,_⟩,hf⟩ => K ⟨hn,Or.inl ⟨hi,hf⟩⟩,
      fun ⟨hn,⟨hi,_⟩,hf⟩ => K ⟨hn,Or.inr ⟨hi,hf⟩⟩⟩

private theorem extend_colFree {n : ℕ} {A : Set Edge} {E : ESet} (h : Good n A E) (j : ℕ) :
    colFree (extend n E) j ↔ colFree E j ∧
      ¬(9 ≤ n ∧ ((j = n-9 ∧ colFree E (n-9)) ∨ (j = n ∧ rowFree E (n-9)))) := by
  change (∀ i, (i,j) ∉ extend n E) ↔ _
  simp only [mem_extend h, Prod.mk.injEq, not_or]
  constructor
  · intro H
    refine ⟨fun i => (H i).1, ?_⟩
    rintro ⟨hn, ⟨hj,hf⟩ | ⟨hj,hf⟩⟩
    · exact (H n).2.2 ⟨hn,⟨rfl,hj⟩,hf⟩
    · exact (H (n-9)).2.1 ⟨hn,⟨rfl,hj⟩,hf⟩
  · rintro ⟨H, K⟩ i
    exact ⟨H i, fun ⟨hn,⟨_,hj⟩,hf⟩ => K ⟨hn,Or.inr ⟨hj,hf⟩⟩,
      fun ⟨hn,⟨_,hj⟩,hf⟩ => K ⟨hn,Or.inl ⟨hj,hf⟩⟩⟩

private theorem noClash_insert {E : ESet} {r c : ℕ} (h : noClash E)
    (hr : rowFree E r) (hc : colFree E c) : noClash (insert (r,c) E) := by
  intro a b d e ha hd
  simp only [Finset.mem_insert, Prod.mk.injEq] at ha hd
  rcases ha with ⟨rfl,rfl⟩ | ha <;> rcases hd with ⟨rfl,rfl⟩ | hd
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun he => (hr e (he ▸ hd)).elim, fun he => (hc d (he ▸ hd)).elim⟩
  · exact ⟨fun he => (hr b (he ▸ ha)).elim, fun he => (hc a (he ▸ ha)).elim⟩
  · exact h a b d e ha hd

private theorem good_extend {n : ℕ} {E : ESet} (h : Good n legal E) :
    Good (n+1) (forcedAllowed n) (extend n E) := by
  constructor
  · rintro e he
    rcases (mem_extend h e).1 he with he | ⟨hn,rfl,_⟩ | ⟨hn,rfl,_⟩
    · have h' := h.inside e he
      exact ⟨by omega, by omega, h'.2.2, Or.inl ⟨h'.1,h'.2.1⟩⟩
    · change n-9 < n+1 ∧ n < n+1 ∧
        ((n-9 ≠ n ∧ Nat.dist (n-9) n ≤ 9) ∧ _)
      simp [Nat.dist]
      omega
    · change n < n+1 ∧ n-9 < n+1 ∧
        ((n ≠ n-9 ∧ Nat.dist n (n-9) ≤ 9) ∧ _)
      simp [Nat.dist]
      omega
  · intro r c r' c' he he'
    rw [mem_extend h] at he he'
    have hbounds (a b : ℕ) (hh : (a,b) ∈ E) : a < n ∧ b < n :=
      ⟨(h.inside _ hh).1,(h.inside _ hh).2.1⟩
    rcases he with he | ⟨hn,h₁,hr⟩ | ⟨hn,h₁,hc⟩ <;>
      rcases he' with he' | ⟨hn',h₂,hr'⟩ | ⟨hn',h₂,hc'⟩
    · exact h.clash r c r' c' he he'
    all_goals
      simp only [Prod.mk.injEq] at *
      try have hE := hbounds r c he
      try have hE' := hbounds r' c' he'
      constructor <;> intro heq <;>
        (first
        | omega
        | exact False.elim (hr c' (by rwa [← h₁.1, heq]))
        | exact False.elim (hc r' (by rwa [← h₁.2, heq]))
        | exact False.elim (hr' c (by rwa [← h₂.1, ← heq]))
        | exact False.elim (hc' r (by rwa [← h₂.2, ← heq])))
  · intro i hi
    by_cases hi' : i+9 < n
    · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := h.closed i hi'
      exact ⟨⟨j,(mem_extend h _).2 (Or.inl hj)⟩,⟨k,(mem_extend h _).2 (Or.inl hk)⟩⟩
    have hie : i = n-9 := by omega
    have hn : 9 ≤ n := by omega
    classical
    constructor
    · by_cases hf : rowFree E i
      · exact ⟨n,(mem_extend h _).2 (Or.inr (Or.inl ⟨hn,by simp [hie],hie ▸ hf⟩))⟩
      · simp only [rowFree, not_forall, not_not] at hf
        obtain ⟨j,hj⟩ := hf
        exact ⟨j,(mem_extend h _).2 (Or.inl hj)⟩
    · by_cases hf : colFree E i
      · exact ⟨n,(mem_extend h _).2 (Or.inr (Or.inr ⟨hn,by simp [hie],hie ▸ hf⟩))⟩
      · simp only [colFree, not_forall, not_not] at hf
        obtain ⟨j,hj⟩ := hf
        exact ⟨j,(mem_extend h _).2 (Or.inl hj)⟩

private theorem new_edge {n : ℕ} {E : ESet} (h : Good (n+1) (forcedAllowed n) E)
    {r c : ℕ} (he : (r,c) ∈ E) :
    (r < n ∧ c < n) ∨
    (9 ≤ n ∧ r = n-9 ∧ c = n) ∨ (9 ≤ n ∧ r = n ∧ c = n-9) := by
  obtain ⟨hr,hc,hA⟩ := h.inside _ he
  change ((r ≠ c ∧ Nat.dist r c ≤ 9) ∧ ((r < n ∧ c < n) ∨ Nat.dist r c = 9)) at hA
  simp only [Prod.fst, Prod.snd] at hr hc
  unfold Nat.dist at hA
  omega

private theorem good_strip {n : ℕ} {E : ESet} (h : Good (n+1) (forcedAllowed n) E) :
    Good n legal (strip n E) := by
  constructor
  · intro e he
    obtain ⟨he,hr,hc⟩ := mem_strip.1 he
    exact ⟨hr,hc,(h.inside e he).2.2.1⟩
  · intro a b c d hab hcd
    exact h.clash a b c d (mem_strip.1 hab).1 (mem_strip.1 hcd).1
  · intro i hi
    obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := h.closed i (by omega)
    have hj' := new_edge h hj
    have hk' := new_edge h hk
    exact ⟨⟨j,mem_strip.2 ⟨hj,by omega,by omega⟩⟩,⟨k,mem_strip.2 ⟨hk,by omega,by omega⟩⟩⟩

private theorem strip_extend {n : ℕ} {E : ESet} (h : Good n legal E) :
    strip n (extend n E) = E := by
  ext e
  rw [mem_strip, mem_extend h]
  have hin : e ∈ E → e.1 < n ∧ e.2 < n := fun he => ⟨(h.inside e he).1,(h.inside e he).2.1⟩
  grind

private theorem extend_strip {n : ℕ} {E : ESet} (h : Good (n+1) (forcedAllowed n) E) :
    extend n (strip n E) = E := by
  ext ⟨r,c⟩
  rw [mem_extend (good_strip h), mem_strip]
  simp only [Prod.mk.injEq, Prod.fst, Prod.snd]
  constructor
  · rintro (h' | ⟨hn,⟨hr,hc⟩,hf⟩ | ⟨hn,⟨hr,hc⟩,hf⟩)
    · exact h'.1
    · rw [hr,hc]
      obtain ⟨j,hj⟩ := (h.closed (n-9) (by omega)).1
      have he := new_edge h hj
      by_cases hjn : j = n
      · rwa [hjn] at hj
      · exact False.elim (hf j (mem_strip.2 ⟨hj,by omega,by omega⟩))
    · rw [hr,hc]
      obtain ⟨j,hj⟩ := (h.closed (n-9) (by omega)).2
      have he := new_edge h hj
      by_cases hjn : j = n
      · rwa [hjn] at hj
      · exact False.elim (hf j (mem_strip.2 ⟨hj,by omega,by omega⟩))
  · intro he
    rcases new_edge h he with h' | ⟨hn,rfl,rfl⟩ | ⟨hn,rfl,rfl⟩
    · exact Or.inl ⟨he,h'⟩
    · refine Or.inr (Or.inl ⟨hn,⟨rfl,rfl⟩,fun j hj => ?_⟩)
      have hh := mem_strip.1 hj
      have hc := (h.clash _ _ _ _ he hh.1).1 rfl
      simp only [Prod.snd] at hh
      omega
    · refine Or.inr (Or.inr ⟨hn,⟨rfl,rfl⟩,fun j hj => ?_⟩)
      have hh := mem_strip.1 hj
      have hr := (h.clash _ _ _ _ he hh.1).2 rfl
      simp only [Prod.fst] at hh
      omega

private theorem avail_extend {n : ℕ} {E : ESet} (h : Good n legal E) :
    avail (n+1) (extend n E) = unroll (avail n E) := by
  apply state_ext
  · intro i
    cases i using Fin.cases with
    | zero =>
      change avail (n+1) (extend n E) (left 0) = !(avail n E (right 8))
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, avail_left, avail_right]
      change 0 < n+1 ∧ rowFree (extend n E) n ↔ ¬(8 < n ∧ colFree E (n-9))
      by_cases hn : 9 ≤ n
      · simp [extend_rowFree h, rowFree_far h, hn, show 8<n by omega, show n ≠ n-9 by omega]
      · simp [extend_rowFree h, rowFree_far h, hn, show ¬ 8<n by omega]
    | succ i =>
      have he : unroll (avail n E) (left i.succ) = avail n E (left i.castSucc) := by
        fin_cases i <;> rfl
      rw [he, Bool.eq_iff_iff, avail_left, avail_left, extend_rowFree h]
      have hi := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]
      have hh : n+1-1-(i.val+1) = n-1-i.val := by omega
      rw [hh, show i.val+1 < n+1 ↔ i.val < n by omega]
      by_cases hv : i.val < n
      · have hne : ¬(9 ≤ n ∧ (n-1-i.val = n-9 ∨ n-1-i.val = n)) := by omega
        simp [hv]
        tauto
      · simp [hv]
  · intro i
    cases i using Fin.cases with
    | zero =>
      change avail (n+1) (extend n E) (right 0) = !(avail n E (left 8))
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, avail_left, avail_right]
      change 0 < n+1 ∧ colFree (extend n E) n ↔ ¬(8 < n ∧ rowFree E (n-9))
      by_cases hn : 9 ≤ n
      · simp [extend_colFree h, colFree_far h, hn, show 8<n by omega, show n ≠ n-9 by omega]
      · simp [extend_colFree h, colFree_far h, hn, show ¬ 8<n by omega]
    | succ i =>
      have he : unroll (avail n E) (right i.succ) = avail n E (right i.castSucc) := by
        fin_cases i <;> rfl
      rw [he, Bool.eq_iff_iff, avail_right, avail_right, extend_colFree h]
      have hi := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]
      have hh : n+1-1-(i.val+1) = n-1-i.val := by omega
      rw [hh, show i.val+1 < n+1 ↔ i.val < n by omega]
      by_cases hv : i.val < n
      · have hne : ¬(9 ≤ n ∧ (n-1-i.val = n-9 ∨ n-1-i.val = n)) := by omega
        simp [hv]
        tauto
      · simp [hv]

private theorem count_forced (n : ℕ) (b : State) :
    count (n+1) (forcedAllowed n) b = count n legal (roll b) := by
  refine Nat.card_congr (Equiv.symm ?_)
  refine
    { toFun := fun E => ⟨extend n E.val, good_extend E.prop.1, by
        rw [avail_extend E.prop.1, E.prop.2, unroll_roll]⟩
      invFun := fun E => ⟨strip n E.val, good_strip E.prop.1, by
        have he := avail_extend (good_strip E.prop.1)
        rw [extend_strip E.prop.1, E.prop.2] at he
        exact (roll_unroll _).symm.trans (congrArg roll he).symm⟩
      left_inv := fun E => Subtype.ext (strip_extend E.prop.1)
      right_inv := fun E => Subtype.ext (extend_strip E.prop.1) }

private def clear (b : State) (i : Coord) : State := Function.update b i false
private def loc (n : ℕ) (i : Fin 9) := n-1-i.val

private theorem free_insert_row (E : ESet) (r c i : ℕ) :
    rowFree (insert (r,c) E) i ↔ rowFree E i ∧ i ≠ r := by
  simp only [rowFree, Finset.mem_insert, Prod.mk.injEq, not_or]
  constructor
  · intro h
    exact ⟨fun j => (h j).2, fun hi => (h c).1 ⟨hi,rfl⟩⟩
  · rintro ⟨h,hi⟩ j
    exact ⟨fun hh => hi hh.1, h j⟩

private theorem free_insert_col (E : ESet) (r c j : ℕ) :
    colFree (insert (r,c) E) j ↔ colFree E j ∧ j ≠ c := by
  simp only [colFree, Finset.mem_insert, Prod.mk.injEq, not_or]
  constructor
  · intro h
    exact ⟨fun i => (h i).2, fun hj => (h r).1 ⟨rfl,hj⟩⟩
  · rintro ⟨h,hj⟩ i
    exact ⟨fun hh => hj hh.2, h i⟩

private theorem avail_insert (n : ℕ) (E : ESet) (i j : Fin 9)
    (hi : i.val < n) (hj : j.val < n) :
    avail n (insert (loc n i,loc n j) E) =
      clear (clear (avail n E) (left i)) (right j) := by
  apply state_ext
  · intro k
    rw [clear, Function.update_of_ne (left_ne_right k j)]
    by_cases hk : k = i
    · subst k
      simp only [clear, Function.update_self, Bool.eq_false_iff]
      simp only [ne_eq, avail_left, free_insert_row]
      simp [loc]
    · have hki : left k ≠ left i := fun h => hk (leftEmb.injective h)
      rw [clear, Function.update_of_ne hki, Bool.eq_iff_iff, avail_left, avail_left, free_insert_row]
      have hki' : k.val ≠ i.val := fun h => hk (Fin.ext h)
      by_cases hv : k.val < n
      · have he : n-1-k.val ≠ loc n i := by unfold loc; omega
        simp [hv,he]
      · simp [hv]
  · intro k
    by_cases hk : k = j
    · subst k
      simp only [clear, Function.update_self, Bool.eq_false_iff]
      simp only [ne_eq, avail_right, free_insert_col]
      simp [loc]
    · have hkj : right k ≠ right j := fun h => hk (rightEmb.injective h)
      rw [clear, Function.update_of_ne hkj, clear,
        Function.update_of_ne (Ne.symm (left_ne_right i k)), Bool.eq_iff_iff,
        avail_right, avail_right, free_insert_col]
      have hkj' : k.val ≠ j.val := fun h => hk (Fin.ext h)
      by_cases hv : k.val < n
      · have he : n-1-k.val ≠ loc n j := by unfold loc; omega
        simp [hv,he]
      · simp [hv]

private theorem good_insert {n : ℕ} {A : Set Edge} {E : ESet} {r c : ℕ}
    (hE : Good n A E) (hr : r < n) (hc : c < n)
    (hfr : rowFree E r) (hfc : colFree E c) :
    Good n (insert (r,c) A) (insert (r,c) E) := by
  constructor
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨hr,hc,Set.mem_insert _ _⟩
    · exact ⟨(hE.inside _ he).1,(hE.inside _ he).2.1,Or.inr (hE.inside _ he).2.2⟩
  · exact noClash_insert hE.clash hfr hfc
  · intro k hk
    obtain ⟨⟨j,hj⟩,⟨l,hl⟩⟩ := hE.closed k hk
    exact ⟨⟨j,Finset.mem_insert_of_mem hj⟩,⟨l,Finset.mem_insert_of_mem hl⟩⟩

private theorem good_without {n : ℕ} {A : Set Edge} {E : ESet} {e : Edge}
    (h : Good n (insert e A) E) (he : e ∉ E) : Good n A E := by
  refine ⟨fun q hq => ?_, h.clash, h.closed⟩
  obtain ⟨hr,hc,ha⟩ := h.inside q hq
  exact ⟨hr,hc,(Set.mem_insert_iff.1 ha).resolve_left (fun hq' => he (hq' ▸ hq))⟩

private theorem good_mono {n : ℕ} {A B : Set Edge} {E : ESet}
    (h : Good n A E) (hab : A ⊆ B) : Good n B E :=
  ⟨fun e he => ⟨(h.inside e he).1,(h.inside e he).2.1,hab (h.inside e he).2.2⟩, h.clash, h.closed⟩

private theorem good_erase {n : ℕ} {A : Set Edge} {E : ESet} {r c : ℕ}
    (h : Good n (insert (r,c) A) E) (hr : n ≤ r+9) (hc : n ≤ c+9) :
    Good n A (E.erase (r,c)) := by
  apply good_without _ (Finset.notMem_erase _ _)
  constructor
  · exact fun e he => h.inside e (Finset.mem_erase.1 he).2
  · exact fun a b d e hab hde => h.clash a b d e (Finset.mem_erase.1 hab).2 (Finset.mem_erase.1 hde).2
  · intro k hk
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h.closed k hk
    refine ⟨⟨i,Finset.mem_erase.2 ⟨?_,hi⟩⟩,⟨j,Finset.mem_erase.2 ⟨?_,hj⟩⟩⟩
    · intro he
      have he' := congrArg Prod.fst he
      change k = r at he'
      omega
    · intro he
      have he' := congrArg Prod.snd he
      change k = c at he'
      omega

private theorem erase_free {E : ESet} (h : noClash E) {r c : ℕ} (he : (r,c) ∈ E) :
    rowFree (E.erase (r,c)) r ∧ colFree (E.erase (r,c)) c := by
  constructor
  · intro j hj
    obtain ⟨hne,hm⟩ := Finset.mem_erase.1 hj
    exact hne (by rw [(h r j r c hm he).1 rfl])
  · intro j hj
    obtain ⟨hne,hm⟩ := Finset.mem_erase.1 hj
    exact hne (by rw [(h j c r c hm he).2 rfl])

private theorem avail_set_erase {n : ℕ} {E : ESet} {i j : Fin 9}
    (hi : i.val < n) (hj : j.val < n)
    (h : noClash E) (he : (loc n i,loc n j) ∈ E) :
    avail n (E.erase (loc n i,loc n j)) =
      set (set (avail n E) (left i)) (right j) := by
  let E' := E.erase (loc n i,loc n j)
  have hf := erase_free h he
  have ha : avail n E = clear (clear (avail n E') (left i)) (right j) := by
    rw [← avail_insert n E' i j hi hj, Finset.insert_erase he]
  have hl := (avail_left n E' i).2 ⟨hi,hf.1⟩
  have hr := (avail_right n E' j).2 ⟨hj,hf.2⟩
  change avail n E' = _
  rw [ha]
  funext k
  by_cases hki : k = left i <;> by_cases hkj : k = right j <;>
    simp_all [set, clear, Function.update]

private theorem clear_set (b : State) {x y : Coord} (h : x ≠ y)
    (hx : b x = false) (hy : b y = false) :
    clear (clear (set (set b x) y) x) y = b := by
  funext k
  by_cases hki : k = x <;> by_cases hkj : k = y <;>
    simp_all [clear, set, Function.update]

-- Partition the matchings according to whether they contain the newly allowed edge.
private theorem count_insert (n : ℕ) (A : Set Edge) (i j : Fin 9)
    (hi : i.val < n) (hj : j.val < n)
    (hne : (loc n i,loc n j) ∉ A) :
    count n (insert (loc n i,loc n j) A) = addEdge (left i,right j) (count n A) := by
  classical
  funext b
  let e : Edge := (loc n i,loc n j)
  let P (M : Family n (insert e A) b) := e ∉ M.val
  change Nat.card (Family n (insert e A) b) = addEdge (left i,right j) (count n A) b
  rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum]
  have hno : Nat.card {M // P M} = count n A b := by
    apply Nat.card_congr
    exact
      { toFun := fun M => ⟨M.val.val,good_without M.val.prop.1 M.prop,M.val.prop.2⟩
        invFun := fun M =>
          ⟨⟨M.val,good_mono M.prop.1 (fun _ h => Or.inr h),M.prop.2⟩,
            fun he => hne (M.prop.1.inside _ he).2.2⟩
        left_inv := fun M => Subtype.ext (Subtype.ext rfl)
        right_inv := fun M => Subtype.ext rfl }
  rw [hno]
  have hbits (M : {M // ¬ P M}) : b (left i) = false ∧ b (right j) = false := by
    have he : e ∈ M.val.val := not_not.mp M.prop
    rw [← M.val.prop.2]
    constructor
    · simp only [Bool.eq_false_iff, ne_eq, avail_left]
      intro hh
      exact hh.2 _ he
    · simp only [Bool.eq_false_iff, ne_eq, avail_right]
      intro hh
      exact hh.2 _ he
  have hs : set b (left i) (right j) = b (right j) :=
    Function.update_of_ne (Ne.symm (left_ne_right i j)) _ _
  simp only [addEdge, Pi.add_apply, raise, hs]
  by_cases hl : b (left i) = true
  · have hempty : IsEmpty {M // ¬ P M} := ⟨fun M => by have hh := (hbits M).1; simp [hl] at hh⟩
    simp [hl, Nat.card_eq_zero.mpr (Or.inl hempty)]
  by_cases hr : b (right j) = true
  · have hempty : IsEmpty {M // ¬ P M} := ⟨fun M => by have hh := (hbits M).2; simp [hr] at hh⟩
    simp [hl, hr, Nat.card_eq_zero.mpr (Or.inl hempty)]
  have hlf : b (left i) = false := Bool.eq_false_iff.2 hl
  have hrf : b (right j) = false := Bool.eq_false_iff.2 hr
  simp only [hl, hr, if_false, Nat.add_right_inj]
  change Nat.card {M // ¬ P M} = Nat.card (Family n A (set (set b (left i)) (right j)))
  apply Nat.card_congr
  refine
    { toFun := fun M => ⟨M.val.val.erase e,
        good_erase M.val.prop.1 (by have := i.isLt; unfold loc; omega)
          (by have := j.isLt; unfold loc; omega), by
          rw [avail_set_erase hi hj M.val.prop.1.clash (not_not.mp M.prop), M.val.prop.2]⟩
      invFun := fun M =>
        ⟨⟨insert e M.val, ?_, ?_⟩, fun h => h (Finset.mem_insert_self _ _)⟩
      left_inv := fun M => Subtype.ext (Subtype.ext (Finset.insert_erase (not_not.mp M.prop)))
      right_inv := fun M => Subtype.ext (Finset.erase_insert (fun he => hne (M.prop.1.inside _ he).2.2)) }
  · have hl' : avail n M.val (left i) = true := by
      rw [M.prop.2, set, Function.update_of_ne (left_ne_right i j), set, Function.update_self]
    have hr' : avail n M.val (right j) = true := by rw [M.prop.2, set, Function.update_self]
    exact good_insert M.prop.1 (by unfold loc; omega) (by unfold loc; omega)
      ((avail_left n M.val i).1 hl').2 ((avail_right n M.val j).1 hr').2
  · rw [avail_insert n M.val i j hi hj, M.prop.2, clear_set b (left_ne_right i j) hlf hrf]

private theorem count_invalid (n : ℕ) (A : Set Edge) (i j : Fin 9)
    (hinv : ¬(i.val < n ∧ j.val < n)) :
    count n A = addEdge (left i,right j) (count n A) := by
  classical
  funext b
  have hs : set b (left i) (right j) = b (right j) :=
    Function.update_of_ne (Ne.symm (left_ne_right i j)) _ _
  simp only [addEdge, Pi.add_apply, raise, hs]
  by_cases hl : b (left i) = true
  · simp [hl]
  by_cases hr : b (right j) = true
  · simp [hl,hr]
  simp only [hl,hr,if_false]
  have h : IsEmpty (Family n A (set (set b (left i)) (right j))) := by
    constructor
    intro M
    have hl' : avail n M.val (left i) = true := by
      rw [M.prop.2, set, Function.update_of_ne (left_ne_right i j), set, Function.update_self]
    have hr' : avail n M.val (right j) = true := by rw [M.prop.2, set, Function.update_self]
    exact hinv ⟨((avail_left n M.val i).1 hl').1,((avail_right n M.val j).1 hr').1⟩
  simp [count, Nat.card_eq_zero.mpr (Or.inl h)]

private abbrev Ages := Fin 9 × Fin 9
-- The remaining choices join a new vertex to a vertex of age one through eight.
private def ageList : List Ages :=
  ((List.finRange 8).map fun i => (i.succ,0)) ++ ((List.finRange 8).map fun i => (0,i.succ))
private def coords (p : Ages) : Coord × Coord := (left p.1,right p.2)
private def admissible (p : Ages) : Prop :=
  (p.1.val = 0 ∧ 0 < p.2.val) ∨ (0 < p.1.val ∧ p.2.val = 0)

private instance admissibleDec (p : Ages) : Decidable (admissible p) := by unfold admissible; infer_instance

private theorem mem_ageList : ∀ p : Ages, p ∈ ageList ↔ admissible p := by decide
private theorem nodup_ageList : ageList.Nodup := by decide
private theorem coord_ageList : ageList.map coords = eastList ++ westList := by decide

private def atTime (n : ℕ) (p : Ages) : Edge := (loc (n+1) p.1, loc (n+1) p.2)
private def present (n : ℕ) (p : Ages) : Prop := p.1.val < n+1 ∧ p.2.val < n+1
private def allowed (n : ℕ) (P : Finset Ages) : Set Edge :=
  {e | e ∈ forcedAllowed n ∨ ∃ p ∈ P, present n p ∧ e = atTime n p}

private theorem optional_dist (n : ℕ) (p : Ages) (hp : admissible p) (hn : present n p) :
    (atTime n p).1 ≠ (atTime n p).2 ∧ Nat.dist (atTime n p).1 (atTime n p).2 < 9 ∧
    ((atTime n p).1 = n ∨ (atTime n p).2 = n) := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  change p.1.val < n+1 ∧ p.2.val < n+1 at hn
  unfold atTime loc Nat.dist admissible at *
  simp only [Prod.fst, Prod.snd]
  omega

private theorem optional_fresh (n : ℕ) (P : Finset Ages) (p : Ages) (hp : admissible p)
    (hP : p ∉ P) (hn : present n p) : atTime n p ∉ allowed n P := by
  intro h
  have hd := optional_dist n p hp hn
  rcases h with hf | ⟨q,hq,hpr,heq⟩
  · exact hf.2.elim (fun hm => by omega) (fun hm => by omega)
  · have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    change n+1-1-p.1.val = n+1-1-q.1.val at h1
    change n+1-1-p.2.val = n+1-1-q.2.val at h2
    change p.1.val < n+1 ∧ p.2.val < n+1 at hn
    change q.1.val < n+1 ∧ q.2.val < n+1 at hpr
    have he : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact hP (he ▸ hq)

private theorem allowed_insert_on (n : ℕ) (P : Finset Ages) (p : Ages)
    (hp : present n p) : allowed n (insert p P) = insert (atTime n p) (allowed n P) := by
  ext e
  simp only [allowed, Set.mem_setOf_eq, Finset.mem_insert, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨q,hq | hq,hn,he⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hq ▸ he)
    · exact Or.inr (Or.inr ⟨q,hq,hn,he⟩)
  · rintro (he | h | ⟨q,hq,hn,he⟩)
    · exact Or.inr ⟨p, Or.inl rfl, hp, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨q,Or.inr hq,hn,he⟩

private theorem allowed_insert_off (n : ℕ) (P : Finset Ages) (p : Ages)
    (hp : ¬ present n p) : allowed n (insert p P) = allowed n P := by
  ext e
  simp only [allowed, Set.mem_setOf_eq, Finset.mem_insert]
  constructor
  · rintro (h | ⟨q,hq | hq,hn,he⟩)
    · exact Or.inl h
    · exact (hp (hq ▸ hn)).elim
    · exact Or.inr ⟨q,hq,hn,he⟩
  · rintro (h | ⟨q,hq,hn,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q,Or.inr hq,hn,he⟩

private theorem count_add_age (n : ℕ) (P : Finset Ages) (p : Ages)
    (hp : admissible p) (hP : p ∉ P) :
    count (n+1) (allowed n (insert p P)) =
      addEdge (coords p) (count (n+1) (allowed n P)) := by
  by_cases hv : present n p
  · rw [allowed_insert_on n P p hv]
    exact count_insert (n+1) (allowed n P) p.1 p.2 hv.1 hv.2 (optional_fresh n P p hp hP hv)
  · rw [allowed_insert_off n P p hv]
    exact count_invalid (n+1) (allowed n P) p.1 p.2 hv

private theorem fold_count (n : ℕ) (Q : List Ages) (P : Finset Ages)
    (hn : Q.Nodup) (ha : ∀ p ∈ Q, admissible p)
    (hd : ∀ p ∈ Q, p ∉ P) :
    (Q.map coords).foldl (fun f p => addEdge p f) (count (n+1) (allowed n P)) =
      count (n+1) (allowed n (Q.toFinset ∪ P)) := by
  induction Q generalizing P with
  | nil => simp
  | cons q Q ih =>
    have hm := List.nodup_cons.mp hn
    simp only [List.map_cons, List.foldl_cons]
    rw [← count_add_age n P q (ha q (by simp)) (hd q (by simp))]
    rw [ih _ hm.2 (fun p h => ha p (List.mem_cons_of_mem _ h)) (by
      intro p hp h
      rcases Finset.mem_insert.1 h with rfl | hp'
      · exact hm.1 hp
      · exact hd p (List.mem_cons_of_mem _ hp) hp')]
    congr 2
    ext p
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
    tauto

private theorem allowed_full (n : ℕ) (e : Edge) (hr : e.1 < n+1) (hc : e.2 < n+1) :
    e ∈ allowed n ageList.toFinset ↔ e ∈ legal := by
  constructor
  · rintro (h | ⟨p,hp,hv,he⟩)
    · exact h.1
    · have ha := mem_ageList p |>.1 (List.mem_toFinset.1 hp)
      have hh := optional_dist n p ha hv
      rw [he]
      exact ⟨hh.1,Nat.le_of_lt hh.2.1⟩
  · intro h
    have hn : e.1 ≠ e.2 ∧ Nat.dist e.1 e.2 ≤ 9 := h
    by_cases hh : e.1 < n ∧ e.2 < n
    · exact Or.inl ⟨h,Or.inl hh⟩
    by_cases hd : Nat.dist e.1 e.2 = 9
    · exact Or.inl ⟨h,Or.inr hd⟩
    have hsmall : Nat.dist e.1 e.2 < 9 := by omega
    have hdist := hn.2
    unfold Nat.dist at hsmall
    let i : Fin 9 := ⟨n-e.1,by omega⟩
    let j : Fin 9 := ⟨n-e.2,by omega⟩
    have ha : admissible (i,j) := by
      change (n-e.1 = 0 ∧ 0 < n-e.2) ∨ (0 < n-e.1 ∧ n-e.2 = 0)
      have := hn.1
      omega
    exact Or.inr ⟨(i,j),List.mem_toFinset.2 ((mem_ageList _).2 ha),
      ⟨by change n-e.1 < n+1; omega,by change n-e.2 < n+1; omega⟩,
      Prod.ext (by change e.1 = n+1-1-(n-e.1); omega) (by change e.2 = n+1-1-(n-e.2); omega)⟩

private theorem count_congr (n : ℕ) {A B : Set Edge}
    (h : ∀ e : Edge, e.1 < n → e.2 < n → (e ∈ A ↔ e ∈ B)) : count n A = count n B := by
  funext b
  apply Nat.card_congr
  let aux (P Q : Set Edge) (hv : ∀ e : Edge, e.1<n → e.2<n → e∈P → e∈Q)
      (M : Family n P b) : Family n Q b :=
    ⟨M.val,⟨fun e he => by
      obtain ⟨h1,h2,h3⟩ := M.prop.1.inside e he
      exact ⟨h1,h2,hv e h1 h2 h3⟩,
     M.prop.1.clash,M.prop.1.closed⟩,M.prop.2⟩
  exact
    { toFun := aux A B (fun e h1 h2 => (h e h1 h2).1)
      invFun := aux B A (fun e h1 h2 => (h e h1 h2).2)
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

private theorem count_step (n : ℕ) : count (n+1) legal = step (count n legal) := by
  have hpre : (count n legal ∘ roll) = count (n+1) (allowed n ∅) := by
    have ha : allowed n ∅ = forcedAllowed n := by
      ext e
      simp [allowed]
    rw [ha]
    funext b
    exact (count_forced n b).symm
  rw [step, ← coord_ageList, hpre, fold_count n ageList ∅ nodup_ageList
    (fun p hp => (mem_ageList p).1 hp) (by simp), Finset.union_empty]
  exact (count_congr (n+1) (allowed_full n)).symm

private theorem avail_zero (E : ESet) : avail 0 E = blank := by
  apply state_ext <;> intro i <;>
    simp [blank, Bool.eq_false_iff, avail_left, avail_right]

private theorem good_empty : Good 0 legal ∅ := by
  constructor <;> simp [noClash]

private theorem count_zero : count 0 legal = (initial : State → ℕ) := by
  classical
  funext b
  have h (M : Family 0 legal b) : M.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro e he
    exact Nat.not_lt_zero _ (M.prop.1.inside e he).1
  by_cases hb : b = blank
  · subst b
    simp only [initial, if_true]
    apply Nat.card_eq_one_iff_exists.2
    refine ⟨⟨∅,good_empty,avail_zero ∅⟩,fun M => Subtype.ext ?_⟩
    exact h M
  · simp only [initial,hb,if_false]
    exact Nat.card_eq_zero.2 (Or.inl ⟨fun M => hb (M.prop.2.symm.trans (avail_zero _))⟩)

private theorem covered (n : ℕ) (M : Family n legal blank) (i : Fin n) :
    (∃ j, (i.val,j) ∈ M.val) ∧ (∃ j, (j,i.val) ∈ M.val) := by
  by_cases h : i.val+9 < n
  · exact M.prop.1.closed i.val h
  have hi := i.isLt
  let k : Fin 9 := ⟨n-1-i.val,by omega⟩
  have hl : ¬ (k.val < n ∧ rowFree M.val (n-1-k.val)) := by
    rw [← avail_left, M.prop.2]
    simp [blank]
  have hr : ¬ (k.val < n ∧ colFree M.val (n-1-k.val)) := by
    rw [← avail_right, M.prop.2]
    simp [blank]
  have hk : k.val < n := by change n-1-i.val < n; omega
  have he : n-1-k.val = i.val := by change n-1-(n-1-i.val) = i.val; omega
  rw [he] at hl hr
  have hlf : ¬ rowFree M.val i.val := fun hf => hl ⟨hk,hf⟩
  have hrf : ¬ colFree M.val i.val := fun hf => hr ⟨hk,hf⟩
  simpa only [rowFree,colFree,not_forall,not_not] using And.intro hlf hrf

-- With an empty frontier, the matching is the graph of a permutation.
private def ValidPerm (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) // ∀ i : Fin n, σ i ≠ i ∧ Nat.dist (σ i).val i.val ≤ 9}

private def graph {n : ℕ} (σ : Equiv.Perm (Fin n)) : ESet :=
  Finset.univ.image (fun i : Fin n => (i.val,(σ i).val))

private theorem mem_graph {n : ℕ} (σ : Equiv.Perm (Fin n)) (r c : ℕ) :
    (r,c) ∈ graph σ ↔ ∃ i : Fin n, i.val = r ∧ (σ i).val = c := by
  simp [graph, Finset.mem_image]

private def graph_match {n : ℕ} (S : ValidPerm n) : Family n legal blank := by
  let σ := S.val
  refine ⟨graph σ,⟨?_,?_,?_⟩,?_⟩
  · rintro ⟨r,c⟩ he
    obtain ⟨i,rfl,rfl⟩ := (mem_graph σ _ _).1 he
    refine ⟨i.isLt,(σ i).isLt,?_⟩
    exact ⟨fun h => (S.prop i).1 (Fin.ext h.symm),by rw [Nat.dist_comm]; exact (S.prop i).2⟩
  · intro r c r' c' he he'
    obtain ⟨i,rfl,rfl⟩ := (mem_graph σ _ _).1 he
    obtain ⟨j,rfl,rfl⟩ := (mem_graph σ _ _).1 he'
    exact ⟨fun h => congrArg (fun i => (σ i).val) (Fin.ext h),
            fun h => congrArg Fin.val (σ.injective (Fin.ext h))⟩
  · intro i hi
    let x : Fin n := ⟨i,by omega⟩
    exact ⟨⟨(σ x).val,(mem_graph σ _ _).2 ⟨x,rfl,rfl⟩⟩,
      ⟨(σ.symm x).val,(mem_graph σ _ _).2 ⟨σ.symm x,rfl,by simp [x]⟩⟩⟩
  · apply state_ext <;> intro i
    · simp only [blank, Bool.eq_false_iff, ne_eq, avail_left]
      rintro ⟨hi,hf⟩
      let x : Fin n := ⟨loc n i,by unfold loc; omega⟩
      exact hf _ ((mem_graph σ _ _).2 ⟨x,rfl,rfl⟩)
    · simp only [blank, Bool.eq_false_iff, ne_eq, avail_right]
      rintro ⟨hi,hf⟩
      let x : Fin n := ⟨loc n i,by unfold loc; omega⟩
      exact hf _ ((mem_graph σ _ _).2 ⟨σ.symm x,rfl,congrArg Fin.val (σ.apply_symm_apply x)⟩)

private theorem graph_bijective (n : ℕ) : Function.Bijective (graph_match (n := n)) := by
  constructor
  · intro S T h
    apply Subtype.ext
    ext i
    have hg : graph S.val = graph T.val := congrArg (fun M : Family n legal blank => M.val) h
    have he := (mem_graph S.val i.val (S.val i).val).2 ⟨i,rfl,rfl⟩
    rw [hg] at he
    obtain ⟨j,hj,hk⟩ := (mem_graph T.val _ _).1 he
    have heq : j = i := Fin.ext hj
    subst j
    exact hk.symm
  · intro M
    classical
    let f (i : Fin n) : Fin n :=
      ⟨Classical.choose (covered n M i).1,
        (M.prop.1.inside _ (Classical.choose_spec (covered n M i).1)).2.1⟩
    have hm (i : Fin n) : (i.val,(f i).val) ∈ M.val := Classical.choose_spec (covered n M i).1
    have hf : Function.Injective f := by
      intro i j h
      exact Fin.ext ((M.prop.1.clash _ _ _ _ (hm i) (hm j)).2 (congrArg Fin.val h))
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
    have hσ (i : Fin n) : σ i ≠ i ∧ Nat.dist (σ i).val i.val ≤ 9 := by
      have hs := (M.prop.1.inside _ (hm i)).2.2
      exact ⟨fun he => hs.1 (congrArg Fin.val he).symm,by rw [Nat.dist_comm]; exact hs.2⟩
    refine ⟨⟨σ,hσ⟩, Subtype.ext ?_⟩
    change graph σ = M.val
    ext ⟨r,c⟩
    rw [mem_graph]
    constructor
    · rintro ⟨i,rfl,rfl⟩
      exact hm i
    · intro he
      let i : Fin n := ⟨r,(M.prop.1.inside _ he).1⟩
      exact ⟨i,rfl,(M.prop.1.clash _ _ _ _ (hm i) he).1 rfl⟩

private theorem sequence_count (n : ℕ) :
    OMA.S_oeis_a259782.sequence n = count n legal blank := by
  classical
  have h := Nat.card_congr (Equiv.ofBijective _ (graph_bijective n))
  change OMA.S_oeis_a259782.sequence n = Nat.card (Family n legal blank)
  rw [← h, OMA.S_oeis_a259782.sequence]
  change _ = Nat.card {σ : Equiv.Perm (Fin n) //
    ∀ i : Fin n, σ i ≠ i ∧ Nat.dist (σ i).val i.val ≤ 9}
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun σ => by simp [ValidPerm])).symm

private abbrev Balanced := {b : State // balance b}

-- Complement the right half to identify balanced states with nine-element subsets.
private noncomputable def stateAsSet : State ≃ Finset Coord := by
  classical
  exact
    { toFun := fun b => Finset.univ.filter (fun i => b i)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun b => by funext i; simp
      right_inv := fun s => by ext i; simp }

private def negateRight (b : State) : State := fun i => if i.val < 9 then b i else !(b i)

private noncomputable def balanceAsSet : State ≃ Finset Coord :=
  (Function.Involutive.toPerm negateRight (by intro b; funext i; by_cases hi : i.val<9 <;> simp [negateRight,hi])).trans stateAsSet

private theorem balance_card (b : State) : balance b ↔ (balanceAsSet b).card = 9 := by
  classical
  have hsum (x : State) :
      (stateAsSet x).card = ∑ i : Coord, (x i).toNat := by
    change (Finset.univ.filter (fun i : Coord => x i)).card = _
    rw [← Nat.cast_id (Finset.univ.filter (fun i : Coord => x i)).card, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> rfl
  have hL (i : Fin 9) : negateRight b (left i) = b (left i) := by
    simp [negateRight, left, i.isLt]
  have hR (i : Fin 9) : negateRight b (right i) = !(b (right i)) := by
    have h : ¬ (right i).val < 9 := by change ¬ 9+i.val < 9; omega
    simp [negateRight,h]
  have hc : (∑ i : Fin 9, (b (right i)).toNat) +
      (∑ i : Fin 9, (!(b (right i))).toNat) = 9 := by
    rw [← Finset.sum_add_distrib]
    have hf (i : Fin 9) : (b (right i)).toNat + (!(b (right i))).toNat = 1 := by
      cases b (right i) <;> decide
    simp [hf]
  change balance b ↔ (stateAsSet (negateRight b)).card = 9
  rw [hsum, Fin.sum_univ_add (a := 9) (b := 9)]
  change balance b ↔
      (∑ i : Fin 9, (negateRight b (left i)).toNat) +
        (∑ i : Fin 9, (negateRight b (right i)).toNat) = 9
  simp only [balance, hL, hR]
  omega

private theorem card_balanced : Nat.card Balanced = 48620 := by
  classical
  let S := (Finset.univ : Finset Coord).powersetCard 9
  have e : Balanced ≃ ↥S :=
    balanceAsSet.subtypeEquiv (fun b => by
      change balance b ↔ balanceAsSet b ∈ S
      rw [Finset.mem_powersetCard_univ]
      exact balance_card b)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  change ((Finset.univ : Finset Coord).powersetCard 9).card = _
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private def mirror (b : Balanced) : Balanced :=
  ⟨trans b.val,(balance_trans _).2 b.prop⟩

private theorem mirror_mirror (b : Balanced) : mirror (mirror b) = b :=
  Subtype.ext (trans_trans _)

private theorem side_left (i : Fin 9) : side (left i) = right i := by
  apply Fin.ext
  simp [side, left, right, Fin.val_add, Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val+9 < 18)]

private theorem side_side (i : Coord) : side (side i) = i := by
  simp [side, add_assoc, show (9+9 : Coord) = 0 by decide]

private theorem side_right (i : Fin 9) : side (right i) = left i := by
  rw [← side_left, side_side]

private theorem card_fixed : Nat.card {b : Balanced // mirror b = b} = 512 := by
  let fromLeft (l : Fin 9 → Bool) : State :=
    fun i => Fin.addCases (motive := fun _ => Bool) l l i
  have hl (l : Fin 9 → Bool) (i : Fin 9) : fromLeft l (left i) = l i :=
    Fin.addCases_left i
  have hr (l : Fin 9 → Bool) (i : Fin 9) : fromLeft l (right i) = l i :=
    Fin.addCases_right i
  let toFixed (l : Fin 9 → Bool) : {b : Balanced // mirror b = b} :=
    ⟨⟨fromLeft l, by simp [balance,hl,hr]⟩, Subtype.ext (by
      apply state_ext
      · intro i
        simp [mirror,trans,side_left,hl,hr]
      · intro i
        simp [mirror,trans,side_right,hl,hr])⟩
  have eq : {b : Balanced // mirror b = b} ≃ (Fin 9 → Bool) :=
    { toFun := fun b i => b.val.val (left i)
      invFun := toFixed
      left_inv := fun M => Subtype.ext (Subtype.ext (by
        change fromLeft (fun i => M.val.val (left i)) = M.val.val
        apply state_ext
        · intro i
          exact hl _ i
        · intro i
          rw [hr]
          have h := congrArg (fun x : Balanced => x.val (left i)) M.prop
          change M.val.val (side (left i)) = _ at h
          rwa [side_left, eq_comm] at h))
      right_inv := fun l => funext (hl l) }
  rw [Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  decide

private noncomputable instance balancedFintype : Fintype Balanced := Fintype.ofFinite _
private noncomputable def rankB (b : Balanced) := (Fintype.equivFin Balanced b).val
private theorem rankB_inj : Function.Injective rankB := fun a b h =>
  (Fintype.equivFin Balanced).injective (Fin.ext h)

private abbrev Orbit := {b : Balanced // rankB b ≤ rankB (mirror b)}
private noncomputable instance orbitFintype : Fintype Orbit := Fintype.ofFinite _
private abbrev Low := {b : Balanced // rankB b < rankB (mirror b)}
private abbrev High := {b : Balanced // rankB (mirror b) < rankB b}
private abbrev Fixed := {b : Balanced // mirror b = b}

private noncomputable def rep (b : Balanced) : Orbit :=
  if h : rankB b ≤ rankB (mirror b) then ⟨b,h⟩ else ⟨mirror b,by rw [mirror_mirror]; omega⟩

private theorem rep_of_le (b : Orbit) : rep b.val = b := by
  simp [rep,b.prop]

private theorem rep_mirror (b : Balanced) : rep (mirror b) = rep b := by
  unfold rep
  simp only [mirror_mirror]
  by_cases h : rankB b ≤ rankB (mirror b)
  · by_cases h' : rankB (mirror b) ≤ rankB b
    · have he : mirror b = b := rankB_inj (by omega)
      simp [h,h',he]
    · simp [h,h',mirror_mirror]
  · have h' : rankB (mirror b) ≤ rankB b := by omega
    simp [h,h']

-- The involution pairs the strict low and high states and leaves the fixed states alone.
private theorem card_orbit : Fintype.card Orbit = 24566 := by
  classical
  have h₁ : Nat.card Balanced = Nat.card Orbit + Nat.card High := by
    let P (b : Balanced) := rankB b ≤ rankB (mirror b)
    rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum]
    congr 1
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun b => by change (¬ rankB b ≤ rankB (mirror b)) ↔ _; omega)
  have h₂ : Nat.card High = Nat.card Low := by
    apply Nat.card_congr
    exact
      { toFun := fun b => ⟨mirror b.val,by rw [mirror_mirror]; exact b.prop⟩
        invFun := fun b => ⟨mirror b.val,by rw [mirror_mirror]; exact b.prop⟩
        left_inv := fun b => Subtype.ext (mirror_mirror _)
        right_inv := fun b => Subtype.ext (mirror_mirror _) }
  have h₃ : Nat.card Orbit = Nat.card Fixed + Nat.card Low := by
    let P (b : Orbit) := mirror b.val = b.val
    rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum]
    congr 1
    · apply Nat.card_congr
      exact
        { toFun := fun b => ⟨b.val.val,b.prop⟩
          invFun := fun b => ⟨⟨b.val,by rw [b.prop]⟩,b.prop⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · apply Nat.card_congr
      exact
        { toFun := fun b => ⟨b.val.val,lt_of_le_of_ne b.val.prop (fun h => b.prop (rankB_inj h.symm))⟩
          invFun := fun b => ⟨⟨b.val,b.prop.le⟩,fun h => b.prop.ne (by rw [h])⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  rw [card_balanced,h₂] at h₁
  rw [card_fixed] at h₃
  rw [← Nat.card_eq_fintype_card]
  omega

private def supported {R : Type*} [Zero R] (f : State → R) : Prop :=
  ∀ b, ¬ balance b → f b = 0
private def symmetric {R : Type*} (f : State → R) : Prop :=
  ∀ b, f (trans b) = f b

private theorem edge_supported {R : Type*} [AddZeroClass R] (i j : Fin 9) (f : State → R)
    (hf : supported f) : supported (addEdge (left i,right j) f) := by
  intro b hb
  have hh : set b (left i) (right j) = b (right j) :=
    Function.update_of_ne (Ne.symm (left_ne_right i j)) _ _
  simp only [addEdge, Pi.add_apply, hf b hb, zero_add, raise, hh]
  by_cases hi : b (left i) = false
  · by_cases hj : b (right j) = false
    · simp [hi,hj,hf _ (fun h => hb ((balance_set b i j hi hj).1 h))]
    · simp [hi,Bool.eq_true_of_not_eq_false hj]
  · simp [Bool.eq_true_of_not_eq_false hi]

private theorem step_supported {R : Type*} [AddZeroClass R] (f : State → R)
    (hf : supported f) : supported (step f) := by
  rw [step, ← coord_ageList]
  have h₀ : supported (f ∘ roll) := fun b hb => hf (roll b) (fun h => hb ((balance_roll _).1 h))
  generalize f ∘ roll = g at *
  generalize ageList = Q
  induction Q generalizing g with
  | nil => exact h₀
  | cons p Q ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih _ (edge_supported p.1 p.2 _ h₀)

private theorem trans_set (b : State) (i : Coord) : trans (set b i) = set (trans b) (side i) := by
  funext k
  have h : side k = i ↔ k = side i := by
    constructor <;> intro h
    · rw [← h, side_side]
    · rw [h, side_side]
  simp [trans,set,Function.update,h]

private theorem raise_trans {R : Type*} [Zero R] (i : Coord) (f : State → R) :
    (raise i f) ∘ trans = raise (side i) (f ∘ trans) := by
  funext b
  simp only [Function.comp_apply,raise,trans_set,side_side]
  rfl

private theorem trans_edge {R : Type*} [AddCommMonoid R] (p : Coord × Coord) (f : State → R) :
    (addEdge p f) ∘ trans = addEdge (side p.2,side p.1) (f ∘ trans) := by
  change f ∘ trans + (raise p.1 (raise p.2 f)) ∘ trans = _
  rw [raise_trans, raise_trans, raise_comm (side p.1) (side p.2)]
  rfl

private theorem trans_fold {R : Type*} [AddCommMonoid R] (P : List (Coord × Coord)) (f : State → R) :
    (P.foldl (fun f p => addEdge p f) f) ∘ trans =
      (P.map fun p => (side p.2,side p.1)).foldl (fun f p => addEdge p f) (f ∘ trans) := by
  induction P generalizing f with
  | nil => rfl
  | cons p P ih => simp only [List.foldl_cons,List.map_cons,ih,trans_edge]

private theorem edge_fold_comm {R : Type*} [AddCommMonoid R] (P : List (Coord × Coord))
    (p : Coord × Coord) (f : State → R) :
    addEdge p (P.foldl (fun f p => addEdge p f) f) =
      P.foldl (fun f p => addEdge p f) (addEdge p f) := by
  induction P generalizing f with
  | nil => rfl
  | cons q P ih =>
    simp only [List.foldl_cons,ih,addEdge_comm p q]

private theorem fold_swap {R : Type*} [AddCommMonoid R] (P Q : List (Coord × Coord)) (f : State → R) :
    (P ++ Q).foldl (fun f p => addEdge p f) f =
      (Q ++ P).foldl (fun f p => addEdge p f) f := by
  simp only [List.foldl_append]
  induction Q generalizing f with
  | nil => rfl
  | cons q Q ih =>
      simp only [List.foldl_cons]
      rw [edge_fold_comm, ih]

private theorem step_symmetric {R : Type*} [AddCommMonoid R] (f : State → R)
    (hf : symmetric f) : symmetric (step f) := by
  have hpre : (f ∘ roll) ∘ trans = f ∘ roll := by
    funext b
    simp only [Function.comp_apply,roll_trans]
    exact hf (roll b)
  have he : eastList.map (fun p => (side p.2,side p.1)) = westList := by decide
  have hw : westList.map (fun p => (side p.2,side p.1)) = eastList := by decide
  have ht : step f ∘ trans = step f := by
    rw [step, trans_fold, List.map_append, he, hw, hpre, fold_swap]
  exact fun b => congrFun ht b

-- The contribution from adding one edge squares to zero.
private theorem edge_injective (p : Coord × Coord) :
    Function.Injective (addEdge p : (State → ℤ) → (State → ℤ)) := by
  let N : (State → ℤ) → (State → ℤ) := fun f => raise p.1 (raise p.2 f)
  have hN (f : State → ℤ) : N (N f) = 0 := by
    change raise p.1 (raise p.2 (raise p.1 (raise p.2 f))) = 0
    rw [raise_comm p.2 p.1, raise_self]
  intro f g h
  have h₁ := congrArg N h
  change f + N f = g + N g at h
  change N (f + N f) = N (g + N g) at h₁
  simp only [N,raise_add] at h₁
  change N f + N (N f) = N g + N (N g) at h₁
  simp only [hN, add_zero] at h₁
  rw [h₁] at h
  exact add_right_cancel h

private theorem step_injective : Function.Injective (step : (State → ℤ) → (State → ℤ)) := by
  have hfold (P : List (Coord × Coord)) :
      Function.Injective (fun f : State → ℤ => P.foldl (fun f p => addEdge p f) f) := by
    induction P with
    | nil => exact fun _ _ h => h
    | cons p P ih => exact ih.comp (edge_injective p)
  intro f g h
  have he := hfold _ h
  funext b
  have hb := congrFun he (unroll b)
  simpa [Function.comp_apply,roll_unroll] using hb

private def raiseLin (i : Coord) : Module.End ℤ (State → ℤ) where
  toFun := raise i
  map_add' := raise_add i
  map_smul' a f := by
    funext b
    by_cases hb : b i = true <;> simp [raise,hb]

private def rollLin : Module.End ℤ (State → ℤ) where
  toFun := fun f => f ∘ roll
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def extendLin (T : Module.End ℤ (State → ℤ)) (p : Coord × Coord) :
    Module.End ℤ (State → ℤ) :=
  (LinearMap.id + (raiseLin p.1).comp (raiseLin p.2)).comp T

private def stepLin : Module.End ℤ (State → ℤ) := (eastList ++ westList).foldl extendLin rollLin

private theorem stepLin_apply (f : State → ℤ) : stepLin f = step f := by
  have h (P : List (Coord × Coord)) (A : Module.End ℤ (State → ℤ)) :
      (P.foldl extendLin A) f = P.foldl (fun g p => addEdge p g) (A f) := by
    induction P generalizing A with
    | nil => rfl
    | cons p P ih => exact ih _
  exact h _ _

private noncomputable def expand (f : Orbit → ℤ) (b : State) : ℤ := by
  classical
  exact if h : balance b then f (rep ⟨b,h⟩) else 0

private theorem expand_rep (f : Orbit → ℤ) (b : Orbit) : expand f b.val.val = f b := by
  simp [expand,b.val.prop,rep_of_le]

private theorem expand_supported (f : Orbit → ℤ) : supported (expand f) := by
  intro b h
  simp [expand,h]

private theorem expand_symmetric (f : Orbit → ℤ) : symmetric (expand f) := by
  intro b
  by_cases hb : balance b
  · have ht := (balance_trans b).2 hb
    simp only [expand,dif_pos hb,dif_pos ht]
    exact congrArg f (rep_mirror (⟨b,hb⟩ : Balanced))
  · have ht : ¬balance (trans b) := fun h => hb ((balance_trans b).1 h)
    simp [expand,hb,ht]

private theorem expand_restrict (f : State → ℤ) (hs : supported f) (ht : symmetric f) :
    expand (fun b => f b.val.val) = f := by
  classical
  funext b
  by_cases hb : balance b
  · simp only [expand,dif_pos hb,rep]
    split
    · rfl
    · exact ht b
  · simp [expand,hb,hs b hb]

private noncomputable def expandLin : (Orbit → ℤ) →ₗ[ℤ] (State → ℤ) where
  toFun := expand
  map_add' f g := by
    funext b
    by_cases hb : balance b <;> simp [expand,hb]
  map_smul' a f := by
    funext b
    by_cases hb : balance b <;> simp [expand,hb]

private def restrictLin : (State → ℤ) →ₗ[ℤ] (Orbit → ℤ) where
  toFun f b := f b.val.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private noncomputable def orbitStep : Module.End ℤ (Orbit → ℤ) :=
  restrictLin.comp (stepLin.comp expandLin)

private theorem expandLin_apply (f : Orbit → ℤ) : expandLin f = expand f := rfl

private theorem restrictLin_apply (f : State → ℤ) (b : Orbit) :
    restrictLin f b = f b.val.val := rfl

private theorem orbitStep_apply (f : Orbit → ℤ) :
    orbitStep f = fun b : Orbit => stepLin (expand f) b.val.val := by
  funext b
  simp only [orbitStep,LinearMap.comp_apply,expandLin_apply,restrictLin_apply]

private theorem expand_orbitStep (f : Orbit → ℤ) : expand (orbitStep f) = step (expand f) := by
  rw [orbitStep_apply]
  calc
    _ = expand (fun b : Orbit => step (expand f) b.val.val) :=
        congrArg (fun g : State → ℤ => expand (fun b : Orbit => g b.val.val))
          (stepLin_apply (expand f))
    _ = _ := expand_restrict _ (step_supported _ (expand_supported f)) (step_symmetric _ (expand_symmetric f))

private theorem orbitStep_inj : Function.Injective orbitStep := by
  intro f g h
  have he : expand f = expand g := step_injective (by
    rw [← expand_orbitStep, ← expand_orbitStep, h])
  funext b
  simpa only [expand_rep] using congrFun he b

private theorem cast_step {R : Type*} [AddMonoidWithOne R] (f : State → ℕ) :
    (fun b => ((step (R := ℕ) f b : ℕ) : R)) = step (fun b => (f b : R)) := by
  have hcast (P : List (Coord × Coord)) (g : State → ℕ) :
      (fun b => ((P.foldl (fun g p => addEdge p g) g) b : R)) =
        P.foldl (fun g p => addEdge p g) (fun b => (g b : R)) := by
    induction P generalizing g with
    | nil => rfl
    | cons p P ih =>
        simp only [List.foldl_cons,ih]
        congr 1
        funext b
        simp only [addEdge,Pi.add_apply,raise,Nat.cast_add]
        by_cases h : b p.1 = true <;> by_cases h' : set b p.1 p.2 = true <;> simp [h,h']
  exact hcast _ (f ∘ roll)

private theorem cast_count_step (n : ℕ) :
    (fun b => (count (n+1) legal b : ℤ)) = step (fun b => (count n legal b : ℤ)) := by
  rw [count_step]
  exact cast_step (R := ℤ) (count n legal)

private noncomputable def orbitInitial (b : Orbit) : ℤ := if b.val.val = blank then 1 else 0

private theorem empty_expand : expand orbitInitial = fun b => (count 0 legal b : ℤ) := by
  rw [count_zero]
  change expand (fun b => (initial b.val.val : ℤ)) = _
  have he (b : State) : ((initial b : ℕ) : ℤ) = initial b := by
    by_cases h : b = blank <;> simp [initial,h]
  simp only [he]
  apply expand_restrict
  · intro b hb
    have hne : b ≠ blank := fun h => hb (h.symm ▸ balance_blank)
    simp [initial,hne]
  · intro b
    have h : trans b = blank ↔ b = blank := by
      constructor
      · intro h
        have he := congrArg trans h
        rw [trans_trans] at he
        exact he
      · rintro rfl
        rfl
    simp [initial,h]

private theorem orbit_power (n : ℕ) :
    expand ((orbitStep ^ n) orbitInitial) = (fun b => (count n legal b : ℤ)) := by
  induction n with
  | zero => simpa using empty_expand
  | succ n ih =>
      rw [pow_succ',Module.End.mul_apply, expand_orbitStep, ih, cast_count_step]

-- Cayley–Hamilton gives an integral recurrence with nonzero constant coefficient.
private theorem recurrence_of_injective {I : Type} [Fintype I]
    (T : Module.End ℤ (I → ℤ)) (hT : Function.Injective T) (v : I → ℤ)
    (L : (I → ℤ) →ₗ[ℤ] ℤ) (d : ℕ) (hdeg : T.charpoly.natDegree = d) :
    ∃ c : ℕ → ℤ, c 0 ≠ 0 ∧ ∀ n : ℕ,
      L ((T^(n+d)) v) = ∑ j : Fin d, c j.val * L ((T^(n+j.val)) v) := by
  classical
  let p := T.charpoly
  have hker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.2 hT
  have hdet : LinearMap.det T ≠ 0 :=
    fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) hker
  have hp0 : p.coeff 0 ≠ 0 := by
    intro hz
    apply hdet
    let B := Pi.basisFun ℤ I
    rw [← LinearMap.det_toMatrix B, Matrix.det_eq_sign_charpoly_coeff,
      LinearMap.charpoly_toMatrix T B]
    change _ * p.coeff 0 = 0
    rw [hz,mul_zero]
  refine ⟨fun j => -p.coeff j, neg_ne_zero.mpr hp0, fun n => ?_⟩
  have hP : Polynomial.aeval T p = 0 := LinearMap.aeval_self_charpoly T
  have heq := (LinearMap.charpoly_monic T).as_sum
  change p = _ at heq
  rw [hdeg] at heq
  rw [heq] at hP
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum,
    map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hP
  rw [← Fin.sum_univ_eq_sum_range] at hP
  have happ := congrArg (fun A : Module.End ℤ (I → ℤ) => L (A ((T ^ n) v))) hP
  have hpow (k : ℕ) : L ((T^k) ((T^n) v)) = L ((T^(n+k)) v) := by
    rw [← Module.End.mul_apply, ← pow_add, add_comm k n]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_add, map_sum, map_smul, hpow, LinearMap.zero_apply, map_zero] at happ
  simp only [zsmul_eq_mul] at happ
  change L ((T^(n+d)) v) + ∑ j : Fin d, p.coeff j.val * L ((T^(n+j.val)) v) = 0 at happ
  simp only [neg_mul, Finset.sum_neg_distrib]
  omega

private theorem integer_recurrence :
    ∃ c : Fin 24566 → ℤ, c 0 ≠ 0 ∧ ∀ n : ℕ,
      (OMA.S_oeis_a259782.sequence (n+24566) : ℤ) =
        ∑ j : Fin 24566, c j * (OMA.S_oeis_a259782.sequence (n+j.val) : ℤ) := by
  let L := (LinearMap.proj (R := ℤ) blank).comp expandLin
  have hdeg : orbitStep.charpoly.natDegree = 24566 := by
    rw [LinearMap.charpoly_natDegree,Module.finrank_fintype_fun_eq_card,card_orbit]
  obtain ⟨c,h₀,h⟩ := recurrence_of_injective orbitStep orbitStep_inj orbitInitial L 24566 hdeg
  have hout (k : ℕ) : L ((orbitStep^k) orbitInitial) = (OMA.S_oeis_a259782.sequence k : ℤ) := by
    change expand ((orbitStep^k) orbitInitial) blank = _
    rw [sequence_count]
    exact congrFun (orbit_power k) blank
  exact ⟨fun j => c j.val, h₀, fun n => by simpa only [hout] using h n⟩

private def copies (w p n : ℕ) : ℕ :=
  Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n

private def span (s : ℕ) := (1 <<< (3*s))-1
private def mask (i : ℕ) :=
  let s := 1 <<< i
  copies ((span s) <<< (3*s)) (2*s) (18-(i+1))
private def full := span 262144
private def ones := copies 1 1 18

-- Each coefficient occupies one base-eight digit.
private def digit (w i : ℕ) := w / 8^i % 8
private def packN (N : ℕ) (d : ℕ → ℕ) := Nat.ofDigits 8 (List.ofFn fun i : Fin N => d i)

private theorem digit_test (w i r : ℕ) (hr : r < 3) :
    (digit w i).testBit r = w.testBit (3*i+r) := by
  unfold digit
  rw [show (8 : ℕ) = 2^3 by decide, Nat.testBit_mod_two_pow]
  simp only [hr, decide_true, Bool.true_and]
  rw [← pow_mul, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem ofDigits_getElem (l : List ℕ) (h : ∀ x ∈ l, x < 8) (i : ℕ) :
    digit (Nat.ofDigits 8 l) i = l[i]?.getD 0 := by
  unfold digit
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide : 0 < 8) l h]
  rw [show l[i]? = (l.drop i)[0]? by rw [List.getElem?_drop, Nat.add_zero]]
  cases he : l.drop i with
  | nil => simp
  | cons a tl =>
      have ha : a < 8 := h a (List.mem_of_mem_drop (by rw [he]; simp))
      rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rfl

private theorem digit_pack {N : ℕ} (f : ℕ → ℕ) (hf : ∀ i, i < N → f i < 8) (i : ℕ) :
    digit (packN N f) i = if i < N then f i else 0 := by
  unfold packN
  rw [ofDigits_getElem]
  · by_cases hi : i < N
    · simp [hi, List.getElem?_eq_getElem]
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)]
      simp [hi]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hf i i.isLt

private theorem pack_add (N : ℕ) (f g : ℕ → ℕ) : packN N (fun i => f i + g i) = packN N f + packN N g := by
  unfold packN
  rw [Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq
      (by simp : (List.ofFn (fun i : Fin N => f i)).length =
                 (List.ofFn (fun i : Fin N => g i)).length)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem ofDigits_mul (m : ℕ) (l : List ℕ) :
    Nat.ofDigits 8 (l.map (m * ·)) = m * Nat.ofDigits 8 l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, Nat.ofDigits_cons, ih]; ring

private theorem pack_mul (N m : ℕ) (f : ℕ → ℕ) : packN N (fun i => m * f i) = m * packN N f := by
  unfold packN
  rw [← ofDigits_mul, List.map_ofFn]
  rfl

private theorem copies_test (w p n k : ℕ)
    (_hp : 0 < p) (hw : ∀ k ≥ 3*p, w.testBit k = false) :
    (copies w p n).testBit k = (decide (k < 3*p*2^n) && w.testBit (k % (3*p))) := by
  induction n generalizing k with
  | zero =>
      simp only [copies, Nat.rec_zero, pow_zero, mul_one]
      by_cases hk : k < 3*p
      · simp [hk, Nat.mod_eq_of_lt hk]
      · simp [hk, hw k (by omega)]
  | succ n ih =>
      change (copies w p n ||| (copies w p n <<< (3*(p <<< n)))).testBit k = _
      have hs : 3*(p <<< n) = 3*p*2^n := by rw [Nat.shiftLeft_eq]; ac_rfl
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, hs, ih, ih, pow_succ, ← mul_assoc]
      by_cases hk : k < 3*p*2^n
      · have hh : k < 3*p*2^n*2 := by omega
        simp [hk, hh, show ¬3*p*2^n ≤ k by omega]
      · have hh : (k - 3*p*2^n < 3*p*2^n) ↔ k < 3*p*2^n*2 := by omega
        have hmod : (k - 3*p*2^n) % (3*p) = k % (3*p) := by
          have he : k = (k-3*p*2^n) + (3*p)*2^n := by omega
          conv_rhs => rw [he, Nat.add_mul_mod_self_left]
        simp [hk, show 3*p*2^n ≤ k by omega, hh, hmod]

private theorem span_test (s k : ℕ) : (span s).testBit k = decide (k < 3*s) := by
  simp only [span, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem full_test (k : ℕ) : full.testBit k = decide (k < 3*262144) := span_test _ _

private theorem mask_test (i k : ℕ) (hi : i < 18) :
    (mask i).testBit k = (decide (k < 3*262144) && (k/3).testBit i) := by
  have hpow : 2^i * 2 ^ (18-(i+1)) * 2 = (262144 : ℕ) := by
    rw [← pow_add, ← pow_succ, show i + (18-(i+1)) + 1 = 18 by omega]
    decide
  have hmask (t : ℕ) :
      ((span (2^i)) <<< (3*2^i)).testBit t =
        (decide (3*2^i ≤ t) && decide (t < 3*(2*2^i))) := by
    rw [Nat.testBit_shiftLeft, span_test]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold mask
  rw [Nat.shiftLeft_eq, one_mul,
    copies_test _ _ _ _ (by positivity) (by intro t ht; simp [hmask, show ¬ t < 3*(2*2^i) by omega])]
  rw [hmask]
  have hbase : 3*(2*2^i)*2^(18-(i+1)) = 3*262144 := by
    rw [← hpow]
    ring
  rw [hbase, show decide (k % (3*(2*2^i)) < 3*(2*2^i)) = true by
     exact decide_eq_true (Nat.mod_lt _ (by positivity))]
  simp only [Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  congr 1
  have hs : 0 < 3*2^i := by positivity
  rw [show 3*(2*2^i) = (3*2^i)*2 by ring, Nat.div_div_eq_div_mul,
    ← Nat.mod_mul_right_div_self]
  have hb := Nat.mod_lt k (show 0 < (3*2^i)*2 by positivity)
  have hd := (Nat.div_lt_iff_lt_mul hs).2 (show k % (3*2^i*2) < 2*(3*2^i) by omega)
  apply propext
  constructor
  · intro h
    have h' := (Nat.le_div_iff_mul_le hs).2 (show 1*(3*2^i) ≤ k % (3*2^i*2) by omega)
    omega
  · intro h
    have h' := (Nat.le_div_iff_mul_le hs).1 (show 1 ≤ k % (3*2^i*2) / (3*2^i) by omega)
    omega


private def encVec (b : State) : BitVec 18 :=
  (BitVec.ofBoolListLE (List.ofFn b)).cast (by simp)

private def enc (b : State) : ℕ := (encVec b).toNat
private def bits (k : ℕ) : State := fun i => k.testBit i.val

private theorem enc_lt (b : State) : enc b < 262144 := (encVec b).isLt

private theorem enc_test (b : State) (i : Coord) : (enc b).testBit i.val = b i := by
  change (encVec b).getLsbD i.val = b i
  simp only [encVec, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using i.isLt), Option.getD_some, List.getElem_ofFn]

private theorem bits_enc (b : State) : bits (enc b) = b := funext (enc_test b)

private theorem high_false (k i : ℕ) (hk : k < 262144) (hi : 18 ≤ i) :
    k.testBit i = false :=
  Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

private theorem enc_bits (k : ℕ) (hk : k < 262144) : enc (bits k) = k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 18
  · exact enc_test (bits k) ⟨i,hi⟩
  · rw [high_false _ _ (enc_lt _) (by omega), high_false _ _ hk (by omega)]

private def encEquiv : State ≃ Fin 262144 where
  toFun b := ⟨enc b,enc_lt b⟩
  invFun k := bits k.val
  left_inv := bits_enc
  right_inv k := Fin.ext (enc_bits k.val k.isLt)

private theorem blank_enc : enc blank = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < 18
  · exact enc_test blank ⟨i,hi⟩
  · exact high_false _ _ (enc_lt _) (by omega)

private theorem addPow_test (k i j : ℕ) (hi : k.testBit i = false) :
    (k+2^i).testBit j = (if i = j then true else k.testBit j) := by
  have hr := Nat.mod_lt k (Nat.two_pow_pos i)
  have he : 2^i * (k / 2^i) + k % 2^i = k := by
    have := Nat.mod_add_div k (2^i)
    omega
  have hs : 2^i*(k/2^i+1) + k%2^i = k+2^i := by
    rw [Nat.mul_add,mul_one]
    omega
  conv_lhs => rw [← hs, Nat.testBit_two_pow_mul_add _ hr]
  conv_rhs => rw [← he, Nat.testBit_two_pow_mul_add _ hr]
  have hbit : k/2^i % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hi
    have : k/2^i % 2 ≠ 1 := of_decide_eq_false hi
    omega
  have hd : (k/2^i+1)/2 = (k/2^i)/2 := by omega
  by_cases hj : j < i
  · simp [hj,show ¬ i = j by omega]
  · rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl | hj'
    · simp [Nat.testBit_zero,hbit,show (k/2^i+1)%2=1 by omega]
    · have hjn : j-i = (j-i-1)+1 := by omega
      have hjne : i ≠ j := by omega
      simp only [hj, if_false, hjne]
      rw [hjn, Nat.testBit_add_one, Nat.testBit_add_one, hd]

private theorem enc_set (b : State) (i : Coord) (hi : b i = false) :
    enc (set b i) = enc b + 2^i.val := by
  have he := enc_test b i
  rw [hi] at he
  apply Nat.eq_of_testBit_eq
  intro j
  rw [addPow_test _ _ _ he]
  by_cases hj : j < 18
  · rw [enc_test _ ⟨j,hj⟩, enc_test _ ⟨j,hj⟩]
    simp [set, Function.update, Fin.ext_iff, eq_comm]
  · rw [high_false _ _ (enc_lt _) (by omega), high_false _ _ (enc_lt _) (by omega)]
    simp [ne_of_lt (i.isLt.trans_le (Nat.le_of_not_gt hj))]

private theorem packN_sum (N : ℕ) (d : ℕ → ℕ) :
    packN N d = ∑ i : Fin N, d i.val * 8^i.val := by
  induction N generalizing d with
  | zero => simp [packN]
  | succ n ih =>
      rw [packN, List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
      change d 0 + 8 * packN n (fun i => d (i+1)) = _
      rw [ih, Finset.mul_sum]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro i _
        simp [pow_succ]
        ring

-- The packing formula is used propositionally so conversion never expands the word into its digits.
private theorem packS_exists :
    ∃ P : (State → ℕ) → ℕ, ∀ d, P d = packN 262144 (fun k => d (bits k)) :=
  ⟨fun d => packN 262144 (fun k => d (bits k)), fun _ => rfl⟩

private noncomputable def packS : (State → ℕ) → ℕ := Classical.choose packS_exists

private theorem packS_def (d : State → ℕ) : packS d = packN 262144 (fun k => d (bits k)) :=
  Classical.choose_spec packS_exists d

private theorem packS_sum (d : State → ℕ) : packS d = ∑ b : State, d b * 8^(enc b) := by
  rw [packS_def,packN_sum]
  symm
  exact Fintype.sum_equiv encEquiv
    (fun b => d b * 8^(enc b))
    (fun i : Fin 262144 => d (bits i.val) * 8^i.val)
    (fun b => by change d b * 8^(enc b) = d (bits (enc b)) * 8^(enc b); rw [bits_enc])

private theorem packS_add (f g : State → ℕ) :
    packS (fun b => f b+g b) = packS f + packS g := by
  simp only [packS_def]
  exact pack_add 262144 (fun k => f (bits k)) (fun k => g (bits k))

private theorem packS_mul (m : ℕ) (f : State → ℕ) :
    packS (fun b => m*f b) = m * packS f := by
  simp only [packS_def]
  exact pack_mul 262144 m (fun k => f (bits k))

private theorem packS_bit (f : State → ℕ) (hf : ∀ b, f b < 8) (k r : ℕ) (hr : r < 3) :
    (packS f).testBit (3*k+r) = (if k < 262144 then f (bits k) else 0).testBit r := by
  rw [← digit_test _ _ _ hr, packS_def, digit_pack _ (fun i _ => hf _) k]

private theorem packS_mask (m : ℕ) (P : State → Bool)
    (hm : ∀ k r, k < 262144 → r < 3 → m.testBit (3*k+r) = P (bits k))
    (f : State → ℕ) (hf : ∀ b, f b < 8) :
    packS f &&& m = packS (fun b => if P b then f b else 0) := by
  apply Nat.eq_of_testBit_eq
  intro l
  have hr : l%3 < 3 := Nat.mod_lt _ (by decide)
  have hl : 3*(l/3)+l%3 = l := by omega
  rw [← hl, Nat.testBit_and, packS_bit f hf _ _ hr,
    packS_bit _ (by intro b; split <;> simp [hf]) _ _ hr]
  by_cases hk : l/3 < 262144
  · rw [hm _ _ hk hr]
    cases P (bits (l/3)) <;> simp [hk]
  · simp [hk]

private theorem packS_or (f g : State → ℕ) (hf : ∀ b, f b < 8) (hg : ∀ b, g b < 8)
    (hd : ∀ b, f b = 0 ∨ g b = 0) :
    packS f ||| packS g = packS (fun b => f b+g b) := by
  apply Nat.eq_of_testBit_eq
  intro l
  have hr : l%3 < 3 := Nat.mod_lt _ (by decide)
  have hl : 3*(l/3)+l%3 = l := by omega
  have hab (b : State) : f b + g b < 8 := by rcases hd b with h | h <;> simp [h,hf,hg]
  rw [← hl, Nat.testBit_or, packS_bit f hf _ _ hr,
    packS_bit g hg _ _ hr, packS_bit _ hab _ _ hr]
  by_cases hk : l/3 < 262144
  · rcases hd (bits (l/3)) with h | h <;> simp [hk,h]
  · simp [hk]

private theorem packS_land (f g : State → ℕ) (hf : ∀ b, f b < 8) (hg : ∀ b, g b < 8)
    (hh : ∀ b, f b &&& g b < 8) :
    packS f &&& packS g = packS (fun b => f b &&& g b) := by
  apply Nat.eq_of_testBit_eq
  intro l
  have hr : l%3 < 3 := Nat.mod_lt _ (by decide)
  have hl : 3*(l/3)+l%3 = l := by omega
  rw [← hl, Nat.testBit_and, packS_bit f hf _ _ hr,
    packS_bit g hg _ _ hr, packS_bit _ hh _ _ hr]
  by_cases hk : l/3 < 262144 <;> simp [hk]

-- A shift reindexes a weighted sum when each nonzero term moves by the same offset.
private theorem packS_shl (d : State → ℕ) (e : State ≃ State) (s : ℕ)
    (h : ∀ b, d b ≠ 0 → enc (e b) = enc b + s) :
    packS d <<< (3*s) = packS (d ∘ e.symm) := by
  rw [Nat.shiftLeft_eq, pow_mul, packS_sum, packS_sum, Finset.sum_mul]
  apply Fintype.sum_equiv e
  intro b
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  by_cases hb : d b = 0
  · simp [hb]
  · rw [h b hb,pow_add]
    exact Nat.mul_assoc _ _ _

private theorem packS_shr (d : State → ℕ) (e : State ≃ State) (s : ℕ)
    (h : ∀ b, d b ≠ 0 → enc b = enc (e b) + s) :
    packS d >>> (3*s) = packS (d ∘ e.symm) := by
  have hs := packS_shl (d ∘ e.symm) e.symm s (fun b hb => by
    have h' := h (e.symm b) hb
    rwa [Equiv.apply_symm_apply] at h')
  have hcomp : (d ∘ e.symm) ∘ e.symm.symm = d := by funext b; simp
  rw [hcomp] at hs
  rw [← hs, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity)]

private theorem full_group (k r : ℕ) (hk : k < 262144) (hr : r < 3) :
    full.testBit (3*k+r) = true := by
  rw [full_test, decide_eq_true_eq]
  omega

private theorem mask_group (i : Coord) (k r : ℕ) (hk : k < 262144) (hr : r < 3) :
    (mask i.val).testBit (3*k+r) = bits k i := by
  rw [mask_test _ _ i.isLt, show (3*k+r)/3 = k by omega]
  simp [show 3*k+r < 3*262144 by omega, bits]

private def swapS (i : Fin 17) : State ≃ State :=
  Function.Involutive.toPerm (fun b => b ∘ Equiv.swap i.castSucc i.succ) (by
    intro b
    funext j
    simp [Function.comp_apply])

private def flipS (i : Coord) : State ≃ State :=
  Function.Involutive.toPerm (fun b => Function.update b i (!(b i))) (by
    intro b
    funext j
    by_cases h : j = i <;> simp [Function.update,h])

private theorem swap_at (i : Fin 17) (b : State) (j : Coord) :
    swapS i b j = if j = i.castSucc then b i.succ else if j = i.succ then b i.castSucc else b j := by
  change b (Equiv.swap i.castSucc i.succ j) = _
  have hn : i.castSucc ≠ i.succ := by intro h; have he := congrArg Fin.val h; simp at he
  by_cases h₁ : j = i.castSucc
  · subst j
    simp
  by_cases h₂ : j = i.succ
  · subst j
    simp [hn.symm]
  · simp [h₁,h₂,Equiv.swap_apply_of_ne_of_ne]

private theorem flip_at (i : Coord) (b : State) (j : Coord) :
    flipS i b j = if j = i then !(b i) else b j := by
  change Function.update b i (!(b i)) j = _
  simp [Function.update]

private theorem swap_symm (i : Fin 17) : (swapS i).symm = swapS i := by
  ext b j
  rfl

private theorem flip_symm (i : Coord) : (flipS i).symm = flipS i := by
  ext b j
  rfl

private theorem enc_flip_false (i : Coord) (b : State) (h : b i = false) :
    enc (flipS i b) = enc b + 2^i.val := by
  have he : flipS i b = set b i := by
    funext j
    simp [flip_at,set,Function.update,h]
  rw [he,enc_set _ _ h]

private theorem enc_flip_true (i : Coord) (b : State) (h : b i = true) :
    enc b = enc (flipS i b) + 2^i.val := by
  have he := enc_flip_false i (flipS i b) (by simp [flip_at,h])
  have hff : flipS i (flipS i b) = b := by
    exact (flipS i).symm_apply_apply b
  rwa [hff] at he

private theorem enc_swap_left (i : Fin 17) (b : State)
    (hl : b i.castSucc = true) (hr : b i.succ = false) :
    enc (swapS i b) = enc b + 2^i.val := by
  have hd : i.castSucc ≠ i.succ := by intro h; have he := congrArg Fin.val h; simp at he
  let d := clear b i.castSucc
  have h1 : set d i.castSucc = b := by
    funext j
    by_cases hj : j = i.castSucc <;> simp [d,clear,set,Function.update,hl,hj]
  have h2 : set d i.succ = swapS i b := by
    funext j
    by_cases hj : j = i.succ <;> by_cases hk : j = i.castSucc <;>
      simp_all [d,clear,set,Function.update,swap_at]
  rw [← h2, ← h1]
  have hl' : d i.castSucc = false := Function.update_self _ _ _
  have hr' : d i.succ = false := (Function.update_of_ne hd.symm _ _).trans hr
  rw [enc_set _ _ hl', enc_set _ _ hr']
  change enc d + 2^(i.val+1) = enc d + 2^i.val + 2^i.val
  rw [pow_succ]
  omega

private theorem enc_swap_right (i : Fin 17) (b : State)
    (hl : b i.castSucc = false) (hr : b i.succ = true) :
    enc b = enc (swapS i b) + 2^i.val := by
  have hd : i.castSucc ≠ i.succ := by intro h; have he := congrArg Fin.val h; simp at he
  have he := enc_swap_left i (swapS i b) (by simp [swap_at,hr]) (by simp [swap_at,hd.symm,hl])
  have hss : swapS i (swapS i b) = b := by
    exact (swapS i).symm_apply_apply b
  rwa [hss] at he

private def swapParam (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let a := mask i
  let b := mask (i+1)
  (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)

private def swapWord (z : ℕ) : ℕ × ℕ × ℕ × ℕ → ℕ :=
  fun (a,b,c,s) => (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))

private def flipParam (i : ℕ) : ℕ × ℕ × ℕ := (full ^^^ mask i,mask i,1 <<< i)
private def flipWord (z : ℕ) : ℕ × ℕ × ℕ → ℕ :=
  fun (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))

private def moveParam (i j : ℕ) : ℕ × ℕ := (mask i &&& mask j,(1 <<< i)+(1 <<< j))
private def moveWord (z : ℕ) : ℕ × ℕ → ℕ :=
  fun (m,s) => let q := z + ((z &&& m) >>> (3*s))
               q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)

private theorem packed_partition (a b c f : State → ℕ) (hf : ∀ s, f s < 8)
    (h : ∀ s, (a s = f s ∧ b s = 0 ∧ c s = 0) ∨
               (a s = 0 ∧ b s = f s ∧ c s = 0) ∨ (a s = 0 ∧ b s = 0 ∧ c s = f s)) :
    packS a ||| packS b ||| packS c = packS f := by
  have ha s : a s < 8 := by rcases h s with ⟨h₁,_,_⟩ | ⟨h₁,_,_⟩ | ⟨h₁,_,_⟩ <;> simp [h₁,hf]
  have hb s : b s < 8 := by rcases h s with ⟨_,h₁,_⟩ | ⟨_,h₁,_⟩ | ⟨_,h₁,_⟩ <;> simp [h₁,hf]
  have hc s : c s < 8 := by rcases h s with ⟨_,_,h₁⟩ | ⟨_,_,h₁⟩ | ⟨_,_,h₁⟩ <;> simp [h₁,hf]
  have hab s : a s+b s < 8 := by rcases h s with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ <;> simp [h₁,h₂,hf]
  have hab₀ s : a s = 0 ∨ b s = 0 := by
    rcases h s with ⟨_,h₂,_⟩ | ⟨h₁,_,_⟩ | ⟨h₁,_,_⟩
    · exact Or.inr h₂
    · exact Or.inl h₁
    · exact Or.inl h₁
  have hc₀ s : (a s+b s) = 0 ∨ c s = 0 := by
    rcases h s with ⟨_,_,h₁⟩ | ⟨_,_,h₁⟩ | ⟨h₁,h₂,_⟩
    · exact Or.inr h₁
    · exact Or.inr h₁
    · exact Or.inl (by simp [h₁,h₂])
  rw [packS_or a b ha hb hab₀, packS_or _ c hab hc hc₀]
  congr 1
  funext s
  rcases h s with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;> simp [h₁,h₂,h₃]

private theorem pack_swap (i : Fin 17) (f : State → ℕ) (hf : ∀ b, f b < 8) :
    swapWord (packS f) (swapParam i.val) = packS (f ∘ swapS i) := by
  let l := i.castSucc
  let r := i.succ
  have hl : l.val = i.val := rfl
  have hr : r.val = i.val+1 := rfl
  let L (b : State) := b l && !(b r)
  let R (b : State) := b r && !(b l)
  let K (b : State) := !(b l ^^ b r)
  have hs (b : State) (h : b l = b r) : swapS i b = b := by
    funext j
    by_cases h₁ : j = l <;> by_cases h₂ : j = r <;> simp [swap_at,← hl,← hr,l,r,h,h₁,h₂]
  have hbL (k t : ℕ) (hk : k < 262144) (ht : t < 3) :
      (mask i.val).testBit (3*k+t) = bits k l := mask_group l k t hk ht
  have hbR (k t : ℕ) (hk : k < 262144) (ht : t < 3) :
      (mask (i.val+1)).testBit (3*k+t) = bits k r := mask_group r k t hk ht
  have hL : packS f &&& (mask i.val &&& (full ^^^ mask (i.val+1))) =
      packS (fun b => if L b then f b else 0) := by
    apply packS_mask _ _ _ f hf
    intro k t hk ht
    simp only [Nat.testBit_and,Nat.testBit_xor, full_group _ _ hk ht,
      hbL _ _ hk ht,hbR _ _ hk ht,L]
    cases bits k r <;> simp
  have hR : packS f &&& (mask (i.val+1) &&& (full ^^^ mask i.val)) =
      packS (fun b => if R b then f b else 0) := by
    apply packS_mask _ _ _ f hf
    intro k t hk ht
    simp only [Nat.testBit_and,Nat.testBit_xor, full_group _ _ hk ht,
      hbL _ _ hk ht,hbR _ _ hk ht,R]
    cases bits k l <;> simp
  have hK : packS f &&& (full ^^^ (mask i.val ^^^ mask (i.val+1))) =
      packS (fun b => if K b then f b else 0) := by
    apply packS_mask _ _ _ f hf
    intro k t hk ht
    simp only [Nat.testBit_xor,full_group _ _ hk ht,hbL _ _ hk ht,hbR _ _ hk ht,K]
    cases bits k l <;> cases bits k r <;> decide
  have hUp : (packS (fun b => if L b then f b else 0) <<< (3*2^i.val)) =
      packS ((fun b => if L b then f b else 0) ∘ swapS i) := by
    rw [← swap_symm i]
    apply packS_shl
    intro b hb
    have hs : L b = true := by by_contra hh; simp [hh] at hb
    simp only [L,Bool.and_eq_true,Bool.not_eq_true'] at hs
    exact enc_swap_left i b hs.1 hs.2
  have hDown : (packS (fun b => if R b then f b else 0) >>> (3*2^i.val)) =
      packS ((fun b => if R b then f b else 0) ∘ swapS i) := by
    rw [← swap_symm i]
    apply packS_shr
    intro b hb
    have hs : R b = true := by by_contra hh; simp [hh] at hb
    simp only [R,Bool.and_eq_true,Bool.not_eq_true'] at hs
    exact enc_swap_right i b hs.2 hs.1
  simp only [swapWord,swapParam,Nat.shiftLeft_eq (a := 1), one_mul]
  rw [hK,hL,hR,hUp,hDown]
  apply packed_partition _ _ _ _ (fun b => hf _)
  intro b
  have hne : i.succ ≠ i.castSucc := by intro h; have he := congrArg Fin.val h; simp at he
  cases h₁ : b l <;> cases h₂ : b r <;>
    simp_all [K,L,R,l,r,Function.comp_apply,swap_at]

private theorem pack_flip (i : Coord) (f : State → ℕ) (hf : ∀ b, f b < 8) :
    flipWord (packS f) (flipParam i.val) = packS (f ∘ flipS i) := by
  have ha : packS f &&& (full ^^^ mask i.val) = packS (fun b => if !(b i) then f b else 0) := by
    apply packS_mask _ _ _ f hf
    intro k r hk hr
    simp only [Nat.testBit_xor,full_group _ _ hk hr,mask_group _ _ _ hk hr]
    cases bits k i <;> decide
  have hb : packS f &&& mask i.val = packS (fun b => if b i then f b else 0) :=
    packS_mask _ _ (mask_group i) _ hf
  have hUp : packS (fun b => if !(b i) then f b else 0) <<< (3*2^i.val) =
      packS ((fun b => if !(b i) then f b else 0) ∘ flipS i) := by
    rw [← flip_symm i]
    apply packS_shl
    intro b h
    apply enc_flip_false
    cases hb : b i <;> simp [hb] at h ⊢
  have hDown : packS (fun b => if b i then f b else 0) >>> (3*2^i.val) =
      packS ((fun b => if b i then f b else 0) ∘ flipS i) := by
    rw [← flip_symm i]
    apply packS_shr
    intro b h
    apply enc_flip_true
    cases hb : b i <;> simp [hb] at h ⊢
  simp only [flipWord,flipParam,Nat.shiftLeft_eq (a := 1), one_mul]
  rw [ha,hb,hUp,hDown,packS_or]
  · congr 1
    funext b
    cases h : flipS i b i <;> simp [Function.comp_apply,h]
  · intro b
    simp only [Function.comp_apply]
    split <;> simp [hf]
  · intro b
    simp only [Function.comp_apply]
    split <;> simp [hf]
  · intro b
    cases h : flipS i b i <;> simp [Function.comp_apply,h]

private theorem pack_ones : ones = packS (fun _ => 1) := by
  apply Nat.eq_of_testBit_eq
  intro l
  have hr : l%3 < 3 := Nat.mod_lt _ (by decide)
  have hl : 3*(l/3)+l%3 = l := by omega
  have hcopy : ones.testBit l = (decide (l < 3*262144) && decide (l%3 = 0)) := by
    unfold ones
    rw [copies_test _ _ _ _ (by decide) (by
      intro k hk
      apply Bool.eq_false_iff.2
      exact Nat.testBit_one_eq_true_iff_self_eq_zero.not.2 (by omega))]
    have h2 : 3*1*2^18 = (3*262144 : ℕ) := by decide
    rw [h2]
    congr 1
    simp only [Nat.mul_one, Nat.testBit_two_pow (n := 0)]
    simp [eq_comm]
  have hs := packS_bit (fun _ => 1) (fun _ => by decide) (l/3) (l%3) hr
  rw [hl] at hs
  rw [hcopy, hs, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hk : l/3 < 262144
  · rw [if_pos hk, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [hk, show ¬ l < 3*262144 by omega]

private def bothFlip (i j : Coord) : State ≃ State := (flipS i).trans (flipS j)

private theorem bothFlip_symm (i j : Coord) (h : i ≠ j) :
    (bothFlip i j).symm = bothFlip i j := by
  apply Equiv.ext
  intro b
  funext k
  change flipS i (flipS j b) k = flipS j (flipS i b) k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [flip_at]

private theorem bothFlip_sub (i j : Coord) (h : i ≠ j) (b : State)
    (hi : b i = true) (hj : b j = true) :
    enc b = enc (bothFlip i j b) + (2^i.val + 2^j.val) := by
  have h' : flipS i b j = true := by simp [flip_at,h.symm,hj]
  have h1 := enc_flip_true i b hi
  have h2 := enc_flip_true j (flipS i b) h'
  change enc b = enc (flipS j (flipS i b)) + _
  omega

private theorem bothFlip_apply_false (i j : Coord) (h : i ≠ j) (b : State)
    (hi : b i = false) (hj : b j = false) : bothFlip i j b = set (set b i) j := by
  funext k
  change flipS j (flipS i b) k = _
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp_all [flip_at,set,Function.update]

private theorem pack_move_extra (i j : Coord) (h : i ≠ j) (f : State → ℕ) (hf : ∀ b, f b < 8) :
    ((packS f &&& (moveParam i.val j.val).1) >>> (3*(moveParam i.val j.val).2)) =
      packS (raise i (raise j f)) := by
  have hm : (moveParam i.val j.val).1.testBit = (mask i.val &&& mask j.val).testBit := rfl
  have hmask : packS f &&& (moveParam i.val j.val).1 =
      packS (fun b => if b i && b j then f b else 0) := by
    apply packS_mask _ _ _ f hf
    intro k r hk hr
    rw [hm,Nat.testBit_and,mask_group _ _ _ hk hr,mask_group _ _ _ hk hr]
  rw [hmask]
  change packS (fun b => if b i && b j then f b else 0) >>> (3*((1 <<< i.val)+(1 <<< j.val))) = _
  simp only [Nat.shiftLeft_eq (a := 1), one_mul]
  rw [packS_shr _ (bothFlip i j) _ (by
    intro b hb
    have hs : (b i && b j) = true := by by_contra hn; simp [hn] at hb
    rw [Bool.and_eq_true] at hs
    exact bothFlip_sub i j h b hs.1 hs.2)]
  rw [bothFlip_symm i j h]
  congr 1
  funext b
  have hi : bothFlip i j b i = !(b i) := by change flipS j (flipS i b) i = _; simp [flip_at,h]
  have hj : bothFlip i j b j = !(b j) := by change flipS j (flipS i b) j = _; simp [flip_at,h.symm]
  have hs : set b i j = b j := Function.update_of_ne h.symm _ _
  simp only [Function.comp_apply,hi,hj,raise,hs]
  cases hi' : b i <;> cases hj' : b j <;> simp [hi',hj',bothFlip_apply_false i j h]

-- The temporary digit is at most four, so adding one exposes the reduction flag in bit two.
private theorem mod3_correction (t : ℕ) (ht : t ≤ 4) :
    t = t % 3 + 3 * (((t+1) &&& 4) / 4) := by
  interval_cases t <;> decide

private theorem and4_mul (t : ℕ) (ht : t ≤ 4) :
    (t+1) &&& (4*1) = 4*(((t+1) &&& 4)/4) := by
  interval_cases t <;> decide

private theorem norm_word_aux (o : ℕ) (ho : o = packS (fun _ => 1))
    (f : State → ℕ) (hf : ∀ b, f b ≤ 4) :
    packS f - 3*(((packS f+o) &&& (o <<< 2)) >>> 2) =
      packS (fun b => f b % 3) := by
  rw [ho,← packS_add, Nat.shiftLeft_eq, (show (2:ℕ)^2=4 by decide)]
  rw [Nat.mul_comm (packS _), ← packS_mul 4]
  rw [packS_land _ _ (fun b => by have := hf b; omega) (fun _ => by decide)
    (fun b => Nat.and_le_right.trans_lt (by decide))]
  let flag (b : State) := ((f b+1) &&& 4)/4
  have hflag : (fun b => (f b+1) &&& (4*1)) = fun b => 4*flag b := by
    exact funext (fun b => and4_mul (f b) (hf b))
  rw [hflag,packS_mul,Nat.shiftRight_eq_div_pow, (show (2:ℕ)^2=4 by decide),
    Nat.mul_div_cancel_left _ (by decide : 0<4)]
  have he : packS f = packS (fun b => f b%3) + 3*packS flag := by
    rw [← packS_mul,← packS_add]
    exact congrArg packS (funext (fun b => mod3_correction (f b) (hf b)))
  exact (congrArg (fun k => k - 3*packS flag) he).trans (Nat.add_sub_cancel _ _)

private theorem norm_word (f : State → ℕ) (hf : ∀ b, f b ≤ 4) :
    packS f - 3*(((packS f+ones) &&& (ones <<< 2)) >>> 2) =
      packS (fun b => f b % 3) := norm_word_aux ones pack_ones f hf

private noncomputable def zpack (f : State → ZMod 3) := packS (fun b => (f b).val)

private theorem pack_move (i j : Coord) (h : i ≠ j) (f : State → ZMod 3) :
    moveWord (zpack f) (moveParam i.val j.val) = zpack (addEdge (i,j) f) := by
  have hb (b : State) : (f b).val < 3 := ZMod.val_lt _
  have hval (b : State) : (raise i (raise j f) b).val = raise i (raise j (fun b => (f b).val)) b := by
    simp only [raise]
    split
    · rfl
    · split <;> rfl
  have hv (b : State) : raise i (raise j (fun b => (f b).val)) b < 3 := by
    rw [← hval]
    exact ZMod.val_lt _
  unfold moveWord zpack
  change (let q := packS _ + ((packS _ &&& (moveParam i.val j.val).1) >>> (3*(moveParam i.val j.val).2))
          q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) = _
  rw [pack_move_extra i j h _ (by intro b; have := hb b; omega), ← packS_add, norm_word _ (by
    intro b
    have := hb b
    have := hv b
    omega)]
  congr 1
  funext b
  simp only [addEdge,Pi.add_apply,ZMod.val_add,hval]

private def swapIndex (i : Fin 17) : Coord → Coord := Equiv.swap i.castSucc i.succ

private def rotateIndices (L : List (Fin 17)) (F : Coord → Coord) : Coord → Coord :=
  L.foldl (fun F i => swapIndex i ∘ F) F

private theorem swap_fold (L : List (Fin 17)) (F : Coord → Coord) (f : State → ℕ)
    (hf : ∀ b, f b < 8) :
    (L.map (fun i => swapParam i.val)).foldl swapWord (packS (fun b => f (b ∘ F))) =
      packS (fun b => f (b ∘ rotateIndices L F)) := by
  induction L generalizing F with
  | nil => rfl
  | cons i L ih =>
      simp only [List.map_cons,List.foldl_cons]
      rw [pack_swap i _ (fun b => hf _)]
      exact ih (swapIndex i ∘ F)

private theorem rotate_all :
    rotateIndices (List.finRange 17).reverse id = fun i => i+1 := by
  funext i
  exact (show ∀ k : Coord, rotateIndices (List.finRange 17).reverse id k = k+1 by decide) i

private theorem words_roll (w : State → ℕ) (hw : ∀ b, w b < 8) :
    ([0,9].map flipParam).foldl flipWord
      (((List.range 17).reverse.map swapParam).foldl swapWord (packS w)) =
      packS (w ∘ roll) := by
  have hl : (List.range 17).reverse = (List.finRange 17).reverse.map Fin.val := by decide
  rw [hl,List.map_map]
  change ([0,9].map flipParam).foldl flipWord
    ((((List.finRange 17).reverse).map (fun i => swapParam i.val)).foldl swapWord
      (packS (fun b => w (b ∘ id)))) = _
  rw [swap_fold _ _ _ hw,rotate_all]
  let g (b : State) := w (b ∘ fun i => i+1)
  change flipWord (flipWord (packS g) (flipParam (0 : Coord).val)) (flipParam (9 : Coord).val) = _
  rw [pack_flip (0 : Coord) g (fun b => hw _)]
  rw [pack_flip (9 : Coord) (g ∘ flipS 0) (fun b => hw _)]
  congr 1
  funext b
  apply congrArg w
  funext i
  change flipS 0 (flipS 9 b) (i+1) = roll b i
  fin_cases i <;> simp [flip_at,roll,Fin.reduceAdd]

private def packedMoves :=
  (List.range 8).map (fun i => moveParam (i+1) 9) ++
    (List.range 8).map (fun i => moveParam (9+i+1) 0)

private theorem packedMoves_eq :
    packedMoves = (ageList.map coords).map (fun p => moveParam p.1.val p.2.val) := by
  have hc (i j : ℕ) : moveParam i j = moveParam j i := by
    simp only [moveParam,Nat.and_comm, Nat.add_comm]
  unfold packedMoves
  rw [show (List.range 8).map (fun i => moveParam (9+i+1) 0) =
      (List.range 8).map (fun i => moveParam 0 (9+i+1)) by simp only [hc _ 0]]
  let P : List (ℕ × ℕ) := (List.range 8).map (fun i => (i+1,9)) ++
    (List.range 8).map (fun i => (0,9+i+1))
  have hp : P = (ageList.map coords).map (fun p => (p.1.val,p.2.val)) := by decide
  simpa only [P,List.map_append,List.map_map,Function.comp_def] using
    congrArg (fun L : List (ℕ × ℕ) => L.map fun p => moveParam p.1 p.2) hp

private theorem moves_fold (L : List Ages) (f : State → ZMod 3) :
    ((L.map coords).map (fun p => moveParam p.1.val p.2.val)).foldl moveWord (zpack f) =
      zpack ((L.map coords).foldl (fun f p => addEdge p f) f) := by
  induction L generalizing f with
  | nil => rfl
  | cons p L ih =>
      simp only [List.map_cons,List.foldl_cons]
      have hd : (coords p).1 ≠ (coords p).2 := left_ne_right p.1 p.2
      rw [pack_move (coords p).1 (coords p).2 hd f]
      exact ih _

private def advance (w : ℕ) : ℕ :=
  let u := ((List.range 17).reverse.map swapParam).foldl swapWord w
  let v := ([0,9].map flipParam).foldl flipWord u
  packedMoves.foldl moveWord v

private theorem advance_pack (f : State → ZMod 3) : advance (zpack f) = zpack (step f) := by
  change packedMoves.foldl moveWord (([0,9].map flipParam).foldl flipWord
      (((List.range 17).reverse.map swapParam).foldl swapWord (zpack f))) = _
  rw [show ([0,9].map flipParam).foldl flipWord
      (((List.range 17).reverse.map swapParam).foldl swapWord (zpack f)) =
      zpack (f ∘ roll) from words_roll _ (fun b => (ZMod.val_lt (f b)).trans (by decide)),
    packedMoves_eq,moves_fold,coord_ageList]
  rfl

private theorem zpack_initial : zpack (initial : State → ZMod 3) = 1 := by
  classical
  rw [zpack,packS_sum,Finset.sum_eq_single blank]
  · simp [initial,blank_enc,ZMod.val_one_eq_one_mod]
  · intro b _ hb
    simp [initial,hb]
  · simp

private theorem pack_project (f : State → ZMod 3) : ((zpack f % 8 : ℕ) : ZMod 3) = f blank := by
  have hbits : bits 0 = blank := by funext b; exact Nat.zero_testBit _
  have he := digit_pack (N := 262144) (fun k => (f (bits k)).val)
    (fun i _ => (ZMod.val_lt (f (bits i))).trans (by decide)) 0
  rw [← packS_def (fun b => (f b).val)] at he
  change zpack f / 8^0 % 8 = _ at he
  simp only [pow_zero,Nat.div_one,Nat.zero_lt_succ,if_true,hbits] at he
  rw [he,ZMod.natCast_zmod_val]

private theorem packed_iterate (n : ℕ) :
    (advance^[n]) 1 = zpack (fun b => (count n legal b : ZMod 3)) := by
  induction n with
  | zero =>
      rw [count_zero]
      change 1 = _
      have he (b : State) : ((initial b : ℕ) : ZMod 3) = initial b := by
        by_cases h : b = blank <;> simp [initial,h]
      simp only [he,zpack_initial]
  | succ n ih =>
      rw [Function.iterate_succ_apply',ih,advance_pack,count_step,cast_step]

private theorem packed_sequence (n : ℕ) :
    (((advance^[n]) 1 % 8 : ℕ) : ZMod 3) = (OMA.S_oeis_a259782.sequence n : ZMod 3) := by
  rw [packed_iterate,pack_project,sequence_count]

end Frontier

theorem OMA.solution : OMA.R_oeis_a259782_R1.H1 := by
  exact ⟨Frontier.integer_recurrence, Frontier.packed_sequence⟩

import OMAStatements.S_oeis_a080070

/-!
A080070 via a fixed-size orbit. Write [a,b] for the forest with two trees
whose child forests are a and b. Write F for plane reflection after binary
mirror. Starting with the one-tree forest [Tₙ], we have

  F^(i+1) [Tₙ] = [Tⱼ, refl Tᵢ]  whenever  n = i+j+1.

Hence a symmetric Tₙ starts a run of two-tree forests. Its midpoint is
fixed by one of the two *different* reflections. The two hypotheses ask
only about such runs, with an arbitrary symmetric start, no growing trees
and no Dyck words. The right component of every run is forced, so these
criteria do not introduce spurious counterexamples (see the two converse
lemmas below).

The fixed-size action was suggested by @jaykobdetar in note #2432811.
The word decoder is adapted from @NIGHTPURI's #2551905.
-/

namespace OMA.R_oeis_a080070_R3
open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT

/-- A run ending at a plane-symmetric two-tree forest has length at most two. -/
def H1 : Prop := ∀ (x : BT) (k : ℕ), x.refl = x →
  let F := fun t : BT => t.mirror.refl
  (∀ i ≤ k, ∃ a b, F^[i+1] (node x leaf) = node a (node b leaf)) →
  (F^[k+1] (node x leaf)).refl = F^[k+1] (node x leaf) → k ≤ 1

/-- A run ending at a binary-mirror fixed point has length at most two. -/
def H2 : Prop := ∀ (x : BT) (k : ℕ), x.refl = x →
  let F := fun t : BT => t.mirror.refl
  (∀ i ≤ k, ∃ a b, F^[i+1] (node x leaf) = node a (node b leaf)) →
  (F^[k+1] (node x leaf)).mirror = F^[k+1] (node x leaf) → k ≤ 1

theorem plane_word (t : BT) : (t.word.map not).reverse = t.refl.word := by
  have cat (a b : BT) : (a.fappend b).word = a.word ++ b.word := by
    induction a with
    | leaf => rfl
    | node _ _ _ ih => simp [fappend, word, ih]
  induction t with
  | leaf => rfl
  | node _ _ ih jh => simp [word, BT.refl, cat, ih, jh]

theorem faithful : Function.Injective BT.word := by
  let read : Bool → List BT → List BT
    | false, s => leaf :: s
    | true, a :: b :: s => node a b :: s
    | true, s => s
  have parse (t : BT) (s : List BT) : t.word.foldr read (leaf :: s) = t :: s := by
    induction t generalizing s with
    | leaf => rfl
    | node a b ha hb =>
      simp only [word, List.cons_append, List.foldr_cons, List.foldr_append, hb, read, ha]
  intro a b h
  have p := parse a []
  rw [h, parse] at p
  exact (List.cons.inj p).1.symm

theorem plane_twice (x : BT) : x.refl.refl = x := by
  apply faithful
  simp [← plane_word, List.map_reverse, List.map_map, Function.comp_def]

theorem mirror_twice (x : BT) : x.mirror.mirror = x := by
  induction x <;> simp_all [mirror]

theorem rot_left (j : ℕ) : (fun x : BT => x.mirror.refl) (seqT (j+1)) = node (seqT j) leaf := by
  simp only [seqT, mirror_twice, BT.refl, plane_twice, fappend]

theorem orbit (i j : ℕ) : (fun x : BT => x.mirror.refl)^[i+1] (node (seqT (i+j+1)) leaf) =
    node (seqT j) (node (seqT i).refl leaf) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add j, Function.iterate_one]
    change (((fun x : BT => x.mirror.refl) (seqT (j+1))).fappend (node leaf leaf)) = _
    rw [rot_left]
    rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', show i+1+j+1 = i+(j+1)+1 by omega, ih]
    change ((fun x : BT => x.mirror.refl) (seqT (j+1))).fappend (node (seqT (i+1)).refl leaf) = _
    rw [rot_left]
    rfl

theorem two_trees (n i : ℕ) (h : i < n) :
    ∃ a b, (fun x : BT => x.mirror.refl)^[i+1] (node (seqT n) leaf) = node a (node b leaf) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show i.succ+j = i+j+1 by omega, orbit]
  exact ⟨_, _, rfl⟩

/-- Even with an arbitrary starting tree, the second component has no freedom. -/
theorem forced (x : BT) (k : ℕ)
    (run : ∀ i ≤ k, ∃ a b, (fun x : BT => x.mirror.refl)^[i+1] (node x leaf) = node a (node b leaf)) :
    ∃ a, (fun x : BT => x.mirror.refl)^[k+1] (node x leaf) = node a (node (seqT k).refl leaf) := by
  have last (u v a b : BT) (e : u.fappend (node v leaf) = node a (node b leaf)) : v = b := by
    cases u with
    | leaf => cases e
    | node c d =>
      cases d with
      | leaf => exact (BT.node.inj (BT.node.inj e).2).1
      | node _ z => cases z <;> simp [fappend] at e
  induction k with
  | zero =>
    obtain ⟨a,b,h⟩ := run 0 le_rfl
    have hb : leaf = b := last ((fun x : BT => x.mirror.refl) x) leaf a b h
    exact ⟨a, by rw [h, ← hb]; rfl⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih (fun i hi => run i (by omega))
    obtain ⟨a,b,h⟩ := run (k+1) le_rfl
    have h' := h
    rw [Function.iterate_succ_apply', hu] at h'
    have hb := last ((fun x : BT => x.mirror.refl) u) (seqT (k+1)).refl a b h'
    exact ⟨a, by rw [h, hb]⟩

theorem rot_injective : Function.Injective (fun x : BT => x.mirror.refl) := by
  intro a b e
  have p := congrArg BT.mirror (congrArg BT.refl e)
  simpa only [plane_twice, mirror_twice] using p

theorem plane_start (x : BT) (k : ℕ)
    (run : ∀ i ≤ k, ∃ a b, (fun x : BT => x.mirror.refl)^[i+1] (node x leaf) = node a (node b leaf))
    (sym : ((fun x : BT => x.mirror.refl)^[k+1] (node x leaf)).refl = (fun x : BT => x.mirror.refl)^[k+1] (node x leaf)) :
    x = seqT (k+k+1) := by
  obtain ⟨a,h⟩ := forced x k run
  rw [h] at sym
  have ha : seqT k = a := by
    simpa only [BT.refl, fappend, plane_twice] using (BT.node.inj sym).1
  rw [← ha, ← orbit] at h
  exact (BT.node.inj ((rot_injective.iterate _) h)).1

theorem mirror_start (x : BT) (k : ℕ)
    (run : ∀ i ≤ k, ∃ a b, (fun x : BT => x.mirror.refl)^[i+1] (node x leaf) = node a (node b leaf))
    (sym : ((fun x : BT => x.mirror.refl)^[k+1] (node x leaf)).mirror = (fun x : BT => x.mirror.refl)^[k+1] (node x leaf)) :
    x = seqT (k+(k+1)+1) := by
  obtain ⟨a,h⟩ := forced x k run
  rw [h] at sym
  have ha : seqT (k+1) = a := (BT.node.inj sym).1
  rw [← ha, ← orbit] at h
  exact (BT.node.inj ((rot_injective.iterate _) h)).1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080070.main := by
  intro hp hb n
  by_cases small : n ≤ 4
  · interval_cases n <;> decide
  suffices ¬ ((seqT n).word.map not).reverse = (seqT n).word by
    simp only [this, false_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [plane_word, faithful.eq_iff]
  intro sym
  let k := (n-1)/2
  have run := fun (i : ℕ) (h : i ≤ k) => two_trees n i (by omega)
  rcases show n = k+k+1 ∨ n = k+(k+1)+1 by omega with e | e
  · have short := hp (seqT n) k sym run (by
      rw [e, orbit]
      simp only [BT.refl, fappend, plane_twice])
    omega
  · have short := hb (seqT n) k sym run (by
      rw [e, orbit]
      simp only [seqT, mirror, mirror_twice])
    omega

end OMA.R_oeis_a080070_R3

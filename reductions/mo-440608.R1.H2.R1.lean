import OMAReductions.R_mo_440608_R1

-- Reduction mo-440608.R1.H2.R1 of step mo-440608.R1.H2
-- Credit: @ksepehr

namespace OMA.R_mo_440608_R1_H2_R1

/-!
# Spanning double rays

Three classes are resolved here, by constructing global permutations
with no finite orbit.

* If every finite set has at least twice as many open neighbors, apply
  Hall to two copies of each vertex. Split the resulting children into two
  aperiodic injections and pair the one-sided chains.
* If any transitive group of graph automorphisms has unequal paired
  suborbits on a directed edge, the stabilizer index ratio gives a height.
  The general layered theorem covers even ratios strictly between one and
  two, using mandatory and optional slots in a bipartite matching.
* If some transitive group has an acyclic directed edge orbit, ordinary
  Hall suffices in the remaining case of equal paired suborbit sizes.

For the remaining graphs we distinguish vanishing vertex isoperimetric
constant from positive constant. The first task calls only for finite
linear forests with sparse endpoints and boundary, on some finite sets.
A counting argument on stabilizer orbits translates any prescribed finite
patch away from the defects. The second task asks only for integer labels
satisfying two one-sided neighborhood inequalities on the test set.
A single matching on an enlarged finite window gives consistent routes.

The finite test formulation comes from the parent reduction by @Deldor14.
-/

open Function SimpleGraph Finset MulAction Subgroup

/-- In the amenable case, on some finite sets with small boundary
find a family of disjoint paths with few ends. The elements of B may
include the boundary, the terminal vertices and all uncovered vertices.
The injection and strict labels on the rest encode just the path edges. -/
def H1 : Prop := ∀ (G : SimpleGraph ℕ), G.Connected →
    (∀ x, (G.neighborSet x).Finite) → (∀ x y, ∃ f : G ≃g G, f x = y) →
    (∀ K : Subgroup (G ≃g G), (∀ x y : ℕ, ∃ g : K, g • x = y) →
      ∀ u v : ℕ, G.Adj u v →
        (stabilizer K u).relIndex (stabilizer K v) =
          (stabilizer K v).relIndex (stabilizer K u) ∧
        ∃ (m : ℕ) (w : ℕ → ℕ), 0 < m ∧ w m = w 0 ∧
          ∀ i < m, ∃ g : K, g • u = w i ∧ g • v = w (i+1)) →
    (∀ k : ℕ, ∃ T B : Finset ℕ, B.card*k < T.card ∧
      ∀ x ∈ T, x ∉ B → ∀ y, G.Adj x y → y ∈ T) →
    ∀ k : ℕ, ∃ (T B : Finset ℕ) (q : ℕ → ℕ) (h : ℕ → ℤ),
      B.card*k < T.card ∧ (∀ x ∈ T, x ∉ B → ∀ y, G.Adj x y → y ∈ T) ∧
      Set.InjOn q (↑(T \ B) : Set ℕ) ∧ ∀ x ∈ T \ B, G.Adj x (q x) ∧ h x < h (q x)

/-- In the positive expansion case below doubling, look for labels
on each finite patch and its neighbors. Every subset should see enough
higher neighbors and enough lower neighbors, counted separately. -/
def H2 : Prop := ∀ (G : SimpleGraph ℕ), G.Connected →
    ∀ loc : (∀ x, (G.neighborSet x).Finite), (∀ x y, ∃ f : G ≃g G, f x = y) →
    (∀ K : Subgroup (G ≃g G), (∀ x y : ℕ, ∃ g : K, g • x = y) →
      ∀ u v : ℕ, G.Adj u v →
        (stabilizer K u).relIndex (stabilizer K v) =
          (stabilizer K v).relIndex (stabilizer K u) ∧
        ∃ (m : ℕ) (w : ℕ → ℕ), 0 < m ∧ w m = w 0 ∧
          ∀ i < m, ∃ g : K, g • u = w i ∧ g • v = w (i+1)) →
    (∃ k : ℕ, ∀ T B : Finset ℕ, (∀ x ∈ T, x ∉ B → ∀ y, G.Adj x y → y ∈ T) →
      T.card ≤ B.card*k) →
    (∃ A : Finset ℕ, (A.biUnion fun x => (loc x).toFinset).card < 2 * A.card) →
    ∀ S : Finset ℕ, ∃ h : ℕ → ℤ, ∀ A ⊆ S,
      A.card ≤ (A.biUnion fun x => (loc x).toFinset.filter fun y => h x < h y).card ∧
      A.card ≤ (A.biUnion fun x => (loc x).toFinset.filter fun y => h y < h x).card

section
/-- Steps whose targets always increase along a hypothetical return cannot have one. -/
lemma no_ring (h : ℕ → ℕ)
    (rise : ∀ x n, h^[n+1] x = x → x < h x) :
    ∀ x j, 0 < j → h^[j] x ≠ x := by
  rintro x (_|n) pos ret
  · omega
  have all (k) : h^[n+1] (h^[k] x) = h^[k] x := by
    rw [← iterate_add_apply, add_comm, iterate_add_apply, ret]
  have inc : StrictMono (fun k : ℕ => h^[k] x) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simpa only [iterate_succ_apply'] using rise _ n (all k)
  have := inc (show 0 < n+1 from pos)
  exact this.ne ret.symm

lemma no_ring_rev (h : ℕ → ℕ)
    (fall : ∀ x n, h^[n+1] x = x → h x < x) :
    ∀ x j, 0 < j → h^[j] x ≠ x := by
  rintro x (_|n) pos ret
  · omega
  have all (k) : h^[n+1] (h^[k] x) = h^[k] x := by
    rw [← iterate_add_apply, add_comm, iterate_add_apply, ret]
  have dec : StrictAnti (fun k : ℕ => h^[k] x) := by
    apply strictAnti_nat_of_succ_lt
    intro k
    simpa only [iterate_succ_apply'] using fall _ n (all k)
  have := dec (show 0 < n+1 from pos)
  exact this.ne ret

lemma trace_back (P h : ℕ → ℕ) (left : ∀ x, P (h x) = x) (x n : ℕ)
    (ret : h^[n+1] x = x) : P^[n] x = h x := by
  have hi : LeftInverse P h := left
  calc
    P^[n] x = P^[n] (h^[n+1] x) := congrArg (P^[n]) ret.symm
    _ = h x := hi.iterate n (h x)

/-- A digraph with two outgoing edges and at most one incoming edge per
vertex splits into two aperiodic injections. Along any directed circuit
assign the increasing steps to the first family, the decreasing steps to
the second. The unique parent makes the circuit constraint unambiguous. -/
theorem split_paths (G : SimpleGraph ℕ) (f : ℕ × Bool → ℕ) (inj : Injective f)
    (fit : ∀ v, G.Adj v.1 (f v)) :
    ∃ h g : ℕ → ℕ, Injective h ∧ Injective g ∧ (∀ x y, h x ≠ g y) ∧
      (∀ x, G.Adj x (h x)) ∧ (∀ x, G.Adj x (g x)) ∧
      (∀ x j, 0 < j → h^[j] x ≠ x) ∧ (∀ x j, 0 < j → g^[j] x ≠ x) := by
  classical
  let P := fun v => (invFun f v).1
  have par (x b) : P (f (x,b)) = x := by simp [P,leftInverse_invFun inj _]
  let R := fun x b => ∃ k : ℕ, P^[k] x = f (x,b)
  have unique (x b c) (r : R x b) (s : R x c) : b = c := by
    obtain ⟨i,hi⟩ := r
    obtain ⟨j,hj⟩ := s
    have e : P^[i+j+1] x = f (x,b) := by
      rw [add_assoc, iterate_add_apply, iterate_succ_apply', hj, par, hi]
    have a : P^[i+j+1] x = f (x,c) := by
      rw [add_comm i, add_assoc, iterate_add_apply, iterate_succ_apply', hi, par, hj]
    exact congrArg Prod.snd (inj (e.symm.trans a))
  let b := fun x => if (R x false ∧ f (x,false) < x) ∨
        (R x true ∧ x < f (x,true)) then true else false
  let h := fun x => f (x,b x)
  let g := fun x => f (x,!(b x))
  have dis (x y) (e : h x = g y) : False := by
    have u := inj e
    have t : x = y := congrArg Prod.fst u
    subst y
    simpa using (show b x = !(b x) from congrArg Prod.snd u)
  refine ⟨h,g,fun _ _ e => congrArg Prod.fst (inj e),fun _ _ e => congrArg Prod.fst (inj e),
    dis,fun x => fit (x,b x),fun x => fit (x,!(b x)),no_ring h ?_,no_ring_rev g ?_⟩
  · intro x n ret
    have r : R x (b x) := ⟨n,trace_back P h (fun _ => par _ _) x n ret⟩
    have ne : h x ≠ x := (fit (x,b x)).ne.symm
    change x < f (x,b x)
    change f (x,b x) ≠ x at ne
    unfold b at r ne ⊢
    by_cases hc : (R x false ∧ f (x,false) < x) ∨ (R x true ∧ x < f (x,true))
    · simp only [if_pos hc] at r ne ⊢
      rcases hc with hc|hc
      · exact (Bool.false_ne_true (unique _ _ _ hc.1 r)).elim
      · exact hc.2
    · simp only [if_neg hc] at r ne ⊢
      exact lt_of_not_ge (fun le => hc (Or.inl ⟨r,lt_of_le_of_ne le ne⟩))
  · intro x n ret
    have r : R x (!(b x)) := ⟨n,trace_back P g (fun _ => par _ _) x n ret⟩
    have ne : f (x,!(b x)) ≠ x := (fit (x,!(b x))).ne.symm
    change f (x,!(b x)) < x
    unfold b at r ne ⊢
    by_cases hc : (R x false ∧ f (x,false) < x) ∨ (R x true ∧ x < f (x,true))
    · simp only [if_pos hc, Bool.not_true] at r ne ⊢
      rcases hc with hc|hc
      · exact hc.2
      · exact (Bool.false_ne_true (unique _ _ _ r hc.1)).elim
    · simp only [if_neg hc, Bool.not_false] at r ne ⊢
      exact lt_of_not_ge (fun le => hc (Or.inr ⟨r,lt_of_le_of_ne le ne.symm⟩))
end

section
/-- Choose alternating vertices on the chains of an injective, aperiodic
map on a subset. Force every initial vertex into the chosen class. In a
finite test set, the number of ancestors present goes up by exactly one
along an edge. Rado's lemma makes these choices coherent. -/
lemma alternate (D : ℕ → Prop) (g : ℕ → ℕ)
    (maps : ∀ x, D (g x)) (inj : Injective g) (free : ∀ x j, 0 < j → g^[j] x ≠ x) :
    ∃ B : ℕ → Prop,
      (∀ x, D x → D (g x) → (B (g x) ↔ ¬ B x)) ∧
      (∀ x, D x → ¬ B x → ∃ y, D y ∧ g y = x) := by
  classical
  let pred := fun (T : Finset ℕ) x => T.filter (fun y => D y ∧ ∃ k : ℕ, g^[k] y = x)
  let choose := fun (T : Finset ℕ) x => decide ((pred T x).card % 2 = 1)
  obtain ⟨c,agree⟩ := Finset.rado_selection (β := fun _ => Bool) choose
  refine ⟨fun x => c x = true,?_,?_⟩
  · intro x dx dy
    obtain ⟨T,sub,e⟩ := agree {x,g x}
    have yy : g x ∈ T := sub (by simp)
    have step : pred T (g x) = insert (g x) (pred T x) := by
      ext y
      simp only [pred,mem_filter,mem_insert]
      constructor
      · rintro ⟨h,hy,(_|k),hxy⟩
        · exact Or.inl hxy
        · rw [iterate_succ_apply'] at hxy
          exact Or.inr ⟨h,hy,k,inj hxy⟩
      · rintro (rfl|⟨h,hy,k,hxy⟩)
        · exact ⟨yy,dy,0,rfl⟩
        · exact ⟨h,hy,k+1,by rw [iterate_succ_apply',hxy]⟩
    have missing : g x ∉ pred T x := by
      intro h
      obtain ⟨k,t⟩ := (mem_filter.mp h).2.2
      exact free x (k+1) (by omega) t
    change c (g x) = true ↔ ¬ c x = true
    rw [e x (by simp),e (g x) (by simp)]
    simp only [choose,step,card_insert_of_notMem missing,decide_eq_true_eq]
    omega
  · intro x dx hx
    by_contra none
    apply hx
    obtain ⟨T,sub,e⟩ := agree {x}
    have exact_one : pred T x = {x} := by
      ext y
      simp only [pred,mem_filter,mem_singleton]
      constructor
      · rintro ⟨_,hy,(_|k),t⟩
        · exact t
        · rw [iterate_succ_apply'] at t
          have hd : D (g^[k] y) := by
            cases k with
            | zero => exact hy
            | succ l =>
              rw [iterate_succ_apply']
              exact maps _
          exact (none ⟨_,hd,t⟩).elim
      · rintro rfl
        exact ⟨sub (by simp),dx,0,rfl⟩
    rw [e x (by simp)]
    simp [choose,exact_one]
end

section
/-- Forward progress in the second chain, or strictly backwards in the
first. A closed circuit would have to stay entirely in one chain. -/
lemma no_return (h q : ℕ → ℕ) (A : ℕ → Prop)
    (free : ∀ x j, 0 < j → h^[j] x ≠ x)
    (go : ∀ x, ¬ A x → q x = h x ∧ ¬ A (q x))
    (back : ∀ x, A (q x) → A x ∧ h (q x) = x) :
    ∀ x j, 0 < j → q^[j] x ≠ x := by
  intro x j pos hit
  apply free x j pos
  by_cases a : A x
  · have r (k) : A (q^[k] x) → h^[k] (q^[k] x) = x := by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        rw [iterate_succ_apply' q]
        intro t
        rw [iterate_succ_apply h,(back _ t).2,ih (back _ t).1]
    have e := r j (hit.symm ▸ a)
    rwa [hit] at e
  · have r (k) : ¬ A (q^[k] x) ∧ h^[k] x = q^[k] x := by
      induction k with
      | zero => exact ⟨a,rfl⟩
      | succ k ih =>
        rw [iterate_succ_apply' q,iterate_succ_apply' h,ih.2]
        exact ⟨(go _ ih.1).2,(go _ ih.1).1.symm⟩
    exact (r j).2.trans hit
end

section
/-- Each one-sided h-chain has a unique start. Color the starts alternately
along g. Extend this color to the whole h-chain. -/
lemma orient_from_starts (h g : ℕ → ℕ) (ih : Injective h)
    (maps : ∀ x, (∀ y, h y ≠ x) → ∀ y, h y ≠ g x)
    (B : ℕ → Prop) (alt : ∀ x, (∀ y, h y ≠ x) → (B (g x) ↔ ¬ B x))
    (base : ∀ x, (∀ y, h y ≠ x) → ¬ B x → ∃ y, (∀ z, h z ≠ y) ∧ g y = x) :
    ∃ A : ℕ → Prop, (∀ x, A (h x) ↔ A x) ∧
      (∀ x, (∀ y, h y ≠ x) → (A (g x) ↔ ¬ A x)) ∧
      (∀ x, (∀ y, h y ≠ x) → ¬ A x → ∃ y, (∀ z, h z ≠ y) ∧ g y = x) := by
  classical
  let D := fun x => ∀ y, h y ≠ x
  let A := fun x => ∃ y, D y ∧ B y ∧ ∃ k : ℕ, h^[k] y = x
  have start (x) (hx : D x) : A x ↔ B x := by
    constructor
    · rintro ⟨y,hy,by',(_|k),eq⟩
      · exact (show y=x from eq) ▸ by'
      · rw [iterate_succ_apply'] at eq
        exact (hx _ eq).elim
    · exact fun bx => ⟨x,hx,bx,0,rfl⟩
  refine ⟨A,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨y,hy,by',(_|k),eq⟩
      · exact (hy x eq.symm).elim
      · rw [iterate_succ_apply'] at eq
        exact ⟨y,hy,by',k,ih eq⟩
    · rintro ⟨y,hy,by',k,eq⟩
      exact ⟨y,hy,by',k+1,by rw [iterate_succ_apply',eq]⟩
  · intro x hx
    rw [start _ (maps x hx),start x hx]
    exact alt _ hx
  · intro x hx a
    exact base _ hx (fun b => a ((start x hx).mpr b))

/-- Orient h backwards on the selected chains, then join the starts
of paired chains by the edge from the selected start to its g-image. -/
theorem link_heads (G : SimpleGraph ℕ) (h g : ℕ → ℕ)
    (ih : Injective h)
    (ig : ∀ x y, (∀ v, h v ≠ x) → (∀ v, h v ≠ y) → g x = g y → x=y)
    (maps : ∀ x, (∀ y, h y ≠ x) → ∀ y, h y ≠ g x)
    (eh : ∀ x, G.Adj x (h x)) (eg : ∀ x, G.Adj x (g x))
    (fh : ∀ x j, 0 < j → h^[j] x ≠ x)
    (B : ℕ → Prop) (alts : ∀ x, (∀ y, h y ≠ x) → (B (g x) ↔ ¬ B x))
    (first : ∀ x, (∀ y, h y ≠ x) → ¬ B x → ∃ y, (∀ z, h z ≠ y) ∧ g y = x) :
    ∃ q : ℕ → ℕ, Bijective q ∧ (∀ x, G.Adj x (q x)) ∧
      ∀ x j, 0 < j → q^[j] x ≠ x := by
  classical
  obtain ⟨A,same,alt,base⟩ := orient_from_starts h g ih maps B alts first
  let D := fun x => ∀ y, h y ≠ x
  let R := fun x y => (¬ A x ∧ y = h x) ∨
    (A x ∧ x = h y) ∨ (A x ∧ D x ∧ y = g x)
  have out (x) : ∃ y, R x y := by
    by_cases a : A x
    · by_cases d : ∃ y, h y = x
      · obtain ⟨y,ey⟩ := d
        exact ⟨y,.inr (.inl ⟨a,ey.symm⟩)⟩
      · exact ⟨g x,.inr (.inr ⟨a,fun y e => d ⟨y,e⟩,rfl⟩)⟩
    · exact ⟨h x,.inl ⟨a,rfl⟩⟩
  have one (x y z) (u : R x y) (v : R x z) : y = z := by
    rcases u with ⟨a,e⟩|⟨a,e⟩|⟨a,d,e⟩ <;> rcases v with ⟨b,t⟩|⟨b,t⟩|⟨b,f,t⟩
    · exact e.trans t.symm
    · exact (a b).elim
    · exact (a b).elim
    · exact (b a).elim
    · exact ih (e.symm.trans t)
    · exact (f _ e.symm).elim
    · exact (b a).elim
    · exact (d _ t.symm).elim
    · exact e.trans t.symm
  have backwards (x y) (r : R x y) (a : A y) : A x ∧ h y = x := by
    rcases r with ⟨b,rfl⟩|⟨b,e⟩|⟨b,d,rfl⟩
    · exact (b ((same _).mp a)).elim
    · exact ⟨b,e.symm⟩
    · exact ((alt _ d).mp a b).elim
  have onwards (x y) (r : R x y) (a : ¬ A y) : (h x = y ∧ ¬ A x) ∨ (g x = y ∧ D x) := by
    rcases r with ⟨b,e⟩|⟨b,e⟩|⟨b,d,e⟩
    · exact .inl ⟨e.symm,b⟩
    · exact (a ((same y).mp (e ▸ b))).elim
    · exact .inr ⟨e.symm,d⟩
  choose q spec using out
  refine ⟨q,⟨?_,?_⟩,?_,no_return h q A fh ?_ (fun x => backwards _ _ (spec x))⟩
  · intro x y e
    have sy : R y (q x) := e.symm ▸ spec y
    by_cases a : A (q x)
    · exact (backwards _ _ (spec x) a).2.symm.trans (backwards _ _ sy a).2
    rcases onwards _ _ (spec x) a with ⟨u,_⟩|⟨u,du⟩ <;>
      rcases onwards _ _ sy a with ⟨v,_⟩|⟨v,dv⟩
    · exact ih (u.trans v.symm)
    · exact (maps y dv _ (u.trans v.symm)).elim
    · exact (maps x du _ (v.trans u.symm)).elim
    · exact ig x y du dv (u.trans v.symm)
  · intro y
    by_cases a : A y
    · exact ⟨h y,one _ _ _ (spec _) (.inr (.inl ⟨(same _).mpr a,rfl⟩))⟩
    by_cases d : ∃ x, h x = y
    · obtain ⟨x,rfl⟩ := d
      exact ⟨x,one _ _ _ (spec _) (.inl ⟨fun b => a ((same _).mpr b),rfl⟩)⟩
    obtain ⟨x,dx,rfl⟩ := base y (fun x e => d ⟨x,e⟩) a
    have b : A x := Classical.byContradiction fun t => a ((alt x dx).mpr t)
    exact ⟨x,one _ _ _ (spec _) (.inr (.inr ⟨b,dx,rfl⟩))⟩
  · intro x
    rcases spec x with ⟨_,e⟩|⟨_,e⟩|⟨_,_,e⟩
    · exact e.symm ▸ eh x
    · exact (congrArg (fun z => G.Adj z (q x)) e).mpr (eh (q x)).symm
    · exact e.symm ▸ eg x
  · intro x a
    have eq := one _ _ _ (spec x) (.inl ⟨a,rfl⟩)
    exact ⟨eq,fun b => a ((same _).mp (eq ▸ b))⟩
end

section
/-- Expansion by a factor of two gives a disjoint union of two-way
infinite paths covering every vertex. The graph need not be transitive. -/
theorem expanded (G : SimpleGraph ℕ) (loc : ∀ x, (G.neighborSet x).Finite)
    (expand : ∀ s : Finset ℕ, 2 * s.card ≤ (s.biUnion fun x => (loc x).toFinset).card) :
    ∃ q : ℕ → ℕ, Bijective q ∧ (∀ x, G.Adj x (q x)) ∧
      ∀ x j, 0 < j → q^[j] x ≠ x := by
  classical
  let N := fun x : ℕ × Bool => (loc x.1).toFinset
  have hall (T : Finset (ℕ × Bool)) : T.card ≤ (T.biUnion N).card := by
    let s := T.image Prod.fst
    have sub : T ⊆ s ×ˢ (univ : Finset Bool) := by
      intro z hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
    have bound : T.card ≤ 2 * s.card := by
      simpa [card_product,mul_comm] using card_le_card sub
    apply (bound.trans (expand s)).trans
    apply card_le_card
    intro x hx
    obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨z,hz,hx⟩
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have adj (x : ℕ × Bool) : G.Adj x.1 (f x) := (Set.Finite.mem_toFinset _).mp (h x)
  obtain ⟨u,v,iu,iv,dis,eu,ev,fu,fv⟩ := split_paths G f hf adj
  let D := fun x => ∀ y, u y ≠ x
  have maps (x) : D (v x) := fun y => dis y x
  obtain ⟨B,alt,first⟩ := alternate D v maps iv fv
  exact link_heads G u v iu (fun _ _ _ _ e => iv e) (fun x _ => maps x)
    eu ev fu B (fun x hx => alt x hx (maps x)) first

theorem routes (G : SimpleGraph ℕ) (q : ℕ → ℕ) (bij : Bijective q)
    (edge : ∀ x, G.Adj x (q x)) (free : ∀ x j, 0 < j → q^[j] x ≠ x)
    (S : Finset ℕ) (n : ℕ) :
    ∃ p' q' : ℕ → ℕ, (∀ v ∈ S, G.Adj v (p' v) ∧ G.Adj v (q' v) ∧ p' v ≠ q' v) ∧
      (∀ v ∈ S, ∀ w ∈ S, q' v = w ↔ p' w = v) ∧
      ∀ v ∈ S, ∀ j, 0 < j → j ≤ n → (∀ i < j, q'^[i] v ∈ S) → q'^[j] v ≠ v := by
  let p := invFun q
  have cancel (x) : q (p x) = x := rightInverse_invFun bij.2 x
  refine ⟨p,q,?_,?_,fun v _ j h _ _ => free v j h⟩
  · intro v _
    refine ⟨?_,edge v,?_⟩
    · have e := (edge (p v)).symm
      rwa [cancel] at e
    · intro eq
      apply free v 2 (by decide)
      exact (congrArg q eq.symm).trans (cancel v)
  · intro v _ w _
    constructor
    · rintro rfl
      exact leftInverse_invFun bij.1 v
    · intro h
      rw [← h,cancel]
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/wp-1-factorization-conjecture.R1.H2.R1.H1.lean#L12-L39 (via LTS Wiki)
/-- Count the edges leaving a set in a biregular relation. -/
lemma size_step (U D : ℕ → Finset ℕ) {a b : ℕ}
    (pair : ∀ x y, y ∈ U x ↔ x ∈ D y)
    (out : ∀ x, (U x).card = a) (ins : ∀ y, (D y).card = b)
    (A B : Finset ℕ) (sub : ∀ x ∈ A, ∀ y ∈ U x, y ∈ B) :
    A.card*a ≤ B.card*b := by
  classical
  apply card_mul_le_card_mul (fun x y => y ∈ U x)
  · intro x hx
    rw [← out x]
    apply card_le_card
    intro y hy
    exact (mem_bipartiteAbove _).mpr ⟨sub x hx y hy,hy⟩
  · intro y _
    rw [← ins y]
    apply card_le_card
    intro x hx
    exact (pair x y).mp ((mem_bipartiteBelow _).mp hx).2

lemma split_count (T : Finset (ℕ × Bool)) :
    ∃ C : Bool → Finset ℕ, (∀ x b, x ∈ C b ↔ (x,b) ∈ T) ∧
      T.card = (C false).card + (C true).card := by
  classical
  let C := fun b => (T.filter fun z => z.2 = b).image Prod.fst
  have mem (x b) : x ∈ C b ↔ (x,b) ∈ T := by
    constructor
    · intro hx
      obtain ⟨⟨w,c⟩,ht,e⟩ := mem_image.mp hx
      obtain ⟨t,f⟩ := mem_filter.mp ht
      change w=x at e
      change c=b at f
      subst w c
      exact t
    · intro hx
      exact mem_image.mpr ⟨(x,b),mem_filter.mpr ⟨hx,rfl⟩,rfl⟩
  have size (b) : (C b).card = (T.filter fun z => z.2=b).card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    exact Prod.ext eq ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine ⟨C,mem,?_⟩
  rw [size,size]
  simpa only [Bool.not_eq_false] using (T.card_filter_add_card_filter_not (fun z => z.2=false)).symm

lemma both_count {a b m o r s : ℕ} (pos : 0 < b) (le : b ≤ a)
    (hu : m*a ≤ s*b) (hv : o*a ≤ s*b) (hw : o*b ≤ r*a) : o+m ≤ s+r := by
  have os : o ≤ s := le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left o le) hv) pos
  have e := Nat.mul_le_mul_right (a-b) os
  have eq : a-b+b=a := Nat.sub_add_cancel le
  apply le_of_mul_le_mul_right _ (pos.trans_le le)
  nlinarith [congrArg (fun z => o*z) eq, congrArg (fun z => s*z) eq]

/-- Label the two slots at x as true (must go up) and false (may go
either way). The true slot can meet only a false slot above it. A
false slot also reaches both slots below it. This relation satisfies
Hall even when the layer sizes grow by a factor strictly below two. -/
theorem layer_injection (U D : ℕ → Finset ℕ) {a b : ℕ} (pos : 0 < b) (le : b ≤ a)
    (pair : ∀ x y, y ∈ U x ↔ x ∈ D y)
    (out : ∀ x, (U x).card = a) (ins : ∀ y, (D y).card = b) :
    ∃ f : ℕ × Bool → ℕ × Bool, Injective f ∧ ∀ x,
      ((f x).2=false ∧ (f x).1 ∈ U x.1) ∨ (x.2=false ∧ x.1 ∈ U (f x).1) := by
  classical
  let N := fun x : ℕ × Bool =>
    ((U x.1).image (fun y => (y,false))) ∪
      if x.2 = false then (D x.1) ×ˢ (univ : Finset Bool) else ∅
  have mem (x y : ℕ × Bool) : y ∈ N x ↔
      (y.2=false ∧ y.1 ∈ U x.1) ∨ (x.2=false ∧ x.1 ∈ U y.1) := by
    rcases x with ⟨x,(_|_)⟩ <;> rcases y with ⟨y,(_|_)⟩ <;> simp [N,pair]
  have hall (T : Finset (ℕ × Bool)) : T.card ≤ (T.biUnion N).card := by
    obtain ⟨C,mc,sc⟩ := split_count T
    obtain ⟨F,mf,sf⟩ := split_count (T.biUnion N)
    have up (t : Bool) : (C t).card*a ≤ (F false).card*b := by
      apply size_step U D pair out ins
      intro x hx y hy
      exact (mf y _).mpr (mem_biUnion.mpr ⟨(x,t),(mc _ _).mp hx,
        (mem _ _).mpr (.inl ⟨rfl,hy⟩)⟩)
    rw [sc,sf]
    apply both_count pos le (up true) (up false)
    apply size_step D U (fun x y => (pair y x).symm) ins out
    intro x hx y hy
    exact (mf y _).mpr (mem_biUnion.mpr ⟨(x,false),(mc _ _).mp hx,
      (mem _ _).mpr (.inr ⟨rfl,(pair _ _).mpr hy⟩)⟩)
  obtain ⟨f,hf,fit⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨f,hf,fun x => (mem x _).mp (fit x)⟩
end

section
/-- A symmetric relation with Hall's property that changes a parity
admits an involutive matching. -/
theorem two_sides {X : Type} (R : X → X → Prop) (C : X → Prop)
    (symm : ∀ x y, R x y → R y x) (cross : ∀ x y, R x y → (C y ↔ ¬ C x))
    (f : X → X) (inj : Injective f) (fit : ∀ x, R x (f x)) :
    ∃ M : X → X, Involutive M ∧ ∀ x, R x (M x) := by
  classical
  obtain ⟨h,hb,hr⟩ := Function.Embedding.schroeder_bernstein_of_rel inj inj R fit
    (fun y => symm _ _ (fit y))
  let e := Equiv.ofBijective h hb
  have he (x) : R x (e x) := hr x
  have hi (x) : R x (e.symm x) := by simpa using symm _ _ (he (e.symm x))
  let M := fun x => if C x then e x else e.symm x
  refine ⟨M,?_,?_⟩
  · intro x
    have a := cross _ _ (he x)
    have b := cross _ _ (hi x)
    by_cases t : C x <;> simp [M,a,b,t]
  · intro x
    dsimp [M]
    split
    · exact he x
    · exact hi x

theorem layer_matching (U D : ℕ → Finset ℕ) {a b : ℕ} (pos : 0 < b) (le : b ≤ a)
    (pair : ∀ x y, y ∈ U x ↔ x ∈ D y)
    (out : ∀ x, (U x).card = a) (ins : ∀ y, (D y).card = b)
    (H : ℕ → ℤ) (level : ∀ x y, y ∈ U x → H y = H x + 1) :
    ∃ M : ℕ × Bool → ℕ × Bool, Involutive M ∧ ∀ x,
      ((M x).2=false ∧ (M x).1 ∈ U x.1) ∨ (x.2=false ∧ x.1 ∈ U (M x).1) := by
  let R := fun x y : ℕ × Bool => (y.2=false ∧ y.1 ∈ U x.1) ∨ (x.2=false ∧ x.1 ∈ U y.1)
  obtain ⟨f,inj,fit⟩ := layer_injection U D pos le pair out ins
  apply two_sides R (fun x => H x.1 % 2 = 0) (fun _ _ => Or.symm) _ f inj fit
  intro x y r
  rcases r with ⟨_,u⟩|⟨_,u⟩ <;> have hi := level _ _ u <;> omega

/-- Read off the mandatory ascending step h. The second slot is either
used up by an incoming h edge, or matched to the second slot of some
other start. -/
theorem partner (G : SimpleGraph ℕ) (U : ℕ → Finset ℕ)
    (edge : ∀ x y, y ∈ U x → G.Adj x y)
    (M : ℕ × Bool → ℕ × Bool) (inv : Involutive M)
    (mat : ∀ x, ((M x).2=false ∧ (M x).1 ∈ U x.1) ∨ (x.2=false ∧ x.1 ∈ U (M x).1)) :
    ∃ h g : ℕ → ℕ, Injective h ∧ (∀ x, h x ∈ U x) ∧
      (∀ x, G.Adj x (g x)) ∧ ∀ x, (∀ y, h y ≠ x) →
        (∀ y, h y ≠ g x) ∧ g (g x) = x := by
  let h := fun x => (M (x,true)).1
  let g := fun x => (M (x,false)).1
  have mh (x) : M (x,true) = (h x,false) ∧ h x ∈ U x := by
    rcases mat (x,true) with ⟨a,b⟩|⟨e,_⟩
    · exact ⟨Prod.ext rfl a,b⟩
    · cases e
  have start (x) : (∀ y, h y ≠ x) ↔ M (x,false) = (g x,false) := by
    constructor
    · intro a
      refine Prod.ext rfl ?_
      change (M (x,false)).2 = false
      cases u : (M (x,false)).2 with
      | false => rfl
      | true =>
        have e : M (x,false) = (g x,true) := Prod.ext rfl u
        have t : (x,false) = (h (g x),false) := by
          rw [← (mh (g x)).1,← e,inv]
        exact (a _ (congrArg Prod.fst t.symm)).elim
    · intro e y bad
      have t : M (y,true) = (x,false) := by rw [(mh y).1,bad]
      have eq := inv (y,true)
      rw [t,e] at eq
      cases eq
  refine ⟨h,g,?_,fun x => (mh x).2,?_,?_⟩
  · intro x y u
    have e : M (x,true) = M (y,true) := by rw [(mh x).1,(mh y).1,u]
    exact congrArg Prod.fst (inv.injective e)
  · intro x
    rcases mat (x,false) with ⟨_,t⟩|⟨_,t⟩
    · exact edge _ _ t
    · exact (edge _ _ t).symm
  · intro x a
    have e : M (g x,false) = (x,false) := by rw [← (start x).mp a,inv]
    have w : g (g x) = x := congrArg Prod.fst e
    exact ⟨(start _).mpr (by rw [w,e]),w⟩
end

section
/-- If a graph has a layered spanning subgraph with a constant positive
number of edges to the next layer and a constant positive number to the
previous layer, it admits a spanning family of double rays. No hypothesis
on the ratio of the two layer degrees is needed. -/
theorem graded (G : SimpleGraph ℕ) (U D : ℕ → Finset ℕ) {a b : ℕ}
    (pos : 0 < b) (le : b ≤ a) (pair : ∀ x y, y ∈ U x ↔ x ∈ D y)
    (out : ∀ x, (U x).card = a) (ins : ∀ y, (D y).card = b)
    (edge : ∀ x y, y ∈ U x → G.Adj x y)
    (H : ℕ → ℤ) (level : ∀ x y, y ∈ U x → H y = H x + 1) :
    ∃ q : ℕ → ℕ, Bijective q ∧ (∀ x, G.Adj x (q x)) ∧
      ∀ x j, 0 < j → q^[j] x ≠ x := by
  obtain ⟨M,inv,mat⟩ := layer_matching U D pos le pair out ins H level
  obtain ⟨h,g,ih,eh,eg,mate⟩ := partner G U edge M inv mat
  have free (x j) (pos : 0<j) : h^[j] x ≠ x := by
    have mono : StrictMono (fun k : ℕ => H (h^[k] x)) := by
      apply strictMono_nat_of_lt_succ
      intro k
      rw [iterate_succ_apply',level _ _ (eh _)]
      omega
    intro e
    exact (mono pos).ne (congrArg H e.symm)
  apply link_heads G h g ih _ (fun x hx => (mate x hx).1)
    (fun x => edge _ _ (eh x)) eg free (fun x => x < g x)
  · intro x hx
    have ne := (eg x).ne
    rw [(mate x hx).2]
    omega
  · intro x hx _
    exact ⟨g x,mate x hx⟩
  · intro x y hx hy e
    exact (mate x hx).2.symm.trans ((congrArg g e).trans (mate y hy).2)
end

section
lemma via_smaller {K : Type} [Group K] (A B T : Subgroup K) (ta : T ≤ A)
    (tb : T ≤ B) (fin : T.relIndex A ≠ 0) :
    (B.relIndex A : ℝ) / (A.relIndex B : ℝ) = T.relIndex A / (T.relIndex B : ℝ) := by
  have e := relIndex_mul_relIndex T (A ⊓ B) A (le_inf ta tb) inf_le_left
  have f := relIndex_mul_relIndex T (A ⊓ B) B (le_inf ta tb) inf_le_right
  rw [inf_relIndex_left] at e
  rw [inf_relIndex_right] at f
  have pos : (T.relIndex (A ⊓ B) : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro eq
    rw [eq,zero_mul] at e
    exact fin e.symm
  rw [← e,← f,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ pos]

/-- Relative indices record the change of stabilizer size without
assigning orders to possibly infinite groups. -/
lemma chain_ratio {K : Type} [Group K] (S : ℕ → Subgroup K)
    (fin : ∀ u v, (S u).relIndex (S v) ≠ 0) (x y z : ℕ) :
    ((S y).relIndex (S x) : ℝ) / ((S x).relIndex (S y) : ℝ) *
      (((S z).relIndex (S y) : ℝ) / ((S y).relIndex (S z) : ℝ)) =
      ((S z).relIndex (S x) : ℝ) / ((S x).relIndex (S z) : ℝ) := by
  let T := (S x ⊓ S y) ⊓ S z
  have h (v) : T.relIndex (S v) ≠ 0 :=
    relIndex_inf_ne_zero (relIndex_inf_ne_zero (fin _ v) (fin _ v)) (fin _ v)
  have hx : T ≤ S x := inf_le_left.trans inf_le_left
  have hy : T ≤ S y := inf_le_left.trans inf_le_right
  have hz : T ≤ S z := inf_le_right
  rw [via_smaller _ _ T hx hy (h x),via_smaller _ _ T hy hz (h y),
    via_smaller _ _ T hx hz (h x),div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (h y))]

/-- A fixed nontrivial ratio picks out integer levels. -/
theorem levels {K : Type} [Group K] (S : ℕ → Subgroup K)
    (fin : ∀ u v, (S u).relIndex (S v) ≠ 0)
    (a b : ℕ) (pos : 0 < b) (lt : b < a) :
    ∃ H : ℕ → ℤ, ∀ x y, (S y).relIndex (S x) = a →
      (S x).relIndex (S y) = b → H y = H x + 1 := by
  let w := fun v => ((S v).relIndex (S 0) : ℝ) / ((S 0).relIndex (S v) : ℝ)
  let r := (a : ℝ)/b
  have gt : 1 < r := (one_lt_div (by exact_mod_cast pos : (0:ℝ)<b)).mpr (by exact_mod_cast lt)
  have np : r ≠ 0 := ne_of_gt (by linarith)
  have log : Real.log r ≠ 0 := ne_of_gt (Real.log_pos gt)
  refine ⟨fun v => ⌊Real.log (w v) / Real.log r⌋,?_⟩
  intro x y hx hy
  have key : w x * r = w y := by
    have t := chain_ratio S fin 0 x y
    rw [hx,hy] at t
    exact t
  have nz : w x ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (fin _ _)) (Nat.cast_ne_zero.mpr (fin _ _))
  change ⌊Real.log (w y) / Real.log r⌋ = ⌊Real.log (w x) / Real.log r⌋ + 1

  rw [← key,Real.log_mul nz np,add_div,div_self log,Int.floor_add_one]

variable {G : SimpleGraph ℕ} (K : Subgroup (G ≃g G))

lemma orb_size (x y : ℕ) :
    (stabilizer K y).relIndex (stabilizer K x) = (orbit (stabilizer K x) y).ncard := by
  have key : (stabilizer K y).subgroupOf (stabilizer K x) = stabilizer (stabilizer K x) y := by
    ext
    rfl
  rw [relIndex,key,index_stabilizer]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/mo-136929.R1.lean#L89-L94 (via LTS Wiki)
lemma finite_neighbor (loc : ∀ x, (G.neighborSet x).Finite) {x y : ℕ} (e : G.Adj x y) :
    (stabilizer K y).relIndex (stabilizer K x) ≠ 0 := by
  rw [orb_size]
  have h : orbit (stabilizer K x) y ⊆ G.neighborSet x := by
    intro z hz
    obtain ⟨g,rfl⟩ := mem_orbit_iff.mp hz
    change G.Adj x (g.val.val y)
    have step : g.val.val x = x := g.property
    simpa only [step] using (g.val.val.map_adj_iff.mpr e)
  exact (Set.ncard_pos ((loc x).subset h) |>.mpr ⟨y,mem_orbit_iff.mpr ⟨1,one_smul _ _⟩⟩).ne'

lemma finite_stabilizer_index (con : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (x y : ℕ) : (stabilizer K x).relIndex (stabilizer K y) ≠ 0 := by
  obtain ⟨p⟩ := con.preconnected x y
  induction p with
  | nil => simp
  | cons e p ih => exact relIndex_ne_zero_trans (finite_neighbor K loc e.symm) ih

lemma transport (x y : ℕ) (g : K) :
    (stabilizer K (g • y)).relIndex (stabilizer K (g • x)) =
      (stabilizer K y).relIndex (stabilizer K x) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj,stabilizer_smul_eq_stabilizer_map_conj]
  exact relIndex_map_map_of_injective _ _ (MulAut.conj g).injective
end

section
variable {G : SimpleGraph ℕ} (K : Subgroup (G ≃g G))

/-- A binary relation invariant under a transitive group has constant
out-degree. Return the finite sets as well as their common positive size. -/
lemma uniform (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y : ℕ, ∃ g : K, g • x = y)
    (R : ℕ → ℕ → Prop) (edge : ∀ x y, R x y → G.Adj x y)
    (inv : ∀ (g : K) x y, R (g • x) (g • y) ↔ R x y)
    {u v : ℕ} (e : R u v) :
    ∃ (a : ℕ) (U : ℕ → Finset ℕ), 0 < a ∧ (∀ x y, y ∈ U x ↔ R x y) ∧
      ∀ x, (U x).card = a := by
  classical
  let U := fun x => (loc x).toFinset.filter (R x)
  have mem (x y) : y ∈ U x ↔ R x y := by
    unfold U
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => (Set.Finite.mem_toFinset _).mpr (edge _ _ h))
  refine ⟨(U u).card,U,card_pos.mpr ⟨v,(mem _ _).mpr e⟩,mem,?_⟩
  intro x
  obtain ⟨g,rfl⟩ := tr u x
  symm
  refine Finset.card_bij (fun z _ => g • z) ?_ ?_ ?_
  · intro y hy
    exact (mem _ _).mpr ((inv _ _ _).mpr ((mem _ _).mp hy))
  · intro x hx y hy eq
    exact g.val.injective eq
  · intro y hy
    refine ⟨g⁻¹ • y,?_,smul_inv_smul g y⟩
    apply (mem _ _).mpr
    apply (inv g _ _).mp
    rw [smul_inv_smul]
    exact (mem _ _).mp hy

/-- A layered edge relation fixed by a transitive group gives the desired
factor. Choose the orientation with at least as many up as down edges. -/
theorem inv_layers (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y : ℕ, ∃ g : K, g • x = y)
    (R : ℕ → ℕ → Prop) (edge : ∀ x y, R x y → G.Adj x y)
    (inv : ∀ (g : K) x y, R (g • x) (g • y) ↔ R x y)
    {u v : ℕ} (e : R u v) (H : ℕ → ℤ) (step : ∀ x y, R x y → H y = H x + 1) :
    ∃ q : ℕ → ℕ, Bijective q ∧ (∀ x, G.Adj x (q x)) ∧
      ∀ x j, 0 < j → q^[j] x ≠ x := by
  obtain ⟨a,U,pa,mu,cu⟩ := uniform K loc tr R edge inv e
  obtain ⟨b,D,pb,md,cd⟩ := uniform K loc tr (fun x y => R y x)
    (fun _ _ t => (edge _ _ t).symm) (fun g x y => inv g y x) (u:=v) (v:=u) e
  rcases le_total b a with le|le
  · exact graded G U D pb le (fun x y => (mu x y).trans (md y x).symm) cu cd
      (fun x y h => edge x y ((mu x y).mp h)) H
      (fun x y h => step _ _ ((mu _ _).mp h))
  · apply graded G D U pa le (fun x y => (md x y).trans (mu y x).symm) cd cu
      (fun x y h => (edge y x ((md x y).mp h)).symm) (fun x => -H x)
    intro x y h
    have := step _ _ ((md _ _).mp h)
    omega

/-- A transitive action with unequal forward and backward neighbor
orbit sizes supplies the levels via the ratios of stabilizer indices.
Consequently only actions with balanced suborbits can pose an obstruction. -/
theorem unequal (con : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y : ℕ, ∃ g : K, g • x = y) {u v : ℕ} (e : G.Adj u v)
    (ne : (stabilizer K u).relIndex (stabilizer K v) <
      (stabilizer K v).relIndex (stabilizer K u)) :
    ∃ q : ℕ → ℕ, Bijective q ∧ (∀ x, G.Adj x (q x)) ∧
      ∀ x j, 0 < j → q^[j] x ≠ x := by
  let a := (stabilizer K v).relIndex (stabilizer K u)
  let b := (stabilizer K u).relIndex (stabilizer K v)
  let R := fun x y : ℕ => G.Adj x y ∧
    (stabilizer K y).relIndex (stabilizer K x) = a ∧
    (stabilizer K x).relIndex (stabilizer K y) = b
  have inv (g : K) (x y : ℕ) : R (g • x) (g • y) ↔ R x y := by
    dsimp only [R]
    rw [transport K x y g,transport K y x g]
    exact and_congr_left' g.val.map_adj_iff
  have fin := finite_stabilizer_index K con loc
  obtain ⟨H,layer⟩ := levels (stabilizer K) fin a b (Nat.pos_of_ne_zero (fin _ _)) ne
  exact inv_layers K loc tr R (fun _ _ h => h.1) inv (u:=u) (v:=v) ⟨e,rfl,rfl⟩ H
    (fun _ _ h => layer _ _ h.2.1 h.2.2)
end

section
lemma equal_match (U D : ℕ → Finset ℕ) {a : ℕ} (pos : 0 < a)
    (pair : ∀ x y, y ∈ U x ↔ x ∈ D y)
    (out : ∀ x, (U x).card = a) (ins : ∀ y, (D y).card = a) :
    ∃ q : ℕ → ℕ, Bijective q ∧ ∀ x, q x ∈ U x := by
  have up (T : Finset ℕ) : T.card ≤ (T.biUnion U).card :=
    le_of_mul_le_mul_right (size_step U D pair out ins _ _
      (fun x hx y hy => mem_biUnion.mpr ⟨x,hx,hy⟩)) pos
  have dn (T : Finset ℕ) : T.card ≤ (T.biUnion D).card :=
    le_of_mul_le_mul_right (size_step D U (fun x y => (pair y x).symm) ins out _ _
      (fun x hx y hy => mem_biUnion.mpr ⟨x,hx,hy⟩)) pos
  obtain ⟨f,hf,fit⟩ := (all_card_le_biUnion_card_iff_exists_injective U).mp up
  obtain ⟨g,hg,git⟩ := (all_card_le_biUnion_card_iff_exists_injective D).mp dn
  exact Function.Embedding.schroeder_bernstein_of_rel hf hg (fun x y => y ∈ U x)
    fit (fun x => (pair _ _).mpr (git x))

variable {G : SimpleGraph ℕ} (K : Subgroup (G ≃g G))

lemma pair_count (U : ℕ → Finset ℕ) (u v : ℕ)
    (mem : ∀ y, y ∈ U u ↔ ∃ g : K, g • u = u ∧ g • v = y) :
    (U u).card = (stabilizer K v).relIndex (stabilizer K u) := by
  have eq : (↑(U u) : Set ℕ) = orbit (stabilizer K u) v := by
    ext y
    rw [mem_coe,mem,mem_orbit_iff]
    constructor
    · rintro ⟨g,h,e⟩
      exact ⟨⟨g,h⟩,e⟩
    · rintro ⟨g,e⟩
      exact ⟨g.val,g.property,e⟩
  rw [orb_size,← eq,Set.ncard_coe_finset]

/-- If the translates of one directed edge contain no circuit, match
within its orbit. In particular this includes Cayley graphs with a
generator of infinite order, without requiring a homomorphism to ℤ. -/
theorem orbit_free (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y : ℕ, ∃ g : K, g • x = y) {u v : ℕ} (e : G.Adj u v)
    (bal : (stabilizer K u).relIndex (stabilizer K v) =
      (stabilizer K v).relIndex (stabilizer K u))
    (free : ¬ ∃ (m : ℕ) (w : ℕ → ℕ), 0 < m ∧ w m = w 0 ∧
      ∀ i < m, ∃ g : K, g • u = w i ∧ g • v = w (i+1)) :
    ∃ q : ℕ → ℕ, Bijective q ∧ (∀ x, G.Adj x (q x)) ∧
      ∀ x j, 0 < j → q^[j] x ≠ x := by
  let R := fun x y : ℕ => ∃ g : K, g • u = x ∧ g • v = y
  have step (x y : ℕ) (r : R x y) : G.Adj x y := by
    obtain ⟨g,rfl,rfl⟩ := r
    exact g.val.map_adj_iff.mpr e
  have inv (g : K) (x y : ℕ) : R (g • x) (g • y) ↔ R x y := by
    constructor
    · rintro ⟨f,a,b⟩
      exact ⟨g⁻¹*f,by rw [mul_smul,a,inv_smul_smul],by rw [mul_smul,b,inv_smul_smul]⟩
    · rintro ⟨f,a,b⟩
      exact ⟨g*f,by rw [mul_smul,a],by rw [mul_smul,b]⟩
  have root : R u v := ⟨1,one_smul _ _,one_smul _ _⟩
  obtain ⟨a,U,pa,mu,cu⟩ := uniform K loc tr R step inv root
  obtain ⟨b,D,pb,md,cd⟩ := uniform K loc tr (fun x y => R y x)
    (fun _ _ r => (step _ _ r).symm) (fun g x y => inv g y x) (u:=v) (v:=u) root
  have ca := pair_count K U u v (mu u)
  have cb := pair_count K D v u (fun y => (md v y).trans
    (exists_congr (fun g => and_comm)))
  rw [cu] at ca
  rw [cd] at cb
  have ab : b = a := cb.trans (bal.trans ca.symm)
  obtain ⟨q,bj,fit⟩ := equal_match U D pa (fun x y => (mu x y).trans (md y x).symm)
    cu (fun x => (cd x).trans ab)
  have qr (x) : R x (q x) := (mu x _).mp (fit x)
  refine ⟨q,bj,fun x => step _ _ (qr x),?_⟩
  intro x j pos ret
  apply free
  refine ⟨j,fun i => q^[i] x,pos,ret,?_⟩
  intro i _
  simpa only [iterate_succ_apply'] using qr (q^[i] x)
end

section
lemma increasing_ports (G : SimpleGraph ℕ) (S : Finset ℕ) (n : ℕ)
    (h : ℕ → ℤ) (p q : ℕ → ℕ)
    (good : ∀ x ∈ S, G.Adj x (p x) ∧ G.Adj x (q x) ∧ h (p x) < h x ∧ h x < h (q x))
    (agree : ∀ x ∈ S, ∀ y ∈ S, q x = y ↔ p y = x) :
    ∃ p' q' : ℕ → ℕ, (∀ v ∈ S, G.Adj v (p' v) ∧ G.Adj v (q' v) ∧ p' v ≠ q' v) ∧
      (∀ v ∈ S, ∀ w ∈ S, q' v = w ↔ p' w = v) ∧
      ∀ v ∈ S, ∀ j, 0 < j → j ≤ n → (∀ i < j, q'^[i] v ∈ S) → q'^[j] v ≠ v := by
  refine ⟨p,q,?_,agree,?_⟩
  · intro v hv
    obtain ⟨a,b,c,d⟩ := good v hv
    exact ⟨a,b,fun e => (c.trans d).ne (congrArg h e)⟩
  · intro v hv j pos lim inside e
    have inc (i : ℕ) (hi : i < j) : h v < h (q^[i+1] v) := by
      induction i with
      | zero => exact (good _ hv).2.2.2
      | succ i ih =>
        rw [iterate_succ_apply' q (i+1)]
        exact (ih (by omega)).trans (good _ (inside _ hi)).2.2.2
    have t := inc (j-1) (by omega)
    rw [Nat.sub_add_cancel pos,e] at t
    exact lt_irrefl _ t

/-- Match both ends of every tested vertex using the two Hall bounds.
The additional vertices outside S form a complete bipartite block. If a
set of rows meets that block, its omitted columns all lie in S and the
reverse Hall test on those omitted columns proves the desired inequality. -/
lemma patch_hall (G : SimpleGraph ℕ) (loc : ∀ x, (G.neighborSet x).Finite)
    (S : Finset ℕ) (n : ℕ) (h : ℕ → ℤ)
    (hall : ∀ A ⊆ S,
      A.card ≤ (A.biUnion fun x => (loc x).toFinset.filter fun y => h x < h y).card ∧
      A.card ≤ (A.biUnion fun x => (loc x).toFinset.filter fun y => h y < h x).card) :
    ∃ p' q' : ℕ → ℕ, (∀ v ∈ S, G.Adj v (p' v) ∧ G.Adj v (q' v) ∧ p' v ≠ q' v) ∧
      (∀ v ∈ S, ∀ w ∈ S, q' v = w ↔ p' w = v) ∧
      ∀ v ∈ S, ∀ j, 0 < j → j ≤ n → (∀ i < j, q'^[i] v ∈ S) → q'^[j] v ≠ v := by
  classical
  let W := S ∪ S.biUnion fun x => (loc x).toFinset
  let N := fun x => W.filter fun y => (G.Adj x y ∧ h x < h y) ∨ (x∉S ∧ y∉S)
  have sw : S ⊆ W := subset_union_left
  have near {x y} (xs : x ∈ S) (a : G.Adj x y) : y ∈ W :=
    mem_union.mpr (.inr (mem_biUnion.mpr ⟨x,xs,(Set.Finite.mem_toFinset _).mpr a⟩))
  have nw (x) : N x ⊆ W := filter_subset _ _
  have full (T : Finset ℕ) (sub : T ⊆ W) : T.card ≤ (T.biUnion N).card := by
    by_cases test : T ⊆ S
    · apply (hall T test).1.trans
      apply card_le_card
      intro y hy
      obtain ⟨x,xt,yx⟩ := mem_biUnion.mp hy
      obtain ⟨a,b⟩ := mem_filter.mp yx
      have e : G.Adj x y := (Set.Finite.mem_toFinset _).mp a
      exact mem_biUnion.mpr ⟨x,xt,mem_filter.mpr ⟨near (test xt) e,.inl ⟨e,b⟩⟩⟩
    obtain ⟨u,ut,us⟩ := not_subset.mp test
    let Y := W \ T.biUnion N
    have subY : Y ⊆ S := by
      intro y hy
      obtain ⟨yw,miss⟩ := mem_sdiff.mp hy
      by_contra ys
      exact miss (mem_biUnion.mpr ⟨u,ut,mem_filter.mpr ⟨yw,.inr ⟨us,ys⟩⟩⟩)
    have loss : Y.card ≤ (W \ T).card := by
      apply (hall Y subY).2.trans
      apply card_le_card
      intro x hx
      obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
      obtain ⟨step,up⟩ := mem_filter.mp hxy
      have e : G.Adj y x := (Set.Finite.mem_toFinset _).mp step
      refine mem_sdiff.mpr ⟨near (subY hy) e,fun xt => (mem_sdiff.mp hy).2 ?_⟩
      exact mem_biUnion.mpr ⟨x,xt,mem_filter.mpr ⟨sw (subY hy),.inl ⟨e.symm,up⟩⟩⟩
    dsimp only [Y] at loss
    have range : T.biUnion N ⊆ W := by
      intro x hx
      obtain ⟨y,_,hxy⟩ := mem_biUnion.mp hx
      exact nw y hxy
    rw [card_sdiff_of_subset range,card_sdiff_of_subset sub] at loss
    have := card_le_card sub
    omega
  let M := fun x : ↥W => N x.val
  have test (A : Finset ↥W) : A.card ≤ (A.biUnion M).card := by
    have sub : A.image Subtype.val ⊆ W := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property
    have t := full _ sub
    rw [card_image_of_injective _ Subtype.val_injective,image_biUnion] at t
    exact t
  obtain ⟨f,inj,fit⟩ := (all_card_le_biUnion_card_iff_exists_injective M).mp test
  let F := fun x : ↥W => (⟨f x,nw _ (fit x)⟩ : ↥W)
  have fi : Injective F := fun _ _ e => inj (congrArg Subtype.val e)
  let e : ↥W ≃ ↥W := Equiv.ofBijective F (Finite.injective_iff_bijective.mp fi)
  let q := fun x => if t : x∈W then (e ⟨x,t⟩).val else x
  let p := fun x => if t : x∈W then (e.symm ⟨x,t⟩).val else x
  have link (x : ↥W) : (G.Adj x.val (e x).val ∧ h x.val < h (e x).val) ∨
      (x.val ∉ S ∧ (e x).val ∉ S) := (mem_filter.mp (fit x)).2
  apply increasing_ports G S n h p q
  · intro x xs
    let a : ↥W := ⟨x,sw xs⟩
    have b := (link a).resolve_right (fun t => t.1 xs)
    have c := link (e.symm a)
    rw [e.apply_symm_apply] at c
    have d := c.resolve_right (fun t => t.2 xs)
    rw [show p x = _ from dif_pos (sw xs),show q x = _ from dif_pos (sw xs)]
    exact ⟨d.1.symm,b.1,d.2,b.2⟩
  · intro x xs y ys
    rw [show q x = _ from dif_pos (sw xs),show p y = _ from dif_pos (sw ys)]
    constructor
    · intro t
      have eq : e ⟨x,sw xs⟩ = ⟨y,sw ys⟩ := Subtype.ext t
      exact congrArg Subtype.val (e.symm_apply_eq.mpr eq.symm)
    · intro t
      have eq : e.symm ⟨y,sw ys⟩ = ⟨x,sw xs⟩ := Subtype.ext t
      exact congrArg Subtype.val (e.eq_symm_apply.mp eq.symm)
end

section
/-- In a locally finite transitive graph a fixed shape has boundedly
many possible root positions if it must meet one specified vertex.
Thus an automorphism moving the root into a sufficiently large set
can avoid any proportionally small forbidden set. -/
lemma avoid (G : SimpleGraph ℕ) (con : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y, ∃ f : G ≃g G, f x = y) (S : Finset ℕ) :
    ∃ k : ℕ, ∀ T B : Finset ℕ, B.card*k < T.card →
      ∃ f : G ≃g G, f 0 ∈ T ∧ ∀ x ∈ S, f x ∉ B := by
  classical
  let K := (⊤ : Subgroup (G ≃g G))
  have map (x y : ℕ) : ∃ g : K, g • x = y := by
    obtain ⟨f,hf⟩ := tr x y
    exact ⟨⟨f,Subgroup.mem_top _⟩,hf⟩
  choose a step using map
  have fin (x : ℕ) : (orbit (stabilizer K x) (0:ℕ)).Finite := by
    apply Set.finite_of_ncard_ne_zero
    rw [← orb_size]
    exact finite_stabilizer_index K con loc _ _
  let C := fun x => (fin x).toFinset
  let k := ∑ x ∈ S, (C x).card
  let cover := fun y => S.biUnion fun x => (C x).image (fun z => a x y • z)
  have size (y) : (cover y).card ≤ k := by
    apply card_biUnion_le.trans
    exact sum_le_sum (fun _ _ => card_image_le)
  have inside (x) (xs : x ∈ S) (g : K) : g • (0:ℕ) ∈ cover (g • x) := by
    let u := a x (g • x)
    have st : u⁻¹ * g ∈ stabilizer K x := by
      rw [mem_stabilizer_iff,mul_smul]
      exact (inv_smul_eq_iff.mpr (step x (g • x)).symm)
    let w : stabilizer K x := ⟨u⁻¹ * g,st⟩
    have hx : w • (0:ℕ) ∈ C x := (Set.Finite.mem_toFinset _).mpr (mem_orbit_iff.mpr ⟨w,rfl⟩)
    apply mem_biUnion.mpr
    refine ⟨x,xs,mem_image.mpr ⟨_,hx,?_⟩⟩
    change u • ((u⁻¹ * g) • (0:ℕ)) = _
    rw [mul_smul,smul_inv_smul]
  refine ⟨k,?_⟩
  intro T B gap
  have small : (B.biUnion cover).card < T.card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) gap
    simpa using (sum_le_sum (s:=B) (fun i _ => size i))
  obtain ⟨z,hz,no⟩ := not_subset.mp (show ¬ T ⊆ B.biUnion cover from
    fun h => (not_le_of_gt small) (card_le_card h))
  let f := a 0 z
  have eq : f • (0:ℕ) = z := step _ _
  refine ⟨f.val,show f • (0:ℕ) ∈ T from eq.symm ▸ hz,?_⟩
  intro x xs bad
  have h := inside x xs f
  rw [eq] at h
  exact no (mem_biUnion.mpr ⟨_,bad,h⟩)

lemma walk_inside {G : SimpleGraph ℕ} (f : G ≃g G) (T B : Finset ℕ)
    (near : ∀ x ∈ T, x ∉ B → ∀ y, G.Adj x y → y ∈ T)
    {x y : ℕ} (p : G.Walk x y) (hx : f x ∈ T)
    (ok : ∀ z ∈ p.support, f z ∉ B) : f y ∈ T ∧ f y ∉ B := by
  induction p with
  | nil => exact ⟨hx,ok _ (by simp)⟩
  | cons e p ih =>
    have next := near _ hx (ok _ (by simp)) _ (f.map_adj_iff.mpr e)
    exact ih next (fun z hz => ok z (by simp [hz]))

theorem deep_patch (G : SimpleGraph ℕ) (con : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y, ∃ f : G ≃g G, f x = y) (S : Finset ℕ) :
    ∃ k : ℕ, ∀ T B : Finset ℕ, B.card*k < T.card →
      (∀ x ∈ T, x ∉ B → ∀ y, G.Adj x y → y ∈ T) →
      ∃ f : G ≃g G, ∀ x ∈ S, f x ∈ T ∧ f x ∉ B := by
  classical
  let p : ∀ x, G.Walk 0 x := fun x => Classical.choice (con.preconnected _ _)
  let U := S.biUnion fun x => (p x).support.toFinset
  obtain ⟨k,hk⟩ := avoid G con loc tr U
  refine ⟨k,?_⟩
  intro T B gap near
  obtain ⟨f,hf,ok⟩ := hk _ _ gap
  refine ⟨f,?_⟩
  intro x xs
  exact walk_inside f T B near (p x) hf
    (fun z hz => ok z (mem_biUnion.mpr ⟨x,xs,List.mem_toFinset.mpr hz⟩))
end

section
/-- In a transitive graph one only needs a finite patch whose boundary,
uncovered vertices and path endpoints are sparse. An injection increasing
an integer rank describes the paths without auxiliary indexing. -/
theorem almost (G : SimpleGraph ℕ) (con : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y, ∃ f : G ≃g G, f x = y) (S : Finset ℕ) (n : ℕ)
    (approx : ∀ k : ℕ, ∃ (T B : Finset ℕ) (q : ℕ → ℕ) (h : ℕ → ℤ),
      B.card*k < T.card ∧ (∀ x ∈ T, x ∉ B → ∀ y, G.Adj x y → y ∈ T) ∧
      Set.InjOn q (↑(T \ B) : Set ℕ) ∧ ∀ x ∈ T \ B, G.Adj x (q x) ∧ h x < h (q x)) :
    ∃ p' q' : ℕ → ℕ, (∀ v ∈ S, G.Adj v (p' v) ∧ G.Adj v (q' v) ∧ p' v ≠ q' v) ∧
      (∀ v ∈ S, ∀ w ∈ S, q' v = w ↔ p' w = v) ∧
      ∀ v ∈ S, ∀ j, 0 < j → j ≤ n → (∀ i < j, q'^[i] v ∈ S) → q'^[j] v ≠ v := by
  classical
  obtain ⟨k,find⟩ := deep_patch G con loc tr S
  obtain ⟨T,B,q,h,size,near,inj,edge⟩ := approx (k+k)
  let W := T \ B
  let Y := T \ W.image q
  have into : W.image q ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact near _ (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 _ (edge y hy).1
  have bound : Y.card ≤ B.card := by
    unfold Y
    rw [card_sdiff_of_subset into,card_image_of_injOn inj]
    have diff : T \ W ⊆ B := by
      intro x hx
      by_contra h
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    have a := card_le_card diff
    rwa [card_sdiff_of_subset (show W ⊆ T from sdiff_subset)] at a
  have enough : (B ∪ Y).card*k < T.card := by
    apply lt_of_le_of_lt _ size
    rw [mul_add,← add_mul]
    exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add_left bound _))
  obtain ⟨f,good⟩ := find T (B ∪ Y) enough (fun x hx out =>
    near x hx (fun b => out (mem_union_left _ b)))
  have front (x) (xs : x ∈ S) : f x ∈ W :=
    mem_sdiff.mpr ⟨(good x xs).1,fun b => (good x xs).2 (mem_union_left _ b)⟩
  have occ (x) (xs : x ∈ S) : ∃ y ∈ W, q y = f x := by
    apply mem_image.mp
    by_contra no
    exact (good x xs).2 (mem_union_right _ (mem_sdiff.mpr ⟨(good x xs).1,no⟩))
  choose! b wb eq using occ
  apply increasing_ports G S n (fun x => h (f x))
    (fun x => f.symm (b x)) (fun x => f.symm (q (f x)))
  · intro x xs
    have a := edge _ (front x xs)
    have c := edge _ (wb x xs)
    rw [eq _ xs] at c
    refine ⟨f.map_adj_iff.mp ?_,f.map_adj_iff.mp ?_,?_,?_⟩
    · simpa using c.1.symm
    · simpa using a.1
    · simpa using c.2
    · simpa using a.2
  · intro x xs y ys
    constructor
    · intro t
      have e : q (f x) = f y := by simpa using congrArg f t
      have s : b y = f x := inj (wb y ys) (front x xs) ((eq _ ys).trans e.symm)
      simp [s]
    · intro t
      have e : b y = f x := by simpa using congrArg f t
      have u := eq y ys
      rw [e] at u
      simp [u]
end

theorem main : H1 → H2 → OMA.R_mo_440608_R1.H2 := by
  intro small large G con loc tr S r _ _ _ _ _ _ _ _
  by_cases expand : ∀ A : Finset ℕ, 2 * A.card ≤ (A.biUnion fun x => (loc x).toFinset).card
  · obtain ⟨q,b,adj,free⟩ := expanded G loc expand
    exact routes G q b adj free S (r+1)
  by_contra no
  have blocked : ¬ ∃ q : ℕ → ℕ, Bijective q ∧ (∀ x, G.Adj x (q x)) ∧
      ∀ x j, 0 < j → q^[j] x ≠ x := by
    rintro ⟨q,b,adj,free⟩
    exact no (routes G q b adj free S (r+1))
  have all (K : Subgroup (G ≃g G)) (tran : ∀ x y : ℕ, ∃ g : K, g • x = y)
      (u v : ℕ) (uv : G.Adj u v) :
      (stabilizer K u).relIndex (stabilizer K v) =
        (stabilizer K v).relIndex (stabilizer K u) ∧
        ∃ (m : ℕ) (w : ℕ → ℕ), 0 < m ∧ w m = w 0 ∧
          ∀ i < m, ∃ g : K, g • u = w i ∧ g • v = w (i+1) := by
    rcases lt_trichotomy ((stabilizer K u).relIndex (stabilizer K v))
        ((stabilizer K v).relIndex (stabilizer K u)) with l|e|g
    · exact (blocked (unequal K con loc tran uv l)).elim
    · refine ⟨e,?_⟩
      by_contra ac
      exact blocked (orbit_free K loc tran uv e ac)
    · exact (blocked (unequal K con loc tran uv.symm g)).elim
  by_cases sparse : ∀ k : ℕ, ∃ T B : Finset ℕ, B.card*k < T.card ∧
      ∀ x ∈ T, x ∉ B → ∀ y, G.Adj x y → y ∈ T
  · exact no (almost G con loc tr S (r+1) (small G con loc tr all sparse))
  push Not at expand
  have dense : ∃ k : ℕ, ∀ T B : Finset ℕ, (∀ x ∈ T, x ∉ B → ∀ y, G.Adj x y → y ∈ T) →
      T.card ≤ B.card*k := by
    obtain ⟨k,hk⟩ := not_forall.mp sparse
    refine ⟨k,?_⟩
    intro T B edge
    exact le_of_not_gt (fun lt => hk ⟨T,B,lt,edge⟩)
  obtain ⟨h,test⟩ := large G con loc tr all dense expand S
  exact no (patch_hall G loc S (r+1) h test)

end OMA.R_mo_440608_R1_H2_R1

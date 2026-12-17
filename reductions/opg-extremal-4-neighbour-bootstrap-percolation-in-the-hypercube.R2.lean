import OMAStatements.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-!
Alternative static optimization formulation. A rank map encodes an acyclic
orientation of the cube by placing earlier vertices before later vertices.
Exactly the vertices with fewer than four earlier neighbours need be seeded.
Every percolating set yields such an order (first infection times, refined to
an injective rank); conversely every order seeds a percolating set.
The hypotheses below are purely finite order/cardinality claims about Boolean
vectors, with no bootstrap process, time iteration, or infimum. This also
gives a static certificate criterion for checking explicit constructions.
-/

namespace OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R2
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
variable {V : Type*} [Fintype V]

private theorem iter_mono (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    Monotone (infectIter G r A) := by
  apply monotone_nat_of_le_succ
  intro n
  change infectIter G r A n ⊆ infectStep G r (infectIter G r A n)
  exact Set.subset_union_left

private theorem stabilizes (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    ∃ t : ℕ, ∀ s : ℕ, infectIter G r A s ⊆ infectIter G r A t := by
  classical
  let S := {v : V | ∃ n : ℕ, v ∈ infectIter G r A n}
  let time : V→ℕ := fun v => if h : v ∈ S then Nat.find h else 0
  let t := Finset.univ.sup time
  refine ⟨t,fun s v hv => ?_⟩
  have h : v∈S := ⟨s,hv⟩
  have hc : v∈infectIter G r A (time v) := by
    dsimp [time]
    rw [dif_pos h]
    exact Nat.find_spec h
  exact iter_mono G r A (Finset.le_sup (f:=time) (Finset.mem_univ v)) hc

private theorem percolates_iff_no_stable_complement (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    Percolates G r A ↔ ¬ ∃ B : Set V, B.Nonempty ∧ Disjoint A B ∧
      ∀ v ∈ B, (G.neighborSet v ∩ Bᶜ).ncard < r := by
  classical
  constructor
  · intro hp ⟨B,hB,hAB,hstab⟩
    have hd : ∀ n : ℕ, Disjoint (infectIter G r A n) B := by
      intro n
      induction n with
      | zero => exact hAB
      | succ n ih =>
        rw [Set.disjoint_left] at ih ⊢
        intro v hv hvB
        change v ∈ infectStep G r (infectIter G r A n) at hv
        rcases hv with hv | hv
        · exact ih hv hvB
        · have hsub : G.neighborSet v ∩ infectIter G r A n ⊆ G.neighborSet v ∩ Bᶜ := by
            intro x hx
            exact ⟨hx.1, fun h => ih hx.2 h⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          have hlt := hstab v hvB
          change r ≤ (G.neighborSet v ∩ infectIter G r A n).ncard at hv
          omega
    obtain ⟨v,hv⟩ := hB
    obtain ⟨n,hn⟩ := hp v
    exact (Set.disjoint_left.mp (hd n)) hn hv
  · intro hn
    by_contra! hp
    unfold Percolates at hp
    push Not at hp
    obtain ⟨v,hv⟩ := hp
    obtain ⟨t,ht⟩ := stabilizes G r A
    let B := (infectIter G r A t)ᶜ
    apply hn
    refine ⟨B,⟨v,hv t⟩,?_,?_⟩
    · rw [Set.disjoint_left]
      intro x hx hB
      change x ∉ infectIter G r A t at hB
      exact hB ((ht 0) hx)
    · intro x hx
      by_contra! hge
      have h : x∈infectIter G r A (t+1) := by
        change x ∈ infectStep G r (infectIter G r A t)
        right
        change r ≤ (G.neighborSet x ∩ infectIter G r A t).ncard
        simpa [B] using hge
      exact hx (ht (t+1) h)

private theorem rank_bad_percolates (G : SimpleGraph V) (r : ℕ) (f : V→ℕ) :
    Percolates G r {v : V | (G.neighborSet v ∩ {w | f w < f v}).ncard < r} := by
  classical
  rw [percolates_iff_no_stable_complement]
  rintro ⟨B,⟨b,hb⟩,hdis,hstab⟩
  let T := {n : ℕ | ∃ v ∈ B, f v=n}
  have hT : T.Nonempty := ⟨f b,b,hb,rfl⟩
  have ht := Nat.sInf_mem hT
  obtain ⟨v,hv,hf⟩ := ht
  have hn : ¬ (G.neighborSet v ∩ {w | f w < f v}).ncard < r := by
    intro h
    exact Set.disjoint_left.mp hdis h hv
  have hsub : G.neighborSet v ∩ {w | f w < f v} ⊆ G.neighborSet v ∩ Bᶜ := by
    intro w hw
    refine ⟨hw.1,?_⟩
    intro hwB
    have hle : sInf T ≤ f w := Nat.sInf_le ⟨w,hwB,rfl⟩
    rw [←hf] at hle
    exact (not_lt_of_ge hle) hw.2
  have h := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hlt := hstab v hv
  omega

private theorem percolates_rank (G : SimpleGraph V) (r : ℕ) (A : Set V)
    (hA : Percolates G r A) :
    ∃ f : V→ℕ, {v : V | (G.neighborSet v ∩ {w | f w < f v}).ncard < r} ⊆ A := by
  classical
  let f : V→ℕ := fun v => Nat.find (hA v)
  have hf (v : V) : v ∈ infectIter G r A (f v) := Nat.find_spec (hA v)
  have hmin (v : V) (t : ℕ) (h : v ∈ infectIter G r A t) : f v ≤ t := Nat.find_min' (hA v) h
  refine ⟨f,?_⟩
  intro v hv
  by_contra! hn
  have hv0 : f v≠0 := by
    intro e
    exact hn (by simpa [e, infectIter] using hf v)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hv0
  have hvt := hf v
  rw [ht] at hvt
  change v∈infectStep G r (infectIter G r A t) at hvt
  rcases hvt with h | h
  · have hle := hmin v t h
    omega
  · have hsub : G.neighborSet v ∩ infectIter G r A t ⊆ G.neighborSet v ∩ {w | f w < f v} := by
      intro w hw
      have hw' := hmin w t hw.2
      exact ⟨hw.1,by change f w < f v; omega⟩
    have hl := Set.ncard_le_ncard hsub (Set.toFinite _)
    change r ≤ (G.neighborSet v ∩ infectIter G r A t).ncard at h
    change (G.neighborSet v ∩ {w | f w < f v}).ncard < r at hv
    omega

private theorem min_rank_upper (G : SimpleGraph V) (r : ℕ) (f : V→ℕ) :
    m G r ≤ {v : V | (G.neighborSet v ∩ {w | f w < f v}).ncard < r}.ncard :=
  Nat.sInf_le ⟨_,rfl,rank_bad_percolates G r f⟩

private theorem refine_rank (f : V→ℕ) :
    ∃ g : V→ℕ, Function.Injective g ∧ ∀ u v, f u < f v → g u < g v := by
  classical
  let e := Fintype.equivFin V
  let N := Fintype.card V+1
  let g : V→ℕ := fun v => f v*N+(e v).val
  have hbound (v : V) : (e v).val < N := by
    have h := (e v).isLt
    dsimp [N]
    omega
  have hn : 0<N := by dsimp [N]; omega
  have hmono (u v : V) (h : f u < f v) : g u < g v := by
    have hb := hbound u
    have hh : (f u+1)*N ≤ f v*N := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at hh
    dsimp [g]
    omega
  refine ⟨g,?_,hmono⟩
  intro u v huv
  have he : f u=f v := by
    rcases lt_trichotomy (f u) (f v) with h|h|h
    · exact False.elim ((ne_of_lt (hmono u v h)) huv)
    · exact h
    · exact False.elim ((ne_of_gt (hmono v u h)) huv)
  dsimp [g] at huv
  rw [he] at huv
  apply e.injective
  apply Fin.ext
  omega

private theorem percolates_injective_rank (G : SimpleGraph V) (r : ℕ) (A : Set V)
    (hA : Percolates G r A) :
    ∃ f : V→ℕ, Function.Injective f ∧
      {v : V | (G.neighborSet v ∩ {w | f w < f v}).ncard < r} ⊆ A := by
  obtain ⟨f,hf⟩ := percolates_rank G r A hA
  obtain ⟨g,hgi,hg⟩ := refine_rank f
  refine ⟨g,hgi,?_⟩
  intro v hv
  apply hf
  have hsub : G.neighborSet v ∩ {w | f w < f v} ⊆ G.neighborSet v ∩ {w | g w < g v} := by
    intro w hw
    exact ⟨hw.1,hg w v hw.2⟩
  exact lt_of_le_of_lt (Set.ncard_le_ncard hsub (Set.toFinite _)) hv

private theorem min_injective_rank_lower (G : SimpleGraph V) (r k : ℕ)
    (h : ∀ f : V→ℕ, Function.Injective f →
      k ≤ {v : V | (G.neighborSet v ∩ {w | f w < f v}).ncard < r}.ncard) :
    k ≤ m G r := by
  have hne : {k : ℕ | ∃ A : Set V, A.ncard=k ∧ Percolates G r A}.Nonempty :=
    ⟨_,Set.univ,rfl,fun v => ⟨0,by simp [infectIter]⟩⟩
  obtain ⟨A,hAc,hA⟩ := Nat.sInf_mem hne
  obtain ⟨f,hi,hf⟩ := percolates_injective_rank G r A hA
  have hle := Set.ncard_le_ncard hf (Set.toFinite A)
  rw [hAc] at hle
  exact (h f hi).trans hle


private theorem adj_iff_diffone {d : ℕ} (v w : Fin d→Bool) :
    (hypercube d).Adj v w ↔ DiffOne v w := by
  have hs : ∀ u v : Fin d→Bool, DiffOne u v → DiffOne v u := by
    intro a b h
    obtain ⟨i,hi,hj⟩ := h
    exact ⟨i,Ne.symm hi,fun j hj' => (hj j hj').symm⟩
  unfold hypercube
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,h | h⟩
    · exact h
    · exact hs _ _ h
  · intro h
    obtain ⟨i,hi,hj⟩ := h
    exact ⟨fun e => hi (congrFun e i),Or.inl ⟨i,hi,hj⟩⟩

private theorem bad_eq {d : ℕ} (f : (Fin d→Bool)→ℕ) :
    {v : Fin d→Bool | ((hypercube d).neighborSet v ∩ {w | f w < f v}).ncard < 4} =
    {v : Fin d→Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4} := by
  ext v
  have he : (hypercube d).neighborSet v ∩ {w | f w < f v} =
      {w | DiffOne v w ∧ f w < f v} := by
    ext w
    simp only [Set.mem_inter_iff,SimpleGraph.mem_neighborSet,Set.mem_ofPred_eq,adj_iff_diffone]
  simp only [Set.mem_ofPred_eq,he]

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ f : (Fin d → Bool) → ℕ, Function.Injective f →
    (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 ≤ {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4}.ncard

def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∃ f : (Fin d → Bool) → ℕ, Function.Injective f ∧
    {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4}.ncard ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

def H3 : Prop :=
  ∀ d : ℕ, 7 ≤ d → (d % 6 = 1 ∨ d % 6 = 3) →
    ∃ f : (Fin d → Bool) → ℕ, Function.Injective f ∧
    {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4}.ncard ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

def H4 : Prop :=
  ∀ d : ℕ, 11 ≤ d → d % 6 = 5 →
    ∃ f : (Fin d → Bool) → ℕ, Function.Injective f ∧
    {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4}.ncard ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.main := by
  intro h1 h2 h3 h4 d hd hne
  apply le_antisymm
  · have hex : ∃ f : (Fin d → Bool) → ℕ, Function.Injective f ∧
        {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4}.ncard ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 := by
      by_cases he : Even d
      · exact h2 d hd he
      · have ho : d%2=1 := by
          rcases Nat.even_or_odd d with h | ⟨k,rfl⟩
          · exact (he h).elim
          · omega
        by_cases h13 : d%6=1 ∨ d%6=3
        · exact h3 d (by omega) h13
        · exact h4 d (by omega) (by omega)
    obtain ⟨f,_,hf⟩ := hex
    have hb := min_rank_upper (hypercube d) 4 f
    rw [bad_eq f] at hb
    exact hb.trans hf
  · apply min_injective_rank_lower
    intro f hf
    rw [bad_eq f]
    exact h1 d hd f hf

end OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R2

import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

-- Reused by lts-wiki: OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1.H2 states the same proposition as OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1.H2,
-- solved in proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H1.R1.H2.lean (LTS 5886597). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5886597c3ec493562a608525c26f00d906f75936/proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H1.R1.H2.lean (via LTS Wiki)

section RedScope
/-! The odd-order two-Hamilton construction. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 4 ≤ w → w ≤ 5 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 6 ≤ w → w ≤ 6 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

def H3 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 7 ≤ w → w ≤ 7 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

def H4 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 8 ≤ w → w ≤ 8 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1.H2]
  intro a b c d n odd hn inst pairs w t q h lo hi
  by_cases low : w ≤ 5
  · exact a n odd hn pairs w t q h lo low
  by_cases six : w = 6
  · exact b n odd hn pairs w t q h (by omega) (by omega)
  by_cases seven : w = 7
  · exact c n odd hn pairs w t q h (by omega) (by omega)
  exact d n odd hn pairs w t q h (by omega) hi

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1
end RedScope

namespace SharedTwoHams
/-! The odd-order two-Hamilton construction. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_quads {n a : ℕ} [NeZero n] (pos : 1 ≤ a) (bound : 2*(a+3) < n) :
    Realizes (Circulant n (Finset.Icc a (a+3))) (Multiset.replicate n 4) := by
  let S := Finset.Icc a (a+3)
  let G := Circulant n S
  let u : Fin n := a
  let v : Fin n := (2*a+3 : ℕ)
  let w : Fin n := (a+2 : ℕ)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    omega
  have eq1 : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eq2 : s(u,v) = stepEdge u (a+3) := by simp [stepEdge,u,v,two_mul,add_assoc]
  have eq3 : s(v,w) = stepEdge w (a+1) := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    unfold stepEdge
    congr 1
    change ((_ : ℕ) : Fin n) = ((a+2 : ℕ) : Fin n) + ((a+1 : ℕ) : Fin n)
    rw [← Nat.cast_add, show 2*a+3 = (a+2)+(a+1) by omega]
  have eq4 : s(w,(0 : Fin n)) = stepEdge 0 (a+2) := by simp [w,stepEdge]
  have adj (x y p : Fin n) (d : ℕ) (hd : d ∈ S) (eq : s(x,y) = stepEdge p d) : G.Adj x y :=
    (circulant_edge_iff short _).mpr ⟨d,hd,p,eq⟩
  let p : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq1)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq2)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq3)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq4) .nil)))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have uv : u.val = a := Nat.mod_eq_of_lt (by omega)
    have vv : v.val = 2*a+3 := Nat.mod_eq_of_lt (by omega)
    have wv : w.val = a+2 := Nat.mod_eq_of_lt (by omega)
    simp [p, Fin.ext_iff,uv,vv,wv]
    omega
  let c : Cycle G := ⟨0,p,hc⟩
  let o := fun d : ℕ => if d = a+3 then u else if d = a+1 then w else 0
  apply develop short c o
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq1,eq2,eq3,eq4]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+3,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+1,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+2,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    rcases (show d=a ∨ d=a+3 ∨ d=a+1 ∨ d=a+2 by omega) with rfl|rfl|rfl|rfl <;> simp [o]

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private def triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj w u) : Cycle G where
  base := u
  walk := .cons a (.cons b (.cons c .nil))
  isCycle := by
    have uv := a.ne
    have vw := b.ne
    have wu := c.ne
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp [Walk.edges_cons, Walk.support_cons, *]
    tauto

theorem difference_triple {n a b c : ℕ} [NeZero n] (short : Short n {a,b,c})
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (u v w A B C : Fin n)
    (ea : s(u,v) = stepEdge A a) (eb : s(v,w) = stepEdge B b)
    (ec : s(w,u) = stepEdge C c) :
    Realizes (Circulant n {a,b,c}) (Multiset.replicate n 3) := by
  let G := Circulant n {a,b,c}
  have uv : G.Adj u v := (circulant_edge_iff short _).mpr ⟨a,by simp,A,ea⟩
  have vw : G.Adj v w := (circulant_edge_iff short _).mpr ⟨b,by simp,B,eb⟩
  have wu : G.Adj w u := (circulant_edge_iff short _).mpr ⟨c,by simp,C,ec⟩
  let orig := fun d : ℕ => if d = a then A else if d = b then B else C
  apply develop short (triangle uv vw wu) orig
  intro e
  change e ∈ [s(u,v),s(v,w),s(w,u)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [ea, eb, ec, orig]
  grind

theorem additive_triple {n a b : ℕ} [NeZero n] (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hs : 2*(a+b) < n) :
    Realizes (Circulant n {a,b,a+b}) (Multiset.replicate n 3) := by
  have short : Short n {a,b,a+b} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact difference_triple short ab (by omega) (by omega)
    0 a (a+b : ℕ) 0 a 0 (by simp [stepEdge]) (by simp [stepEdge])
    (by simp [stepEdge])

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

theorem hamTail_of_pairs (odd : Odd n) (pairs : ConsecutivePairs n) {w h : ℕ}
    (total : w+h = n/2) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← complement_interval w (by omega)]
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    obtain ⟨k,hk⟩ := odd
    have half : n/2 = k := by omega
    by_cases hz : h = 0
    · have empty : Finset.Icc (w+1) (n/2) = ∅ := by
        apply Finset.Icc_eq_empty_of_lt; omega
      rw [empty,hz]
      simpa using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
    by_cases one : h = 1
    · have single : Finset.Icc (w+1) (n/2) = {k} := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [single,one,Multiset.replicate_one]
      have unit : k.Coprime n := by
        rw [hk, Nat.coprime_mul_right_add_right]
        exact Nat.coprime_one_right _
      exact single_ham (by omega) unit
    let A : Finset ℕ := {w+1,w+2}
    let B := Finset.Icc (w+3) (n/2)
    have union : A ∪ B = Finset.Icc (w+1) (n/2) := by
      ext d; simp only [A,B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro d da db
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at da
      have := (Finset.mem_Icc.mp db).1
      change w+3 ≤ d at this
      omega
    have short : Short n (A ∪ B) := by
      rw [union]
      intro d hd
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
      omega
    have pair := pairs (w+1) (by omega) (by omega)
    have rest := ih (h-2) (by omega) (w := w+2) (by omega)
    have both := join_jumps short disj pair rest
    rw [union, ← Multiset.replicate_add, show 2+(h-2) = h by omega] at both
    exact both

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- Starters -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

end TwoHams
end

/- OrbitFamilies -/
section
open SimpleGraph

namespace TwoHams

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem square_blocks {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q))) (rep (q*n) 4) := by
  induction q with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ q ih =>
    have rest := ih (by omega)
    let lo := b+4*q+1
    have sq := consecutive_quads (n := n) (a := lo) (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc lo (lo+3) =
        Finset.Icc (b+1) (b+4*(q+1)) := by ext d; simp [lo]; omega
    have short : Short n (Finset.Icc (b+1) (b+4*(q+1))) := by
      intro d hd; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd; omega
    have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc lo (lo+3)) := by
      rw [Finset.disjoint_left]
      intro d h h'
      have := (Finset.mem_Icc.mp h).2
      have := (Finset.mem_Icc.mp h').1
      dsimp [lo] at this
      omega
    have both := join_jumps (union.symm ▸ short) disj rest sq
    rw [union] at both
    rw [show (q+1)*n = q*n+n by ring, rep, Multiset.replicate_add]
    exact both

theorem available_graph {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) :
    Circulant n (Finset.Icc 1 (n/2) \ S) = (Circulant n S)ᶜ := by
  let U := Finset.Icc 1 (n/2)
  have full : Circulant n U = completeGraph (Fin n) := by
    have eq := complement_interval (n := n) 0 (Nat.zero_le _)
    have empty : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : Short n U := by
    intro d hd
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have sh := fun d (hd : d ∈ U \ S) => short d (Finset.mem_sdiff.mp hd).1
  have ss := fun d (hd : d ∈ S) => short d (sub hd)
  ext u v
  change s(u,v) ∈ (Circulant n (U \ S)).edgeSet ↔ u ≠ v ∧ s(u,v) ∉ (Circulant n S).edgeSet
  rw [circulant_edge_iff sh,circulant_edge_iff ss]
  constructor
  · intro h
    have ha := (circulant_edge_iff sh _).mpr h
    obtain ⟨d,hd,p,eq⟩ := h
    refine ⟨(show (Circulant n (U \ S)).Adj u v from ha).ne,?_⟩
    rintro ⟨f,hf,q,eq'⟩
    have := (step_unique (sh d hd) (ss f hf) (eq.symm.trans eq')).2
    exact (Finset.mem_sdiff.mp hd).2 (this ▸ hf)
  · rintro ⟨hne,hn⟩
    have ha : (Circulant n U).Adj u v := full ▸ hne
    obtain ⟨d,hd,p,eq⟩ := (circulant_edge_iff short s(u,v)).mp ha
    exact ⟨d,Finset.mem_sdiff.mpr ⟨hd,fun ds => hn ⟨d,ds,p,eq⟩⟩,p,eq⟩

end TwoHams
end

/- PairComplements -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private theorem pair_adj {n a b : ℕ} [NeZero n] (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (x y : Fin n) : (Circulant n {a,b}).Adj x y ↔
    (x-y = ↑a ∨ x-y = ↑b) ∨ (y-x = ↑a ∨ y-x = ↑b) := by
  change (x ≠ y ∧ _) ↔ _
  have av : ((a : Fin n)).val = a := Nat.mod_eq_of_lt ha.2
  have bv : ((b : Fin n)).val = b := Nat.mod_eq_of_lt hb.2
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,av,bv]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp only [sub_self,Fin.val_zero] at h
  omega

theorem distance_two_pair {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (a : ℕ) (pos : 0 < a) (room : 2*(a+2) < n) :
    Realizes (Circulant n {a,a+2}) (rep 2 n) := by
  have unit : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  let f (x : Fin n) := 2*x
  have fi : Function.Injective f := by
    intro x y h
    have modEq : 2*x.val ≡ 2*y.val [MOD n] := by
      have h' := congrArg Fin.val h
      simpa [f,Nat.ModEq,Fin.val_mul,show (2 : Fin n).val = 2 from Nat.mod_eq_of_lt (show 2 < n by omega)] using h'
    exact Fin.ext ((modEq.cancel_left_of_coprime unit.symm).eq_of_lt_of_lt x.isLt y.isLt)
  have mul (d u v : ℕ) (hd : 0 < d) (bd : 2*(d+1) < n)
      (uv : {u,v} = ({a,a+2} : Finset ℕ))
      (hu : 0 < u ∧ u < n) (hv : 0 < v ∧ v < n)
      (sign : (f (d : Fin n) = ↑u ∧ f ((d+1 : ℕ) : Fin n) = ↑v) ∨
        (f (d : Fin n) = -↑u ∧ f ((d+1 : ℕ) : Fin n) = -↑v)) :
      Realizes (Circulant n {a,a+2}) (rep 2 n) := by
    rw [← uv]
    have diff (x y : Fin n) : f x - f y = f (x-y) := (mul_sub ..).symm
    apply relabel (G := Circulant n {d,d+1}) _ (pairs d hd bd)
    refine { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), map_rel_iff' := ?_ }
    intro x y
    change (Circulant n {u,v}).Adj (f x) (f y) ↔ _
    rw [pair_adj hu hv,pair_adj (by omega) (by omega),diff,diff]
    rcases sign with ⟨ua,va⟩|⟨ua,va⟩
    · simp only [← ua,← va,fi.eq_iff]
    · have fd (x y : Fin n) (k b : ℕ) (eq : f (k : Fin n) = -↑b) :
          f (x-y) = ↑b ↔ y-x = ↑k := by
        rw [← fi.eq_iff (a := y-x) (b := (k : Fin n)),eq,← diff,← diff]
        rw [← neg_sub (f x) (f y), neg_inj]
      rw [fd _ _ _ _ ua,fd _ _ _ _ va,fd _ _ _ _ ua,fd _ _ _ _ va,or_comm]
  have cast (t : ℕ) : f (t : Fin n) = ((2*t : ℕ) : Fin n) := by
    apply Fin.ext
    simp [f,Fin.val_mul,Fin.val_natCast]
  obtain ⟨k,hk⟩ := odd
  by_cases even : a%2=0
  · apply mul (a/2) a (a+2) (by omega) (by omega) rfl (by omega) (by omega)
    left
    constructor <;> rw [cast] <;> congr 1 <;> omega
  · let d := (n-(a+2))/2
    have u : 2*d+(a+2) = n := by dsimp [d]; omega
    have v : 2*(d+1)+a = n := by omega
    apply mul d (a+2) a (by dsimp [d]; omega) (by omega) (Finset.pair_comm ..) (by omega) (by omega)
    right
    constructor
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,u,Fin.natCast_self]
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,v,Fin.natCast_self]

variable {n : ℕ} [NeZero n]

theorem squares_then_hams (odd : Odd n) (pairs : ConsecutivePairs n)
    (b q h : ℕ) (total : b+4*q+h = n/2) :
    Realizes (Circulant n (Finset.Icc (b+1) (n/2))) (rep (q*n) 4 + rep h n) := by
  obtain ⟨k,hk⟩ := odd
  have sq := square_blocks (n := n) b q (by omega)
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs total
  rw [← complement_interval _ (by omega)] at tail
  have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc (b+4*q+1) (n/2) =
      Finset.Icc (b+1) (n/2) := by ext; simp; omega
  have short : Short n (Finset.Icc (b+1) (n/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc (b+4*q+1) (n/2)) := by
    rw [Finset.disjoint_left]; intro j hj hj'
    have := Finset.mem_Icc.mp hj
    have := Finset.mem_Icc.mp hj'
    omega
  exact union ▸ join_jumps (union.symm ▸ short) disj sq tail

end TwoHams
end

/- MixedRows -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleRow where
  a : ℕ
  b : ℕ
  c : ℕ

structure SquareRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure HamiltonRow where
  a : ℕ
  b : ℕ

def TriangleRow.labels (R : TriangleRow) := [R.a,R.b,R.c]
def SquareRow.labels (R : SquareRow) := [R.a,R.b,R.c,R.d]
def HamiltonRow.labels (R : HamiltonRow) := if R.b = 0 then [R.a] else [R.a,R.b]

def TriangleRow.valid (R : TriangleRow) (N : ℕ) := R.a+R.b=R.c ∨ R.a+R.b+R.c=N
def SquareRow.valid (R : SquareRow) := R.a+R.b=R.c+R.d
def HamiltonRow.valid (R : HamiltonRow) (N : ℕ) :=
  if R.b=0 then R.a.Coprime N else R.b=R.a+1 ∨ R.b=R.a+2 ∨ R.a.Coprime N ∧ R.b.Coprime N

instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by unfold TriangleRow.valid; infer_instance
instance SquareRow.decidableValid (R : SquareRow) : Decidable R.valid := by unfold SquareRow.valid; infer_instance
instance HamiltonRow.decidableValid (R : HamiltonRow) (N : ℕ) : Decidable (R.valid N) := by unfold HamiltonRow.valid; split <;> infer_instance

variable {n : ℕ} [NeZero n]

theorem TriangleRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (R : TriangleRow) (ok : R.valid N)
    (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep n 3) := by
  rcases R with ⟨a,b,c⟩
  simp [labels] at nd sh ⊢
  have sa := sh a (by simp)
  have sb := sh b (by simp)
  have sc := sh c (by simp)
  rcases ok with eq|eq
  · change a+b=c at eq
    subst c
    exact additive_triple sa.1 sb.1 nd.1.1 sc.2
  · change a+b+c=N at eq
    have sum : a+b+c=n := by omega
    have cycle := difference_triple sh nd.1.1 nd.2 nd.1.2 (0 : Fin n) a (a+b : ℕ) 0 a (a+b : ℕ)
      (by simp [stepEdge]) (by simp [stepEdge]) (by
        have h : ((a+b : ℕ) : Fin n)+(c : Fin n)=0 := by rw [← Nat.cast_add,sum,Fin.natCast_self]
        simp only [stepEdge,h])
    exact cycle

theorem SquareRow.realizes (R : SquareRow) (ok : R.valid) (nd : R.labels.Nodup)
    (sh : Short n R.labels.toFinset) : Realizes (Circulant n R.labels.toFinset) (rep n 4) := by
  rcases R with ⟨a,b,c,d⟩
  change a+b=c+d at ok
  simp [labels] at nd sh ⊢
  let S : Finset ℕ := {a,b,c,d}
  let G := Circulant n S
  let u : Fin n := ↑a
  let v : Fin n := ↑(a+b)
  let w : Fin n := ↑c
  have ea : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eb : s(u,v) = stepEdge u b := by simp [u,v,stepEdge]
  have ec : s(w,(0 : Fin n)) = stepEdge 0 c := by simp [w,stepEdge]
  have ed : s(v,w) = stepEdge w d := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    change s(w,((a+b : ℕ) : Fin n)) = s(w,((c : Fin n)+(d : Fin n)))
    rw [← Nat.cast_add,ok]
  have adj (x y p : Fin n) (k : ℕ) (hk : k ∈ S) (e : s(x,y) = stepEdge p k) : G.Adj x y :=
    (circulant_edge_iff sh s(x,y)).mpr ⟨k,hk,p,e⟩
  let path : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (by simp [S]) ea) (.cons (adj _ _ _ _ (by simp [S]) eb)
      (.cons (adj _ _ _ _ (by simp [S]) ed) (.cons (adj _ _ _ _ (by simp [S]) ec) .nil)))
  have cyc : path.IsCycle := by
    have ha := sh a (by simp)
    have hb := sh b (by simp)
    have hc := sh c (by simp)
    have hd := sh d (by simp)
    have va : u.val=a := Nat.mod_eq_of_lt (show a<n by omega)
    have vb : v.val=a+b := Nat.mod_eq_of_lt (show a+b<n by omega)
    have vc : w.val=c := Nat.mod_eq_of_lt (show c<n by omega)
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    simp [path,Fin.ext_iff,va,vb,vc]
    omega
  let cycle : Cycle G := ⟨_,path,cyc⟩
  let origin (k : ℕ) : Fin n := if k=b then u else if k=d then w else 0
  apply develop sh cycle origin
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,ea,eb,ec,ed,Finset.mem_insert,Finset.mem_singleton]
  simp only [origin]
  grind

theorem HamiltonRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (odd : Odd n) (pairs : ConsecutivePairs n)
    (R : HamiltonRow) (ok : R.valid N) (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep R.labels.length n) := by
  rcases R with ⟨a,b⟩
  have unit (x : ℕ) (h : x.Coprime N) : x.Coprime n := by
    rcases order with rfl|rfl
    · simpa using (show x=1 by simpa using h) ▸ Nat.coprime_one_left n
    · exact h
  by_cases z : b=0
  · simp [valid,z] at ok
    simp [labels,z,rep] at sh ⊢
    exact single_ham (sh a (by simp)) (unit a ok)
  · simp [valid,labels,z] at ok sh nd ⊢
    rcases ok with eq|eq|⟨ha,hb⟩
    · subst b
      exact pairs a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact distance_two_pair odd pairs a (sh a (by simp)).1 (sh (a+2) (by simp)).2
    · have both := coprime_hams {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

end TwoHams
end

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem closed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = stepEdge (o i) (d i)) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := Circulant n S
  have sh : Short n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (circulant_edge_iff sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : stepEdge (o i) (d i) = stepEdge (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (step_unique (short i) (short (i+1)) he).2
    exact (by decide : ∀ j : Fin 5, j ≠ j+1) i bad
  let p : G.Walk (x 0) (x 0) :=
    .cons (adj 0) (.cons (adj 1) (.cons (adj 2) (.cons (adj 3) (.cons (adj 4) .nil))))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have h01 := one 0
    have h12 := one 1
    have h23 := one 2
    have h34 := one 3
    have h40 := one 4
    have h02 := two 0
    have h13 := two 1
    have h24 := two 2
    have h30 := two 3
    have h41 := two 4
    change x 4 ≠ x 0 at h40
    change x 3 ≠ x 0 at h30
    change x 4 ≠ x 1 at h41
    constructor
    · change [x 1,x 2,x 3,x 4,x 0].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil]
      grind
    · exact (by decide : 3 ≤ 5)
  let c : Cycle G := ⟨_,p,hc⟩
  let start := fun k => o (Function.invFun d k)
  apply develop sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = stepEdge (start k) k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨d i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by
        simpa only [start, Function.leftInverse_invFun di i] using hi.trans (step i)⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i,by simpa only [start,Function.leftInverse_invFun di i, step] using he⟩
  rw [← src]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

theorem signed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply closed_quintuple d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]

end TwoHams
end

/- PentagonPlans -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure PentagonRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace PentagonRow

def labels (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def balanced (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.balanced := inferInstanceAs (Decidable (_ = _))

theorem realizes {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.balanced)
    (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.labels := by fin_cases i <;> simp [d,labels]
  have distinct : Function.Injective d := by
    simp [labels] at nd
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let positive : Fin 5 → Bool := ![true,true,true,false,false]
  let v (i : Fin 5) : Fin n := if positive i then ↑(d i) else -↑(d i)
  have bal := congrArg (fun t : ℕ => (t : Fin n)) ok
  change ((P.a+P.b+P.c : ℕ) : Fin n) = ((P.d+P.e : ℕ) : Fin n) at bal
  push_cast at bal
  have sum : v 0+v 1+v 2+v 3+v 4 = 0 := by
    change (P.a : Fin n)+P.b+P.c+-P.d+-P.e = 0
    rw [bal]; abel
  have S : Finset.univ.image d = P.labels.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ signed_quintuple d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem pentagon_rows {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.balanced) (nd : (L.flatMap PentagonRow.labels).Nodup)
    (sh : Short n (L.flatMap PentagonRow.labels).toFinset) :
    Realizes (Circulant n (L.flatMap PentagonRow.labels).toFinset) (rep (L.length*n) 5) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.realizes (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.labels.toFinset (L.flatMap PentagonRow.labels).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,rep,Multiset.replicate_add]
    exact join_jumps sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ jumps w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

theorem PentagonPlan.realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (P : PentagonPlan) (w r h : ℕ) (ok : P.Valid w r) (hw : 4 ≤ w) (hh : 2 ≤ h)
    (total : w+5*r+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  let H := Finset.Icc (B+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have frontUnion : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have bounded (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ B := by
    unfold jumps at hd
    dsimp [B]
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := fun {d} hd => by
    have := bounded d hd
    dsimp [B] at this
    apply Finset.mem_Icc.mpr; omega
  have union : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have b := bounded d hd
      simp [hd]; omega
    · dsimp [B]
      simp [hd]; omega
  have short : Short n (U \ jumps w) := by
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  have shA : Short n A := fun d hd => short d (union ▸ Finset.mem_union_left H hd)
  have shQD : Short n (Q ∪ D) := frontUnion.symm ▸ shA
  have dq : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro d hd dd
    have h := (List.nodup_append.mp nd).2.2
    apply h _ (List.mem_toFinset.mp hd) d _ rfl
    simpa [D] using dd
  have front := pentagon_rows P.rows balanced (List.nodup_append.mp nd).1
    (fun d hd => shQD d (Finset.mem_union_left D hd))
  have su := shQD P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := shQD P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have pair : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa only [D,eq] using pairs P.u su.1 (by omega : 2*(P.u+1)<n)
    · simpa only [D,eq] using distance_two_pair ⟨k,hk⟩ pairs P.u su.1 (by omega : 2*(P.u+2)<n)
  have packed := join_jumps shQD dq front pair
  rw [frontUnion,len] at packed
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs (w:=B) (h:=h-2) (by dsimp [B]; omega)
  rw [← complement_interval _ (by dsimp [B]; omega)] at tail
  have disj : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro d da dh
    have a := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp da).1).2
    have b := (Finset.mem_Icc.mp dh).1
    omega
  have full := join_jumps (union.symm ▸ short) disj packed tail
  rw [union,available_graph ⟨k,hk⟩ _ sub] at full
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_assoc,
    ← Multiset.replicate_add,show 2+(h-2)=h by omega] using full

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

end TwoHams
end

/- LangfordTriangles -/
section
namespace TwoHams

def TriangleBlock (d m : ℕ) : Prop := ∃ L : List TriangleRow,
  L.length = m ∧ (∀ P ∈ L, P.a+P.b=P.c) ∧ (L.flatMap TriangleRow.labels).Nodup ∧
    (L.flatMap TriangleRow.labels).toFinset = Finset.Icc (d+1) (d+3*m)

theorem LangfordBands.triangleBlock {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands (d+1) m b) :
    TriangleBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : TriangleRow :=
    let z := (b i.1).diff i.2
    ⟨z,d+m+(b i.1).lo i.2,d+m+(b i.1).hi i.2⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.a+P.b=P.c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [row,PairBand.diff] at *
    omega
  have nd : (L.flatMap TriangleRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp [TriangleRow.labels,row]; omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List TriangleRow) : (A.flatMap TriangleRow.labels).length = 3*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [TriangleRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

theorem odd_langford_triangles {d m : ℕ} (hd : 4 ≤ d+1) (room : 2*(d+1)-1 ≤ m)
    (cong : m%4 = (2*(d+1)-1)%4) : TriangleBlock d m := by
  obtain ⟨b,cert⟩ := odd_langford_bands hd room cong
  exact cert.triangleBlock

end TwoHams
end

/- MixedPlans -/
section
open SimpleGraph

namespace TwoHams

private theorem assemble_rows {n : ℕ} [NeZero n] {α : Type} (lab : α → List ℕ)
    (weight : α → ℕ) (k : ℕ) (L : List α)
    (one : ∀ a ∈ L, (lab a).Nodup → Short n (lab a).toFinset →
      Realizes (Circulant n (lab a).toFinset) (rep (weight a) k))
    (nd : (L.flatMap lab).Nodup) (sh : Short n (L.flatMap lab).toFinset) :
    Realizes (Circulant n (L.flatMap lab).toFinset) (rep (L.map weight).sum k) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons a L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append'] at nd
    have front := one a List.mem_cons_self nd.1 (fun x hx => sh _ (Finset.mem_union_left _ hx))
    have rest := ih (fun b h => one b (List.mem_cons_of_mem _ h)) nd.2.1
      (fun x hx => sh _ (Finset.mem_union_right _ hx))
    have disjoint : Disjoint (lab a).toFinset (L.flatMap lab).toFinset :=
      Finset.disjoint_left.mpr fun _ h h' => nd.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
    simpa only [List.map_cons,List.sum_cons,rep,Multiset.replicate_add] using join_jumps sh disjoint front rest

structure MixedPlan where
  triangles : List TriangleRow
  squares : List SquareRow
  hams : List HamiltonRow

def MixedPlan.labels (P : MixedPlan) :=
  P.triangles.flatMap TriangleRow.labels ++
    (P.squares.flatMap SquareRow.labels ++ P.hams.flatMap HamiltonRow.labels)

def MixedPlan.Valid (P : MixedPlan) (N w t q h : ℕ) :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum = h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    P.labels.Nodup ∧ P.labels.toFinset = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w

instance MixedPlan.decidableValid (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.Valid N w t q h) := by
  unfold MixedPlan.Valid
  infer_instance

private theorem sum_const {α : Type} (L : List α) (n : ℕ) :
    (L.map fun _ => n).sum = L.length*n := by induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem MixedPlan.prefix_graph {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    {N w t q h : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q h)
    (room : 2*(w+3*t+4*q+h)<n) :
    Realizes (Circulant n (Finset.Icc 1 (w+3*t+4*q+h) \ jumps w)) (bulk n t q 0 h) := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := ok
  let A := (P.triangles.flatMap TriangleRow.labels).toFinset
  let B := (P.squares.flatMap SquareRow.labels).toFinset
  let C := (P.hams.flatMap HamiltonRow.labels).toFinset
  have un : A ∪ (B ∪ C) = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w := by
    simpa [labels,A,B,C] using cov
  have sh : Short n (A ∪ (B ∪ C)) := by
    rw [un]
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  simp only [labels,List.nodup_append'] at nd
  have sa : Short n A := fun d hd => sh _ (Finset.mem_union_left _ hd)
  have sbc : Short n (B ∪ C) := fun d hd => sh _ (Finset.mem_union_right _ hd)
  have da : Disjoint A (B ∪ C) := by
    apply Finset.disjoint_left.mpr
    intro d hd h
    apply nd.2.2 (List.mem_toFinset.mp hd)
    simpa only [List.mem_append,Finset.mem_union,B,C,List.mem_toFinset] using h
  have db : Disjoint B C := Finset.disjoint_left.mpr fun _ h h' =>
    nd.2.1.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  have tri := assemble_rows TriangleRow.labels (fun _ => n) 3 P.triangles
    (fun a ha => a.realizes order (tv a ha)) nd.1 sa
  have sq := assemble_rows SquareRow.labels (fun _ => n) 4 P.squares
    (fun a ha => a.realizes (qv a ha)) nd.2.1.1 (fun d hd => sbc _ (Finset.mem_union_left _ hd))
  have ham := assemble_rows HamiltonRow.labels (fun a => a.labels.length) n P.hams
    (fun a ha => a.realizes order odd pairs (hv a ha)) nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := join_jumps sh da tri (join_jumps sbc db sq ham)
  rw [un,nh,sum_const,sum_const,nt,nq] at all
  simpa [bulk,parts,rep,add_assoc] using all

theorem MixedPlan.complete {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    {N w t q h q₀ h₀ : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (dq : q₀ ≤ q) (dh : h₀ ≤ h) (total : w+3*t+4*q+h = n/2) (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  let b := w+3*t+4*q₀+h₀
  obtain ⟨z,hz⟩ := odd
  have base := P.prefix_graph ⟨z,hz⟩ pairs order ok (by omega)
  have rest := squares_then_hams ⟨z,hz⟩ pairs b (q-q₀) (h-h₀) (by dsimp [b]; omega)
  let A := Finset.Icc 1 b \ jumps w
  let H := Finset.Icc (b+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have bound (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ b := by
    unfold jumps at hd; dsimp [b]; split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := by intro d hd; have := bound d hd; apply Finset.mem_Icc.mpr; dsimp [b] at this; omega
  have un : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have := bound d hd
      simp [hd]; omega
    · dsimp [b]; simp [hd]; omega
  have sh : Short n (U \ jumps w) := by intro d hd; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1; omega
  have dis : Disjoint A H := by
    rw [Finset.disjoint_left]; intro j ja jh
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ja).1).2
    have := (Finset.mem_Icc.mp jh).1
    omega
  have full := join_jumps (un.symm ▸ sh) dis base rest
  rw [un,available_graph ⟨z,hz⟩ _ sub] at full
  simp only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,add_zero] at full ⊢
  rw [show q*n=q₀*n+(q-q₀)*n by rw [← Nat.add_mul]; congr 1; omega,
    show h=h₀+(h-h₀) by omega,Multiset.replicate_add,Multiset.replicate_add]
  convert full using 1; ac_rfl

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- MixedExtend -/
section
namespace TwoHams

def MixedPlan.check (P : MixedPlan) (N w t q h : ℕ) : Prop :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum=h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    sameLabels P.labels (availableLabels w (w+3*t+4*q+h))

instance MixedPlan.decidableCheck (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.check N w t q h) := by unfold MixedPlan.check; infer_instance

theorem MixedPlan.valid_of_check {P : MixedPlan} {N w t q h : ℕ} (test : P.check N w t q h) :
    P.Valid N w t q h := by
  obtain ⟨nt,nq,nh,tv,qv,hv,sorted⟩ := test
  obtain ⟨nd,eq⟩ := verified_labels sorted
  exact ⟨nt,nq,nh,tv,qv,hv,nd,eq⟩

theorem MixedPlan.with_triangle_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2)
    (block : TriangleBlock (w+3*s+2) m) : ∃ Q : MixedPlan, Q.Valid 0 w (s+m) 0 2 := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := old
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : MixedPlan := { P with triangles := L ++ P.triangles }
  have labels : Q.labels = L.flatMap TriangleRow.labels ++ P.labels := by
    simp [Q,MixedPlan.labels,List.append_assoc]
  have oldB (x : ℕ) (hx : x ∈ P.labels) : x ≤ w+3*s+2 := by
    have t := List.mem_toFinset.mpr hx
    rw [cov] at t
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp t).1).2
    omega
  have newB (x : ℕ) (hx : x ∈ L.flatMap TriangleRow.labels) : w+3*s+2 < x := by
    have t := List.mem_toFinset.mpr hx
    rw [cover] at t
    exact (Finset.mem_Icc.mp t).1
  refine ⟨Q,?_,nq,nh,?_,qv,hv,?_,?_⟩
  · simp [Q,nt,ll,Nat.add_comm]
  · intro r hr
    rcases List.mem_append.mp hr with rL|rP
    · exact Or.inl (balanced r rL)
    · exact tv r rP
  · rw [labels,List.nodup_append']
    exact ⟨fresh,nd,fun x hx h' => (Nat.not_lt.mpr (oldB x h')) (newB x hx)⟩
  · rw [labels,List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

end TwoHams
end

namespace TwoHams

def Exceptional (n w t h : ℕ) : Prop :=
  w = 7 ∧ h = 2 ∧ ((n = 25 ∧ t = 1) ∨ (n = 31 ∧ t = 2))

end TwoHams

end SharedTwoHams
namespace ChildH1
open SharedTwoHams SharedTwoHams.TwoHams AlspachConjecture
/- MixedSmallCases -/
section
open SimpleGraph
namespace TwoHams.MixedSmall

private theorem from_certificate {n N w t q h a b : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (cert : ∃ P : MixedPlan, P.Valid N w t a b) (order : N=0 ∨ N=n)
    (qa : a ≤ q) (hb : b ≤ h) (total : w+3*t+4*q+h=n/2) (room : w+1 ≤ w+3*t+4*a+b) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  obtain ⟨P,ok⟩ := cert
  exact P.complete odd pairs order ok qa hb total room

private theorem c4_1_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 1 1 2 := by
  refine ⟨⟨[⟨5,6,11⟩],
      [⟨7,10,8,9⟩],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 1 0 4 := by
  refine ⟨⟨[⟨5,6,11⟩],
      [],
      [⟨7,8⟩, ⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_2_19 : ∃ P : MixedPlan, P.Valid 19 4 1 0 2 := by
  refine ⟨⟨[⟨5,6,8⟩],
      [],
      [⟨7,9⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_3_21 : ∃ P : MixedPlan, P.Valid 21 4 1 0 3 := by
  refine ⟨⟨[⟨5,6,10⟩],
      [],
      [⟨7,9⟩, ⟨8,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 2 1 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩],
      [⟨9,13,10,12⟩],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 2 0 4 := by
  refine ⟨⟨[⟨5,9,14⟩, ⟨6,7,13⟩],
      [],
      [⟨8,10⟩, ⟨11,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_2_25 : ∃ P : MixedPlan, P.Valid 25 4 2 0 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,10⟩],
      [],
      [⟨9,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_3_27 : ∃ P : MixedPlan, P.Valid 27 4 2 0 3 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,12⟩],
      [],
      [⟨9,10⟩, ⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 3 1 2 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨6,12,18⟩, ⟨7,10,17⟩],
      [⟨8,16,9,15⟩],
      [⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 3 0 4 := by
  refine ⟨⟨[⟨5,12,17⟩, ⟨6,10,16⟩, ⟨7,8,15⟩],
      [],
      [⟨9,11⟩, ⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_2_31 : ∃ P : MixedPlan, P.Valid 31 4 3 0 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩, ⟨9,10,12⟩],
      [],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_3_33 : ∃ P : MixedPlan, P.Valid 33 4 3 0 3 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩, ⟨9,10,14⟩],
      [],
      [⟨12,13⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 4 1 2 := by
  refine ⟨⟨[⟨5,17,22⟩, ⟨6,15,21⟩, ⟨7,13,20⟩, ⟨8,11,19⟩],
      [⟨12,18,14,16⟩],
      [⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 4 0 4 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨6,13,19⟩, ⟨7,11,18⟩, ⟨8,9,17⟩],
      [],
      [⟨10,12⟩, ⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_2_37 : ∃ P : MixedPlan, P.Valid 37 4 4 0 2 := by
  refine ⟨⟨[⟨5,13,18⟩, ⟨6,11,17⟩, ⟨7,9,16⟩, ⟨8,14,15⟩],
      [],
      [⟨10,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_3_39 : ∃ P : MixedPlan, P.Valid 39 4 4 0 3 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨6,12,18⟩, ⟨7,10,17⟩, ⟨11,13,15⟩],
      [],
      [⟨8,9⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 1 1 2 := by
  refine ⟨⟨[⟨5,7,12⟩],
      [⟨8,11,9,10⟩],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 1 0 4 := by
  refine ⟨⟨[⟨5,7,12⟩],
      [],
      [⟨8,9⟩, ⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_2_21 : ∃ P : MixedPlan, P.Valid 21 5 1 0 2 := by
  refine ⟨⟨[⟨5,7,9⟩],
      [],
      [⟨8,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_3_23 : ∃ P : MixedPlan, P.Valid 23 5 1 0 3 := by
  refine ⟨⟨[⟨5,7,11⟩],
      [],
      [⟨8,9⟩, ⟨10,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 2 1 2 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,17⟩],
      [⟨10,14,11,13⟩],
      [⟨15,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 2 0 4 := by
  refine ⟨⟨[⟨5,9,14⟩, ⟨7,8,15⟩],
      [],
      [⟨10,12⟩, ⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_2_27 : ∃ P : MixedPlan, P.Valid 27 5 2 0 2 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,10⟩],
      [],
      [⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_3_29 : ∃ P : MixedPlan, P.Valid 29 5 2 0 3 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,10,11⟩],
      [],
      [⟨9,13⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 3 1 2 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨7,12,19⟩, ⟨8,10,18⟩],
      [⟨13,17,14,16⟩],
      [⟨9,11⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 3 0 4 := by
  refine ⟨⟨[⟨5,10,15⟩, ⟨7,11,18⟩, ⟨8,9,17⟩],
      [],
      [⟨12,13⟩, ⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_2_33 : ∃ P : MixedPlan, P.Valid 33 5 3 0 2 := by
  refine ⟨⟨[⟨5,11,16⟩, ⟨7,8,15⟩, ⟨9,10,14⟩],
      [],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_3_35 : ∃ P : MixedPlan, P.Valid 35 5 3 0 3 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,17⟩, ⟨10,11,14⟩],
      [],
      [⟨13,15⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 4 1 2 := by
  refine ⟨⟨[⟨5,18,23⟩, ⟨7,15,22⟩, ⟨8,13,21⟩, ⟨9,11,20⟩],
      [⟨10,19,12,17⟩],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 4 0 4 := by
  refine ⟨⟨[⟨5,16,21⟩, ⟨7,11,18⟩, ⟨8,12,20⟩, ⟨9,10,19⟩],
      [],
      [⟨13,14⟩, ⟨15,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_2_39 : ∃ P : MixedPlan, P.Valid 39 5 4 0 2 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨7,11,18⟩, ⟨8,15,16⟩, ⟨9,13,17⟩],
      [],
      [⟨10,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_3_41 : ∃ P : MixedPlan, P.Valid 41 5 4 0 3 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨7,12,19⟩, ⟨8,10,18⟩, ⟨11,13,17⟩],
      [],
      [⟨9,16⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 5 1 2 := by
  refine ⟨⟨[⟨5,21,26⟩, ⟨7,18,25⟩, ⟨8,16,24⟩, ⟨9,14,23⟩, ⟨10,12,22⟩],
      [⟨11,17,13,15⟩],
      [⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 5 0 4 := by
  refine ⟨⟨[⟨5,19,24⟩, ⟨7,16,23⟩, ⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [],
      [⟨14,15⟩, ⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_2_45 : ∃ P : MixedPlan, P.Valid 45 5 5 0 2 := by
  refine ⟨⟨[⟨5,17,22⟩, ⟨7,14,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩, ⟨11,16,18⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_3_47 : ∃ P : MixedPlan, P.Valid 47 5 5 0 3 := by
  refine ⟨⟨[⟨5,18,23⟩, ⟨7,15,22⟩, ⟨8,13,21⟩, ⟨9,11,20⟩, ⟨12,16,19⟩],
      [],
      [⟨10,17⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 6 1 2 := by
  refine ⟨⟨[⟨5,24,29⟩, ⟨7,21,28⟩, ⟨8,19,27⟩, ⟨9,17,26⟩, ⟨10,15,25⟩, ⟨11,12,23⟩],
      [⟨16,22,18,20⟩],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 6 0 4 := by
  refine ⟨⟨[⟨5,22,27⟩, ⟨7,19,26⟩, ⟨8,13,21⟩, ⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [],
      [⟨15,17⟩, ⟨18,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_2_51 : ∃ P : MixedPlan, P.Valid 51 5 6 0 2 := by
  refine ⟨⟨[⟨5,20,25⟩, ⟨7,17,24⟩, ⟨8,15,23⟩, ⟨9,10,19⟩, ⟨11,18,22⟩, ⟨14,16,21⟩],
      [],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_3_53 : ∃ P : MixedPlan, P.Valid 53 5 6 0 3 := by
  refine ⟨⟨[⟨5,21,26⟩, ⟨7,18,25⟩, ⟨8,16,24⟩, ⟨9,11,20⟩, ⟨10,13,23⟩, ⟨14,17,22⟩],
      [],
      [⟨12,19⟩, ⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short4_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 1 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_1_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_1_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_1_0_2_19 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_1_0_3_21 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 2 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_2_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_2_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_2_0_2_25 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_2_0_3_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 3 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_3_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_3_0_2_31 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_3_0_3_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 4 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_4_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_4_0_2_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_4_0_3_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 1 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_1_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_1_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_1_0_2_21 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_1_0_3_23 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 2 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_2_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_2_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_2_0_2_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_2_0_3_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 3 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_3_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_3_0_2_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_3_0_3_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 4 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_4_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_4_0_2_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_4_0_3_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_5 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*5+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 5 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 5 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_5_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_5_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_5_0_2_45 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_5_0_3_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_6 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*6+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 6 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 6 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_6_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_6_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_6_0_2_51 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_6_0_3_53 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

theorem realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w t q h : ℕ) (hw : 4 ≤ w) (up : w ≤ 5) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ Exceptional n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl
    · exact short4_1 odd pairs q h hh total exc extra
    · exact short4_2 odd pairs q h hh total exc extra
    · exact short4_3 odd pairs q h hh total exc extra
    · exact short4_4 odd pairs q h hh total exc extra
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact short5_1 odd pairs q h hh total exc extra
    · exact short5_2 odd pairs q h hh total exc extra
    · exact short5_3 odd pairs q h hh total exc extra
    · exact short5_4 odd pairs q h hh total exc extra
    · exact short5_5 odd pairs q h hh total exc extra
    · exact short5_6 odd pairs q h hh total exc extra

end TwoHams.MixedSmall
end

/- MixedSchedule -/
section
namespace TwoHams.MixedTable

def seed (w t : ℕ) :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then 0 else a+1+(v+3-a%4)%4

def grows (w t : ℕ) :=
  let s := seed w t
  s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s

def Base (w t : ℕ) := ∃ P : MixedPlan, P.Valid 0 w t 0 2

theorem extend_to_all {w : ℕ} (lookup : ∀ t, 4 ≤ w → w ≤ 8 → (t=0 ∨ 2*w-4<t) → ¬ grows w t → Base w t)
    {t : ℕ} (hw : 4 ≤ w) (up : w ≤ 8) (ht : t=0 ∨ 2*w-4<t) : Base w t := by
  by_cases large : grows w t
  · let s := seed w t
    have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := large
    have span : s=0 ∨ 2*w-4<s := by dsimp [s,seed]; split_ifs <;> omega
    have le : s ≤ 2*w := by dsimp [s,seed]; split_ifs <;> omega
    have early : ¬ grows w s := by unfold grows; omega
    obtain ⟨P,ok⟩ := lookup _ hw up span early
    have cong : (t-s)%4 = (2*((w+3*s+2)+1)-1)%4 := by
      dsimp [s,seed] at room ⊢
      split_ifs at room ⊢ <;> omega
    have block := odd_langford_triangles (by omega : 4 ≤ w+3*s+2+1) room.2 cong
    obtain ⟨Q,hQ⟩ := MixedPlan.with_triangle_block ok block
    exact ⟨Q,by simpa only [Nat.add_sub_of_le room.1] using hQ⟩
  · exact lookup t hw up ht large

end TwoHams.MixedTable
end

/- MixedPrefix4 -/
section
namespace TwoHams.MixedTable

private def prefix4 : ℕ → MixedPlan
  | 0 => ⟨[],[],[⟨5,6⟩]⟩
  | 5 => ⟨[⟨5,14,19⟩, ⟨6,12,18⟩, ⟨7,13,20⟩, ⟨8,9,17⟩, ⟨10,11,21⟩],[],[⟨15,16⟩]⟩
  | 6 => ⟨[⟨5,14,19⟩, ⟨6,18,24⟩, ⟨7,16,23⟩, ⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],[],[⟨15,17⟩]⟩
  | 7 => ⟨[⟨5,17,22⟩, ⟨6,19,25⟩, ⟨7,13,20⟩, ⟨8,10,18⟩, ⟨9,15,24⟩, ⟨11,16,27⟩,
      ⟨12,14,26⟩],[],[⟨21,23⟩]⟩
  | 8 => ⟨[⟨5,24,29⟩, ⟨6,15,21⟩, ⟨7,18,25⟩, ⟨8,11,19⟩, ⟨9,17,26⟩, ⟨10,20,30⟩,
      ⟨12,16,28⟩, ⟨13,14,27⟩],[],[⟨22,23⟩]⟩
  | 9 => ⟨[⟨5,20,25⟩, ⟨6,24,30⟩, ⟨7,21,28⟩, ⟨8,18,26⟩, ⟨9,23,32⟩, ⟨10,17,27⟩,
      ⟨11,22,33⟩, ⟨12,19,31⟩, ⟨13,16,29⟩],[],[⟨14,15⟩]⟩
  | 10 => ⟨[⟨5,16,21⟩, ⟨6,26,32⟩, ⟨7,29,36⟩, ⟨8,23,31⟩, ⟨9,13,22⟩, ⟨10,24,34⟩,
      ⟨11,17,28⟩, ⟨12,18,30⟩, ⟨14,19,33⟩, ⟨15,20,35⟩],[],[⟨25,27⟩]⟩
  | 11 => ⟨[⟨5,27,32⟩, ⟨6,30,36⟩, ⟨7,24,31⟩, ⟨8,21,29⟩, ⟨9,17,26⟩, ⟨10,18,28⟩,
      ⟨11,14,25⟩, ⟨12,22,34⟩, ⟨13,20,33⟩, ⟨15,23,38⟩, ⟨16,19,35⟩],[],[⟨37,39⟩]⟩
  | 12 => ⟨[⟨5,27,32⟩, ⟨6,19,25⟩, ⟨7,35,42⟩, ⟨8,22,30⟩, ⟨9,28,37⟩, ⟨10,21,31⟩,
      ⟨11,23,34⟩, ⟨12,24,36⟩, ⟨13,26,39⟩, ⟨14,15,29⟩, ⟨16,17,33⟩, ⟨18,20,38⟩],[],[⟨40,41⟩]⟩
  | 14 => ⟨[⟨5,23,28⟩, ⟨6,26,32⟩, ⟨7,41,48⟩, ⟨8,39,47⟩, ⟨9,24,33⟩, ⟨10,35,45⟩,
      ⟨11,20,31⟩, ⟨12,34,46⟩, ⟨13,17,30⟩, ⟨14,29,43⟩, ⟨15,27,42⟩, ⟨16,21,37⟩,
      ⟨18,22,40⟩, ⟨19,25,44⟩],[],[⟨36,38⟩]⟩
  | 15 => ⟨[⟨5,41,46⟩, ⟨6,36,42⟩, ⟨7,32,39⟩, ⟨8,26,34⟩, ⟨9,40,49⟩, ⟨10,38,48⟩,
      ⟨11,33,44⟩, ⟨12,31,43⟩, ⟨13,17,30⟩, ⟨14,15,29⟩, ⟨16,35,51⟩, ⟨18,19,37⟩,
      ⟨20,27,47⟩, ⟨21,24,45⟩, ⟨22,28,50⟩],[],[⟨23,25⟩]⟩
  | 16 => ⟨[⟨5,28,33⟩, ⟨6,42,48⟩, ⟨7,24,31⟩, ⟨8,37,45⟩, ⟨9,43,52⟩, ⟨10,41,51⟩,
      ⟨11,29,40⟩, ⟨12,32,44⟩, ⟨13,25,38⟩, ⟨14,22,36⟩, ⟨15,34,49⟩, ⟨16,23,39⟩,
      ⟨17,18,35⟩, ⟨19,27,46⟩, ⟨20,30,50⟩, ⟨21,26,47⟩],[],[⟨53,54⟩]⟩
  | 18 => ⟨[⟨5,10,15⟩, ⟨6,41,47⟩, ⟨7,46,53⟩, ⟨8,24,32⟩, ⟨9,50,59⟩, ⟨11,40,51⟩,
      ⟨12,30,42⟩, ⟨13,39,52⟩, ⟨14,31,45⟩, ⟨16,44,60⟩, ⟨17,38,55⟩, ⟨18,25,43⟩,
      ⟨19,29,48⟩, ⟨20,36,56⟩, ⟨21,37,58⟩, ⟨22,27,49⟩, ⟨23,34,57⟩, ⟨26,28,54⟩],[],[⟨33,35⟩]⟩
  | 19 => ⟨[⟨5,47,52⟩, ⟨6,17,23⟩, ⟨7,43,50⟩, ⟨8,40,48⟩, ⟨9,29,38⟩, ⟨10,39,49⟩,
      ⟨11,46,57⟩, ⟨12,24,36⟩, ⟨13,21,34⟩, ⟨14,41,55⟩, ⟨15,45,60⟩, ⟨16,42,58⟩,
      ⟨18,26,44⟩, ⟨19,37,56⟩, ⟨20,31,51⟩, ⟨22,32,54⟩, ⟨25,28,53⟩, ⟨27,35,62⟩,
      ⟨30,33,63⟩],[],[⟨59,61⟩]⟩
  | 20 => ⟨[⟨5,41,46⟩, ⟨6,50,56⟩, ⟨7,37,44⟩, ⟨8,40,48⟩, ⟨9,12,21⟩, ⟨10,53,63⟩,
      ⟨11,51,62⟩, ⟨13,47,60⟩, ⟨14,35,49⟩, ⟨15,42,57⟩, ⟨16,36,52⟩, ⟨17,28,45⟩,
      ⟨18,20,38⟩, ⟨19,24,43⟩, ⟨22,39,61⟩, ⟨23,32,55⟩, ⟨25,29,54⟩, ⟨26,33,59⟩,
      ⟨27,31,58⟩, ⟨30,34,64⟩],[],[⟨65,66⟩]⟩
  | 22 => ⟨[⟨5,53,58⟩, ⟨6,28,34⟩, ⟨7,30,37⟩, ⟨8,32,40⟩, ⟨9,62,71⟩, ⟨10,55,65⟩,
      ⟨11,43,54⟩, ⟨12,24,36⟩, ⟨13,51,64⟩, ⟨14,42,56⟩, ⟨15,52,67⟩, ⟨16,17,33⟩,
      ⟨18,45,63⟩, ⟨19,47,66⟩, ⟨20,39,59⟩, ⟨21,49,70⟩, ⟨22,35,57⟩, ⟨23,38,61⟩,
      ⟨25,44,69⟩, ⟨26,46,72⟩, ⟨27,41,68⟩, ⟨29,31,60⟩],[],[⟨48,50⟩]⟩
  | 23 => ⟨[⟨5,45,50⟩, ⟨6,37,43⟩, ⟨7,40,47⟩, ⟨8,66,74⟩, ⟨9,64,73⟩, ⟨10,62,72⟩,
      ⟨11,60,71⟩, ⟨12,58,70⟩, ⟨13,56,69⟩, ⟨14,53,67⟩, ⟨15,29,44⟩, ⟨16,36,52⟩,
      ⟨17,32,49⟩, ⟨18,28,46⟩, ⟨19,22,41⟩, ⟨20,39,59⟩, ⟨21,42,63⟩, ⟨23,38,61⟩,
      ⟨24,30,54⟩, ⟨25,26,51⟩, ⟨27,48,75⟩, ⟨31,34,65⟩, ⟨33,35,68⟩],[],[⟨55,57⟩]⟩
  | 24 => ⟨[⟨5,52,57⟩, ⟨6,53,59⟩, ⟨7,56,63⟩, ⟨8,36,44⟩, ⟨9,67,76⟩, ⟨10,45,55⟩,
      ⟨11,62,73⟩, ⟨14,51,65⟩, ⟨15,60,75⟩, ⟨16,17,33⟩, ⟨18,23,41⟩, ⟨19,49,68⟩,
      ⟨20,34,54⟩, ⟨21,37,58⟩, ⟨22,48,70⟩, ⟨24,40,64⟩, ⟨25,46,71⟩, ⟨26,35,61⟩,
      ⟨27,50,77⟩, ⟨28,38,66⟩, ⟨29,43,72⟩, ⟨30,39,69⟩, ⟨31,47,78⟩, ⟨32,42,74⟩],[],[⟨12,13⟩]⟩
  | 26 => ⟨[⟨5,65,70⟩, ⟨6,78,84⟩, ⟨7,52,59⟩, ⟨8,75,83⟩, ⟨9,73,82⟩, ⟨10,56,66⟩,
      ⟨11,43,54⟩, ⟨12,49,61⟩, ⟨13,22,35⟩, ⟨14,37,51⟩, ⟨15,45,60⟩, ⟨16,18,34⟩,
      ⟨17,47,64⟩, ⟨19,57,76⟩, ⟨20,38,58⟩, ⟨21,41,62⟩, ⟨23,30,53⟩, ⟨24,39,63⟩,
      ⟨25,42,67⟩, ⟨26,55,81⟩, ⟨27,44,71⟩, ⟨28,40,68⟩, ⟨29,50,79⟩, ⟨31,46,77⟩,
      ⟨32,48,80⟩, ⟨33,36,69⟩],[],[⟨72,74⟩]⟩
  | 27 => ⟨[⟨5,77,82⟩, ⟨6,62,68⟩, ⟨7,59,66⟩, ⟨8,56,64⟩, ⟨9,67,76⟩, ⟨10,73,83⟩,
      ⟨11,44,55⟩, ⟨12,45,57⟩, ⟨13,72,85⟩, ⟨14,70,84⟩, ⟨15,48,63⟩, ⟨16,65,81⟩,
      ⟨17,30,47⟩, ⟨18,33,51⟩, ⟨19,50,69⟩, ⟨20,29,49⟩, ⟨21,54,75⟩, ⟨22,58,80⟩,
      ⟨23,37,60⟩, ⟨24,28,52⟩, ⟨26,35,61⟩, ⟨31,43,74⟩, ⟨32,39,71⟩, ⟨34,53,87⟩,
      ⟨36,42,78⟩, ⟨38,41,79⟩, ⟨40,46,86⟩],[],[⟨25,27⟩]⟩
  | 28 => ⟨[⟨5,70,75⟩, ⟨6,66,72⟩, ⟨7,8,15⟩, ⟨9,10,19⟩, ⟨11,63,74⟩, ⟨12,55,67⟩,
      ⟨13,64,77⟩, ⟨14,59,73⟩, ⟨16,65,81⟩, ⟨17,27,44⟩, ⟨18,50,68⟩, ⟨20,41,61⟩,
      ⟨21,48,69⟩, ⟨22,56,78⟩, ⟨23,53,76⟩, ⟨24,62,86⟩, ⟨25,60,85⟩, ⟨26,31,57⟩,
      ⟨28,51,79⟩, ⟨29,54,83⟩, ⟨30,58,88⟩, ⟨34,46,80⟩, ⟨35,36,71⟩, ⟨37,47,84⟩,
      ⟨38,52,90⟩, ⟨39,43,82⟩, ⟨40,49,89⟩, ⟨42,45,87⟩],[],[⟨32,33⟩]⟩
  | 30 => ⟨[⟨5,71,76⟩, ⟨6,18,24⟩, ⟨7,77,84⟩, ⟨8,12,20⟩, ⟨9,46,55⟩, ⟨10,48,58⟩,
      ⟨11,75,86⟩, ⟨13,53,66⟩, ⟨14,69,83⟩, ⟨15,52,67⟩, ⟨16,54,70⟩, ⟨17,56,73⟩,
      ⟨19,63,82⟩, ⟨21,28,49⟩, ⟨22,68,90⟩, ⟨23,57,80⟩, ⟨25,64,89⟩, ⟨26,62,88⟩,
      ⟨27,65,92⟩, ⟨29,50,79⟩, ⟨30,31,61⟩, ⟨32,42,74⟩, ⟨33,39,72⟩, ⟨34,59,93⟩,
      ⟨35,60,95⟩, ⟨36,45,81⟩, ⟨37,41,78⟩, ⟨38,47,85⟩, ⟨40,51,91⟩, ⟨43,44,87⟩],[],[⟨94,96⟩]⟩
  | 31 => ⟨[⟨5,61,66⟩, ⟨6,63,69⟩, ⟨7,28,35⟩, ⟨8,67,75⟩, ⟨9,50,59⟩, ⟨10,85,95⟩,
      ⟨11,73,84⟩, ⟨12,82,94⟩, ⟨13,80,93⟩, ⟨14,34,48⟩, ⟨15,74,89⟩, ⟨16,71,87⟩,
      ⟨17,51,68⟩, ⟨18,42,60⟩, ⟨19,53,72⟩, ⟨20,76,96⟩, ⟨21,43,64⟩, ⟨22,56,78⟩,
      ⟨23,24,47⟩, ⟨25,45,70⟩, ⟨26,57,83⟩, ⟨27,31,58⟩, ⟨29,62,91⟩, ⟨30,49,79⟩,
      ⟨32,54,86⟩, ⟨33,65,98⟩, ⟨36,52,88⟩, ⟨37,55,92⟩, ⟨38,39,77⟩, ⟨40,41,81⟩,
      ⟨44,46,90⟩],[],[⟨97,99⟩]⟩
  | 32 => ⟨[⟨5,95,100⟩, ⟨6,57,63⟩, ⟨7,48,55⟩, ⟨8,59,67⟩, ⟨9,47,56⟩, ⟨10,52,62⟩,
      ⟨11,87,98⟩, ⟨12,85,97⟩, ⟨13,83,96⟩, ⟨14,80,94⟩, ⟨15,77,92⟩, ⟨16,74,90⟩,
      ⟨17,71,88⟩, ⟨18,64,82⟩, ⟨19,60,79⟩, ⟨20,61,81⟩, ⟨21,72,93⟩, ⟨22,69,91⟩,
      ⟨23,43,66⟩, ⟨24,30,54⟩, ⟨25,28,53⟩, ⟨26,44,70⟩, ⟨27,38,65⟩, ⟨29,39,68⟩,
      ⟨31,58,89⟩, ⟨32,46,78⟩, ⟨33,51,84⟩, ⟨34,42,76⟩, ⟨35,40,75⟩, ⟨36,37,73⟩,
      ⟨41,45,86⟩, ⟨49,50,99⟩],[],[⟨101,102⟩]⟩
  | 34 => ⟨[⟨5,89,94⟩, ⟨6,95,101⟩, ⟨7,93,100⟩, ⟨8,13,21⟩, ⟨9,57,66⟩, ⟨10,88,98⟩,
      ⟨11,18,29⟩, ⟨12,74,86⟩, ⟨14,69,83⟩, ⟨15,26,41⟩, ⟨16,80,96⟩, ⟨17,75,92⟩,
      ⟨19,72,91⟩, ⟨20,82,102⟩, ⟨22,54,76⟩, ⟨23,44,67⟩, ⟨24,55,79⟩, ⟨25,46,71⟩,
      ⟨27,63,90⟩, ⟨28,49,77⟩, ⟨30,48,78⟩, ⟨31,50,81⟩, ⟨32,52,84⟩, ⟨33,70,103⟩,
      ⟨34,53,87⟩, ⟨35,64,99⟩, ⟨36,37,73⟩, ⟨38,68,106⟩, ⟨39,58,97⟩, ⟨40,65,105⟩,
      ⟨42,43,85⟩, ⟨45,59,104⟩, ⟨47,61,108⟩, ⟨51,56,107⟩],[],[⟨60,62⟩]⟩
  | 35 => ⟨[⟨5,78,83⟩, ⟨6,66,72⟩, ⟨7,56,63⟩, ⟨8,62,70⟩, ⟨9,86,95⟩, ⟨10,16,26⟩,
      ⟨11,74,85⟩, ⟨12,93,105⟩, ⟨13,91,104⟩, ⟨14,87,101⟩, ⟨15,35,50⟩, ⟨17,89,106⟩,
      ⟨18,57,75⟩, ⟨19,71,90⟩, ⟨20,44,64⟩, ⟨21,46,67⟩, ⟨22,55,77⟩, ⟨23,61,84⟩,
      ⟨24,68,92⟩, ⟨25,28,53⟩, ⟨27,81,108⟩, ⟨29,82,111⟩, ⟨30,80,110⟩, ⟨31,76,107⟩,
      ⟨32,33,65⟩, ⟨34,39,73⟩, ⟨36,58,94⟩, ⟨37,42,79⟩, ⟨38,60,98⟩, ⟨40,69,109⟩,
      ⟨41,47,88⟩, ⟨43,59,102⟩, ⟨45,51,96⟩, ⟨48,52,100⟩, ⟨49,54,103⟩],[],[⟨97,99⟩]⟩
  | 36 => ⟨[⟨5,65,70⟩, ⟨6,60,66⟩, ⟨7,72,79⟩, ⟨8,37,45⟩, ⟨9,39,48⟩, ⟨10,52,62⟩,
      ⟨11,99,110⟩, ⟨12,97,109⟩, ⟨13,95,108⟩, ⟨14,92,106⟩, ⟨15,89,104⟩, ⟨16,86,102⟩,
      ⟨17,83,100⟩, ⟨18,80,98⟩, ⟨19,77,96⟩, ⟨20,56,76⟩, ⟨21,64,85⟩, ⟨22,53,75⟩,
      ⟨23,34,57⟩, ⟨24,69,93⟩, ⟨25,78,103⟩, ⟨26,61,87⟩, ⟨27,47,74⟩, ⟨28,63,91⟩,
      ⟨29,55,84⟩, ⟨30,38,68⟩, ⟨31,81,112⟩, ⟨32,41,73⟩, ⟨33,49,82⟩, ⟨35,59,94⟩,
      ⟨36,71,107⟩, ⟨40,50,90⟩, ⟨42,46,88⟩, ⟨43,58,101⟩, ⟨44,67,111⟩, ⟨51,54,105⟩],[],[⟨113,114⟩]⟩
  | 38 => ⟨[⟨5,58,63⟩, ⟨6,54,60⟩, ⟨7,103,110⟩, ⟨8,108,116⟩, ⟨9,59,68⟩, ⟨10,72,82⟩,
      ⟨11,102,113⟩, ⟨12,99,111⟩, ⟨13,76,89⟩, ⟨14,100,114⟩, ⟨15,69,84⟩, ⟨16,104,120⟩,
      ⟨17,70,87⟩, ⟨18,67,85⟩, ⟨19,88,107⟩, ⟨20,92,112⟩, ⟨21,53,74⟩, ⟨22,55,77⟩,
      ⟨23,86,109⟩, ⟨24,93,117⟩, ⟨25,80,105⟩, ⟨26,49,75⟩, ⟨27,64,91⟩, ⟨28,78,106⟩,
      ⟨29,52,81⟩, ⟨30,31,61⟩, ⟨32,33,65⟩, ⟨34,62,96⟩, ⟨35,66,101⟩, ⟨37,46,83⟩,
      ⟨39,56,95⟩, ⟨40,79,119⟩, ⟨41,57,98⟩, ⟨42,48,90⟩, ⟨43,51,94⟩, ⟨44,71,115⟩,
      ⟨45,73,118⟩, ⟨47,50,97⟩],[],[⟨36,38⟩]⟩
  | 39 => ⟨[⟨5,58,63⟩, ⟨6,70,76⟩, ⟨7,59,66⟩, ⟨8,27,35⟩, ⟨9,112,121⟩, ⟨10,99,109⟩,
      ⟨11,108,119⟩, ⟨12,62,74⟩, ⟨13,104,117⟩, ⟨14,101,115⟩, ⟨15,98,113⟩, ⟨16,95,111⟩,
      ⟨17,73,90⟩, ⟨18,89,107⟩, ⟨19,86,105⟩, ⟨20,83,103⟩, ⟨21,81,102⟩, ⟨22,78,100⟩,
      ⟨23,57,80⟩, ⟨24,82,106⟩, ⟨25,72,97⟩, ⟨26,61,87⟩, ⟨28,32,60⟩, ⟨29,56,85⟩,
      ⟨30,45,75⟩, ⟨31,65,96⟩, ⟨33,44,77⟩, ⟨34,37,71⟩, ⟨36,48,84⟩, ⟨38,53,91⟩,
      ⟨39,49,88⟩, ⟨40,52,92⟩, ⟨41,79,120⟩, ⟨42,68,110⟩, ⟨43,51,94⟩, ⟨46,47,93⟩,
      ⟨50,64,114⟩, ⟨54,69,123⟩, ⟨55,67,122⟩],[],[⟨116,118⟩]⟩
  | 40 => ⟨[⟨5,48,53⟩, ⟨6,118,124⟩, ⟨7,96,103⟩, ⟨8,77,85⟩, ⟨9,66,75⟩, ⟨10,83,93⟩,
      ⟨11,111,122⟩, ⟨12,109,121⟩, ⟨13,102,115⟩, ⟨14,98,112⟩, ⟨15,101,116⟩, ⟨16,84,100⟩,
      ⟨17,82,99⟩, ⟨18,92,110⟩, ⟨19,89,108⟩, ⟨20,86,106⟩, ⟨21,104,125⟩, ⟨22,45,67⟩,
      ⟨23,74,97⟩, ⟨24,47,71⟩, ⟨25,36,61⟩, ⟨26,87,113⟩, ⟨27,54,81⟩, ⟨28,60,88⟩,
      ⟨29,41,70⟩, ⟨30,49,79⟩, ⟨31,95,126⟩, ⟨32,37,69⟩, ⟨33,58,91⟩, ⟨34,42,76⟩,
      ⟨35,43,78⟩, ⟨38,56,94⟩, ⟨39,51,90⟩, ⟨40,80,120⟩, ⟨44,63,107⟩, ⟨46,59,105⟩,
      ⟨50,64,114⟩, ⟨52,65,117⟩, ⟨55,68,123⟩, ⟨57,62,119⟩],[],[⟨72,73⟩]⟩
  | 42 => ⟨[⟨5,102,107⟩, ⟨6,68,74⟩, ⟨7,99,106⟩, ⟨8,50,58⟩, ⟨9,82,91⟩, ⟨10,116,126⟩,
      ⟨11,118,129⟩, ⟨12,61,73⟩, ⟨13,56,69⟩, ⟨14,109,123⟩, ⟨15,27,42⟩, ⟨16,101,117⟩,
      ⟨17,93,110⟩, ⟨18,96,114⟩, ⟨19,62,81⟩, ⟨20,40,60⟩, ⟨21,24,45⟩, ⟨22,89,111⟩,
      ⟨23,52,75⟩, ⟨25,79,104⟩, ⟨26,71,97⟩, ⟨28,57,85⟩, ⟨29,90,119⟩, ⟨30,92,122⟩,
      ⟨31,77,108⟩, ⟨32,95,127⟩, ⟨33,87,120⟩, ⟨34,49,83⟩, ⟨35,80,115⟩, ⟨36,94,130⟩,
      ⟨37,63,100⟩, ⟨38,65,103⟩, ⟨39,86,125⟩, ⟨41,64,105⟩, ⟨43,88,131⟩, ⟨44,84,128⟩,
      ⟨46,67,113⟩, ⟨47,51,98⟩, ⟨48,76,124⟩, ⟨53,59,112⟩, ⟨54,78,132⟩, ⟨55,66,121⟩],[],[⟨70,72⟩]⟩
  | 43 => ⟨[⟨5,82,87⟩, ⟨6,73,79⟩, ⟨7,21,28⟩, ⟨8,59,67⟩, ⟨9,57,66⟩, ⟨10,97,107⟩,
      ⟨11,120,131⟩, ⟨12,118,130⟩, ⟨13,81,94⟩, ⟨14,113,127⟩, ⟨15,110,125⟩, ⟨16,119,135⟩,
      ⟨17,104,121⟩, ⟨18,45,63⟩, ⟨19,98,117⟩, ⟨20,95,115⟩, ⟨22,112,134⟩, ⟨23,88,111⟩,
      ⟨24,61,85⟩, ⟨25,83,108⟩, ⟨26,77,103⟩, ⟨27,51,78⟩, ⟨29,80,109⟩, ⟨30,76,106⟩,
      ⟨31,91,122⟩, ⟨32,69,101⟩, ⟨33,72,105⟩, ⟨34,65,99⟩, ⟨35,89,124⟩, ⟨36,60,96⟩,
      ⟨37,53,90⟩, ⟨38,48,86⟩, ⟨40,92,132⟩, ⟨42,74,116⟩, ⟨43,71,114⟩, ⟨44,56,100⟩,
      ⟨46,47,93⟩, ⟨49,84,133⟩, ⟨50,52,102⟩, ⟨54,75,129⟩, ⟨55,68,123⟩, ⟨58,70,128⟩,
      ⟨62,64,126⟩],[],[⟨39,41⟩]⟩
  | 44 => ⟨[⟨5,95,100⟩, ⟨6,77,83⟩, ⟨7,72,79⟩, ⟨8,59,67⟩, ⟨9,66,75⟩, ⟨10,125,135⟩,
      ⟨11,123,134⟩, ⟨12,121,133⟩, ⟨13,119,132⟩, ⟨14,116,130⟩, ⟨15,113,128⟩, ⟨16,110,126⟩,
      ⟨17,107,124⟩, ⟨18,104,122⟩, ⟨19,101,120⟩, ⟨20,98,118⟩, ⟨21,96,117⟩, ⟨22,93,115⟩,
      ⟨23,91,114⟩, ⟨24,87,111⟩, ⟨25,80,105⟩, ⟨26,58,84⟩, ⟨27,81,108⟩, ⟨28,62,90⟩,
      ⟨29,74,103⟩, ⟨30,64,94⟩, ⟨31,39,70⟩, ⟨32,65,97⟩, ⟨33,73,106⟩, ⟨34,52,86⟩,
      ⟨35,50,85⟩, ⟨36,40,76⟩, ⟨37,41,78⟩, ⟨38,44,82⟩, ⟨42,47,89⟩, ⟨43,49,92⟩,
      ⟨45,57,102⟩, ⟨46,53,99⟩, ⟨48,88,136⟩, ⟨51,61,112⟩, ⟨54,55,109⟩, ⟨56,71,127⟩,
      ⟨60,69,129⟩, ⟨63,68,131⟩],[],[⟨137,138⟩]⟩
  | 46 => ⟨[⟨5,41,46⟩, ⟨6,130,136⟩, ⟨7,55,62⟩, ⟨8,44,52⟩, ⟨9,105,114⟩, ⟨10,12,22⟩,
      ⟨11,83,94⟩, ⟨13,98,111⟩, ⟨14,127,141⟩, ⟨15,109,124⟩, ⟨16,92,108⟩, ⟨17,126,143⟩,
      ⟨18,89,107⟩, ⟨19,100,119⟩, ⟨20,53,73⟩, ⟨21,110,131⟩, ⟨23,90,113⟩, ⟨24,96,120⟩,
      ⟨25,87,112⟩, ⟨26,77,103⟩, ⟨27,68,95⟩, ⟨28,48,76⟩, ⟨29,42,71⟩, ⟨30,88,118⟩,
      ⟨31,91,122⟩, ⟨32,38,70⟩, ⟨33,82,115⟩, ⟨34,65,99⟩, ⟨35,45,80⟩, ⟨36,97,133⟩,
      ⟨37,102,139⟩, ⟨39,93,132⟩, ⟨40,81,121⟩, ⟨43,101,144⟩, ⟨47,69,116⟩, ⟨49,85,134⟩,
      ⟨50,75,125⟩, ⟨51,86,137⟩, ⟨54,63,117⟩, ⟨56,79,135⟩, ⟨57,72,129⟩, ⟨58,84,142⟩,
      ⟨59,64,123⟩, ⟨60,78,138⟩, ⟨61,67,128⟩, ⟨66,74,140⟩],[],[⟨104,106⟩]⟩
  | 47 => ⟨[⟨5,57,62⟩, ⟨6,121,127⟩, ⟨7,26,33⟩, ⟨8,100,108⟩, ⟨9,68,77⟩, ⟨10,76,86⟩,
      ⟨11,74,85⟩, ⟨12,130,142⟩, ⟨13,128,141⟩, ⟨14,98,112⟩, ⟨15,122,137⟩, ⟨16,119,135⟩,
      ⟨17,116,133⟩, ⟨18,113,131⟩, ⟨19,92,111⟩, ⟨20,89,109⟩, ⟨21,105,126⟩, ⟨22,48,70⟩,
      ⟨23,60,83⟩, ⟨24,66,90⟩, ⟨25,95,120⟩, ⟨27,96,123⟩, ⟨28,78,106⟩, ⟨29,43,72⟩,
      ⟨30,110,140⟩, ⟨31,56,87⟩, ⟨32,107,139⟩, ⟨34,35,69⟩, ⟨36,65,101⟩, ⟨37,99,136⟩,
      ⟨38,80,118⟩, ⟨39,75,114⟩, ⟨40,41,81⟩, ⟨42,46,88⟩, ⟨44,103,147⟩, ⟨45,84,129⟩,
      ⟨47,97,144⟩, ⟨49,94,143⟩, ⟨50,82,132⟩, ⟨51,64,115⟩, ⟨52,73,125⟩, ⟨53,93,146⟩,
      ⟨54,91,145⟩, ⟨55,79,134⟩, ⟨58,59,117⟩, ⟨61,63,124⟩, ⟨67,71,138⟩],[],[⟨102,104⟩]⟩
  | 50 => ⟨[⟨5,103,108⟩, ⟨6,101,107⟩, ⟨7,146,153⟩, ⟨8,27,35⟩, ⟨9,67,76⟩, ⟨10,95,105⟩,
      ⟨11,25,36⟩, ⟨12,92,104⟩, ⟨13,125,138⟩, ⟨14,83,97⟩, ⟨15,99,114⟩, ⟨16,134,150⟩,
      ⟨17,21,38⟩, ⟨18,111,129⟩, ⟨19,123,142⟩, ⟨20,131,151⟩, ⟨22,121,143⟩, ⟨23,132,155⟩,
      ⟨24,112,136⟩, ⟨26,96,122⟩, ⟨28,102,130⟩, ⟨29,98,127⟩, ⟨30,85,115⟩, ⟨31,110,141⟩,
      ⟨32,120,152⟩, ⟨33,86,119⟩, ⟨34,50,84⟩, ⟨37,91,128⟩, ⟨39,41,80⟩, ⟨40,48,88⟩,
      ⟨42,82,124⟩, ⟨43,106,149⟩, ⟨44,45,89⟩, ⟨46,47,93⟩, ⟨49,51,100⟩, ⟨52,74,126⟩,
      ⟨53,87,140⟩, ⟨54,55,109⟩, ⟨56,57,113⟩, ⟨58,59,117⟩, ⟨60,94,154⟩, ⟨61,78,139⟩,
      ⟨62,75,137⟩, ⟨63,81,144⟩, ⟨64,71,135⟩, ⟨65,68,133⟩, ⟨66,90,156⟩, ⟨69,79,148⟩,
      ⟨70,77,147⟩, ⟨72,73,145⟩],[],[⟨116,118⟩]⟩
  | 51 => ⟨[⟨5,86,91⟩, ⟨6,87,93⟩, ⟨7,85,92⟩, ⟨8,81,89⟩, ⟨9,148,157⟩, ⟨10,146,156⟩,
      ⟨11,144,155⟩, ⟨12,142,154⟩, ⟨13,140,153⟩, ⟨14,137,151⟩, ⟨15,134,149⟩, ⟨16,131,147⟩,
      ⟨17,128,145⟩, ⟨18,125,143⟩, ⟨19,122,141⟩, ⟨20,22,42⟩, ⟨21,75,96⟩, ⟨23,72,95⟩,
      ⟨24,70,94⟩, ⟨25,107,132⟩, ⟨26,104,130⟩, ⟨27,102,129⟩, ⟨28,69,97⟩, ⟨29,79,108⟩,
      ⟨30,44,74⟩, ⟨31,90,121⟩, ⟨32,71,103⟩, ⟨33,106,139⟩, ⟨34,101,135⟩, ⟨35,98,133⟩,
      ⟨36,100,136⟩, ⟨37,41,78⟩, ⟨38,80,118⟩, ⟨39,60,99⟩, ⟨40,65,105⟩, ⟨43,77,120⟩,
      ⟨45,82,127⟩, ⟨46,73,119⟩, ⟨47,112,159⟩, ⟨48,110,158⟩, ⟨49,67,116⟩, ⟨50,76,126⟩,
      ⟨51,63,114⟩, ⟨52,61,113⟩, ⟨53,56,109⟩, ⟨54,57,111⟩, ⟨55,83,138⟩, ⟨58,66,124⟩,
      ⟨59,64,123⟩, ⟨62,88,150⟩, ⟨68,84,152⟩],[],[⟨115,117⟩]⟩
  | 54 => ⟨[⟨5,163,168⟩, ⟨6,81,87⟩, ⟨7,159,166⟩, ⟨8,70,78⟩, ⟨9,155,164⟩, ⟨10,147,157⟩,
      ⟨11,149,160⟩, ⟨12,146,158⟩, ⟨13,143,156⟩, ⟨14,140,154⟩, ⟨15,138,153⟩, ⟨16,136,152⟩,
      ⟨17,133,150⟩, ⟨18,82,100⟩, ⟨19,86,105⟩, ⟨20,125,145⟩, ⟨21,76,97⟩, ⟨22,74,96⟩,
      ⟨23,139,162⟩, ⟨24,75,99⟩, ⟨25,112,137⟩, ⟨26,135,161⟩, ⟨27,107,134⟩, ⟨28,66,94⟩,
      ⟨29,72,101⟩, ⟨30,88,118⟩, ⟨31,92,123⟩, ⟨32,95,127⟩, ⟨33,111,144⟩, ⟨34,114,148⟩,
      ⟨35,89,124⟩, ⟨36,62,98⟩, ⟨37,130,167⟩, ⟨38,90,128⟩, ⟨39,64,103⟩, ⟨40,69,109⟩,
      ⟨41,67,108⟩, ⟨42,79,121⟩, ⟨43,59,102⟩, ⟨44,85,129⟩, ⟨45,65,110⟩, ⟨46,71,117⟩,
      ⟨47,73,120⟩, ⟨48,83,131⟩, ⟨49,77,126⟩, ⟨50,115,165⟩, ⟨51,91,142⟩, ⟨52,80,132⟩,
      ⟨53,60,113⟩, ⟨54,68,122⟩, ⟨55,61,116⟩, ⟨56,63,119⟩, ⟨57,84,141⟩, ⟨58,93,151⟩],[],[⟨104,106⟩]⟩
  | 58 => ⟨[⟨5,158,163⟩, ⟨6,160,166⟩, ⟨7,171,178⟩, ⟨8,169,177⟩, ⟨9,142,151⟩, ⟨10,67,77⟩,
      ⟨11,114,125⟩, ⟨12,63,75⟩, ⟨13,146,159⟩, ⟨14,102,116⟩, ⟨15,155,170⟩, ⟨16,164,180⟩,
      ⟨17,95,112⟩, ⟨18,135,153⟩, ⟨19,103,122⟩, ⟨20,110,130⟩, ⟨21,73,94⟩, ⟨22,66,88⟩,
      ⟨23,74,97⟩, ⟨24,138,162⟩, ⟨25,76,101⟩, ⟨26,64,90⟩, ⟨27,129,156⟩, ⟨28,89,117⟩,
      ⟨29,143,172⟩, ⟨30,145,175⟩, ⟨31,121,152⟩, ⟨32,68,100⟩, ⟨33,71,104⟩, ⟨34,123,157⟩,
      ⟨35,109,144⟩, ⟨36,82,118⟩, ⟨37,96,133⟩, ⟨38,69,107⟩, ⟨39,111,150⟩, ⟨40,127,167⟩,
      ⟨41,65,106⟩, ⟨42,134,176⟩, ⟨43,72,115⟩, ⟨44,124,168⟩, ⟨45,81,126⟩, ⟨46,108,154⟩,
      ⟨47,84,131⟩, ⟨48,93,141⟩, ⟨49,70,119⟩, ⟨50,98,148⟩, ⟨51,128,179⟩, ⟨52,80,132⟩,
      ⟨53,120,173⟩, ⟨54,86,140⟩, ⟨55,92,147⟩, ⟨56,83,139⟩, ⟨57,79,136⟩, ⟨58,91,149⟩,
      ⟨59,78,137⟩, ⟨60,105,165⟩, ⟨61,113,174⟩, ⟨62,99,161⟩],[],[⟨85,87⟩]⟩
  | _ => ⟨[],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bounded4 (t : ℕ) (enough : t=0 ∨ 2*4-4<t) (small : ¬ grows 4 t) : Base 4 t := by
  have list : t=0 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=22 ∨ t=23 ∨ t=24 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=38 ∨ t=39 ∨ t=40 ∨ t=42 ∨ t=43 ∨ t=44 ∨ t=46 ∨ t=47 ∨ t=50 ∨ t=51 ∨ t=54 ∨ t=58 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  refine ⟨prefix4 t,MixedPlan.valid_of_check ?_⟩
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.MixedTable
end

/- MixedPrefix5 -/
section
namespace TwoHams.MixedTable

private def prefix5 : ℕ → MixedPlan
  | 0 => ⟨[],[],[⟨5,7⟩]⟩
  | 7 => ⟨[⟨5,19,24⟩, ⟨7,14,21⟩, ⟨8,15,23⟩, ⟨9,18,27⟩, ⟨10,16,26⟩, ⟨11,17,28⟩,
      ⟨12,13,25⟩],[],[⟨20,22⟩]⟩
  | 8 => ⟨[⟨5,20,25⟩, ⟨7,15,22⟩, ⟨8,19,27⟩, ⟨9,21,30⟩, ⟨10,18,28⟩, ⟨11,12,23⟩,
      ⟨13,16,29⟩, ⟨14,17,31⟩],[],[⟨24,26⟩]⟩
  | 9 => ⟨[⟨5,21,26⟩, ⟨7,18,25⟩, ⟨8,23,31⟩, ⟨9,19,28⟩, ⟨10,22,32⟩, ⟨11,13,24⟩,
      ⟨12,15,27⟩, ⟨14,20,34⟩, ⟨16,17,33⟩],[],[⟨29,30⟩]⟩
  | 10 => ⟨[⟨5,20,25⟩, ⟨7,29,36⟩, ⟨8,26,34⟩, ⟨9,21,30⟩, ⟨10,27,37⟩, ⟨11,24,35⟩,
      ⟨12,19,31⟩, ⟨13,15,28⟩, ⟨14,18,32⟩, ⟨16,17,33⟩],[],[⟨22,23⟩]⟩
  | 11 => ⟨[⟨5,26,31⟩, ⟨7,21,28⟩, ⟨8,30,38⟩, ⟨9,27,36⟩, ⟨10,19,29⟩, ⟨11,13,24⟩,
      ⟨12,25,37⟩, ⟨14,20,34⟩, ⟨15,17,32⟩, ⟨16,23,39⟩, ⟨18,22,40⟩],[],[⟨33,35⟩]⟩
  | 12 => ⟨[⟨5,35,40⟩, ⟨7,29,36⟩, ⟨8,22,30⟩, ⟨9,33,42⟩, ⟨10,28,38⟩, ⟨11,20,31⟩,
      ⟨12,27,39⟩, ⟨13,24,37⟩, ⟨14,18,32⟩, ⟨15,19,34⟩, ⟨16,25,41⟩, ⟨17,26,43⟩],[],[⟨21,23⟩]⟩
  | 13 => ⟨[⟨5,33,38⟩, ⟨7,18,25⟩, ⟨8,35,43⟩, ⟨9,32,41⟩, ⟨10,21,31⟩, ⟨11,17,28⟩,
      ⟨12,22,34⟩, ⟨13,27,40⟩, ⟨14,30,44⟩, ⟨15,24,39⟩, ⟨16,29,45⟩, ⟨19,23,42⟩,
      ⟨20,26,46⟩],[],[⟨36,37⟩]⟩
  | 14 => ⟨[⟨5,44,49⟩, ⟨7,41,48⟩, ⟨8,32,40⟩, ⟨9,28,37⟩, ⟨10,29,39⟩, ⟨11,35,46⟩,
      ⟨12,19,31⟩, ⟨13,17,30⟩, ⟨14,24,38⟩, ⟨15,27,42⟩, ⟨16,20,36⟩, ⟨18,25,43⟩,
      ⟨21,26,47⟩, ⟨22,23,45⟩],[],[⟨33,34⟩]⟩
  | 16 => ⟨[⟨5,31,36⟩, ⟨7,28,35⟩, ⟨8,45,53⟩, ⟨9,43,52⟩, ⟨10,44,54⟩, ⟨11,40,51⟩,
      ⟨12,25,37⟩, ⟨13,42,55⟩, ⟨14,24,38⟩, ⟨15,34,49⟩, ⟨16,23,39⟩, ⟨17,33,50⟩,
      ⟨18,29,47⟩, ⟨19,22,41⟩, ⟨20,26,46⟩, ⟨21,27,48⟩],[],[⟨30,32⟩]⟩
  | 17 => ⟨[⟨5,52,57⟩, ⟨7,30,37⟩, ⟨8,48,56⟩, ⟨9,31,40⟩, ⟨10,45,55⟩, ⟨11,28,39⟩,
      ⟨12,46,58⟩, ⟨13,41,54⟩, ⟨14,36,50⟩, ⟨15,23,38⟩, ⟨16,26,42⟩, ⟨17,27,44⟩,
      ⟨18,33,51⟩, ⟨19,24,43⟩, ⟨20,29,49⟩, ⟨21,32,53⟩, ⟨22,25,47⟩],[],[⟨34,35⟩]⟩
  | 18 => ⟨[⟨5,55,60⟩, ⟨7,27,34⟩, ⟨8,51,59⟩, ⟨9,31,40⟩, ⟨10,28,38⟩, ⟨11,47,58⟩,
      ⟨12,44,56⟩, ⟨13,35,48⟩, ⟨14,39,53⟩, ⟨15,42,57⟩, ⟨16,33,49⟩, ⟨17,24,41⟩,
      ⟨18,43,61⟩, ⟨19,26,45⟩, ⟨20,30,50⟩, ⟨21,25,46⟩, ⟨22,32,54⟩, ⟨23,29,52⟩],[],[⟨36,37⟩]⟩
  | 20 => ⟨[⟨5,35,40⟩, ⟨7,34,41⟩, ⟨8,42,50⟩, ⟨9,29,38⟩, ⟨10,55,65⟩, ⟨11,32,43⟩,
      ⟨12,54,66⟩, ⟨13,46,59⟩, ⟨14,53,67⟩, ⟨15,48,63⟩, ⟨16,45,61⟩, ⟨17,47,64⟩,
      ⟨18,44,62⟩, ⟨19,39,58⟩, ⟨20,37,57⟩, ⟨21,31,52⟩, ⟨22,27,49⟩, ⟨23,33,56⟩,
      ⟨24,36,60⟩, ⟨25,26,51⟩],[],[⟨28,30⟩]⟩
  | 21 => ⟨[⟨5,56,61⟩, ⟨7,32,39⟩, ⟨8,59,67⟩, ⟨9,35,44⟩, ⟨10,55,65⟩, ⟨11,31,42⟩,
      ⟨12,36,48⟩, ⟨13,49,62⟩, ⟨14,52,66⟩, ⟨15,38,53⟩, ⟨16,30,46⟩, ⟨17,40,57⟩,
      ⟨18,33,51⟩, ⟨19,45,64⟩, ⟨20,27,47⟩, ⟨21,29,50⟩, ⟨22,41,63⟩, ⟨23,37,60⟩,
      ⟨24,34,58⟩, ⟨25,43,68⟩, ⟨26,28,54⟩],[],[⟨69,70⟩]⟩
  | 22 => ⟨[⟨5,28,33⟩, ⟨7,31,38⟩, ⟨8,39,47⟩, ⟨9,36,45⟩, ⟨10,54,64⟩, ⟨11,58,69⟩,
      ⟨12,60,72⟩, ⟨13,48,61⟩, ⟨14,43,57⟩, ⟨15,55,70⟩, ⟨16,51,67⟩, ⟨17,46,63⟩,
      ⟨18,32,50⟩, ⟨19,49,68⟩, ⟨20,53,73⟩, ⟨21,41,62⟩, ⟨22,37,59⟩, ⟨23,29,52⟩,
      ⟨24,42,66⟩, ⟨25,40,65⟩, ⟨26,30,56⟩, ⟨27,44,71⟩],[],[⟨34,35⟩]⟩
  | 24 => ⟨[⟨5,61,66⟩, ⟨7,36,43⟩, ⟨8,30,38⟩, ⟨9,59,68⟩, ⟨10,32,42⟩, ⟨11,33,44⟩,
      ⟨12,34,46⟩, ⟨13,62,75⟩, ⟨14,60,74⟩, ⟨15,57,72⟩, ⟨16,37,53⟩, ⟨17,54,71⟩,
      ⟨18,40,58⟩, ⟨19,51,70⟩, ⟨20,35,55⟩, ⟨21,31,52⟩, ⟨22,41,63⟩, ⟨23,56,79⟩,
      ⟨24,45,69⟩, ⟨25,39,64⟩, ⟨26,47,73⟩, ⟨27,49,76⟩, ⟨28,50,78⟩, ⟨29,48,77⟩],[],[⟨65,67⟩]⟩
  | 25 => ⟨[⟨5,77,82⟩, ⟨7,74,81⟩, ⟨8,72,80⟩, ⟨9,70,79⟩, ⟨10,41,51⟩, ⟨11,43,54⟩,
      ⟨12,63,75⟩, ⟨13,37,50⟩, ⟨14,39,53⟩, ⟨15,42,57⟩, ⟨16,62,78⟩, ⟨17,47,64⟩,
      ⟨18,55,73⟩, ⟨19,48,67⟩, ⟨20,56,76⟩, ⟨21,31,52⟩, ⟨22,49,71⟩, ⟨23,46,69⟩,
      ⟨24,35,59⟩, ⟨25,33,58⟩, ⟨26,34,60⟩, ⟨27,38,65⟩, ⟨28,40,68⟩, ⟨29,32,61⟩,
      ⟨30,36,66⟩],[],[⟨44,45⟩]⟩
  | 26 => ⟨[⟨5,35,40⟩, ⟨7,77,84⟩, ⟨8,75,83⟩, ⟨9,73,82⟩, ⟨10,71,81⟩, ⟨11,65,76⟩,
      ⟨12,46,58⟩, ⟨13,34,47⟩, ⟨14,60,74⟩, ⟨15,57,72⟩, ⟨16,39,55⟩, ⟨17,52,69⟩,
      ⟨18,43,61⟩, ⟨19,37,56⟩, ⟨20,44,64⟩, ⟨21,33,54⟩, ⟨22,41,63⟩, ⟨23,62,85⟩,
      ⟨24,42,66⟩, ⟨25,45,70⟩, ⟨26,53,79⟩, ⟨27,32,59⟩, ⟨28,50,78⟩, ⟨29,51,80⟩,
      ⟨30,38,68⟩, ⟨31,36,67⟩],[],[⟨48,49⟩]⟩
  | 28 => ⟨[⟨5,79,84⟩, ⟨7,81,88⟩, ⟨8,42,50⟩, ⟨9,76,85⟩, ⟨10,46,56⟩, ⟨11,63,74⟩,
      ⟨12,66,78⟩, ⟨13,44,57⟩, ⟨14,45,59⟩, ⟨15,43,58⟩, ⟨16,48,64⟩, ⟨17,34,51⟩,
      ⟨18,69,87⟩, ⟨19,35,54⟩, ⟨20,70,90⟩, ⟨21,62,83⟩, ⟨22,53,75⟩, ⟨23,49,72⟩,
      ⟨24,41,65⟩, ⟨25,36,61⟩, ⟨26,60,86⟩, ⟨27,55,82⟩, ⟨28,52,80⟩, ⟨29,38,67⟩,
      ⟨30,47,77⟩, ⟨31,37,68⟩, ⟨32,39,71⟩, ⟨33,40,73⟩],[],[⟨89,91⟩]⟩
  | 29 => ⟨[⟨5,36,41⟩, ⟨7,39,46⟩, ⟨8,84,92⟩, ⟨9,40,49⟩, ⟨10,35,45⟩, ⟨11,77,88⟩,
      ⟨12,75,87⟩, ⟨13,72,85⟩, ⟨14,43,57⟩, ⟨15,66,81⟩, ⟨16,44,60⟩, ⟨17,37,54⟩,
      ⟨18,56,74⟩, ⟨19,67,86⟩, ⟨20,42,62⟩, ⟨21,59,80⟩, ⟨22,51,73⟩, ⟨23,48,71⟩,
      ⟨24,58,82⟩, ⟨25,53,78⟩, ⟨26,64,90⟩, ⟨27,52,79⟩, ⟨28,65,93⟩, ⟨29,47,76⟩,
      ⟨30,61,91⟩, ⟨31,63,94⟩, ⟨32,38,70⟩, ⟨33,50,83⟩, ⟨34,55,89⟩],[],[⟨68,69⟩]⟩
  | 30 => ⟨[⟨5,44,49⟩, ⟨7,45,52⟩, ⟨8,87,95⟩, ⟨9,85,94⟩, ⟨10,38,48⟩, ⟨11,50,61⟩,
      ⟨12,53,65⟩, ⟨13,75,88⟩, ⟨14,58,72⟩, ⟨15,51,66⟩, ⟨16,46,62⟩, ⟨17,80,97⟩,
      ⟨18,36,54⟩, ⟨19,77,96⟩, ⟨20,63,83⟩, ⟨21,57,78⟩, ⟨22,69,91⟩, ⟨23,59,82⟩,
      ⟨24,60,84⟩, ⟨25,68,93⟩, ⟨26,55,81⟩, ⟨27,40,67⟩, ⟨28,64,92⟩, ⟨29,42,71⟩,
      ⟨30,56,86⟩, ⟨31,43,74⟩, ⟨32,47,79⟩, ⟨33,37,70⟩, ⟨34,39,73⟩, ⟨35,41,76⟩],[],[⟨89,90⟩]⟩
  | 32 => ⟨[⟨5,82,87⟩, ⟨7,55,62⟩, ⟨8,38,46⟩, ⟨9,67,76⟩, ⟨10,89,99⟩, ⟨11,86,97⟩,
      ⟨12,84,96⟩, ⟨13,40,53⟩, ⟨14,47,61⟩, ⟨15,41,56⟩, ⟨16,77,93⟩, ⟨17,43,60⟩,
      ⟨18,52,70⟩, ⟨19,73,92⟩, ⟨20,75,95⟩, ⟨21,64,85⟩, ⟨22,50,72⟩, ⟨23,58,81⟩,
      ⟨24,74,98⟩, ⟨25,44,69⟩, ⟨26,42,68⟩, ⟨27,39,66⟩, ⟨28,63,91⟩, ⟨29,54,83⟩,
      ⟨30,48,78⟩, ⟨31,49,80⟩, ⟨32,71,103⟩, ⟨33,57,90⟩, ⟨34,45,79⟩, ⟨35,59,94⟩,
      ⟨36,65,101⟩, ⟨37,51,88⟩],[],[⟨100,102⟩]⟩
  | 33 => ⟨[⟨5,43,48⟩, ⟨7,98,105⟩, ⟨8,47,55⟩, ⟨9,94,103⟩, ⟨10,92,102⟩, ⟨11,89,100⟩,
      ⟨12,87,99⟩, ⟨13,84,97⟩, ⟨14,52,66⟩, ⟨15,54,69⟩, ⟨16,49,65⟩, ⟨17,73,90⟩,
      ⟨18,70,88⟩, ⟨19,57,76⟩, ⟨20,42,62⟩, ⟨21,61,82⟩, ⟨22,64,86⟩, ⟨23,58,81⟩,
      ⟨24,39,63⟩, ⟨25,71,96⟩, ⟨26,75,101⟩, ⟨27,68,95⟩, ⟨28,44,72⟩, ⟨29,56,85⟩,
      ⟨30,53,83⟩, ⟨31,60,91⟩, ⟨32,74,106⟩, ⟨33,46,79⟩, ⟨34,59,93⟩, ⟨35,45,80⟩,
      ⟨36,41,77⟩, ⟨37,67,104⟩, ⟨38,40,78⟩],[],[⟨50,51⟩]⟩
  | 34 => ⟨[⟨5,44,49⟩, ⟨7,81,88⟩, ⟨8,99,107⟩, ⟨9,85,94⟩, ⟨10,42,52⟩, ⟨11,40,51⟩,
      ⟨12,89,101⟩, ⟨13,87,100⟩, ⟨14,43,57⟩, ⟨15,41,56⟩, ⟨16,58,74⟩, ⟨17,79,96⟩,
      ⟨18,62,80⟩, ⟨19,86,105⟩, ⟨20,73,93⟩, ⟨21,71,92⟩, ⟨22,46,68⟩, ⟨23,54,77⟩,
      ⟨24,45,69⟩, ⟨25,65,90⟩, ⟨26,50,76⟩, ⟨27,82,109⟩, ⟨28,47,75⟩, ⟨29,55,84⟩,
      ⟨30,78,108⟩, ⟨31,64,95⟩, ⟨32,72,104⟩, ⟨33,70,103⟩, ⟨34,63,97⟩, ⟨35,48,83⟩,
      ⟨36,66,102⟩, ⟨37,61,98⟩, ⟨38,53,91⟩, ⟨39,67,106⟩],[],[⟨59,60⟩]⟩
  | 36 => ⟨[⟨5,90,95⟩, ⟨7,45,52⟩, ⟨8,89,97⟩, ⟨9,46,55⟩, ⟨10,100,110⟩, ⟨11,43,54⟩,
      ⟨12,69,81⟩, ⟨13,51,64⟩, ⟨14,49,63⟩, ⟨15,88,103⟩, ⟨16,44,60⟩, ⟨17,84,101⟩,
      ⟨18,86,104⟩, ⟨19,47,66⟩, ⟨20,91,111⟩, ⟨21,61,82⟩, ⟨22,87,109⟩, ⟨23,92,115⟩,
      ⟨24,70,94⟩, ⟨25,74,99⟩, ⟨26,72,98⟩, ⟨27,56,83⟩, ⟨28,78,106⟩, ⟨29,48,77⟩,
      ⟨30,50,80⟩, ⟨31,62,93⟩, ⟨32,53,85⟩, ⟨33,42,75⟩, ⟨34,71,105⟩, ⟨35,79,114⟩,
      ⟨36,76,112⟩, ⟨37,65,102⟩, ⟨38,58,96⟩, ⟨39,68,107⟩, ⟨40,73,113⟩, ⟨41,67,108⟩],[],[⟨57,59⟩]⟩
  | 37 => ⟨[⟨5,90,95⟩, ⟨7,104,111⟩, ⟨8,55,63⟩, ⟨9,51,60⟩, ⟨10,46,56⟩, ⟨11,94,105⟩,
      ⟨12,103,115⟩, ⟨13,62,75⟩, ⟨14,85,99⟩, ⟨15,52,67⟩, ⟨16,58,74⟩, ⟨17,47,64⟩,
      ⟨18,48,66⟩, ⟨19,88,107⟩, ⟨20,96,116⟩, ⟨21,71,92⟩, ⟨22,43,65⟩, ⟨23,83,106⟩,
      ⟨24,44,68⟩, ⟨25,57,82⟩, ⟨26,61,87⟩, ⟨27,70,97⟩, ⟨28,73,101⟩, ⟨29,69,98⟩,
      ⟨30,72,102⟩, ⟨31,81,112⟩, ⟨32,54,86⟩, ⟨33,77,110⟩, ⟨34,84,118⟩, ⟨35,45,80⟩,
      ⟨36,78,114⟩, ⟨37,76,113⟩, ⟨38,79,117⟩, ⟨39,50,89⟩, ⟨40,53,93⟩, ⟨41,59,100⟩,
      ⟨42,49,91⟩],[],[⟨108,109⟩]⟩
  | 38 => ⟨[⟨5,116,121⟩, ⟨7,113,120⟩, ⟨8,111,119⟩, ⟨9,66,75⟩, ⟨10,107,117⟩, ⟨11,49,60⟩,
      ⟨12,102,114⟩, ⟨13,96,109⟩, ⟨14,69,83⟩, ⟨15,93,108⟩, ⟨16,51,67⟩, ⟨17,88,105⟩,
      ⟨18,85,103⟩, ⟨19,82,101⟩, ⟨20,80,100⟩, ⟨21,55,76⟩, ⟨22,77,99⟩, ⟨23,45,68⟩,
      ⟨24,47,71⟩, ⟨25,90,115⟩, ⟨26,48,74⟩, ⟨27,59,86⟩, ⟨28,50,78⟩, ⟨29,44,73⟩,
      ⟨30,54,84⟩, ⟨31,79,110⟩, ⟨32,57,89⟩, ⟨33,65,98⟩, ⟨34,72,106⟩, ⟨35,62,97⟩,
      ⟨36,58,94⟩, ⟨37,81,118⟩, ⟨38,53,91⟩, ⟨39,56,95⟩, ⟨40,52,92⟩, ⟨41,46,87⟩,
      ⟨42,70,112⟩, ⟨43,61,104⟩],[],[⟨63,64⟩]⟩
  | 40 => ⟨[⟨5,66,71⟩, ⟨7,76,83⟩, ⟨8,117,125⟩, ⟨9,59,68⟩, ⟨10,113,123⟩, ⟨11,108,119⟩,
      ⟨12,60,72⟩, ⟨13,109,122⟩, ⟨14,107,121⟩, ⟨15,47,62⟩, ⟨16,102,118⟩, ⟨17,110,127⟩,
      ⟨18,49,67⟩, ⟨19,55,74⟩, ⟨20,53,73⟩, ⟨21,90,111⟩, ⟨22,84,106⟩, ⟨23,56,79⟩,
      ⟨24,77,101⟩, ⟨25,80,105⟩, ⟨26,70,96⟩, ⟨27,88,115⟩, ⟨28,86,114⟩, ⟨29,75,104⟩,
      ⟨30,69,99⟩, ⟨31,85,116⟩, ⟨32,92,124⟩, ⟨33,58,91⟩, ⟨34,78,112⟩, ⟨35,46,81⟩,
      ⟨36,64,100⟩, ⟨37,89,126⟩, ⟨38,82,120⟩, ⟨39,48,87⟩, ⟨40,57,97⟩, ⟨41,52,93⟩,
      ⟨42,61,103⟩, ⟨43,51,94⟩, ⟨44,54,98⟩, ⟨45,50,95⟩],[],[⟨63,65⟩]⟩
  | 41 => ⟨[⟨5,51,56⟩, ⟨7,116,123⟩, ⟨8,118,126⟩, ⟨9,111,120⟩, ⟨10,60,70⟩, ⟨11,54,65⟩,
      ⟨12,105,117⟩, ⟨13,108,121⟩, ⟨14,113,127⟩, ⟨15,83,98⟩, ⟨16,114,130⟩, ⟨17,107,124⟩,
      ⟨18,78,96⟩, ⟨19,109,128⟩, ⟨20,84,104⟩, ⟨21,74,95⟩, ⟨22,58,80⟩, ⟨23,63,86⟩,
      ⟨24,76,100⟩, ⟨25,64,89⟩, ⟨26,55,81⟩, ⟨27,72,99⟩, ⟨28,97,125⟩, ⟨29,50,79⟩,
      ⟨30,73,103⟩, ⟨31,88,119⟩, ⟨32,61,93⟩, ⟨33,49,82⟩, ⟨34,53,87⟩, ⟨35,75,110⟩,
      ⟨36,66,102⟩, ⟨37,57,94⟩, ⟨38,47,85⟩, ⟨39,90,129⟩, ⟨40,52,92⟩, ⟨41,71,112⟩,
      ⟨42,59,101⟩, ⟨43,48,91⟩, ⟨44,62,106⟩, ⟨45,77,122⟩, ⟨46,69,115⟩],[],[⟨67,68⟩]⟩
  | 42 => ⟨[⟨5,128,133⟩, ⟨7,114,121⟩, ⟨8,55,63⟩, ⟨9,71,80⟩, ⟨10,117,127⟩, ⟨11,105,116⟩,
      ⟨12,92,104⟩, ⟨13,109,122⟩, ⟨14,110,124⟩, ⟨15,59,74⟩, ⟨16,107,123⟩, ⟨17,65,82⟩,
      ⟨18,60,78⟩, ⟨19,101,120⟩, ⟨20,67,87⟩, ⟨21,97,118⟩, ⟨22,73,95⟩, ⟨23,108,131⟩,
      ⟨24,52,76⟩, ⟨25,61,86⟩, ⟨26,77,103⟩, ⟨27,102,129⟩, ⟨28,56,84⟩, ⟨29,64,93⟩,
      ⟨30,100,130⟩, ⟨31,68,99⟩, ⟨32,79,111⟩, ⟨33,50,83⟩, ⟨34,62,96⟩, ⟨35,54,89⟩,
      ⟨36,90,126⟩, ⟨37,48,85⟩, ⟨38,75,113⟩, ⟨39,49,88⟩, ⟨40,66,106⟩, ⟨41,91,132⟩,
      ⟨42,70,112⟩, ⟨43,51,94⟩, ⟨44,81,125⟩, ⟨45,53,98⟩, ⟨46,69,115⟩, ⟨47,72,119⟩],[],[⟨57,58⟩]⟩
  | 44 => ⟨[⟨5,78,83⟩, ⟨7,61,68⟩, ⟨8,115,123⟩, ⟨9,58,67⟩, ⟨10,117,127⟩, ⟨11,59,70⟩,
      ⟨12,52,64⟩, ⟨13,116,129⟩, ⟨14,122,136⟩, ⟨15,119,134⟩, ⟨16,93,109⟩, ⟨17,57,74⟩,
      ⟨18,54,72⟩, ⟨19,89,108⟩, ⟨20,53,73⟩, ⟨21,99,120⟩, ⟨22,92,114⟩, ⟨23,79,102⟩,
      ⟨24,76,100⟩, ⟨25,113,138⟩, ⟨26,65,91⟩, ⟨27,112,139⟩, ⟨28,107,135⟩, ⟨29,96,125⟩,
      ⟨30,101,131⟩, ⟨31,106,137⟩, ⟨32,66,98⟩, ⟨33,51,84⟩, ⟨34,94,128⟩, ⟨35,62,97⟩,
      ⟨36,75,111⟩, ⟨37,87,124⟩, ⟨38,50,88⟩, ⟨39,56,95⟩, ⟨40,90,130⟩, ⟨41,69,110⟩,
      ⟨42,63,105⟩, ⟨43,60,103⟩, ⟨44,77,121⟩, ⟨45,81,126⟩, ⟨46,86,132⟩, ⟨47,71,118⟩,
      ⟨48,85,133⟩, ⟨49,55,104⟩],[],[⟨80,82⟩]⟩
  | 45 => ⟨[⟨5,82,87⟩, ⟨7,134,141⟩, ⟨8,128,136⟩, ⟨9,130,139⟩, ⟨10,65,75⟩, ⟨11,127,138⟩,
      ⟨12,67,79⟩, ⟨13,120,133⟩, ⟨14,56,70⟩, ⟨15,114,129⟩, ⟨16,119,135⟩, ⟨17,109,126⟩,
      ⟨18,71,89⟩, ⟨19,103,122⟩, ⟨20,80,100⟩, ⟨21,77,98⟩, ⟨22,101,123⟩, ⟨23,81,104⟩,
      ⟨24,116,140⟩, ⟨25,53,78⟩, ⟨26,99,125⟩, ⟨27,58,85⟩, ⟨28,64,92⟩, ⟨29,59,88⟩,
      ⟨30,72,102⟩, ⟨31,93,124⟩, ⟨32,54,86⟩, ⟨33,84,117⟩, ⟨34,76,110⟩, ⟨35,83,118⟩,
      ⟨36,106,142⟩, ⟨37,94,131⟩, ⟨38,52,90⟩, ⟨39,73,112⟩, ⟨40,57,97⟩, ⟨41,91,132⟩,
      ⟨42,95,137⟩, ⟨43,68,111⟩, ⟨44,69,113⟩, ⟨45,51,96⟩, ⟨46,61,107⟩, ⟨47,74,121⟩,
      ⟨48,60,108⟩, ⟨49,66,115⟩, ⟨50,55,105⟩],[],[⟨62,63⟩]⟩
  | 46 => ⟨[⟨5,140,145⟩, ⟨7,56,63⟩, ⟨8,54,62⟩, ⟨9,64,73⟩, ⟨10,113,123⟩, ⟨11,104,115⟩,
      ⟨12,58,70⟩, ⟨13,61,74⟩, ⟨14,120,134⟩, ⟨15,114,129⟩, ⟨16,119,135⟩, ⟨17,60,77⟩,
      ⟨18,109,127⟩, ⟨19,106,125⟩, ⟨20,76,96⟩, ⟨21,107,128⟩, ⟨22,88,110⟩, ⟨23,57,80⟩,
      ⟨24,108,132⟩, ⟨25,117,142⟩, ⟨26,59,85⟩, ⟨27,66,93⟩, ⟨28,75,103⟩, ⟨29,71,100⟩,
      ⟨30,69,99⟩, ⟨31,81,112⟩, ⟨32,105,137⟩, ⟨33,68,101⟩, ⟨34,84,118⟩, ⟨35,67,102⟩,
      ⟨36,95,131⟩, ⟨37,55,92⟩, ⟨38,83,121⟩, ⟨39,72,111⟩, ⟨40,82,122⟩, ⟨41,89,130⟩,
      ⟨42,52,94⟩, ⟨43,98,141⟩, ⟨44,53,97⟩, ⟨45,79,124⟩, ⟨46,87,133⟩, ⟨47,91,138⟩,
      ⟨48,78,126⟩, ⟨49,90,139⟩, ⟨50,86,136⟩, ⟨51,65,116⟩],[],[⟨143,144⟩]⟩
  | 48 => ⟨[⟨5,136,141⟩, ⟨7,82,89⟩, ⟨8,87,95⟩, ⟨9,139,148⟩, ⟨10,137,147⟩, ⟨11,134,145⟩,
      ⟨12,128,140⟩, ⟨13,129,142⟩, ⟨14,76,90⟩, ⟨15,123,138⟩, ⟨16,57,73⟩, ⟨17,118,135⟩,
      ⟨18,61,79⟩, ⟨19,131,150⟩, ⟨20,110,130⟩, ⟨21,112,133⟩, ⟨22,105,127⟩, ⟨23,69,92⟩,
      ⟨24,56,80⟩, ⟨25,124,149⟩, ⟨26,65,91⟩, ⟨27,116,143⟩, ⟨28,68,96⟩, ⟨29,78,107⟩,
      ⟨30,67,97⟩, ⟨31,54,85⟩, ⟨32,100,132⟩, ⟨33,93,126⟩, ⟨34,77,111⟩, ⟨35,63,98⟩,
      ⟨36,81,117⟩, ⟨37,88,125⟩, ⟨38,70,108⟩, ⟨39,83,122⟩, ⟨40,74,114⟩, ⟨41,58,99⟩,
      ⟨42,102,144⟩, ⟨43,60,103⟩, ⟨44,71,115⟩, ⟨45,59,104⟩, ⟨46,75,121⟩, ⟨47,62,109⟩,
      ⟨48,72,120⟩, ⟨49,64,113⟩, ⟨50,101,151⟩, ⟨51,55,106⟩, ⟨52,94,146⟩, ⟨53,66,119⟩],[],[⟨84,86⟩]⟩
  | 49 => ⟨[⟨5,69,74⟩, ⟨7,89,96⟩, ⟨8,60,68⟩, ⟨9,128,137⟩, ⟨10,80,90⟩, ⟨11,123,134⟩,
      ⟨12,136,148⟩, ⟨13,95,108⟩, ⟨14,64,78⟩, ⟨15,125,140⟩, ⟨16,135,151⟩, ⟨17,115,132⟩,
      ⟨18,93,111⟩, ⟨19,133,152⟩, ⟨20,83,103⟩, ⟨21,118,139⟩, ⟨22,122,144⟩, ⟨23,107,130⟩,
      ⟨24,63,87⟩, ⟨25,81,106⟩, ⟨26,56,82⟩, ⟨27,57,84⟩, ⟨28,76,104⟩, ⟨29,62,91⟩,
      ⟨30,112,142⟩, ⟨31,119,150⟩, ⟨32,121,153⟩, ⟨33,61,94⟩, ⟨34,65,99⟩, ⟨35,66,101⟩,
      ⟨36,77,113⟩, ⟨37,55,92⟩, ⟨38,59,97⟩, ⟨39,102,141⟩, ⟨40,105,145⟩, ⟨41,73,114⟩,
      ⟨42,85,127⟩, ⟨43,88,131⟩, ⟨44,110,154⟩, ⟨45,98,143⟩, ⟨46,70,116⟩, ⟨47,79,126⟩,
      ⟨48,72,120⟩, ⟨49,100,149⟩, ⟨50,67,117⟩, ⟨51,58,109⟩, ⟨52,86,138⟩, ⟨53,71,124⟩,
      ⟨54,75,129⟩],[],[⟨146,147⟩]⟩
  | 50 => ⟨[⟨5,90,95⟩, ⟨7,127,134⟩, ⟨8,147,155⟩, ⟨9,66,75⟩, ⟨10,143,153⟩, ⟨11,87,98⟩,
      ⟨12,116,128⟩, ⟨13,65,78⟩, ⟨14,131,145⟩, ⟨15,62,77⟩, ⟨16,63,79⟩, ⟨17,124,141⟩,
      ⟨18,121,139⟩, ⟨19,117,136⟩, ⟨20,118,138⟩, ⟨21,133,154⟩, ⟨22,71,93⟩, ⟨23,73,96⟩,
      ⟨24,57,81⟩, ⟨25,89,114⟩, ⟨26,60,86⟩, ⟨27,125,152⟩, ⟨28,64,92⟩, ⟨29,82,111⟩,
      ⟨30,126,156⟩, ⟨31,109,140⟩, ⟨32,76,108⟩, ⟨33,74,107⟩, ⟨34,67,101⟩, ⟨35,102,137⟩,
      ⟨36,83,119⟩, ⟨37,105,142⟩, ⟨38,113,151⟩, ⟨39,91,130⟩, ⟨40,59,99⟩, ⟨41,88,129⟩,
      ⟨42,80,122⟩, ⟨43,69,112⟩, ⟨44,100,144⟩, ⟨45,70,115⟩, ⟨46,58,104⟩, ⟨47,85,132⟩,
      ⟨48,72,120⟩, ⟨49,61,110⟩, ⟨50,56,106⟩, ⟨51,84,135⟩, ⟨52,94,146⟩, ⟨53,97,150⟩,
      ⟨54,103,157⟩, ⟨55,68,123⟩],[],[⟨148,149⟩]⟩
  | 52 => ⟨[⟨5,141,146⟩, ⟨7,112,119⟩, ⟨8,149,157⟩, ⟨9,134,143⟩, ⟨10,73,83⟩, ⟨11,74,85⟩,
      ⟨12,148,160⟩, ⟨13,124,137⟩, ⟨14,81,95⟩, ⟨15,136,151⟩, ⟨16,78,94⟩, ⟨17,79,96⟩,
      ⟨18,68,86⟩, ⟨19,58,77⟩, ⟨20,69,89⟩, ⟨21,123,144⟩, ⟨22,75,97⟩, ⟨23,80,103⟩,
      ⟨24,64,88⟩, ⟨25,128,153⟩, ⟨26,126,152⟩, ⟨27,129,156⟩, ⟨28,135,163⟩, ⟨29,132,161⟩,
      ⟨30,109,139⟩, ⟨31,60,91⟩, ⟨32,110,142⟩, ⟨33,59,92⟩, ⟨34,66,100⟩, ⟨35,98,133⟩,
      ⟨36,63,99⟩, ⟨37,108,145⟩, ⟨38,116,154⟩, ⟨39,101,140⟩, ⟨40,87,127⟩, ⟨41,114,155⟩,
      ⟨42,105,147⟩, ⟨43,82,125⟩, ⟨44,71,115⟩, ⟨45,117,162⟩, ⟨46,72,118⟩, ⟨47,84,131⟩,
      ⟨48,90,138⟩, ⟨49,62,111⟩, ⟨50,70,120⟩, ⟨51,107,158⟩, ⟨52,61,113⟩, ⟨53,106,159⟩,
      ⟨54,76,130⟩, ⟨55,67,122⟩, ⟨56,65,121⟩, ⟨57,93,150⟩],[],[⟨102,104⟩]⟩
  | 53 => ⟨[⟨5,135,140⟩, ⟨7,64,71⟩, ⟨8,87,95⟩, ⟨9,155,164⟩, ⟨10,149,159⟩, ⟨11,79,90⟩,
      ⟨12,62,74⟩, ⟨13,144,157⟩, ⟨14,114,128⟩, ⟨15,138,153⟩, ⟨16,96,112⟩, ⟨17,72,89⟩,
      ⟨18,59,77⟩, ⟨19,102,121⟩, ⟨20,122,142⟩, ⟨21,145,166⟩, ⟨22,94,116⟩, ⟨23,85,108⟩,
      ⟨24,83,107⟩, ⟨25,129,154⟩, ⟨26,67,93⟩, ⟨27,65,92⟩, ⟨28,60,88⟩, ⟨29,75,104⟩,
      ⟨30,61,91⟩, ⟨31,119,150⟩, ⟨32,101,133⟩, ⟨33,80,113⟩, ⟨34,126,160⟩, ⟨35,127,162⟩,
      ⟨36,120,156⟩, ⟨37,115,152⟩, ⟨38,110,148⟩, ⟨39,124,163⟩, ⟨40,118,158⟩, ⟨41,98,139⟩,
      ⟨42,105,147⟩, ⟨43,100,143⟩, ⟨44,97,141⟩, ⟨45,106,151⟩, ⟨46,63,109⟩, ⟨47,99,146⟩,
      ⟨48,84,132⟩, ⟨49,76,125⟩, ⟨50,86,136⟩, ⟨51,66,117⟩, ⟨52,82,134⟩, ⟨53,78,131⟩,
      ⟨54,111,165⟩, ⟨55,68,123⟩, ⟨56,81,137⟩, ⟨57,73,130⟩, ⟨58,103,161⟩],[],[⟨69,70⟩]⟩
  | 54 => ⟨[⟨5,64,69⟩, ⟨7,137,144⟩, ⟨8,159,167⟩, ⟨9,67,76⟩, ⟨10,155,165⟩, ⟨11,60,71⟩,
      ⟨12,150,162⟩, ⟨13,133,146⟩, ⟨14,93,107⟩, ⟨15,141,156⟩, ⟨16,61,77⟩, ⟨17,151,168⟩,
      ⟨18,70,88⟩, ⟨19,147,166⟩, ⟨20,128,148⟩, ⟨21,136,157⟩, ⟨22,72,94⟩, ⟨23,62,85⟩,
      ⟨24,118,142⟩, ⟨25,138,163⟩, ⟨26,113,139⟩, ⟨27,122,149⟩, ⟨28,89,117⟩, ⟨29,111,140⟩,
      ⟨30,78,108⟩, ⟨31,90,121⟩, ⟨32,80,112⟩, ⟨33,86,119⟩, ⟨34,101,135⟩, ⟨35,63,98⟩,
      ⟨36,68,104⟩, ⟨37,83,120⟩, ⟨38,96,134⟩, ⟨39,92,131⟩, ⟨40,66,106⟩, ⟨41,84,125⟩,
      ⟨42,87,129⟩, ⟨43,73,116⟩, ⟨44,65,109⟩, ⟨45,124,169⟩, ⟨46,81,127⟩, ⟨47,105,152⟩,
      ⟨48,82,130⟩, ⟨49,74,123⟩, ⟨50,95,145⟩, ⟨51,75,126⟩, ⟨52,91,143⟩, ⟨53,79,132⟩,
      ⟨54,110,164⟩, ⟨55,99,154⟩, ⟨56,97,153⟩, ⟨57,103,160⟩, ⟨58,100,158⟩, ⟨59,102,161⟩],[],[⟨114,115⟩]⟩
  | 56 => ⟨[⟨5,96,101⟩, ⟨7,161,168⟩, ⟨8,80,88⟩, ⟨9,136,145⟩, ⟨10,62,72⟩, ⟨11,95,106⟩,
      ⟨12,153,165⟩, ⟨13,68,81⟩, ⟨14,156,170⟩, ⟨15,143,158⟩, ⟨16,74,90⟩, ⟨17,142,159⟩,
      ⟨18,75,93⟩, ⟨19,148,167⟩, ⟨20,134,154⟩, ⟨21,131,152⟩, ⟨22,129,151⟩, ⟨23,126,149⟩,
      ⟨24,79,103⟩, ⟨25,121,146⟩, ⟨26,65,91⟩, ⟨27,83,110⟩, ⟨28,64,92⟩, ⟨29,135,164⟩,
      ⟨30,144,174⟩, ⟨31,89,120⟩, ⟨32,73,105⟩, ⟨33,140,173⟩, ⟨34,137,171⟩, ⟨35,112,147⟩,
      ⟨36,77,113⟩, ⟨37,85,122⟩, ⟨38,78,116⟩, ⟨39,69,108⟩, ⟨40,71,111⟩, ⟨41,109,150⟩,
      ⟨42,86,128⟩, ⟨43,98,141⟩, ⟨44,94,138⟩, ⟨45,124,169⟩, ⟨46,87,133⟩, ⟨47,115,162⟩,
      ⟨48,70,118⟩, ⟨49,123,172⟩, ⟨50,82,132⟩, ⟨51,104,155⟩, ⟨52,114,166⟩, ⟨53,107,160⟩,
      ⟨54,76,130⟩, ⟨55,84,139⟩, ⟨56,63,119⟩, ⟨57,100,157⟩, ⟨58,117,175⟩, ⟨59,66,125⟩,
      ⟨60,67,127⟩, ⟨61,102,163⟩],[],[⟨97,99⟩]⟩
  | 57 => ⟨[⟨5,82,87⟩, ⟨7,85,92⟩, ⟨8,83,91⟩, ⟨9,97,106⟩, ⟨10,69,79⟩, ⟨11,77,88⟩,
      ⟨12,66,78⟩, ⟨13,89,102⟩, ⟨14,160,174⟩, ⟨15,153,168⟩, ⟨16,68,84⟩, ⟨17,133,150⟩,
      ⟨18,138,156⟩, ⟨19,139,158⟩, ⟨20,137,157⟩, ⟨21,143,164⟩, ⟨22,154,176⟩, ⟨23,129,152⟩,
      ⟨24,127,151⟩, ⟨25,96,121⟩, ⟨26,122,148⟩, ⟨27,93,120⟩, ⟨28,67,95⟩, ⟨29,74,103⟩,
      ⟨30,125,155⟩, ⟨31,141,172⟩, ⟨32,146,178⟩, ⟨33,112,145⟩, ⟨34,81,115⟩, ⟨35,63,98⟩,
      ⟨36,130,166⟩, ⟨37,76,113⟩, ⟨38,94,132⟩, ⟨39,101,140⟩, ⟨40,107,147⟩, ⟨41,124,165⟩,
      ⟨42,100,142⟩, ⟨43,65,108⟩, ⟨44,126,170⟩, ⟨45,104,149⟩, ⟨46,117,163⟩, ⟨47,72,119⟩,
      ⟨48,123,171⟩, ⟨49,128,177⟩, ⟨50,86,136⟩, ⟨51,110,161⟩, ⟨52,64,116⟩, ⟨53,109,162⟩,
      ⟨54,90,144⟩, ⟨55,80,135⟩, ⟨56,75,131⟩, ⟨57,118,175⟩, ⟨58,111,169⟩, ⟨59,114,173⟩,
      ⟨60,99,159⟩, ⟨61,73,134⟩, ⟨62,105,167⟩],[],[⟨70,71⟩]⟩
  | 58 => ⟨[⟨5,69,74⟩, ⟨7,78,85⟩, ⟨8,95,103⟩, ⟨9,68,77⟩, ⟨10,72,82⟩, ⟨11,161,172⟩,
      ⟨12,122,134⟩, ⟨13,165,178⟩, ⟨14,110,124⟩, ⟨15,162,177⟩, ⟨16,158,174⟩, ⟨17,152,169⟩,
      ⟨18,150,168⟩, ⟨19,118,137⟩, ⟨20,147,167⟩, ⟨21,145,166⟩, ⟨22,119,141⟩, ⟨23,71,94⟩,
      ⟨24,64,88⟩, ⟨25,146,171⟩, ⟨26,86,112⟩, ⟨27,101,128⟩, ⟨28,65,93⟩, ⟨29,144,173⟩,
      ⟨30,84,114⟩, ⟨31,80,111⟩, ⟨32,143,175⟩, ⟨33,73,106⟩, ⟨34,92,126⟩, ⟨35,81,116⟩,
      ⟨36,89,125⟩, ⟨37,102,139⟩, ⟨38,142,180⟩, ⟨39,131,170⟩, ⟨40,123,163⟩, ⟨41,91,132⟩,
      ⟨42,75,117⟩, ⟨43,133,176⟩, ⟨44,135,179⟩, ⟨45,108,153⟩, ⟨46,113,159⟩, ⟨47,109,156⟩,
      ⟨48,107,155⟩, ⟨49,115,164⟩, ⟨50,70,120⟩, ⟨51,100,151⟩, ⟨52,96,148⟩, ⟨53,87,140⟩,
      ⟨54,76,130⟩, ⟨55,83,138⟩, ⟨56,98,154⟩, ⟨57,79,136⟩, ⟨58,99,157⟩, ⟨59,90,149⟩,
      ⟨60,121,181⟩, ⟨61,66,127⟩, ⟨62,67,129⟩, ⟨63,97,160⟩],[],[⟨104,105⟩]⟩
  | 60 => ⟨[⟨5,125,130⟩, ⟨7,178,185⟩, ⟨8,86,94⟩, ⟨9,79,88⟩, ⟨10,81,91⟩, ⟨11,170,181⟩,
      ⟨12,168,180⟩, ⟨13,85,98⟩, ⟨14,87,101⟩, ⟨15,159,174⟩, ⟨16,156,172⟩, ⟨17,154,171⟩,
      ⟨18,151,169⟩, ⟨19,148,167⟩, ⟨20,146,166⟩, ⟨21,143,164⟩, ⟨22,141,163⟩, ⟨23,138,161⟩,
      ⟨24,136,160⟩, ⟨25,133,158⟩, ⟨26,84,110⟩, ⟨27,128,155⟩, ⟨28,68,96⟩, ⟨29,66,95⟩,
      ⟨30,99,129⟩, ⟨31,75,106⟩, ⟨32,80,112⟩, ⟨33,83,116⟩, ⟨34,70,104⟩, ⟨35,127,162⟩,
      ⟨36,139,175⟩, ⟨37,145,182⟩, ⟨38,77,115⟩, ⟨39,74,113⟩, ⟨40,107,147⟩, ⟨41,82,123⟩,
      ⟨42,90,132⟩, ⟨43,144,187⟩, ⟨44,142,186⟩, ⟨45,89,134⟩, ⟨46,71,117⟩, ⟨47,105,152⟩,
      ⟨48,92,140⟩, ⟨49,108,157⟩, ⟨50,103,153⟩, ⟨51,69,120⟩, ⟨52,72,124⟩, ⟨53,97,150⟩,
      ⟨54,111,165⟩, ⟨55,122,177⟩, ⟨56,93,149⟩, ⟨57,78,135⟩, ⟨58,73,131⟩, ⟨59,67,126⟩,
      ⟨60,119,179⟩, ⟨61,76,137⟩, ⟨62,114,176⟩, ⟨63,121,184⟩, ⟨64,109,173⟩, ⟨65,118,183⟩],[],[⟨100,102⟩]⟩
  | 61 => ⟨[⟨5,171,176⟩, ⟨7,162,169⟩, ⟨8,95,103⟩, ⟨9,180,189⟩, ⟨10,138,148⟩, ⟨11,115,126⟩,
      ⟨12,86,98⟩, ⟨13,133,146⟩, ⟨14,163,177⟩, ⟨15,68,83⟩, ⟨16,159,175⟩, ⟨17,143,160⟩,
      ⟨18,84,102⟩, ⟨19,108,127⟩, ⟨20,152,172⟩, ⟨21,75,96⟩, ⟨22,166,188⟩, ⟨23,161,184⟩,
      ⟨24,70,94⟩, ⟨25,165,190⟩, ⟨26,157,183⟩, ⟨27,74,101⟩, ⟨28,153,181⟩, ⟨29,82,111⟩,
      ⟨30,156,186⟩, ⟨31,88,119⟩, ⟨32,91,123⟩, ⟨33,112,145⟩, ⟨34,72,106⟩, ⟨35,79,114⟩,
      ⟨36,99,135⟩, ⟨37,81,118⟩, ⟨38,144,182⟩, ⟨39,71,110⟩, ⟨40,73,113⟩, ⟨41,109,150⟩,
      ⟨42,128,170⟩, ⟨43,93,136⟩, ⟨44,77,121⟩, ⟨45,122,167⟩, ⟨46,132,178⟩, ⟨47,107,154⟩,
      ⟨48,137,185⟩, ⟨49,85,134⟩, ⟨50,67,117⟩, ⟨51,104,155⟩, ⟨52,97,149⟩, ⟨53,89,142⟩,
      ⟨54,120,174⟩, ⟨55,124,179⟩, ⟨56,69,125⟩, ⟨57,116,173⟩, ⟨58,129,187⟩, ⟨59,80,139⟩,
      ⟨60,87,147⟩, ⟨61,90,151⟩, ⟨62,78,140⟩, ⟨63,105,168⟩, ⟨64,100,164⟩, ⟨65,76,141⟩,
      ⟨66,92,158⟩],[],[⟨130,131⟩]⟩
  | 62 => ⟨[⟨5,71,76⟩, ⟨7,161,168⟩, ⟨8,99,107⟩, ⟨9,68,77⟩, ⟨10,104,114⟩, ⟨11,85,96⟩,
      ⟨12,72,84⟩, ⟨13,69,82⟩, ⟨14,176,190⟩, ⟨15,74,89⟩, ⟨16,143,159⟩, ⟨17,111,128⟩,
      ⟨18,174,192⟩, ⟨19,167,186⟩, ⟨20,171,191⟩, ⟨21,91,112⟩, ⟨22,83,105⟩, ⟨23,165,188⟩,
      ⟨24,157,181⟩, ⟨25,97,122⟩, ⟨26,123,149⟩, ⟨27,166,193⟩, ⟨28,98,126⟩, ⟨29,115,144⟩,
      ⟨30,100,130⟩, ⟨31,132,163⟩, ⟨32,146,178⟩, ⟨33,127,160⟩, ⟨34,155,189⟩, ⟨35,150,185⟩,
      ⟨36,148,184⟩, ⟨37,80,117⟩, ⟨38,137,175⟩, ⟨39,138,177⟩, ⟨40,142,182⟩, ⟨41,106,147⟩,
      ⟨42,131,173⟩, ⟨43,75,118⟩, ⟨44,90,134⟩, ⟨45,125,170⟩, ⟨46,108,154⟩, ⟨47,92,139⟩,
      ⟨48,81,129⟩, ⟨49,113,162⟩, ⟨50,95,145⟩, ⟨51,102,153⟩, ⟨52,120,172⟩, ⟨53,103,156⟩,
      ⟨54,87,141⟩, ⟨55,109,164⟩, ⟨56,124,180⟩, ⟨57,101,158⟩, ⟨58,78,136⟩, ⟨59,110,169⟩,
      ⟨60,119,179⟩, ⟨61,79,140⟩, ⟨62,73,135⟩, ⟨63,70,133⟩, ⟨64,88,152⟩, ⟨65,86,151⟩,
      ⟨66,121,187⟩, ⟨67,116,183⟩],[],[⟨93,94⟩]⟩
  | 65 => ⟨[⟨5,185,190⟩, ⟨7,93,100⟩, ⟨8,114,122⟩, ⟨9,189,198⟩, ⟨10,91,101⟩, ⟨11,77,88⟩,
      ⟨12,187,199⟩, ⟨13,180,193⟩, ⟨14,130,144⟩, ⟨15,177,192⟩, ⟨16,99,115⟩, ⟨17,145,162⟩,
      ⟨18,84,102⟩, ⟨19,94,113⟩, ⟨20,161,181⟩, ⟨21,158,179⟩, ⟨22,156,178⟩, ⟨23,173,196⟩,
      ⟨24,151,175⟩, ⟨25,169,194⟩, ⟨26,146,172⟩, ⟨27,174,201⟩, ⟨28,82,110⟩, ⟨29,138,167⟩,
      ⟨30,96,126⟩, ⟨31,155,186⟩, ⟨32,85,117⟩, ⟨33,83,116⟩, ⟨34,142,176⟩, ⟨35,153,188⟩,
      ⟨36,166,202⟩, ⟨37,120,157⟩, ⟨38,109,147⟩, ⟨39,97,136⟩, ⟨40,89,129⟩, ⟨41,90,131⟩,
      ⟨42,112,154⟩, ⟨43,98,141⟩, ⟨44,104,148⟩, ⟨45,74,119⟩, ⟨46,78,124⟩, ⟨47,76,123⟩,
      ⟨48,149,197⟩, ⟨49,111,160⟩, ⟨50,121,171⟩, ⟨51,86,137⟩, ⟨52,75,127⟩, ⟨53,79,132⟩,
      ⟨54,105,159⟩, ⟨55,80,135⟩, ⟨56,72,128⟩, ⟨57,134,191⟩, ⟨58,92,150⟩, ⟨59,106,165⟩,
      ⟨60,108,168⟩, ⟨61,103,164⟩, ⟨62,81,143⟩, ⟨63,107,170⟩, ⟨64,118,182⟩, ⟨65,87,152⟩,
      ⟨66,73,139⟩, ⟨67,133,200⟩, ⟨68,95,163⟩, ⟨69,71,140⟩, ⟨70,125,195⟩],[],[⟨183,184⟩]⟩
  | 66 => ⟨[⟨5,85,90⟩, ⟨7,182,189⟩, ⟨8,192,200⟩, ⟨9,150,159⟩, ⟨10,126,136⟩, ⟨11,92,103⟩,
      ⟨12,97,109⟩, ⟨13,157,170⟩, ⟨14,181,195⟩, ⟨15,91,106⟩, ⟨16,78,94⟩, ⟨17,76,93⟩,
      ⟨18,137,155⟩, ⟨19,80,99⟩, ⟨20,147,167⟩, ⟨21,143,164⟩, ⟨22,74,96⟩, ⟨23,79,102⟩,
      ⟨24,98,122⟩, ⟨25,82,107⟩, ⟨26,158,184⟩, ⟨27,169,196⟩, ⟨28,72,100⟩, ⟨29,176,205⟩,
      ⟨30,135,165⟩, ⟨31,172,203⟩, ⟨32,166,198⟩, ⟨33,101,134⟩, ⟨34,89,123⟩, ⟨35,86,121⟩,
      ⟨36,108,144⟩, ⟨37,141,178⟩, ⟨38,125,163⟩, ⟨39,160,199⟩, ⟨40,162,202⟩, ⟨41,110,151⟩,
      ⟨42,146,188⟩, ⟨43,161,204⟩, ⟨44,133,177⟩, ⟨45,148,193⟩, ⟨46,129,175⟩, ⟨47,95,142⟩,
      ⟨48,149,197⟩, ⟨49,152,201⟩, ⟨50,104,154⟩, ⟨51,117,168⟩, ⟨52,87,139⟩, ⟨53,77,130⟩,
      ⟨54,140,194⟩, ⟨55,128,183⟩, ⟨56,75,131⟩, ⟨57,81,138⟩, ⟨58,116,174⟩, ⟨59,73,132⟩,
      ⟨60,113,173⟩, ⟨61,118,179⟩, ⟨62,83,145⟩, ⟨63,124,187⟩, ⟨64,127,191⟩, ⟨65,115,180⟩,
      ⟨66,105,171⟩, ⟨67,119,186⟩, ⟨68,88,156⟩, ⟨69,84,153⟩, ⟨70,120,190⟩, ⟨71,114,185⟩],[],[⟨111,112⟩]⟩
  | 69 => ⟨[⟨5,98,103⟩, ⟨7,148,155⟩, ⟨8,128,136⟩, ⟨9,80,89⟩, ⟨10,163,173⟩, ⟨11,193,204⟩,
      ⟨12,190,202⟩, ⟨13,199,212⟩, ⟨14,91,105⟩, ⟨15,110,125⟩, ⟨16,93,109⟩, ⟨17,82,99⟩,
      ⟨18,122,140⟩, ⟨19,186,205⟩, ⟨20,88,108⟩, ⟨21,83,104⟩, ⟨22,111,133⟩, ⟨23,169,192⟩,
      ⟨24,187,211⟩, ⟨25,153,178⟩, ⟨26,182,208⟩, ⟨27,124,151⟩, ⟨28,101,129⟩, ⟨29,181,210⟩,
      ⟨30,85,115⟩, ⟨31,141,172⟩, ⟨32,139,171⟩, ⟨33,84,117⟩, ⟨34,79,113⟩, ⟨35,162,197⟩,
      ⟨36,138,174⟩, ⟨37,176,213⟩, ⟨38,157,195⟩, ⟨39,175,214⟩, ⟨40,137,177⟩, ⟨41,147,188⟩,
      ⟨42,167,209⟩, ⟨43,164,207⟩, ⟨44,76,120⟩, ⟨45,144,189⟩, ⟨46,81,127⟩, ⟨47,123,170⟩,
      ⟨48,118,166⟩, ⟨49,97,146⟩, ⟨50,134,184⟩, ⟨51,150,201⟩, ⟨52,102,154⟩, ⟨53,96,149⟩,
      ⟨54,107,161⟩, ⟨55,87,142⟩, ⟨56,112,168⟩, ⟨57,75,132⟩, ⟨58,100,158⟩, ⟨59,121,180⟩,
      ⟨60,143,203⟩, ⟨61,145,206⟩, ⟨62,94,156⟩, ⟨63,135,198⟩, ⟨64,130,194⟩, ⟨65,131,196⟩,
      ⟨66,86,152⟩, ⟨67,116,183⟩, ⟨68,92,160⟩, ⟨69,90,159⟩, ⟨70,95,165⟩, ⟨71,114,185⟩,
      ⟨72,119,191⟩, ⟨73,106,179⟩, ⟨74,126,200⟩],[],[⟨77,78⟩]⟩
  | 70 => ⟨[⟨5,206,211⟩, ⟨7,186,193⟩, ⟨8,194,202⟩, ⟨9,133,142⟩, ⟨10,191,201⟩, ⟨11,204,215⟩,
      ⟨12,188,200⟩, ⟨13,176,189⟩, ⟨14,195,209⟩, ⟨15,114,129⟩, ⟨16,169,185⟩, ⟨17,182,199⟩,
      ⟨18,85,103⟩, ⟨19,80,99⟩, ⟨20,136,156⟩, ⟨21,152,173⟩, ⟨22,95,117⟩, ⟨23,81,104⟩,
      ⟨24,137,161⟩, ⟨25,159,184⟩, ⟨26,179,205⟩, ⟨27,163,190⟩, ⟨28,132,160⟩, ⟨29,98,127⟩,
      ⟨30,183,213⟩, ⟨31,87,118⟩, ⟨32,88,120⟩, ⟨33,79,112⟩, ⟨34,76,110⟩, ⟨35,89,124⟩,
      ⟨36,108,144⟩, ⟨37,130,167⟩, ⟨38,83,121⟩, ⟨39,157,196⟩, ⟨40,113,153⟩, ⟨41,84,125⟩,
      ⟨42,105,147⟩, ⟨43,165,208⟩, ⟨44,134,178⟩, ⟨45,77,122⟩, ⟨46,164,210⟩, ⟨47,93,140⟩,
      ⟨48,166,214⟩, ⟨49,82,131⟩, ⟨50,96,146⟩, ⟨51,119,170⟩, ⟨52,123,175⟩, ⟨53,86,139⟩,
      ⟨54,97,151⟩, ⟨55,126,181⟩, ⟨56,141,197⟩, ⟨57,150,207⟩, ⟨58,91,149⟩, ⟨59,115,174⟩,
      ⟨60,138,198⟩, ⟨61,101,162⟩, ⟨62,109,171⟩, ⟨63,154,217⟩, ⟨64,128,192⟩, ⟨65,90,155⟩,
      ⟨66,92,158⟩, ⟨67,145,212⟩, ⟨68,135,203⟩, ⟨69,111,180⟩, ⟨70,78,148⟩, ⟨71,116,187⟩,
      ⟨72,100,172⟩, ⟨73,143,216⟩, ⟨74,94,168⟩, ⟨75,102,177⟩],[],[⟨106,107⟩]⟩
  | 73 => ⟨[⟨5,200,205⟩, ⟨7,218,225⟩, ⟨8,195,203⟩, ⟨9,96,105⟩, ⟨10,212,222⟩, ⟨11,83,94⟩,
      ⟨12,91,103⟩, ⟨13,93,106⟩, ⟨14,81,95⟩, ⟨15,100,115⟩, ⟨16,118,134⟩, ⟨17,206,223⟩,
      ⟨18,190,208⟩, ⟨19,131,150⟩, ⟨20,191,211⟩, ⟨21,119,140⟩, ⟨22,89,111⟩, ⟨23,179,202⟩,
      ⟨24,90,114⟩, ⟨25,133,158⟩, ⟨26,194,220⟩, ⟨27,170,197⟩, ⟨28,168,196⟩, ⟨29,87,116⟩,
      ⟨30,163,193⟩, ⟨31,155,186⟩, ⟨32,157,189⟩, ⟨33,97,130⟩, ⟨34,192,226⟩, ⟨35,85,120⟩,
      ⟨36,188,224⟩, ⟨37,141,178⟩, ⟨38,79,117⟩, ⟨39,182,221⟩, ⟨40,144,184⟩, ⟨41,112,153⟩,
      ⟨42,127,169⟩, ⟨43,80,123⟩, ⟨44,132,176⟩, ⟨45,107,152⟩, ⟨46,110,156⟩, ⟨47,172,219⟩,
      ⟨48,129,177⟩, ⟨49,138,187⟩, ⟨50,125,175⟩, ⟨51,109,160⟩, ⟨52,164,216⟩, ⟨53,121,174⟩,
      ⟨54,126,180⟩, ⟨55,99,154⟩, ⟨56,161,217⟩, ⟨57,142,199⟩, ⟨58,88,146⟩, ⟨59,108,167⟩,
      ⟨60,102,162⟩, ⟨61,122,183⟩, ⟨62,86,148⟩, ⟨63,84,147⟩, ⟨64,149,213⟩, ⟨65,145,210⟩,
      ⟨66,135,201⟩, ⟨67,92,159⟩, ⟨68,139,207⟩, ⟨69,82,151⟩, ⟨70,101,171⟩, ⟨71,143,214⟩,
      ⟨72,113,185⟩, ⟨73,136,209⟩, ⟨74,124,198⟩, ⟨75,98,173⟩, ⟨76,128,204⟩, ⟨77,104,181⟩,
      ⟨78,137,215⟩],[],[⟨165,166⟩]⟩
  | 74 => ⟨[⟨5,140,145⟩, ⟨7,105,112⟩, ⟨8,91,99⟩, ⟨9,210,219⟩, ⟨10,217,227⟩, ⟨11,87,98⟩,
      ⟨12,96,108⟩, ⟨13,125,138⟩, ⟨14,92,106⟩, ⟨15,143,158⟩, ⟨16,207,223⟩, ⟨17,205,222⟩,
      ⟨18,197,215⟩, ⟨19,168,187⟩, ⟨20,204,224⟩, ⟨21,162,183⟩, ⟨22,160,182⟩, ⟨23,90,113⟩,
      ⟨24,83,107⟩, ⟨25,171,196⟩, ⟨26,115,141⟩, ⟨27,167,194⟩, ⟨28,81,109⟩, ⟨29,93,122⟩,
      ⟨30,169,199⟩, ⟨31,178,209⟩, ⟨32,149,181⟩, ⟨33,85,118⟩, ⟨34,192,226⟩, ⟨35,137,172⟩,
      ⟨36,84,120⟩, ⟨37,119,156⟩, ⟨38,157,195⟩, ⟨39,159,198⟩, ⟨40,176,216⟩, ⟨41,179,220⟩,
      ⟨42,94,136⟩, ⟨43,86,129⟩, ⟨44,177,221⟩, ⟨45,82,127⟩, ⟨46,124,170⟩, ⟨47,95,142⟩,
      ⟨48,100,148⟩, ⟨49,117,166⟩, ⟨50,130,180⟩, ⟨51,150,201⟩, ⟨52,123,175⟩, ⟨53,80,133⟩,
      ⟨54,154,208⟩, ⟨55,151,206⟩, ⟨56,155,211⟩, ⟨57,131,188⟩, ⟨58,89,147⟩, ⟨59,134,193⟩,
      ⟨60,153,213⟩, ⟨61,102,163⟩, ⟨62,103,165⟩, ⟨63,101,164⟩, ⟨64,126,190⟩, ⟨65,121,186⟩,
      ⟨66,152,218⟩, ⟨67,135,202⟩, ⟨68,144,212⟩, ⟨69,116,185⟩, ⟨70,104,174⟩, ⟨71,132,203⟩,
      ⟨72,128,200⟩, ⟨73,88,161⟩, ⟨74,110,184⟩, ⟨75,139,214⟩, ⟨76,97,173⟩, ⟨77,114,191⟩,
      ⟨78,111,189⟩, ⟨79,146,225⟩],[],[⟨228,229⟩]⟩
  | 77 => ⟨[⟨5,188,193⟩, ⟨7,137,144⟩, ⟨8,110,118⟩, ⟨9,86,95⟩, ⟨10,166,176⟩, ⟨11,85,96⟩,
      ⟨12,200,212⟩, ⟨13,106,119⟩, ⟨14,191,205⟩, ⟨15,113,128⟩, ⟨16,211,227⟩, ⟨17,199,216⟩,
      ⟨18,204,222⟩, ⟨19,196,215⟩, ⟨20,208,228⟩, ⟨21,143,164⟩, ⟨22,185,207⟩, ⟨23,92,115⟩,
      ⟨24,170,194⟩, ⟨25,120,145⟩, ⟨26,103,129⟩, ⟨27,179,206⟩, ⟨28,210,238⟩, ⟨29,192,221⟩,
      ⟨30,172,202⟩, ⟨31,153,184⟩, ⟨32,201,233⟩, ⟨33,93,126⟩, ⟨34,91,125⟩, ⟨35,178,213⟩,
      ⟨36,195,231⟩, ⟨37,90,127⟩, ⟨38,116,154⟩, ⟨39,123,162⟩, ⟨40,94,134⟩, ⟨41,97,138⟩,
      ⟨42,88,130⟩, ⟨43,124,167⟩, ⟨44,107,151⟩, ⟨45,132,177⟩, ⟨46,114,160⟩, ⟨47,89,136⟩,
      ⟨48,189,237⟩, ⟨49,174,223⟩, ⟨50,186,236⟩, ⟨51,181,232⟩, ⟨52,87,139⟩, ⟨53,165,218⟩,
      ⟨54,98,152⟩, ⟨55,159,214⟩, ⟨56,142,198⟩, ⟨57,83,140⟩, ⟨58,105,163⟩, ⟨59,131,190⟩,
      ⟨60,122,182⟩, ⟨61,100,161⟩, ⟨62,135,197⟩, ⟨63,84,147⟩, ⟨64,156,220⟩, ⟨65,104,169⟩,
      ⟨66,109,175⟩, ⟨67,168,235⟩, ⟨68,149,217⟩, ⟨69,102,171⟩, ⟨70,117,187⟩, ⟨71,158,229⟩,
      ⟨72,101,173⟩, ⟨73,157,230⟩, ⟨74,150,224⟩, ⟨75,108,183⟩, ⟨76,133,209⟩, ⟨77,148,225⟩,
      ⟨78,141,219⟩, ⟨79,155,234⟩, ⟨80,146,226⟩, ⟨81,99,180⟩, ⟨82,121,203⟩],[],[⟨111,112⟩]⟩
  | 81 => ⟨[⟨5,115,120⟩, ⟨7,92,99⟩, ⟨8,226,234⟩, ⟨9,238,247⟩, ⟨10,236,246⟩, ⟨11,156,167⟩,
      ⟨12,231,243⟩, ⟨13,228,241⟩, ⟨14,225,239⟩, ⟨15,222,237⟩, ⟨16,105,121⟩, ⟨17,100,117⟩,
      ⟨18,104,122⟩, ⟨19,211,230⟩, ⟨20,229,249⟩, ⟨21,206,227⟩, ⟨22,89,111⟩, ⟨23,201,224⟩,
      ⟨24,199,223⟩, ⟨25,123,148⟩, ⟨26,194,220⟩, ⟨27,191,218⟩, ⟨28,188,216⟩, ⟨29,221,250⟩,
      ⟨30,116,146⟩, ⟨31,132,163⟩, ⟨32,103,135⟩, ⟨33,107,140⟩, ⟨34,210,244⟩, ⟨35,170,205⟩,
      ⟨36,129,165⟩, ⟨37,106,143⟩, ⟨38,162,200⟩, ⟨39,159,198⟩, ⟨40,157,197⟩, ⟨41,154,195⟩,
      ⟨42,151,193⟩, ⟨43,149,192⟩, ⟨44,108,152⟩, ⟨45,144,189⟩, ⟨46,93,139⟩, ⟨47,155,202⟩,
      ⟨48,136,184⟩, ⟨49,196,245⟩, ⟨50,130,180⟩, ⟨51,126,177⟩, ⟨52,183,235⟩, ⟨53,187,240⟩,
      ⟨54,91,145⟩, ⟨55,131,186⟩, ⟨56,125,181⟩, ⟨57,128,185⟩, ⟨58,110,168⟩, ⟨59,114,173⟩,
      ⟨60,182,242⟩, ⟨61,97,158⟩, ⟨62,147,209⟩, ⟨63,169,232⟩, ⟨64,96,160⟩, ⟨65,142,207⟩,
      ⟨66,109,175⟩, ⟨67,150,217⟩, ⟨68,98,166⟩, ⟨69,179,248⟩, ⟨70,94,164⟩, ⟨71,119,190⟩,
      ⟨72,102,174⟩, ⟨73,88,161⟩, ⟨74,138,212⟩, ⟨75,101,176⟩, ⟨76,127,203⟩, ⟨77,137,214⟩,
      ⟨78,141,219⟩, ⟨79,134,213⟩, ⟨80,153,233⟩, ⟨81,90,171⟩, ⟨82,133,215⟩, ⟨83,95,178⟩,
      ⟨84,124,208⟩, ⟨85,87,172⟩, ⟨86,118,204⟩],[],[⟨112,113⟩]⟩
  | _ => ⟨[],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bounded5 (t : ℕ) (enough : t=0 ∨ 2*5-4<t) (small : ¬ grows 5 t) : Base 5 t := by
  have list : t=0 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=32 ∨ t=33 ∨ t=34 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=40 ∨ t=41 ∨ t=42 ∨ t=44 ∨ t=45 ∨ t=46 ∨ t=48 ∨ t=49 ∨ t=50 ∨ t=52 ∨ t=53 ∨ t=54 ∨ t=56 ∨ t=57 ∨ t=58 ∨ t=60 ∨ t=61 ∨ t=62 ∨ t=65 ∨ t=66 ∨ t=69 ∨ t=70 ∨ t=73 ∨ t=74 ∨ t=77 ∨ t=81 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  refine ⟨prefix5 t,MixedPlan.valid_of_check ?_⟩
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.Base w t := by
      apply MixedTable.extend_to_all _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.bounded4 s enough small
      · exact MixedTable.bounded5 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.realizes odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
end ChildH1
namespace ChildH2
open SharedTwoHams SharedTwoHams.TwoHams AlspachConjecture
/- MixedSmallCases -/
section
open SimpleGraph
namespace TwoHams.MixedSmall

private theorem from_certificate {n N w t q h a b : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (cert : ∃ P : MixedPlan, P.Valid N w t a b) (order : N=0 ∨ N=n)
    (qa : a ≤ q) (hb : b ≤ h) (total : w+3*t+4*q+h=n/2) (room : w+1 ≤ w+3*t+4*a+b) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  obtain ⟨P,ok⟩ := cert
  exact P.complete odd pairs order ok qa hb total room

private theorem c6_1_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 1 1 2 := by
  refine ⟨⟨[⟨6,8,14⟩],
      [⟨9,12,10,11⟩],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_6_0 : ∃ P : MixedPlan, P.Valid 0 6 1 0 6 := by
  refine ⟨⟨[⟨6,8,14⟩],
      [],
      [⟨9,10⟩, ⟨11,12⟩, ⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_2_23 : ∃ P : MixedPlan, P.Valid 23 6 1 0 2 := by
  refine ⟨⟨[⟨6,8,9⟩],
      [],
      [⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_3_25 : ∃ P : MixedPlan, P.Valid 25 6 1 0 3 := by
  refine ⟨⟨[⟨6,8,11⟩],
      [],
      [⟨9,10⟩, ⟨12,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_4_27 : ∃ P : MixedPlan, P.Valid 27 6 1 0 4 := by
  refine ⟨⟨[⟨6,8,13⟩],
      [],
      [⟨9,10⟩, ⟨11,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_5_29 : ∃ P : MixedPlan, P.Valid 29 6 1 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩],
      [],
      [⟨9,10⟩, ⟨11,12⟩, ⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 2 1 2 := by
  refine ⟨⟨[⟨6,12,18⟩, ⟨8,9,17⟩],
      [⟨10,16,11,15⟩],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_6_0 : ∃ P : MixedPlan, P.Valid 0 6 2 0 6 := by
  refine ⟨⟨[⟨6,12,18⟩, ⟨8,9,17⟩],
      [],
      [⟨10,11⟩, ⟨13,15⟩, ⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_2_29 : ∃ P : MixedPlan, P.Valid 29 6 2 0 2 := by
  refine ⟨⟨[⟨6,9,14⟩, ⟨8,10,11⟩],
      [],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_3_31 : ∃ P : MixedPlan, P.Valid 31 6 2 0 3 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,12⟩],
      [],
      [⟨11,13⟩, ⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_4_33 : ∃ P : MixedPlan, P.Valid 33 6 2 0 4 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,11,13⟩],
      [],
      [⟨10,12⟩, ⟨15,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_5_35 : ∃ P : MixedPlan, P.Valid 35 6 2 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,16⟩],
      [],
      [⟨11,12⟩, ⟨13,15⟩, ⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 3 1 2 := by
  refine ⟨⟨[⟨6,15,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩],
      [⟨11,16,13,14⟩],
      [⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_6_0 : ∃ P : MixedPlan, P.Valid 0 6 3 0 6 := by
  refine ⟨⟨[⟨6,15,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩],
      [],
      [⟨11,13⟩, ⟨14,16⟩, ⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_2_35 : ∃ P : MixedPlan, P.Valid 35 6 3 0 2 := by
  refine ⟨⟨[⟨6,11,17⟩, ⟨8,12,15⟩, ⟨9,10,16⟩],
      [],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_3_37 : ∃ P : MixedPlan, P.Valid 37 6 3 0 3 := by
  refine ⟨⟨[⟨6,12,18⟩, ⟨8,9,17⟩, ⟨10,11,16⟩],
      [],
      [⟨13,15⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_4_39 : ∃ P : MixedPlan, P.Valid 39 6 3 0 4 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,19⟩, ⟨11,12,16⟩],
      [],
      [⟨13,15⟩, ⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_5_41 : ∃ P : MixedPlan, P.Valid 41 6 3 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,19⟩, ⟨11,12,18⟩],
      [],
      [⟨13,15⟩, ⟨16,17⟩, ⟨20,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 4 1 2 := by
  refine ⟨⟨[⟨6,18,24⟩, ⟨8,15,23⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [⟨16,20,17,19⟩],
      [⟨12,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_6_0 : ∃ P : MixedPlan, P.Valid 0 6 4 0 6 := by
  refine ⟨⟨[⟨6,18,24⟩, ⟨8,15,23⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [],
      [⟨12,14⟩, ⟨16,17⟩, ⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_2_41 : ∃ P : MixedPlan, P.Valid 41 6 4 0 2 := by
  refine ⟨⟨[⟨6,14,20⟩, ⟨8,11,19⟩, ⟨9,15,17⟩, ⟨10,13,18⟩],
      [],
      [⟨12,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_3_43 : ∃ P : MixedPlan, P.Valid 43 6 4 0 3 := by
  refine ⟨⟨[⟨6,15,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩, ⟨11,14,18⟩],
      [],
      [⟨13,17⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_4_45 : ∃ P : MixedPlan, P.Valid 45 6 4 0 4 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,19⟩, ⟨11,12,22⟩, ⟨13,15,17⟩],
      [],
      [⟨16,18⟩, ⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_5_47 : ∃ P : MixedPlan, P.Valid 47 6 4 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,19⟩, ⟨11,12,23⟩, ⟨13,16,18⟩],
      [],
      [⟨15,17⟩, ⟨20,21⟩, ⟨22,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_5_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 5 1 2 := by
  refine ⟨⟨[⟨6,21,27⟩, ⟨8,18,26⟩, ⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [⟨13,22,15,20⟩],
      [⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_5_0_4_0 : ∃ P : MixedPlan, P.Valid 0 6 5 0 4 := by
  refine ⟨⟨[⟨6,15,21⟩, ⟨8,17,25⟩, ⟨9,13,22⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [],
      [⟨16,18⟩, ⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_5_0_2_47 : ∃ P : MixedPlan, P.Valid 47 6 5 0 2 := by
  refine ⟨⟨[⟨6,17,23⟩, ⟨8,14,22⟩, ⟨9,12,21⟩, ⟨10,18,19⟩, ⟨11,16,20⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_5_0_3_49 : ∃ P : MixedPlan, P.Valid 49 6 5 0 3 := by
  refine ⟨⟨[⟨6,18,24⟩, ⟨8,15,23⟩, ⟨9,13,22⟩, ⟨10,11,21⟩, ⟨12,17,20⟩],
      [],
      [⟨14,16⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_6_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 6 1 2 := by
  refine ⟨⟨[⟨6,24,30⟩, ⟨8,21,29⟩, ⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,15,26⟩, ⟨12,13,25⟩],
      [⟨14,20,16,18⟩],
      [⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_6_0_4_0 : ∃ P : MixedPlan, P.Valid 0 6 6 0 4 := by
  refine ⟨⟨[⟨6,22,28⟩, ⟨8,16,24⟩, ⟨9,14,23⟩, ⟨10,17,27⟩, ⟨11,15,26⟩, ⟨12,13,25⟩],
      [],
      [⟨18,19⟩, ⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_6_0_2_53 : ∃ P : MixedPlan, P.Valid 53 6 6 0 2 := by
  refine ⟨⟨[⟨6,20,26⟩, ⟨8,17,25⟩, ⟨9,15,24⟩, ⟨10,13,23⟩, ⟨12,19,22⟩, ⟨14,18,21⟩],
      [],
      [⟨11,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_6_0_3_55 : ∃ P : MixedPlan, P.Valid 55 6 6 0 3 := by
  refine ⟨⟨[⟨6,21,27⟩, ⟨8,18,26⟩, ⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩, ⟨13,20,22⟩],
      [],
      [⟨15,17⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_7_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 7 1 2 := by
  refine ⟨⟨[⟨6,27,33⟩, ⟨8,24,32⟩, ⟨9,22,31⟩, ⟨10,20,30⟩, ⟨11,18,29⟩, ⟨12,14,26⟩, ⟨13,15,28⟩],
      [⟨19,25,21,23⟩],
      [⟨16,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_7_0_4_0 : ∃ P : MixedPlan, P.Valid 0 6 7 0 4 := by
  refine ⟨⟨[⟨6,25,31⟩, ⟨8,16,24⟩, ⟨9,21,30⟩, ⟨10,17,27⟩, ⟨11,18,29⟩, ⟨12,14,26⟩, ⟨13,15,28⟩],
      [],
      [⟨19,20⟩, ⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_7_0_2_59 : ∃ P : MixedPlan, P.Valid 59 6 7 0 2 := by
  refine ⟨⟨[⟨6,23,29⟩, ⟨8,20,28⟩, ⟨9,18,27⟩, ⟨10,14,24⟩, ⟨11,15,26⟩, ⟨12,13,25⟩, ⟨16,21,22⟩],
      [],
      [⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_7_0_3_61 : ∃ P : MixedPlan, P.Valid 61 6 7 0 3 := by
  refine ⟨⟨[⟨6,24,30⟩, ⟨8,21,29⟩, ⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,15,26⟩, ⟨12,13,25⟩, ⟨16,22,23⟩],
      [],
      [⟨14,20⟩, ⟨18,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_8_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 8 1 2 := by
  refine ⟨⟨[⟨6,30,36⟩, ⟨8,27,35⟩, ⟨9,25,34⟩, ⟨10,23,33⟩, ⟨11,21,32⟩, ⟨12,16,28⟩, ⟨13,18,31⟩, ⟨14,15,29⟩],
      [⟨17,22,19,20⟩],
      [⟨24,26⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_8_0_4_0 : ∃ P : MixedPlan, P.Valid 0 6 8 0 4 := by
  refine ⟨⟨[⟨6,17,23⟩, ⟨8,26,34⟩, ⟨9,24,33⟩, ⟨10,22,32⟩, ⟨11,18,29⟩, ⟨12,19,31⟩, ⟨13,15,28⟩, ⟨14,16,30⟩],
      [],
      [⟨20,21⟩, ⟨25,27⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_8_0_2_65 : ∃ P : MixedPlan, P.Valid 65 6 8 0 2 := by
  refine ⟨⟨[⟨6,26,32⟩, ⟨8,23,31⟩, ⟨9,21,30⟩, ⟨10,19,29⟩, ⟨11,13,24⟩, ⟨12,15,27⟩, ⟨17,20,28⟩, ⟨18,22,25⟩],
      [],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_8_0_3_67 : ∃ P : MixedPlan, P.Valid 67 6 8 0 3 := by
  refine ⟨⟨[⟨6,27,33⟩, ⟨8,24,32⟩, ⟨9,22,31⟩, ⟨10,20,30⟩, ⟨11,18,29⟩, ⟨12,14,26⟩, ⟨13,15,28⟩, ⟨19,23,25⟩],
      [],
      [⟨17,21⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short6_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 1 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_1_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c6_1_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c6_1_0_2_23 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_1_0_3_25 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_1_0_4_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_1_0_5_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 2 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_2_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c6_2_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c6_2_0_2_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_2_0_3_31 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_2_0_4_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_2_0_5_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 3 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c6_3_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c6_3_0_2_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_3_0_3_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_3_0_4_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_3_0_5_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 4 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c6_4_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c6_4_0_2_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_4_0_3_43 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_4_0_4_45 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_4_0_5_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_5 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*5+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 5 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 5 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_5_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c6_5_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c6_5_0_2_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_5_0_3_49 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_6 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*6+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 6 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 6 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_6_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c6_6_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c6_6_0_2_53 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_6_0_3_55 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_7 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*7+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 7 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 7≠1 ∧ 7≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 7 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_7_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c6_7_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c6_7_0_2_59 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_7_0_3_61 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_8 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*8+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 8 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 8≠1 ∧ 8≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 8 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_8_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c6_8_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c6_8_0_2_65 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_8_0_3_67 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

theorem realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w t q h : ℕ) (hw : 6 ≤ w) (up : w ≤ 6) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ Exceptional n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact short6_1 odd pairs q h hh total exc extra
    · exact short6_2 odd pairs q h hh total exc extra
    · exact short6_3 odd pairs q h hh total exc extra
    · exact short6_4 odd pairs q h hh total exc extra
    · exact short6_5 odd pairs q h hh total exc extra
    · exact short6_6 odd pairs q h hh total exc extra
    · exact short6_7 odd pairs q h hh total exc extra
    · exact short6_8 odd pairs q h hh total exc extra

end TwoHams.MixedSmall
end

/- MixedSchedule -/
section
namespace TwoHams.MixedTable

def seed (w t : ℕ) :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then 0 else a+1+(v+3-a%4)%4

def grows (w t : ℕ) :=
  let s := seed w t
  s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s

def Base (w t : ℕ) := ∃ P : MixedPlan, P.Valid 0 w t 0 2

theorem extend_to_all {w : ℕ} (lookup : ∀ t, 4 ≤ w → w ≤ 8 → (t=0 ∨ 2*w-4<t) → ¬ grows w t → Base w t)
    {t : ℕ} (hw : 4 ≤ w) (up : w ≤ 8) (ht : t=0 ∨ 2*w-4<t) : Base w t := by
  by_cases large : grows w t
  · let s := seed w t
    have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := large
    have span : s=0 ∨ 2*w-4<s := by dsimp [s,seed]; split_ifs <;> omega
    have le : s ≤ 2*w := by dsimp [s,seed]; split_ifs <;> omega
    have early : ¬ grows w s := by unfold grows; omega
    obtain ⟨P,ok⟩ := lookup _ hw up span early
    have cong : (t-s)%4 = (2*((w+3*s+2)+1)-1)%4 := by
      dsimp [s,seed] at room ⊢
      split_ifs at room ⊢ <;> omega
    have block := odd_langford_triangles (by omega : 4 ≤ w+3*s+2+1) room.2 cong
    obtain ⟨Q,hQ⟩ := MixedPlan.with_triangle_block ok block
    exact ⟨Q,by simpa only [Nat.add_sub_of_le room.1] using hQ⟩
  · exact lookup t hw up ht large

end TwoHams.MixedTable
end

/- MixedPrefix6 -/
section
namespace TwoHams.MixedTable

private def prefix6 : ℕ → MixedPlan
  | 0 => ⟨[],[],[⟨6,8⟩]⟩
  | 9 => ⟨[⟨6,22,28⟩, ⟨8,23,31⟩, ⟨9,24,33⟩, ⟨10,19,29⟩, ⟨11,15,26⟩, ⟨12,20,32⟩,
      ⟨13,17,30⟩, ⟨14,21,35⟩, ⟨16,18,34⟩],[],[⟨25,27⟩]⟩
  | 10 => ⟨[⟨6,24,30⟩, ⟨8,29,37⟩, ⟨9,22,31⟩, ⟨10,25,35⟩, ⟨11,21,32⟩, ⟨12,14,26⟩,
      ⟨13,23,36⟩, ⟨15,19,34⟩, ⟨16,17,33⟩, ⟨18,20,38⟩],[],[⟨27,28⟩]⟩
  | 11 => ⟨[⟨6,28,34⟩, ⟨8,29,37⟩, ⟨9,30,39⟩, ⟨10,22,32⟩, ⟨11,20,31⟩, ⟨12,26,38⟩,
      ⟨13,27,40⟩, ⟨14,19,33⟩, ⟨15,21,36⟩, ⟨16,25,41⟩, ⟨17,18,35⟩],[],[⟨23,24⟩]⟩
  | 12 => ⟨[⟨6,29,35⟩, ⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,32,42⟩, ⟨11,27,38⟩, ⟨12,22,34⟩,
      ⟨13,17,30⟩, ⟨14,25,39⟩, ⟨15,28,43⟩, ⟨16,20,36⟩, ⟨18,19,37⟩, ⟨21,23,44⟩],[],[⟨24,26⟩]⟩
  | 13 => ⟨[⟨6,34,40⟩, ⟨8,36,44⟩, ⟨9,20,29⟩, ⟨10,37,47⟩, ⟨11,24,35⟩, ⟨12,31,43⟩,
      ⟨13,26,39⟩, ⟨14,19,33⟩, ⟨15,27,42⟩, ⟨16,22,38⟩, ⟨17,28,45⟩, ⟨18,23,41⟩,
      ⟨21,25,46⟩],[],[⟨30,32⟩]⟩
  | 14 => ⟨[⟨6,28,34⟩, ⟨8,41,49⟩, ⟨9,39,48⟩, ⟨10,21,31⟩, ⟨11,35,46⟩, ⟨12,26,38⟩,
      ⟨13,29,42⟩, ⟨14,36,50⟩, ⟨15,30,45⟩, ⟨16,27,43⟩, ⟨17,23,40⟩, ⟨18,19,37⟩,
      ⟨20,24,44⟩, ⟨22,25,47⟩],[],[⟨32,33⟩]⟩
  | 15 => ⟨[⟨6,47,53⟩, ⟨8,26,34⟩, ⟨9,42,51⟩, ⟨10,33,43⟩, ⟨11,27,38⟩, ⟨12,32,44⟩,
      ⟨13,24,37⟩, ⟨14,21,35⟩, ⟨15,30,45⟩, ⟨16,36,52⟩, ⟨17,22,39⟩, ⟨18,28,46⟩,
      ⟨19,31,50⟩, ⟨20,29,49⟩, ⟨23,25,48⟩],[],[⟨40,41⟩]⟩
  | 16 => ⟨[⟨6,44,50⟩, ⟨8,35,43⟩, ⟨9,24,33⟩, ⟨10,38,48⟩, ⟨11,41,52⟩, ⟨12,30,42⟩,
      ⟨13,27,40⟩, ⟨14,39,53⟩, ⟨15,32,47⟩, ⟨16,20,36⟩, ⟨17,28,45⟩, ⟨18,19,37⟩,
      ⟨21,25,46⟩, ⟨22,34,56⟩, ⟨23,31,54⟩, ⟨26,29,55⟩],[],[⟨49,51⟩]⟩
  | 18 => ⟨[⟨6,56,62⟩, ⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,49,59⟩, ⟨11,46,57⟩, ⟨12,30,42⟩,
      ⟨13,39,52⟩, ⟨14,47,61⟩, ⟨15,45,60⟩, ⟨16,37,53⟩, ⟨17,27,44⟩, ⟨18,25,43⟩,
      ⟨19,29,48⟩, ⟨20,38,58⟩, ⟨21,34,55⟩, ⟨22,32,54⟩, ⟨23,28,51⟩, ⟨24,26,50⟩],[],[⟨35,36⟩]⟩
  | 19 => ⟨[⟨6,27,33⟩, ⟨8,56,64⟩, ⟨9,39,48⟩, ⟨10,47,57⟩, ⟨11,40,51⟩, ⟨12,31,43⟩,
      ⟨13,50,63⟩, ⟨14,32,46⟩, ⟨15,37,52⟩, ⟨16,38,54⟩, ⟨17,45,62⟩, ⟨18,42,60⟩,
      ⟨19,34,53⟩, ⟨20,41,61⟩, ⟨21,44,65⟩, ⟨22,36,58⟩, ⟨23,26,49⟩, ⟨24,35,59⟩,
      ⟨25,30,55⟩],[],[⟨28,29⟩]⟩
  | 20 => ⟨[⟨6,37,43⟩, ⟨8,59,67⟩, ⟨9,36,45⟩, ⟨10,32,42⟩, ⟨11,30,41⟩, ⟨12,40,52⟩,
      ⟨13,51,64⟩, ⟨14,33,47⟩, ⟨15,53,68⟩, ⟨16,50,66⟩, ⟨17,46,63⟩, ⟨18,39,57⟩,
      ⟨19,29,48⟩, ⟨20,35,55⟩, ⟨21,44,65⟩, ⟨22,27,49⟩, ⟨23,38,61⟩, ⟨24,34,58⟩,
      ⟨25,31,56⟩, ⟨26,28,54⟩],[],[⟨60,62⟩]⟩
  | 22 => ⟨[⟨6,44,50⟩, ⟨8,58,66⟩, ⟨9,30,39⟩, ⟨10,63,73⟩, ⟨11,57,68⟩, ⟨12,29,41⟩,
      ⟨13,33,46⟩, ⟨14,51,65⟩, ⟨15,49,64⟩, ⟨16,38,54⟩, ⟨17,43,60⟩, ⟨18,52,70⟩,
      ⟨19,37,56⟩, ⟨20,42,62⟩, ⟨21,53,74⟩, ⟨22,47,69⟩, ⟨23,32,55⟩, ⟨24,48,72⟩,
      ⟨25,36,61⟩, ⟨26,45,71⟩, ⟨27,40,67⟩, ⟨28,31,59⟩],[],[⟨34,35⟩]⟩
  | 23 => ⟨[⟨6,41,47⟩, ⟨8,68,76⟩, ⟨9,66,75⟩, ⟨10,67,77⟩, ⟨11,38,49⟩, ⟨12,60,72⟩,
      ⟨13,57,70⟩, ⟨14,36,50⟩, ⟨15,37,52⟩, ⟨16,35,51⟩, ⟨17,45,62⟩, ⟨18,46,64⟩,
      ⟨19,55,74⟩, ⟨20,53,73⟩, ⟨21,48,69⟩, ⟨22,32,54⟩, ⟨23,40,63⟩, ⟨24,34,58⟩,
      ⟨25,31,56⟩, ⟨26,39,65⟩, ⟨27,44,71⟩, ⟨28,33,61⟩, ⟨29,30,59⟩],[],[⟨42,43⟩]⟩
  | 24 => ⟨[⟨6,45,51⟩, ⟨8,63,71⟩, ⟨9,33,42⟩, ⟨10,65,75⟩, ⟨11,69,80⟩, ⟨12,56,68⟩,
      ⟨13,34,47⟩, ⟨14,46,60⟩, ⟨15,37,52⟩, ⟨16,39,55⟩, ⟨17,31,48⟩, ⟨18,41,59⟩,
      ⟨19,43,62⟩, ⟨20,53,73⟩, ⟨21,58,79⟩, ⟨22,50,72⟩, ⟨23,38,61⟩, ⟨24,54,78⟩,
      ⟨25,32,57⟩, ⟨26,44,70⟩, ⟨27,40,67⟩, ⟨28,49,77⟩, ⟨29,35,64⟩, ⟨30,36,66⟩],[],[⟨74,76⟩]⟩
  | 26 => ⟨[⟨6,80,86⟩, ⟨8,71,79⟩, ⟨9,73,82⟩, ⟨10,37,47⟩, ⟨11,43,54⟩, ⟨12,51,63⟩,
      ⟨13,33,46⟩, ⟨14,38,52⟩, ⟨15,69,84⟩, ⟨16,48,64⟩, ⟨17,49,66⟩, ⟨18,57,75⟩,
      ⟨19,58,77⟩, ⟨20,56,76⟩, ⟨21,62,83⟩, ⟨22,59,81⟩, ⟨23,55,78⟩, ⟨24,50,74⟩,
      ⟨25,36,61⟩, ⟨26,34,60⟩, ⟨27,40,67⟩, ⟨28,42,70⟩, ⟨29,39,68⟩, ⟨30,35,65⟩,
      ⟨31,41,72⟩, ⟨32,53,85⟩],[],[⟨44,45⟩]⟩
  | 27 => ⟨[⟨6,36,42⟩, ⟨8,44,52⟩, ⟨9,34,43⟩, ⟨10,76,86⟩, ⟨11,46,57⟩, ⟨12,37,49⟩,
      ⟨13,56,69⟩, ⟨14,53,67⟩, ⟨15,66,81⟩, ⟨16,58,74⟩, ⟨17,70,87⟩, ⟨18,54,72⟩,
      ⟨19,65,84⟩, ⟨20,59,79⟩, ⟨21,41,62⟩, ⟨22,63,85⟩, ⟨23,60,83⟩, ⟨24,64,88⟩,
      ⟨25,50,75⟩, ⟨26,47,73⟩, ⟨27,55,82⟩, ⟨28,61,89⟩, ⟨29,51,80⟩, ⟨30,48,78⟩,
      ⟨31,40,71⟩, ⟨32,45,77⟩, ⟨33,35,68⟩],[],[⟨38,39⟩]⟩
  | 28 => ⟨[⟨6,38,44⟩, ⟨8,45,53⟩, ⟨9,81,90⟩, ⟨10,79,89⟩, ⟨11,39,50⟩, ⟨12,63,75⟩,
      ⟨13,69,82⟩, ⟨14,70,84⟩, ⟨15,65,80⟩, ⟨16,41,57⟩, ⟨17,35,52⟩, ⟨18,36,54⟩,
      ⟨19,67,86⟩, ⟨20,40,60⟩, ⟨21,37,58⟩, ⟨22,56,78⟩, ⟨23,48,71⟩, ⟨24,59,83⟩,
      ⟨25,47,72⟩, ⟨26,61,87⟩, ⟨27,49,76⟩, ⟨28,64,92⟩, ⟨29,62,91⟩, ⟨30,43,73⟩,
      ⟨31,46,77⟩, ⟨32,42,74⟩, ⟨33,55,88⟩, ⟨34,51,85⟩],[],[⟨66,68⟩]⟩
  | 30 => ⟨[⟨6,90,96⟩, ⟨8,41,49⟩, ⟨9,55,64⟩, ⟨10,43,53⟩, ⟨11,78,89⟩, ⟨12,80,92⟩,
      ⟨13,48,61⟩, ⟨14,42,56⟩, ⟨15,58,73⟩, ⟨16,63,79⟩, ⟨17,77,94⟩, ⟨18,69,87⟩,
      ⟨19,57,76⟩, ⟨20,54,74⟩, ⟨21,70,91⟩, ⟨22,37,59⟩, ⟨23,72,95⟩, ⟨24,44,68⟩,
      ⟨25,60,85⟩, ⟨26,62,88⟩, ⟨27,39,66⟩, ⟨28,65,93⟩, ⟨29,38,67⟩, ⟨30,45,75⟩,
      ⟨31,40,71⟩, ⟨32,50,82⟩, ⟨33,51,84⟩, ⟨34,52,86⟩, ⟨35,46,81⟩, ⟨36,47,83⟩],[],[⟨97,98⟩]⟩
  | 31 => ⟨[⟨6,91,97⟩, ⟨8,48,56⟩, ⟨9,92,101⟩, ⟨10,44,54⟩, ⟨11,40,51⟩, ⟨12,47,59⟩,
      ⟨13,87,100⟩, ⟨14,50,64⟩, ⟨15,38,53⟩, ⟨16,65,81⟩, ⟨17,79,96⟩, ⟨18,71,89⟩,
      ⟨19,55,74⟩, ⟨20,68,88⟩, ⟨21,73,94⟩, ⟨22,76,98⟩, ⟨23,61,84⟩, ⟨24,42,66⟩,
      ⟨25,60,85⟩, ⟨26,49,75⟩, ⟨27,72,99⟩, ⟨28,39,67⟩, ⟨29,57,86⟩, ⟨30,63,93⟩,
      ⟨31,52,83⟩, ⟨32,58,90⟩, ⟨33,62,95⟩, ⟨34,46,80⟩, ⟨35,43,78⟩, ⟨36,41,77⟩,
      ⟨37,45,82⟩],[],[⟨69,70⟩]⟩
  | 32 => ⟨[⟨6,48,54⟩, ⟨8,42,50⟩, ⟨9,87,96⟩, ⟨10,43,53⟩, ⟨11,75,86⟩, ⟨12,39,51⟩,
      ⟨13,82,95⟩, ⟨14,66,80⟩, ⟨15,64,79⟩, ⟨16,41,57⟩, ⟨17,45,62⟩, ⟨18,63,81⟩,
      ⟨19,49,68⟩, ⟨20,83,103⟩, ⟨21,44,65⟩, ⟨22,69,91⟩, ⟨23,70,93⟩, ⟨24,60,84⟩,
      ⟨25,72,97⟩, ⟨26,73,99⟩, ⟨27,61,88⟩, ⟨28,74,102⟩, ⟨29,56,85⟩, ⟨30,47,77⟩,
      ⟨31,58,89⟩, ⟨32,46,78⟩, ⟨33,71,104⟩, ⟨34,67,101⟩, ⟨35,59,94⟩, ⟨36,40,76⟩,
      ⟨37,55,92⟩, ⟨38,52,90⟩],[],[⟨98,100⟩]⟩
  | 34 => ⟨[⟨6,104,110⟩, ⟨8,101,109⟩, ⟨9,91,100⟩, ⟨10,97,107⟩, ⟨11,51,62⟩, ⟨12,53,65⟩,
      ⟨13,90,103⟩, ⟨14,88,102⟩, ⟨15,43,58⟩, ⟨16,66,82⟩, ⟨17,79,96⟩, ⟨18,77,95⟩,
      ⟨19,55,74⟩, ⟨20,85,105⟩, ⟨21,50,71⟩, ⟨22,59,81⟩, ⟨23,41,64⟩, ⟨24,63,87⟩,
      ⟨25,67,92⟩, ⟨26,68,94⟩, ⟨27,49,76⟩, ⟨28,70,98⟩, ⟨29,44,73⟩, ⟨30,45,75⟩,
      ⟨31,52,83⟩, ⟨32,48,80⟩, ⟨33,60,93⟩, ⟨34,72,106⟩, ⟨35,54,89⟩, ⟨36,42,78⟩,
      ⟨37,47,84⟩, ⟨38,61,99⟩, ⟨39,69,108⟩, ⟨40,46,86⟩],[],[⟨56,57⟩]⟩
  | 35 => ⟨[⟨6,56,62⟩, ⟨8,44,52⟩, ⟨9,102,111⟩, ⟨10,84,94⟩, ⟨11,97,108⟩, ⟨12,101,113⟩,
      ⟨13,93,106⟩, ⟨14,91,105⟩, ⟨15,88,103⟩, ⟨16,64,80⟩, ⟨17,50,67⟩, ⟨18,55,73⟩,
      ⟨19,47,66⟩, ⟨20,49,69⟩, ⟨21,57,78⟩, ⟨22,77,99⟩, ⟨23,53,76⟩, ⟨24,83,107⟩,
      ⟨25,87,112⟩, ⟨26,42,68⟩, ⟨27,45,72⟩, ⟨28,82,110⟩, ⟨29,61,90⟩, ⟨30,59,89⟩,
      ⟨31,65,96⟩, ⟨32,60,92⟩, ⟨33,71,104⟩, ⟨34,51,85⟩, ⟨35,46,81⟩, ⟨36,43,79⟩,
      ⟨37,63,100⟩, ⟨38,48,86⟩, ⟨39,70,109⟩, ⟨40,58,98⟩, ⟨41,54,95⟩],[],[⟨74,75⟩]⟩
  | 36 => ⟨[⟨6,110,116⟩, ⟨8,107,115⟩, ⟨9,44,53⟩, ⟨10,101,111⟩, ⟨11,50,61⟩, ⟨12,94,106⟩,
      ⟨13,60,73⟩, ⟨14,78,92⟩, ⟨15,83,98⟩, ⟨16,75,91⟩, ⟨17,86,103⟩, ⟨18,84,102⟩,
      ⟨19,51,70⟩, ⟨20,46,66⟩, ⟨21,43,64⟩, ⟨22,59,81⟩, ⟨23,45,68⟩, ⟨24,76,100⟩,
      ⟨25,87,112⟩, ⟨26,79,105⟩, ⟨27,47,74⟩, ⟨28,71,99⟩, ⟨29,85,114⟩, ⟨30,58,88⟩,
      ⟨31,49,80⟩, ⟨32,72,104⟩, ⟨33,57,90⟩, ⟨34,48,82⟩, ⟨35,62,97⟩, ⟨36,77,113⟩,
      ⟨37,52,89⟩, ⟨38,55,93⟩, ⟨39,69,108⟩, ⟨40,56,96⟩, ⟨41,54,95⟩, ⟨42,67,109⟩],[],[⟨63,65⟩]⟩
  | 38 => ⟨[⟨6,63,69⟩, ⟨8,100,108⟩, ⟨9,111,120⟩, ⟨10,109,119⟩, ⟨11,107,118⟩, ⟨12,105,117⟩,
      ⟨13,102,115⟩, ⟨14,54,68⟩, ⟨15,97,112⟩, ⟨16,94,110⟩, ⟨17,62,79⟩, ⟨18,88,106⟩,
      ⟨19,55,74⟩, ⟨20,56,76⟩, ⟨21,92,113⟩, ⟨22,60,82⟩, ⟨23,93,116⟩, ⟨24,66,90⟩,
      ⟨25,52,77⟩, ⟨26,45,71⟩, ⟨27,58,85⟩, ⟨28,86,114⟩, ⟨29,46,75⟩, ⟨30,53,83⟩,
      ⟨31,67,98⟩, ⟨32,49,81⟩, ⟨33,51,84⟩, ⟨34,70,104⟩, ⟨35,64,99⟩, ⟨36,65,101⟩,
      ⟨37,59,96⟩, ⟨38,57,95⟩, ⟨39,50,89⟩, ⟨40,47,87⟩, ⟨41,80,121⟩, ⟨42,61,103⟩,
      ⟨43,48,91⟩, ⟨44,78,122⟩],[],[⟨72,73⟩]⟩
  | 39 => ⟨[⟨6,60,66⟩, ⟨8,116,124⟩, ⟨9,114,123⟩, ⟨10,112,122⟩, ⟨11,61,72⟩, ⟨12,108,120⟩,
      ⟨13,63,76⟩, ⟨14,97,111⟩, ⟨15,100,115⟩, ⟨16,94,110⟩, ⟨17,53,70⟩, ⟨18,80,98⟩,
      ⟨19,49,68⟩, ⟨20,57,77⟩, ⟨21,83,104⟩, ⟨22,99,121⟩, ⟨23,69,92⟩, ⟨24,64,88⟩,
      ⟨25,46,71⟩, ⟨26,48,74⟩, ⟨27,55,82⟩, ⟨28,85,113⟩, ⟨29,73,102⟩, ⟨30,87,117⟩,
      ⟨31,62,93⟩, ⟨32,54,86⟩, ⟨33,51,84⟩, ⟨34,75,109⟩, ⟨35,56,91⟩, ⟨36,65,101⟩,
      ⟨37,59,96⟩, ⟨38,67,105⟩, ⟨39,79,118⟩, ⟨40,50,90⟩, ⟨41,78,119⟩, ⟨42,47,89⟩,
      ⟨43,52,95⟩, ⟨44,81,125⟩, ⟨45,58,103⟩],[],[⟨106,107⟩]⟩
  | 40 => ⟨[⟨6,70,76⟩, ⟨8,103,111⟩, ⟨9,112,121⟩, ⟨10,67,77⟩, ⟨11,58,69⟩, ⟨12,107,119⟩,
      ⟨13,105,118⟩, ⟨14,106,120⟩, ⟨15,108,123⟩, ⟨16,100,116⟩, ⟨17,56,73⟩, ⟨18,96,114⟩,
      ⟨19,75,94⟩, ⟨20,89,109⟩, ⟨21,47,68⟩, ⟨22,63,85⟩, ⟨23,51,74⟩, ⟨24,48,72⟩,
      ⟨25,54,79⟩, ⟨26,65,91⟩, ⟨27,95,122⟩, ⟨28,50,78⟩, ⟨29,86,115⟩, ⟨30,62,92⟩,
      ⟨31,71,102⟩, ⟨32,49,81⟩, ⟨33,80,113⟩, ⟨34,90,124⟩, ⟨35,82,117⟩, ⟨36,61,97⟩,
      ⟨37,88,125⟩, ⟨38,66,104⟩, ⟨39,60,99⟩, ⟨40,87,127⟩, ⟨41,52,93⟩, ⟨42,59,101⟩,
      ⟨43,83,126⟩, ⟨44,84,128⟩, ⟨45,53,98⟩, ⟨46,64,110⟩],[],[⟨55,57⟩]⟩
  | 42 => ⟨[⟨6,74,80⟩, ⟨8,119,127⟩, ⟨9,55,64⟩, ⟨10,123,133⟩, ⟨11,120,131⟩, ⟨12,88,100⟩,
      ⟨13,117,130⟩, ⟨14,112,126⟩, ⟨15,109,124⟩, ⟨16,106,122⟩, ⟨17,84,101⟩, ⟨18,53,71⟩,
      ⟨19,58,77⟩, ⟨20,95,115⟩, ⟨21,52,73⟩, ⟨22,69,91⟩, ⟨23,63,86⟩, ⟨24,65,89⟩,
      ⟨25,107,132⟩, ⟨26,103,129⟩, ⟨27,70,97⟩, ⟨28,85,113⟩, ⟨29,105,134⟩, ⟨30,51,81⟩,
      ⟨31,61,92⟩, ⟨32,82,114⟩, ⟨33,57,90⟩, ⟨34,76,110⟩, ⟨35,83,118⟩, ⟨36,60,96⟩,
      ⟨37,79,116⟩, ⟨38,56,94⟩, ⟨39,72,111⟩, ⟨40,68,108⟩, ⟨41,87,128⟩, ⟨42,62,104⟩,
      ⟨43,59,102⟩, ⟨44,49,93⟩, ⟨45,54,99⟩, ⟨46,75,121⟩, ⟨47,78,125⟩, ⟨48,50,98⟩],[],[⟨66,67⟩]⟩
  | 43 => ⟨[⟨6,116,122⟩, ⟨8,69,77⟩, ⟨9,120,129⟩, ⟨10,70,80⟩, ⟨11,124,135⟩, ⟨12,109,121⟩,
      ⟨13,119,132⟩, ⟨14,114,128⟩, ⟨15,118,133⟩, ⟨16,110,126⟩, ⟨17,117,134⟩, ⟨18,90,108⟩,
      ⟨19,112,131⟩, ⟨20,91,111⟩, ⟨21,54,75⟩, ⟨22,63,85⟩, ⟨23,66,89⟩, ⟨24,71,95⟩,
      ⟨25,58,83⟩, ⟨26,76,102⟩, ⟨27,55,82⟩, ⟨28,50,78⟩, ⟨29,64,93⟩, ⟨30,100,130⟩,
      ⟨31,84,115⟩, ⟨32,81,113⟩, ⟨33,65,98⟩, ⟨34,60,94⟩, ⟨35,51,86⟩, ⟨36,52,88⟩,
      ⟨37,68,105⟩, ⟨38,59,97⟩, ⟨39,67,106⟩, ⟨40,87,127⟩, ⟨41,96,137⟩, ⟨42,57,99⟩,
      ⟨43,61,104⟩, ⟨44,92,136⟩, ⟨45,62,107⟩, ⟨46,79,125⟩, ⟨47,56,103⟩, ⟨48,53,101⟩,
      ⟨49,74,123⟩],[],[⟨72,73⟩]⟩
  | 44 => ⟨[⟨6,66,72⟩, ⟨8,56,64⟩, ⟨9,129,138⟩, ⟨10,53,63⟩, ⟨11,68,79⟩, ⟨12,123,135⟩,
      ⟨13,84,97⟩, ⟨14,98,112⟩, ⟨15,118,133⟩, ⟨16,57,73⟩, ⟨17,59,76⟩, ⟨18,106,124⟩,
      ⟨19,103,122⟩, ⟨20,101,121⟩, ⟨21,110,131⟩, ⟨22,95,117⟩, ⟨23,113,136⟩, ⟨24,116,140⟩,
      ⟨25,109,134⟩, ⟨26,74,100⟩, ⟨27,51,78⟩, ⟨28,52,80⟩, ⟨29,82,111⟩, ⟨30,60,90⟩,
      ⟨31,58,89⟩, ⟨32,83,115⟩, ⟨33,87,120⟩, ⟨34,91,125⟩, ⟨35,69,104⟩, ⟨36,92,128⟩,
      ⟨37,65,102⟩, ⟨38,61,99⟩, ⟨39,88,127⟩, ⟨40,86,126⟩, ⟨41,67,108⟩, ⟨42,54,96⟩,
      ⟨43,94,137⟩, ⟨44,70,114⟩, ⟨45,62,107⟩, ⟨46,93,139⟩, ⟨47,85,132⟩, ⟨48,71,119⟩,
      ⟨49,81,130⟩, ⟨50,55,105⟩],[],[⟨75,77⟩]⟩
  | 46 => ⟨[⟨6,64,70⟩, ⟨8,127,135⟩, ⟨9,122,131⟩, ⟨10,134,144⟩, ⟨11,79,90⟩, ⟨12,54,66⟩,
      ⟨13,63,76⟩, ⟨14,83,97⟩, ⟨15,58,73⟩, ⟨16,126,142⟩, ⟨17,124,141⟩, ⟨18,53,71⟩,
      ⟨19,59,78⟩, ⟨20,100,120⟩, ⟨21,112,133⟩, ⟨22,69,91⟩, ⟨23,84,107⟩, ⟨24,57,81⟩,
      ⟨25,77,102⟩, ⟨26,104,130⟩, ⟨27,65,92⟩, ⟨28,110,138⟩, ⟨29,86,115⟩, ⟨30,55,85⟩,
      ⟨31,98,129⟩, ⟨32,93,125⟩, ⟨33,99,132⟩, ⟨34,106,140⟩, ⟨35,108,143⟩, ⟨36,80,116⟩,
      ⟨37,74,111⟩, ⟨38,67,105⟩, ⟨39,82,121⟩, ⟨40,56,96⟩, ⟨41,87,128⟩, ⟨42,94,136⟩,
      ⟨43,60,103⟩, ⟨44,101,145⟩, ⟨45,72,117⟩, ⟨46,68,114⟩, ⟨47,62,109⟩, ⟨48,75,123⟩,
      ⟨49,88,137⟩, ⟨50,89,139⟩, ⟨51,95,146⟩, ⟨52,61,113⟩],[],[⟨118,119⟩]⟩
  | 47 => ⟨[⟨6,68,74⟩, ⟨8,99,107⟩, ⟨9,113,122⟩, ⟨10,88,98⟩, ⟨11,134,145⟩, ⟨12,132,144⟩,
      ⟨13,129,142⟩, ⟨14,127,141⟩, ⟨15,124,139⟩, ⟨16,121,137⟩, ⟨17,61,78⟩, ⟨18,130,148⟩,
      ⟨19,112,131⟩, ⟨20,82,102⟩, ⟨21,73,94⟩, ⟨22,67,89⟩, ⟨23,105,128⟩, ⟨24,62,86⟩,
      ⟨25,111,136⟩, ⟨26,65,91⟩, ⟨27,77,104⟩, ⟨28,55,83⟩, ⟨29,118,147⟩, ⟨30,103,133⟩,
      ⟨31,54,85⟩, ⟨32,84,116⟩, ⟨33,59,92⟩, ⟨34,56,90⟩, ⟨35,100,135⟩, ⟨36,57,93⟩,
      ⟨37,106,143⟩, ⟨38,70,108⟩, ⟨39,71,110⟩, ⟨40,79,119⟩, ⟨41,60,101⟩, ⟨42,72,114⟩,
      ⟨43,95,138⟩, ⟨44,81,125⟩, ⟨45,75,120⟩, ⟨46,80,126⟩, ⟨47,76,123⟩, ⟨48,69,117⟩,
      ⟨49,66,115⟩, ⟨50,96,146⟩, ⟨51,58,109⟩, ⟨52,97,149⟩, ⟨53,87,140⟩],[],[⟨63,64⟩]⟩
  | 48 => ⟨[⟨6,74,80⟩, ⟨8,73,81⟩, ⟨9,125,134⟩, ⟨10,139,149⟩, ⟨11,137,148⟩, ⟨12,135,147⟩,
      ⟨13,132,145⟩, ⟨14,130,144⟩, ⟨15,127,142⟩, ⟨16,124,140⟩, ⟨17,121,138⟩, ⟨18,118,136⟩,
      ⟨19,85,104⟩, ⟨20,103,123⟩, ⟨21,79,100⟩, ⟨22,90,112⟩, ⟨23,86,109⟩, ⟨24,102,126⟩,
      ⟨25,64,89⟩, ⟨26,56,82⟩, ⟨27,57,84⟩, ⟨28,55,83⟩, ⟨29,58,87⟩, ⟨30,113,143⟩,
      ⟨31,97,128⟩, ⟨32,60,92⟩, ⟨33,75,108⟩, ⟨34,62,96⟩, ⟨35,94,129⟩, ⟨36,63,99⟩,
      ⟨37,78,115⟩, ⟨38,72,110⟩, ⟨39,67,106⟩, ⟨40,91,131⟩, ⟨41,76,117⟩, ⟨42,59,101⟩,
      ⟨43,77,120⟩, ⟨44,107,151⟩, ⟨45,88,133⟩, ⟨46,65,111⟩, ⟨47,105,152⟩, ⟨48,93,141⟩,
      ⟨49,70,119⟩, ⟨50,66,116⟩, ⟨51,95,146⟩, ⟨52,98,150⟩, ⟨53,61,114⟩, ⟨54,68,122⟩],[],[⟨69,71⟩]⟩
  | 50 => ⟨[⟨6,76,82⟩, ⟨8,67,75⟩, ⟨9,65,74⟩, ⟨10,147,157⟩, ⟨11,68,79⟩, ⟨12,71,83⟩,
      ⟨13,145,158⟩, ⟨14,118,132⟩, ⟨15,108,123⟩, ⟨16,109,125⟩, ⟨17,110,127⟩, ⟨18,136,154⟩,
      ⟨19,124,143⟩, ⟨20,133,153⟩, ⟨21,73,94⟩, ⟨22,128,150⟩, ⟨23,126,149⟩, ⟨24,66,90⟩,
      ⟨25,87,112⟩, ⟨26,120,146⟩, ⟨27,64,91⟩, ⟨28,60,88⟩, ⟨29,86,115⟩, ⟨30,70,100⟩,
      ⟨31,61,92⟩, ⟨32,97,129⟩, ⟨33,122,155⟩, ⟨34,117,151⟩, ⟨35,121,156⟩, ⟨36,101,137⟩,
      ⟨37,102,139⟩, ⟨38,104,142⟩, ⟨39,77,116⟩, ⟨40,95,135⟩, ⟨41,103,144⟩, ⟨42,96,138⟩,
      ⟨43,98,141⟩, ⟨44,63,107⟩, ⟨45,69,114⟩, ⟨46,59,105⟩, ⟨47,72,119⟩, ⟨48,58,106⟩,
      ⟨49,62,111⟩, ⟨50,81,131⟩, ⟨51,89,140⟩, ⟨52,78,130⟩, ⟨53,99,152⟩, ⟨54,80,134⟩,
      ⟨55,93,148⟩, ⟨56,57,113⟩],[],[⟨84,85⟩]⟩
  | 51 => ⟨[⟨6,142,148⟩, ⟨8,85,93⟩, ⟨9,82,91⟩, ⟨10,124,134⟩, ⟨11,59,70⟩, ⟨12,77,89⟩,
      ⟨13,63,76⟩, ⟨14,67,81⟩, ⟨15,95,110⟩, ⟨16,133,149⟩, ⟨17,136,153⟩, ⟨18,79,97⟩,
      ⟨19,135,154⟩, ⟨20,119,139⟩, ⟨21,137,158⟩, ⟨22,129,151⟩, ⟨23,127,150⟩, ⟨24,78,102⟩,
      ⟨25,69,94⟩, ⟨26,60,86⟩, ⟨27,90,117⟩, ⟨28,113,141⟩, ⟨29,118,147⟩, ⟨30,101,131⟩,
      ⟨31,74,105⟩, ⟨32,123,155⟩, ⟨33,107,140⟩, ⟨34,122,156⟩, ⟨35,64,99⟩, ⟨36,68,104⟩,
      ⟨37,109,146⟩, ⟨38,58,96⟩, ⟨39,61,100⟩, ⟨40,66,106⟩, ⟨41,84,125⟩, ⟨42,73,115⟩,
      ⟨43,83,126⟩, ⟨44,72,116⟩, ⟨45,87,132⟩, ⟨46,111,157⟩, ⟨47,112,159⟩, ⟨48,80,128⟩,
      ⟨49,71,120⟩, ⟨50,88,138⟩, ⟨51,92,143⟩, ⟨52,62,114⟩, ⟨53,108,161⟩, ⟨54,98,152⟩,
      ⟨55,75,130⟩, ⟨56,65,121⟩, ⟨57,103,160⟩],[],[⟨144,145⟩]⟩
  | 52 => ⟨[⟨6,96,102⟩, ⟨8,70,78⟩, ⟨9,65,74⟩, ⟨10,139,149⟩, ⟨11,143,154⟩, ⟨12,61,73⟩,
      ⟨13,137,150⟩, ⟨14,130,144⟩, ⟨15,141,156⟩, ⟨16,101,117⟩, ⟨17,146,163⟩, ⟨18,68,86⟩,
      ⟨19,66,85⟩, ⟨20,95,115⟩, ⟨21,72,93⟩, ⟨22,131,153⟩, ⟨23,100,123⟩, ⟨24,83,107⟩,
      ⟨25,64,89⟩, ⟨26,125,151⟩, ⟨27,97,124⟩, ⟨28,59,87⟩, ⟨29,113,142⟩, ⟨30,60,90⟩,
      ⟨31,79,110⟩, ⟨32,94,126⟩, ⟨33,103,136⟩, ⟨34,127,161⟩, ⟨35,98,133⟩, ⟨36,104,140⟩,
      ⟨37,71,108⟩, ⟨38,119,157⟩, ⟨39,121,160⟩, ⟨40,118,158⟩, ⟨41,111,152⟩, ⟨42,120,162⟩,
      ⟨43,116,159⟩, ⟨44,62,106⟩, ⟨45,69,114⟩, ⟨46,63,109⟩, ⟨47,88,135⟩, ⟨48,84,132⟩,
      ⟨49,99,148⟩, ⟨50,105,155⟩, ⟨51,77,128⟩, ⟨52,112,164⟩, ⟨53,92,145⟩, ⟨54,75,129⟩,
      ⟨55,67,122⟩, ⟨56,91,147⟩, ⟨57,81,138⟩, ⟨58,76,134⟩],[],[⟨80,82⟩]⟩
  | 54 => ⟨[⟨6,86,92⟩, ⟨8,68,76⟩, ⟨9,88,97⟩, ⟨10,63,73⟩, ⟨11,142,153⟩, ⟨12,77,89⟩,
      ⟨13,87,100⟩, ⟨14,91,105⟩, ⟨15,78,93⟩, ⟨16,94,110⟩, ⟨17,85,102⟩, ⟨18,150,168⟩,
      ⟨19,145,164⟩, ⟨20,138,158⟩, ⟨21,148,169⟩, ⟨22,140,162⟩, ⟨23,123,146⟩, ⟨24,83,107⟩,
      ⟨25,109,134⟩, ⟨26,70,96⟩, ⟨27,143,170⟩, ⟨28,129,157⟩, ⟨29,137,166⟩, ⟨30,135,165⟩,
      ⟨31,136,167⟩, ⟨32,122,154⟩, ⟨33,108,141⟩, ⟨34,117,151⟩, ⟨35,95,130⟩, ⟨36,84,120⟩,
      ⟨37,75,112⟩, ⟨38,125,163⟩, ⟨39,72,111⟩, ⟨40,119,159⟩, ⟨41,106,147⟩, ⟨42,62,104⟩,
      ⟨43,90,133⟩, ⟨44,71,115⟩, ⟨45,99,144⟩, ⟨46,82,128⟩, ⟨47,67,114⟩, ⟨48,113,161⟩,
      ⟨49,103,152⟩, ⟨50,81,131⟩, ⟨51,98,149⟩, ⟨52,80,132⟩, ⟨53,74,127⟩, ⟨54,64,118⟩,
      ⟨55,61,116⟩, ⟨56,65,121⟩, ⟨57,69,126⟩, ⟨58,66,124⟩, ⟨59,101,160⟩, ⟨60,79,139⟩],[],[⟨155,156⟩]⟩
  | 55 => ⟨[⟨6,79,85⟩, ⟨8,65,73⟩, ⟨9,63,72⟩, ⟨10,135,145⟩, ⟨11,142,153⟩, ⟨12,160,172⟩,
      ⟨13,157,170⟩, ⟨14,70,84⟩, ⟨15,158,173⟩, ⟨16,155,171⟩, ⟨17,124,141⟩, ⟨18,97,115⟩,
      ⟨19,69,88⟩, ⟨20,80,100⟩, ⟨21,77,98⟩, ⟨22,71,93⟩, ⟨23,106,129⟩, ⟨24,130,154⟩,
      ⟨25,91,116⟩, ⟨26,139,165⟩, ⟨27,90,117⟩, ⟨28,118,146⟩, ⟨29,114,143⟩, ⟨30,121,151⟩,
      ⟨31,89,120⟩, ⟨32,127,159⟩, ⟨33,78,111⟩, ⟨34,133,167⟩, ⟨35,126,161⟩, ⟨36,68,104⟩,
      ⟨37,76,113⟩, ⟨38,64,102⟩, ⟨39,99,138⟩, ⟨40,96,136⟩, ⟨41,128,169⟩, ⟨42,66,108⟩,
      ⟨43,101,144⟩, ⟨44,105,149⟩, ⟨45,62,107⟩, ⟨46,86,132⟩, ⟨47,119,166⟩, ⟨48,75,123⟩,
      ⟨49,82,131⟩, ⟨50,87,137⟩, ⟨51,74,125⟩, ⟨52,112,164⟩, ⟨53,81,134⟩, ⟨54,109,163⟩,
      ⟨55,67,122⟩, ⟨56,94,150⟩, ⟨57,83,140⟩, ⟨58,110,168⟩, ⟨59,103,162⟩, ⟨60,92,152⟩,
      ⟨61,95,156⟩],[],[⟨147,148⟩]⟩
  | 56 => ⟨[⟨6,159,165⟩, ⟨8,161,169⟩, ⟨9,88,97⟩, ⟨10,68,78⟩, ⟨11,156,167⟩, ⟨12,92,104⟩,
      ⟨13,140,153⟩, ⟨14,129,143⟩, ⟨15,139,154⟩, ⟨16,148,164⟩, ⟨17,158,175⟩, ⟨18,87,105⟩,
      ⟨19,70,89⟩, ⟨20,63,83⟩, ⟨21,134,155⟩, ⟨22,73,95⟩, ⟨23,145,168⟩, ⟨24,128,152⟩,
      ⟨25,77,102⟩, ⟨26,64,90⟩, ⟨27,149,176⟩, ⟨28,144,172⟩, ⟨29,69,98⟩, ⟨30,96,126⟩,
      ⟨31,86,117⟩, ⟨32,67,99⟩, ⟨33,80,113⟩, ⟨34,107,141⟩, ⟨35,81,116⟩, ⟨36,115,151⟩,
      ⟨37,85,122⟩, ⟨38,100,138⟩, ⟨39,103,142⟩, ⟨40,106,146⟩, ⟨41,79,120⟩, ⟨42,118,160⟩,
      ⟨43,130,173⟩, ⟨44,91,135⟩, ⟨45,65,110⟩, ⟨46,124,170⟩, ⟨47,76,123⟩, ⟨48,114,162⟩,
      ⟨49,82,131⟩, ⟨50,121,171⟩, ⟨51,112,163⟩, ⟨52,84,136⟩, ⟨53,94,147⟩, ⟨54,71,125⟩,
      ⟨55,119,174⟩, ⟨56,101,157⟩, ⟨57,93,150⟩, ⟨58,108,166⟩, ⟨59,74,133⟩, ⟨60,72,132⟩,
      ⟨61,66,127⟩, ⟨62,75,137⟩],[],[⟨109,111⟩]⟩
  | 58 => ⟨[⟨6,78,84⟩, ⟨8,174,182⟩, ⟨9,83,92⟩, ⟨10,69,79⟩, ⟨11,86,97⟩, ⟨12,106,118⟩,
      ⟨13,113,126⟩, ⟨14,68,82⟩, ⟨15,72,87⟩, ⟨16,156,172⟩, ⟨17,151,168⟩, ⟨18,112,130⟩,
      ⟨19,145,164⟩, ⟨20,155,175⟩, ⟨21,140,161⟩, ⟨22,149,171⟩, ⟨23,135,158⟩, ⟨24,80,104⟩,
      ⟨25,141,166⟩, ⟨26,143,169⟩, ⟨27,90,117⟩, ⟨28,110,138⟩, ⟨29,91,120⟩, ⟨30,150,180⟩,
      ⟨31,71,102⟩, ⟨32,77,109⟩, ⟨33,144,177⟩, ⟨34,65,99⟩, ⟨35,124,159⟩, ⟨36,85,121⟩,
      ⟨37,142,179⟩, ⟨38,70,108⟩, ⟨39,137,176⟩, ⟨40,96,136⟩, ⟨41,129,170⟩, ⟨42,81,123⟩,
      ⟨43,88,131⟩, ⟨44,95,139⟩, ⟨45,89,134⟩, ⟨46,76,122⟩, ⟨47,101,148⟩, ⟨48,133,181⟩,
      ⟨49,103,152⟩, ⟨50,115,165⟩, ⟨51,74,125⟩, ⟨52,75,127⟩, ⟨53,66,119⟩, ⟨54,100,154⟩,
      ⟨55,107,162⟩, ⟨56,111,167⟩, ⟨57,116,173⟩, ⟨58,105,163⟩, ⟨59,73,132⟩, ⟨60,93,153⟩,
      ⟨61,67,128⟩, ⟨62,98,160⟩, ⟨63,94,157⟩, ⟨64,114,178⟩],[],[⟨146,147⟩]⟩
  | 59 => ⟨[⟨6,172,178⟩, ⟨8,73,81⟩, ⟨9,176,185⟩, ⟨10,112,122⟩, ⟨11,159,170⟩, ⟨12,77,89⟩,
      ⟨13,167,180⟩, ⟨14,102,116⟩, ⟨15,86,101⟩, ⟨16,157,173⟩, ⟨17,154,171⟩, ⟨18,151,169⟩,
      ⟨19,145,164⟩, ⟨20,90,110⟩, ⟨21,107,128⟩, ⟨22,125,147⟩, ⟨23,83,106⟩, ⟨24,155,179⟩,
      ⟨25,133,158⟩, ⟨26,88,114⟩, ⟨27,150,177⟩, ⟨28,75,103⟩, ⟨29,76,105⟩, ⟨30,68,98⟩,
      ⟨31,153,184⟩, ⟨32,99,131⟩, ⟨33,113,146⟩, ⟨34,66,100⟩, ⟨35,130,165⟩, ⟨36,72,108⟩,
      ⟨37,126,163⟩, ⟨38,143,181⟩, ⟨39,144,183⟩, ⟨40,121,161⟩, ⟨41,111,152⟩, ⟨42,118,160⟩,
      ⟨43,132,175⟩, ⟨44,104,148⟩, ⟨45,123,168⟩, ⟨46,96,142⟩, ⟨47,70,117⟩, ⟨48,87,135⟩,
      ⟨49,80,129⟩, ⟨50,91,141⟩, ⟨51,69,120⟩, ⟨52,82,134⟩, ⟨53,71,124⟩, ⟨54,84,138⟩,
      ⟨55,85,140⟩, ⟨56,93,149⟩, ⟨57,109,166⟩, ⟨58,79,137⟩, ⟨59,115,174⟩, ⟨60,67,127⟩,
      ⟨61,78,139⟩, ⟨62,74,136⟩, ⟨63,119,182⟩, ⟨64,92,156⟩, ⟨65,97,162⟩],[],[⟨94,95⟩]⟩
  | 60 => ⟨[⟨6,81,87⟩, ⟨8,103,111⟩, ⟨9,75,84⟩, ⟨10,162,172⟩, ⟨11,91,102⟩, ⟨12,171,183⟩,
      ⟨13,157,170⟩, ⟨14,90,104⟩, ⟨15,163,178⟩, ⟨16,164,180⟩, ⟨17,92,109⟩, ⟨18,94,112⟩,
      ⟨19,96,115⟩, ⟨20,149,169⟩, ⟨21,146,167⟩, ⟨22,143,165⟩, ⟨23,159,182⟩, ⟨24,77,101⟩,
      ⟨25,151,176⟩, ⟨26,153,179⟩, ⟨27,158,185⟩, ⟨28,128,156⟩, ⟨29,137,166⟩, ⟨30,88,118⟩,
      ⟨31,76,107⟩, ⟨32,123,155⟩, ⟨33,93,126⟩, ⟨34,108,142⟩, ⟨35,86,121⟩, ⟨36,124,160⟩,
      ⟨37,68,105⟩, ⟨38,82,120⟩, ⟨39,113,152⟩, ⟨40,79,119⟩, ⟨41,132,173⟩, ⟨42,133,175⟩,
      ⟨43,71,114⟩, ⟨44,144,188⟩, ⟨45,95,140⟩, ⟨46,70,116⟩, ⟨47,89,136⟩, ⟨48,99,147⟩,
      ⟨49,78,127⟩, ⟨50,98,148⟩, ⟨51,110,161⟩, ⟨52,125,177⟩, ⟨53,97,150⟩, ⟨54,100,154⟩,
      ⟨55,83,138⟩, ⟨56,74,130⟩, ⟨57,117,174⟩, ⟨58,129,187⟩, ⟨59,122,181⟩, ⟨60,85,145⟩,
      ⟨61,80,141⟩, ⟨62,106,168⟩, ⟨63,72,135⟩, ⟨64,67,131⟩, ⟨65,69,134⟩, ⟨66,73,139⟩],[],[⟨184,186⟩]⟩
  | 62 => ⟨[⟨6,89,95⟩, ⟨8,179,187⟩, ⟨9,156,165⟩, ⟨10,183,193⟩, ⟨11,74,85⟩, ⟨12,69,81⟩,
      ⟨13,176,189⟩, ⟨14,163,177⟩, ⟨15,158,173⟩, ⟨16,166,182⟩, ⟨17,93,110⟩, ⟨18,160,178⟩,
      ⟨19,119,138⟩, ⟨20,77,97⟩, ⟨21,79,100⟩, ⟨22,76,98⟩, ⟨23,147,170⟩, ⟨24,144,168⟩,
      ⟨25,142,167⟩, ⟨26,99,125⟩, ⟨27,86,113⟩, ⟨28,122,150⟩, ⟨29,75,104⟩, ⟨30,129,159⟩,
      ⟨31,153,184⟩, ⟨32,140,172⟩, ⟨33,82,115⟩, ⟨34,112,146⟩, ⟨35,116,151⟩, ⟨36,107,143⟩,
      ⟨37,148,185⟩, ⟨38,154,192⟩, ⟨39,91,130⟩, ⟨40,87,127⟩, ⟨41,121,162⟩, ⟨42,78,120⟩,
      ⟨43,92,135⟩, ⟨44,84,128⟩, ⟨45,73,118⟩, ⟨46,88,134⟩, ⟨47,124,171⟩, ⟨48,83,131⟩,
      ⟨49,145,194⟩, ⟨50,141,191⟩, ⟨51,72,123⟩, ⟨52,103,155⟩, ⟨53,111,164⟩, ⟨54,136,190⟩,
      ⟨55,133,188⟩, ⟨56,105,161⟩, ⟨57,80,137⟩, ⟨58,94,152⟩, ⟨59,90,149⟩, ⟨60,126,186⟩,
      ⟨61,96,157⟩, ⟨62,70,132⟩, ⟨63,106,169⟩, ⟨64,117,181⟩, ⟨65,109,174⟩, ⟨66,114,180⟩,
      ⟨67,108,175⟩, ⟨68,71,139⟩],[],[⟨101,102⟩]⟩
  | 63 => ⟨[⟨6,115,121⟩, ⟨8,170,178⟩, ⟨9,73,82⟩, ⟨10,91,101⟩, ⟨11,87,98⟩, ⟨12,173,185⟩,
      ⟨13,77,90⟩, ⟨14,182,196⟩, ⟨15,175,190⟩, ⟨16,92,108⟩, ⟨17,83,100⟩, ⟨18,117,135⟩,
      ⟨19,160,179⟩, ⟨20,156,176⟩, ⟨21,78,99⟩, ⟨22,75,97⟩, ⟨23,96,119⟩, ⟨24,71,95⟩,
      ⟨25,134,159⟩, ⟨26,79,105⟩, ⟨27,89,116⟩, ⟨28,114,142⟩, ⟨29,81,110⟩, ⟨30,74,104⟩,
      ⟨31,141,172⟩, ⟨32,136,168⟩, ⟨33,162,195⟩, ⟨34,130,164⟩, ⟨35,76,111⟩, ⟨36,127,163⟩,
      ⟨37,137,174⟩, ⟨38,133,171⟩, ⟨39,70,109⟩, ⟨40,148,188⟩, ⟨41,113,154⟩, ⟨42,124,166⟩,
      ⟨43,150,193⟩, ⟨44,88,132⟩, ⟨45,122,167⟩, ⟨46,140,186⟩, ⟨47,147,194⟩, ⟨48,107,155⟩,
      ⟨49,138,187⟩, ⟨50,103,153⟩, ⟨51,106,157⟩, ⟨52,131,183⟩, ⟨53,139,192⟩, ⟨54,143,197⟩,
      ⟨55,125,180⟩, ⟨56,72,128⟩, ⟨57,112,169⟩, ⟨58,126,184⟩, ⟨59,118,177⟩, ⟨60,84,144⟩,
      ⟨61,120,181⟩, ⟨62,129,191⟩, ⟨63,102,165⟩, ⟨64,94,158⟩, ⟨65,86,151⟩, ⟨66,123,189⟩,
      ⟨67,85,152⟩, ⟨68,93,161⟩, ⟨69,80,149⟩],[],[⟨145,146⟩]⟩
  | 64 => ⟨[⟨6,90,96⟩, ⟨8,77,85⟩, ⟨9,88,97⟩, ⟨10,71,81⟩, ⟨11,83,94⟩, ⟨12,187,199⟩,
      ⟨13,102,115⟩, ⟨14,174,188⟩, ⟨15,84,99⟩, ⟨16,159,175⟩, ⟨17,176,193⟩, ⟨18,172,190⟩,
      ⟨19,89,108⟩, ⟨20,72,92⟩, ⟨21,136,157⟩, ⟨22,122,144⟩, ⟨23,87,110⟩, ⟨24,153,177⟩,
      ⟨25,117,142⟩, ⟨26,152,178⟩, ⟨27,158,185⟩, ⟨28,169,197⟩, ⟨29,162,191⟩, ⟨30,75,105⟩,
      ⟨31,119,150⟩, ⟨32,74,106⟩, ⟨33,79,112⟩, ⟨34,148,182⟩, ⟨35,120,155⟩, ⟨36,131,167⟩,
      ⟨37,133,170⟩, ⟨38,145,183⟩, ⟨39,104,143⟩, ⟨40,95,135⟩, ⟨41,139,180⟩, ⟨42,86,128⟩,
      ⟨43,73,116⟩, ⟨44,107,151⟩, ⟨45,82,127⟩, ⟨46,146,192⟩, ⟨47,93,140⟩, ⟨48,123,171⟩,
      ⟨49,111,160⟩, ⟨50,113,163⟩, ⟨51,98,149⟩, ⟨52,114,166⟩, ⟨53,147,200⟩, ⟨54,130,184⟩,
      ⟨55,124,179⟩, ⟨56,76,132⟩, ⟨57,141,198⟩, ⟨58,80,138⟩, ⟨59,78,137⟩, ⟨60,121,181⟩,
      ⟨61,103,164⟩, ⟨62,134,196⟩, ⟨63,126,189⟩, ⟨64,109,173⟩, ⟨65,100,165⟩, ⟨66,129,195⟩,
      ⟨67,101,168⟩, ⟨68,118,186⟩, ⟨69,125,194⟩, ⟨70,91,161⟩],[],[⟨154,156⟩]⟩
  | 66 => ⟨[⟨6,169,175⟩, ⟨8,198,206⟩, ⟨9,80,89⟩, ⟨10,193,203⟩, ⟨11,191,202⟩, ⟨12,180,192⟩,
      ⟨13,186,199⟩, ⟨14,111,125⟩, ⟨15,181,196⟩, ⟨16,178,194⟩, ⟨17,167,184⟩, ⟨18,110,128⟩,
      ⟨19,93,112⟩, ⟨20,82,102⟩, ⟨21,109,130⟩, ⟨22,161,183⟩, ⟨23,159,182⟩, ⟨24,150,174⟩,
      ⟨25,143,168⟩, ⟨26,146,172⟩, ⟨27,74,101⟩, ⟨28,96,124⟩, ⟨29,97,126⟩, ⟨30,141,171⟩,
      ⟨31,76,107⟩, ⟨32,156,188⟩, ⟨33,88,121⟩, ⟨34,79,113⟩, ⟨35,87,122⟩, ⟨36,81,117⟩,
      ⟨37,83,120⟩, ⟨38,85,123⟩, ⟨39,75,114⟩, ⟨40,136,176⟩, ⟨41,78,119⟩, ⟨42,135,177⟩,
      ⟨43,104,147⟩, ⟨44,151,195⟩, ⟨45,142,187⟩, ⟨46,127,173⟩, ⟨47,108,155⟩, ⟨48,92,140⟩,
      ⟨49,116,165⟩, ⟨50,154,204⟩, ⟨51,134,185⟩, ⟨52,105,157⟩, ⟨53,152,205⟩, ⟨54,106,160⟩,
      ⟨55,103,158⟩, ⟨56,133,189⟩, ⟨57,144,201⟩, ⟨58,91,149⟩, ⟨59,73,132⟩, ⟨60,77,137⟩,
      ⟨61,84,145⟩, ⟨62,86,148⟩, ⟨63,90,153⟩, ⟨64,115,179⟩, ⟨65,98,163⟩, ⟨66,100,166⟩,
      ⟨67,95,162⟩, ⟨68,129,197⟩, ⟨69,131,200⟩, ⟨70,94,164⟩, ⟨71,99,170⟩, ⟨72,118,190⟩],[],[⟨138,139⟩]⟩
  | 67 => ⟨[⟨6,96,102⟩, ⟨8,136,144⟩, ⟨9,173,182⟩, ⟨10,76,86⟩, ⟨11,180,191⟩, ⟨12,196,208⟩,
      ⟨13,159,172⟩, ⟨14,164,178⟩, ⟨15,192,207⟩, ⟨16,90,106⟩, ⟨17,187,204⟩, ⟨18,177,195⟩,
      ⟨19,157,176⟩, ⟨20,165,185⟩, ⟨21,77,98⟩, ⟨22,92,114⟩, ⟨23,85,108⟩, ⟨24,80,104⟩,
      ⟨25,78,103⟩, ⟨26,153,179⟩, ⟨27,167,194⟩, ⟨28,93,121⟩, ⟨29,91,120⟩, ⟨30,88,118⟩,
      ⟨31,81,112⟩, ⟨32,109,141⟩, ⟨33,95,128⟩, ⟨34,132,166⟩, ⟨35,119,154⟩, ⟨36,74,110⟩,
      ⟨37,137,174⟩, ⟨38,111,149⟩, ⟨39,116,155⟩, ⟨40,158,198⟩, ⟨41,127,168⟩, ⟨42,160,202⟩,
      ⟨43,83,126⟩, ⟨44,99,143⟩, ⟨45,161,206⟩, ⟨46,105,151⟩, ⟨47,101,148⟩, ⟨48,145,193⟩,
      ⟨49,150,199⟩, ⟨50,84,134⟩, ⟨51,89,140⟩, ⟨52,94,146⟩, ⟨53,156,209⟩, ⟨54,129,183⟩,
      ⟨55,107,162⟩, ⟨56,75,131⟩, ⟨57,124,181⟩, ⟨58,139,197⟩, ⟨59,79,138⟩, ⟨60,87,147⟩,
      ⟨61,123,184⟩, ⟨62,113,175⟩, ⟨63,142,205⟩, ⟨64,122,186⟩, ⟨65,125,190⟩, ⟨66,97,163⟩,
      ⟨67,133,200⟩, ⟨68,135,203⟩, ⟨69,100,169⟩, ⟨70,82,152⟩, ⟨71,130,201⟩, ⟨72,117,189⟩,
      ⟨73,115,188⟩],[],[⟨170,171⟩]⟩
  | 68 => ⟨[⟨6,124,130⟩, ⟨8,95,103⟩, ⟨9,83,92⟩, ⟨10,99,109⟩, ⟨11,193,204⟩, ⟨12,81,93⟩,
      ⟨13,189,202⟩, ⟨14,98,112⟩, ⟨15,107,122⟩, ⟨16,153,169⟩, ⟨17,173,190⟩, ⟨18,96,114⟩,
      ⟨19,167,186⟩, ⟨20,175,195⟩, ⟨21,84,105⟩, ⟨22,174,196⟩, ⟨23,88,111⟩, ⟨24,89,113⟩,
      ⟨25,157,182⟩, ⟨26,181,207⟩, ⟨27,184,211⟩, ⟨28,100,128⟩, ⟨29,183,212⟩, ⟨30,158,188⟩,
      ⟨31,178,209⟩, ⟨32,168,200⟩, ⟨33,143,176⟩, ⟨34,172,206⟩, ⟨35,97,132⟩, ⟨36,116,152⟩,
      ⟨37,171,208⟩, ⟨38,149,187⟩, ⟨39,121,160⟩, ⟨40,94,134⟩, ⟨41,86,127⟩, ⟨42,123,165⟩,
      ⟨43,118,161⟩, ⟨44,150,194⟩, ⟨45,154,199⟩, ⟨46,117,163⟩, ⟨47,151,198⟩, ⟨48,91,139⟩,
      ⟨49,115,164⟩, ⟨50,76,126⟩, ⟨51,78,129⟩, ⟨52,110,162⟩, ⟨53,144,197⟩, ⟨54,131,185⟩,
      ⟨55,104,159⟩, ⟨56,145,201⟩, ⟨57,120,177⟩, ⟨58,90,148⟩, ⟨59,77,136⟩, ⟨60,82,142⟩,
      ⟨61,79,140⟩, ⟨62,141,203⟩, ⟨63,75,138⟩, ⟨64,146,210⟩, ⟨65,101,166⟩, ⟨66,125,191⟩,
      ⟨67,80,147⟩, ⟨68,102,170⟩, ⟨69,87,156⟩, ⟨70,85,155⟩, ⟨71,108,179⟩, ⟨72,133,205⟩,
      ⟨73,119,192⟩, ⟨74,106,180⟩],[],[⟨135,137⟩]⟩
  | 70 => ⟨[⟨6,150,156⟩, ⟨8,162,170⟩, ⟨9,169,178⟩, ⟨10,182,192⟩, ⟨11,183,194⟩, ⟨12,81,93⟩,
      ⟨13,87,100⟩, ⟨14,190,204⟩, ⟨15,94,109⟩, ⟨16,117,133⟩, ⟨17,90,107⟩, ⟨18,195,213⟩,
      ⟨19,198,217⟩, ⟨20,83,103⟩, ⟨21,111,132⟩, ⟨22,145,167⟩, ⟨23,152,175⟩, ⟨24,82,106⟩,
      ⟨25,174,199⟩, ⟨26,185,211⟩, ⟨27,77,104⟩, ⟨28,188,216⟩, ⟨29,186,215⟩, ⟨30,78,108⟩,
      ⟨31,79,110⟩, ⟨32,80,112⟩, ⟨33,131,164⟩, ⟨34,125,159⟩, ⟨35,88,123⟩, ⟨36,166,202⟩,
      ⟨37,92,129⟩, ⟨38,153,191⟩, ⟨39,91,130⟩, ⟨40,149,189⟩, ⟨41,124,165⟩, ⟨42,176,218⟩,
      ⟨43,98,141⟩, ⟨44,102,146⟩, ⟨45,163,208⟩, ⟨46,168,214⟩, ⟨47,96,143⟩, ⟨48,99,147⟩,
      ⟨49,161,210⟩, ⟨50,122,172⟩, ⟨51,97,148⟩, ⟨52,154,206⟩, ⟨53,118,171⟩, ⟨54,127,181⟩,
      ⟨55,89,144⟩, ⟨56,95,151⟩, ⟨57,101,158⟩, ⟨58,135,193⟩, ⟨59,128,187⟩, ⟨60,119,179⟩,
      ⟨61,142,203⟩, ⟨62,134,196⟩, ⟨63,114,177⟩, ⟨64,120,184⟩, ⟨65,136,201⟩, ⟨66,139,205⟩,
      ⟨67,113,180⟩, ⟨68,105,173⟩, ⟨69,86,155⟩, ⟨70,137,207⟩, ⟨71,138,209⟩, ⟨72,140,212⟩,
      ⟨73,84,157⟩, ⟨74,126,200⟩, ⟨75,85,160⟩, ⟨76,121,197⟩],[],[⟨115,116⟩]⟩
  | 71 => ⟨[⟨6,104,110⟩, ⟨8,198,206⟩, ⟨9,112,121⟩, ⟨10,209,219⟩, ⟨11,106,117⟩, ⟨12,175,187⟩,
      ⟨13,201,214⟩, ⟨14,199,213⟩, ⟨15,185,200⟩, ⟨16,180,196⟩, ⟨17,190,207⟩, ⟨18,96,114⟩,
      ⟨19,197,216⟩, ⟨20,182,202⟩, ⟨21,194,215⟩, ⟨22,87,109⟩, ⟨23,85,108⟩, ⟨24,91,115⟩,
      ⟨25,195,220⟩, ⟨26,178,204⟩, ⟨27,139,166⟩, ⟨28,136,164⟩, ⟨29,163,192⟩, ⟨30,103,133⟩,
      ⟨31,94,125⟩, ⟨32,161,193⟩, ⟨33,99,132⟩, ⟨34,176,210⟩, ⟨35,127,162⟩, ⟨36,101,137⟩,
      ⟨37,111,148⟩, ⟨38,92,130⟩, ⟨39,138,177⟩, ⟨40,83,123⟩, ⟨41,88,129⟩, ⟨42,149,191⟩,
      ⟨43,124,167⟩, ⟨44,98,142⟩, ⟨45,100,145⟩, ⟨46,172,218⟩, ⟨47,156,203⟩, ⟨48,135,183⟩,
      ⟨49,159,208⟩, ⟨50,131,181⟩, ⟨51,122,173⟩, ⟨52,165,217⟩, ⟨53,102,155⟩, ⟨54,86,140⟩,
      ⟨55,116,171⟩, ⟨56,78,134⟩, ⟨57,93,150⟩, ⟨58,89,147⟩, ⟨59,153,212⟩, ⟨60,119,179⟩,
      ⟨61,107,168⟩, ⟨62,79,141⟩, ⟨63,126,189⟩, ⟨64,157,221⟩, ⟨65,146,211⟩, ⟨66,118,184⟩,
      ⟨67,84,151⟩, ⟨68,120,188⟩, ⟨69,105,174⟩, ⟨70,90,160⟩, ⟨71,81,152⟩, ⟨72,97,169⟩,
      ⟨73,113,186⟩, ⟨74,80,154⟩, ⟨75,95,170⟩, ⟨76,82,158⟩, ⟨77,128,205⟩],[],[⟨143,144⟩]⟩
  | 72 => ⟨[⟨6,108,114⟩, ⟨8,176,184⟩, ⟨9,213,222⟩, ⟨10,211,221⟩, ⟨11,90,101⟩, ⟨12,95,107⟩,
      ⟨13,104,117⟩, ⟨14,206,220⟩, ⟨15,195,210⟩, ⟨16,181,197⟩, ⟨17,201,218⟩, ⟨18,80,98⟩,
      ⟨19,185,204⟩, ⟨20,110,130⟩, ⟨21,154,175⟩, ⟨22,99,121⟩, ⟨23,116,139⟩, ⟨24,164,188⟩,
      ⟨25,169,194⟩, ⟨26,183,209⟩, ⟨27,187,214⟩, ⟨28,112,140⟩, ⟨29,86,115⟩, ⟨30,126,156⟩,
      ⟨31,151,182⟩, ⟨32,135,167⟩, ⟨33,158,191⟩, ⟨34,88,122⟩, ⟨35,189,224⟩, ⟨36,87,123⟩,
      ⟨37,166,203⟩, ⟨38,94,132⟩, ⟨39,81,120⟩, ⟨40,102,142⟩, ⟨41,157,198⟩, ⟨42,96,138⟩,
      ⟨43,93,136⟩, ⟨44,133,177⟩, ⟨45,127,172⟩, ⟨46,146,192⟩, ⟨47,118,165⟩, ⟨48,171,219⟩,
      ⟨49,163,212⟩, ⟨50,103,153⟩, ⟨51,145,196⟩, ⟨52,85,137⟩, ⟨53,170,223⟩, ⟨54,125,179⟩,
      ⟨55,161,216⟩, ⟨56,159,215⟩, ⟨57,148,205⟩, ⟨58,144,202⟩, ⟨59,82,141⟩, ⟨60,89,149⟩,
      ⟨61,129,190⟩, ⟨62,124,186⟩, ⟨63,92,155⟩, ⟨64,109,173⟩, ⟨65,143,208⟩, ⟨66,134,200⟩,
      ⟨67,83,150⟩, ⟨68,100,168⟩, ⟨69,91,160⟩, ⟨70,147,217⟩, ⟨71,128,199⟩, ⟨72,106,178⟩,
      ⟨73,79,152⟩, ⟨74,119,193⟩, ⟨75,105,180⟩, ⟨76,131,207⟩, ⟨77,97,174⟩, ⟨78,84,162⟩],[],[⟨111,113⟩]⟩
  | 74 => ⟨[⟨6,104,110⟩, ⟨8,82,90⟩, ⟨9,206,215⟩, ⟨10,197,207⟩, ⟨11,149,160⟩, ⟨12,192,204⟩,
      ⟨13,217,230⟩, ⟨14,93,107⟩, ⟨15,208,223⟩, ⟨16,152,168⟩, ⟨17,182,199⟩, ⟨18,209,227⟩,
      ⟨19,205,224⟩, ⟨20,106,126⟩, ⟨21,113,134⟩, ⟨22,102,124⟩, ⟨23,150,173⟩, ⟨24,98,122⟩,
      ⟨25,194,219⟩, ⟨26,114,140⟩, ⟨27,92,119⟩, ⟨28,174,202⟩, ⟨29,133,162⟩, ⟨30,170,200⟩,
      ⟨31,94,125⟩, ⟨32,112,144⟩, ⟨33,177,210⟩, ⟨34,191,225⟩, ⟨35,176,211⟩, ⟨36,111,147⟩,
      ⟨37,143,180⟩, ⟨38,188,226⟩, ⟨39,89,128⟩, ⟨40,155,195⟩, ⟨41,171,212⟩, ⟨42,115,157⟩,
      ⟨43,108,151⟩, ⟨44,83,127⟩, ⟨45,145,190⟩, ⟨46,86,132⟩, ⟨47,154,201⟩, ⟨48,88,136⟩,
      ⟨49,81,130⟩, ⟨50,166,216⟩, ⟨51,97,148⟩, ⟨52,87,139⟩, ⟨53,167,220⟩, ⟨54,84,138⟩,
      ⟨55,158,213⟩, ⟨56,103,159⟩, ⟨57,85,142⟩, ⟨58,95,153⟩, ⟨59,120,179⟩, ⟨60,121,181⟩,
      ⟨61,123,184⟩, ⟨62,156,218⟩, ⟨63,100,163⟩, ⟨64,165,229⟩, ⟨65,131,196⟩, ⟨66,137,203⟩,
      ⟨67,161,228⟩, ⟨68,96,164⟩, ⟨69,129,198⟩, ⟨70,105,175⟩, ⟨71,116,187⟩, ⟨72,117,189⟩,
      ⟨73,99,172⟩, ⟨74,109,183⟩, ⟨75,118,193⟩, ⟨76,146,222⟩, ⟨77,101,178⟩, ⟨78,91,169⟩,
      ⟨79,135,214⟩, ⟨80,141,221⟩],[],[⟨185,186⟩]⟩
  | 75 => ⟨[⟨6,89,95⟩, ⟨8,144,152⟩, ⟨9,222,231⟩, ⟨10,108,118⟩, ⟨11,147,158⟩, ⟨12,142,154⟩,
      ⟨13,213,226⟩, ⟨14,211,225⟩, ⟨15,166,181⟩, ⟨16,205,221⟩, ⟨17,202,219⟩, ⟨18,206,224⟩,
      ⟨19,100,119⟩, ⟨20,84,104⟩, ⟨21,191,212⟩, ⟨22,138,160⟩, ⟨23,207,230⟩, ⟨24,98,122⟩,
      ⟨25,190,215⟩, ⟨26,111,137⟩, ⟨27,196,223⟩, ⟨28,143,171⟩, ⟨29,83,112⟩, ⟨30,168,198⟩,
      ⟨31,197,228⟩, ⟨32,163,195⟩, ⟨33,124,157⟩, ⟨34,193,227⟩, ⟨35,88,123⟩, ⟨36,153,189⟩,
      ⟨37,99,136⟩, ⟨38,91,129⟩, ⟨39,94,133⟩, ⟨40,92,132⟩, ⟨41,85,126⟩, ⟨42,97,139⟩,
      ⟨43,173,216⟩, ⟨44,134,178⟩, ⟨45,188,233⟩, ⟨46,102,148⟩, ⟨47,128,175⟩, ⟨48,114,162⟩,
      ⟨49,116,165⟩, ⟨50,106,156⟩, ⟨51,169,220⟩, ⟨52,177,229⟩, ⟨53,164,217⟩, ⟨54,107,161⟩,
      ⟨55,159,214⟩, ⟨56,130,186⟩, ⟨57,93,150⟩, ⟨58,121,179⟩, ⟨59,141,200⟩, ⟨60,172,232⟩,
      ⟨61,90,151⟩, ⟨62,87,149⟩, ⟨63,145,208⟩, ⟨64,146,210⟩, ⟨65,105,170⟩, ⟨66,117,183⟩,
      ⟨67,127,194⟩, ⟨68,131,199⟩, ⟨69,113,182⟩, ⟨70,115,185⟩, ⟨71,103,174⟩, ⟨72,120,192⟩,
      ⟨73,82,155⟩, ⟨74,135,209⟩, ⟨75,109,184⟩, ⟨76,125,201⟩, ⟨77,110,187⟩, ⟨78,140,218⟩,
      ⟨79,101,180⟩, ⟨80,96,176⟩, ⟨81,86,167⟩],[],[⟨203,204⟩]⟩
  | 76 => ⟨[⟨6,84,90⟩, ⟨8,212,220⟩, ⟨9,86,95⟩, ⟨10,211,221⟩, ⟨11,128,139⟩, ⟨12,88,100⟩,
      ⟨13,151,164⟩, ⟨14,121,135⟩, ⟨15,204,219⟩, ⟨16,117,133⟩, ⟨17,200,217⟩, ⟨18,131,149⟩,
      ⟨19,91,110⟩, ⟨20,182,202⟩, ⟨21,93,114⟩, ⟨22,208,230⟩, ⟨23,209,232⟩, ⟨24,192,216⟩,
      ⟨25,210,235⟩, ⟨26,207,233⟩, ⟨27,197,224⟩, ⟨28,106,134⟩, ⟨29,112,141⟩, ⟨30,185,215⟩,
      ⟨31,92,123⟩, ⟨32,199,231⟩, ⟨33,87,120⟩, ⟨34,136,170⟩, ⟨35,102,137⟩, ⟨36,94,130⟩,
      ⟨37,168,205⟩, ⟨38,108,146⟩, ⟨39,144,183⟩, ⟨40,196,236⟩, ⟨41,126,167⟩, ⟨42,152,194⟩,
      ⟨43,132,175⟩, ⟨44,129,173⟩, ⟨45,115,160⟩, ⟨46,138,184⟩, ⟨47,187,234⟩, ⟨48,165,213⟩,
      ⟨49,107,156⟩, ⟨50,124,174⟩, ⟨51,155,206⟩, ⟨52,166,218⟩, ⟨53,97,150⟩, ⟨54,99,153⟩,
      ⟨55,143,198⟩, ⟨56,172,228⟩, ⟨57,83,140⟩, ⟨58,96,154⟩, ⟨59,142,201⟩, ⟨60,109,169⟩,
      ⟨61,125,186⟩, ⟨62,163,225⟩, ⟨63,127,190⟩, ⟨64,113,177⟩, ⟨65,157,222⟩, ⟨66,148,214⟩,
      ⟨67,159,226⟩, ⟨68,111,179⟩, ⟨69,119,188⟩, ⟨70,101,171⟩, ⟨71,158,229⟩, ⟨72,89,161⟩,
      ⟨73,103,176⟩, ⟨74,104,178⟩, ⟨75,118,193⟩, ⟨76,105,181⟩, ⟨77,85,162⟩, ⟨78,145,223⟩,
      ⟨79,116,195⟩, ⟨80,147,227⟩, ⟨81,122,203⟩, ⟨82,98,180⟩],[],[⟨189,191⟩]⟩
  | 78 => ⟨[⟨6,203,209⟩, ⟨8,105,113⟩, ⟨9,88,97⟩, ⟨10,206,216⟩, ⟨11,194,205⟩, ⟨12,125,137⟩,
      ⟨13,210,223⟩, ⟨14,207,221⟩, ⟨15,92,107⟩, ⟨16,168,184⟩, ⟨17,155,172⟩, ⟨18,120,138⟩,
      ⟨19,117,136⟩, ⟨20,212,232⟩, ⟨21,93,114⟩, ⟨22,215,237⟩, ⟨23,86,109⟩, ⟨24,195,219⟩,
      ⟨25,157,182⟩, ⟨26,196,222⟩, ⟨27,132,159⟩, ⟨28,162,190⟩, ⟨29,106,135⟩, ⟨30,101,131⟩,
      ⟨31,169,200⟩, ⟨32,199,231⟩, ⟨33,154,187⟩, ⟨34,208,242⟩, ⟨35,166,201⟩, ⟨36,115,151⟩,
      ⟨37,197,234⟩, ⟨38,110,148⟩, ⟨39,94,133⟩, ⟨40,193,233⟩, ⟨41,108,149⟩, ⟨42,87,129⟩,
      ⟨43,175,218⟩, ⟨44,90,134⟩, ⟨45,98,143⟩, ⟨46,96,142⟩, ⟨47,103,150⟩, ⟨48,99,147⟩,
      ⟨49,116,165⟩, ⟨50,167,217⟩, ⟨51,178,229⟩, ⟨52,186,238⟩, ⟨53,91,144⟩, ⟨54,102,156⟩,
      ⟨55,124,179⟩, ⟨56,183,239⟩, ⟨57,173,230⟩, ⟨58,95,153⟩, ⟨59,139,198⟩, ⟨60,176,236⟩,
      ⟨61,128,189⟩, ⟨62,126,188⟩, ⟨63,164,227⟩, ⟨64,177,241⟩, ⟨65,170,235⟩, ⟨66,160,226⟩,
      ⟨67,158,225⟩, ⟨68,146,214⟩, ⟨69,112,181⟩, ⟨70,104,174⟩, ⟨71,121,192⟩, ⟨72,119,191⟩,
      ⟨73,140,213⟩, ⟨74,111,185⟩, ⟨75,145,220⟩, ⟨76,152,228⟩, ⟨77,127,204⟩, ⟨78,85,163⟩,
      ⟨79,161,240⟩, ⟨80,100,180⟩, ⟨81,130,211⟩, ⟨82,89,171⟩, ⟨83,141,224⟩, ⟨84,118,202⟩],[],[⟨122,123⟩]⟩
  | 79 => ⟨[⟨6,118,124⟩, ⟨8,117,125⟩, ⟨9,146,155⟩, ⟨10,196,206⟩, ⟨11,222,233⟩, ⟨12,119,131⟩,
      ⟨13,228,241⟩, ⟨14,201,215⟩, ⟨15,127,142⟩, ⟨16,200,216⟩, ⟨17,219,236⟩, ⟨18,186,204⟩,
      ⟨19,188,207⟩, ⟨20,218,238⟩, ⟨21,113,134⟩, ⟨22,129,151⟩, ⟨23,144,167⟩, ⟨24,220,244⟩,
      ⟨25,128,153⟩, ⟨26,214,240⟩, ⟨27,202,229⟩, ⟨28,87,115⟩, ⟨29,195,224⟩, ⟨30,213,243⟩,
      ⟨31,163,194⟩, ⟨32,176,208⟩, ⟨33,97,130⟩, ⟨34,192,226⟩, ⟨35,154,189⟩, ⟨36,181,217⟩,
      ⟨37,161,198⟩, ⟨38,94,132⟩, ⟨39,184,223⟩, ⟨40,108,148⟩, ⟨41,111,152⟩, ⟨42,122,164⟩,
      ⟨43,95,138⟩, ⟨44,116,160⟩, ⟨45,91,136⟩, ⟨46,103,149⟩, ⟨47,96,143⟩, ⟨48,179,227⟩,
      ⟨49,109,158⟩, ⟨50,187,237⟩, ⟨51,191,242⟩, ⟨52,110,162⟩, ⟨53,177,230⟩, ⟨54,86,140⟩,
      ⟨55,92,147⟩, ⟨56,175,231⟩, ⟨57,178,235⟩, ⟨58,174,232⟩, ⟨59,126,185⟩, ⟨60,123,183⟩,
      ⟨61,150,211⟩, ⟨62,104,166⟩, ⟨63,107,170⟩, ⟨64,93,157⟩, ⟨65,100,165⟩, ⟨66,173,239⟩,
      ⟨67,101,168⟩, ⟨68,88,156⟩, ⟨69,141,210⟩, ⟨70,135,205⟩, ⟨71,98,169⟩, ⟨72,137,209⟩,
      ⟨73,99,172⟩, ⟨74,171,245⟩, ⟨75,159,234⟩, ⟨76,121,197⟩, ⟨77,105,182⟩, ⟨78,102,180⟩,
      ⟨79,133,212⟩, ⟨80,145,225⟩, ⟨81,112,193⟩, ⟨82,139,221⟩, ⟨83,120,203⟩, ⟨84,106,190⟩,
      ⟨85,114,199⟩],[],[⟨89,90⟩]⟩
  | 82 => ⟨[⟨6,245,251⟩, ⟨8,106,114⟩, ⟨9,237,246⟩, ⟨10,90,100⟩, ⟨11,105,116⟩, ⟨12,241,253⟩,
      ⟨13,235,248⟩, ⟨14,94,108⟩, ⟨15,150,165⟩, ⟨16,227,243⟩, ⟨17,225,242⟩, ⟨18,220,238⟩,
      ⟨19,202,221⟩, ⟨20,232,252⟩, ⟨21,119,140⟩, ⟨22,209,231⟩, ⟨23,102,125⟩, ⟨24,204,228⟩,
      ⟨25,95,120⟩, ⟨26,208,234⟩, ⟨27,121,148⟩, ⟨28,194,222⟩, ⟨29,118,147⟩, ⟨30,189,219⟩,
      ⟨31,153,184⟩, ⟨32,192,224⟩, ⟨33,124,157⟩, ⟨34,216,250⟩, ⟨35,143,178⟩, ⟨36,176,212⟩,
      ⟨37,169,206⟩, ⟨38,99,137⟩, ⟨39,113,152⟩, ⟨40,163,203⟩, ⟨41,103,144⟩, ⟨42,158,200⟩,
      ⟨43,155,198⟩, ⟨44,91,135⟩, ⟨45,93,138⟩, ⟨46,187,233⟩, ⟨47,132,179⟩, ⟨48,181,229⟩,
      ⟨49,166,215⟩, ⟨50,164,214⟩, ⟨51,196,247⟩, ⟨52,141,193⟩, ⟨53,146,199⟩, ⟨54,97,151⟩,
      ⟨55,142,197⟩, ⟨56,111,167⟩, ⟨57,123,180⟩, ⟨58,149,207⟩, ⟨59,171,230⟩, ⟨60,126,186⟩,
      ⟨61,183,244⟩, ⟨62,110,172⟩, ⟨63,107,170⟩, ⟨64,109,173⟩, ⟨65,130,195⟩, ⟨66,188,254⟩,
      ⟨67,101,168⟩, ⟨68,92,160⟩, ⟨69,122,191⟩, ⟨70,156,226⟩, ⟨71,104,175⟩, ⟨72,139,211⟩,
      ⟨73,112,185⟩, ⟨74,131,205⟩, ⟨75,115,190⟩, ⟨76,98,174⟩, ⟨77,159,236⟩, ⟨78,145,223⟩,
      ⟨79,161,240⟩, ⟨80,133,213⟩, ⟨81,129,210⟩, ⟨82,136,218⟩, ⟨83,134,217⟩, ⟨84,117,201⟩,
      ⟨85,154,239⟩, ⟨86,96,182⟩, ⟨87,162,249⟩, ⟨88,89,177⟩],[],[⟨127,128⟩]⟩
  | 83 => ⟨[⟨6,105,111⟩, ⟨8,227,235⟩, ⟨9,144,153⟩, ⟨10,222,232⟩, ⟨11,198,209⟩, ⟨12,117,129⟩,
      ⟨13,133,146⟩, ⟨14,123,137⟩, ⟨15,238,253⟩, ⟨16,110,126⟩, ⟨17,118,135⟩, ⟨18,239,257⟩,
      ⟨19,230,249⟩, ⟨20,99,119⟩, ⟨21,195,216⟩, ⟨22,116,138⟩, ⟨23,233,256⟩, ⟨24,107,131⟩,
      ⟨25,181,206⟩, ⟨26,122,148⟩, ⟨27,201,228⟩, ⟨28,93,121⟩, ⟨29,208,237⟩, ⟨30,128,158⟩,
      ⟨31,214,245⟩, ⟨32,127,159⟩, ⟨33,221,254⟩, ⟨34,191,225⟩, ⟨35,97,132⟩, ⟨36,179,215⟩,
      ⟨37,163,200⟩, ⟨38,210,248⟩, ⟨39,197,236⟩, ⟨40,212,252⟩, ⟨41,166,207⟩, ⟨42,142,184⟩,
      ⟨43,143,186⟩, ⟨44,199,243⟩, ⟨45,109,154⟩, ⟨46,130,176⟩, ⟨47,203,250⟩, ⟨48,114,162⟩,
      ⟨49,202,251⟩, ⟨50,155,205⟩, ⟨51,139,190⟩, ⟨52,115,167⟩, ⟨53,165,218⟩, ⟨54,175,229⟩,
      ⟨55,192,247⟩, ⟨56,101,157⟩, ⟨57,104,161⟩, ⟨58,183,241⟩, ⟨59,92,151⟩, ⟨60,182,242⟩,
      ⟨61,108,169⟩, ⟨62,98,160⟩, ⟨63,150,213⟩, ⟨64,140,204⟩, ⟨65,120,185⟩, ⟨66,112,178⟩,
      ⟨67,188,255⟩, ⟨68,100,168⟩, ⟨69,125,194⟩, ⟨70,141,211⟩, ⟨71,102,173⟩, ⟨72,124,196⟩,
      ⟨73,147,220⟩, ⟨74,113,187⟩, ⟨75,171,246⟩, ⟨76,164,240⟩, ⟨77,149,226⟩, ⟨78,94,172⟩,
      ⟨79,152,231⟩, ⟨80,90,170⟩, ⟨81,136,217⟩, ⟨82,95,177⟩, ⟨83,91,174⟩, ⟨84,96,180⟩,
      ⟨85,134,219⟩, ⟨86,103,189⟩, ⟨87,106,193⟩, ⟨88,156,244⟩, ⟨89,145,234⟩],[],[⟨223,224⟩]⟩
  | 86 => ⟨[⟨6,150,156⟩, ⟨8,240,248⟩, ⟨9,241,250⟩, ⟨10,141,151⟩, ⟨11,143,154⟩, ⟨12,137,149⟩,
      ⟨13,139,152⟩, ⟨14,132,146⟩, ⟨15,129,144⟩, ⟨16,201,217⟩, ⟨17,114,131⟩, ⟨18,192,210⟩,
      ⟨19,239,258⟩, ⟨20,102,122⟩, ⟨21,99,120⟩, ⟨22,95,117⟩, ⟨23,221,244⟩, ⟨24,124,148⟩,
      ⟨25,237,262⟩, ⟨26,108,134⟩, ⟨27,209,236⟩, ⟨28,100,128⟩, ⟨29,232,261⟩, ⟨30,203,233⟩,
      ⟨31,199,230⟩, ⟨32,196,228⟩, ⟨33,198,231⟩, ⟨34,226,260⟩, ⟨35,188,223⟩, ⟨36,186,222⟩,
      ⟨37,227,264⟩, ⟨38,162,200⟩, ⟨39,224,263⟩, ⟨40,216,256⟩, ⟨41,211,252⟩, ⟨42,93,135⟩,
      ⟨43,204,247⟩, ⟨44,121,165⟩, ⟨45,170,215⟩, ⟨46,220,266⟩, ⟨47,112,159⟩, ⟨48,160,208⟩,
      ⟨49,193,242⟩, ⟨50,118,168⟩, ⟨51,214,265⟩, ⟨52,167,219⟩, ⟨53,190,243⟩, ⟨54,109,163⟩,
      ⟨55,127,182⟩, ⟨56,123,179⟩, ⟨57,101,158⟩, ⟨58,180,238⟩, ⟨59,96,155⟩, ⟨60,125,185⟩,
      ⟨61,133,194⟩, ⟨62,104,166⟩, ⟨63,94,157⟩, ⟨64,161,225⟩, ⟨65,126,191⟩, ⟨66,111,177⟩,
      ⟨67,140,207⟩, ⟨68,178,246⟩, ⟨69,136,205⟩, ⟨70,142,212⟩, ⟨71,116,187⟩, ⟨72,173,245⟩,
      ⟨73,103,176⟩, ⟨74,107,181⟩, ⟨75,138,213⟩, ⟨76,119,195⟩, ⟨77,106,183⟩, ⟨78,97,175⟩,
      ⟨79,110,189⟩, ⟨80,171,251⟩, ⟨81,172,253⟩, ⟨82,153,235⟩, ⟨83,174,257⟩, ⟨84,145,229⟩,
      ⟨85,164,249⟩, ⟨86,98,184⟩, ⟨87,147,234⟩, ⟨88,130,218⟩, ⟨89,113,202⟩, ⟨90,169,259⟩,
      ⟨91,115,206⟩, ⟨92,105,197⟩],[],[⟨254,255⟩]⟩
  | 90 => ⟨[⟨6,239,245⟩, ⟨8,135,143⟩, ⟨9,244,253⟩, ⟨10,268,278⟩, ⟨11,130,141⟩, ⟨12,137,149⟩,
      ⟨13,139,152⟩, ⟨14,250,264⟩, ⟨15,148,163⟩, ⟨16,254,270⟩, ⟨17,259,276⟩, ⟨18,97,115⟩,
      ⟨19,182,201⟩, ⟨20,238,258⟩, ⟨21,235,256⟩, ⟨22,233,255⟩, ⟨23,144,167⟩, ⟨24,183,207⟩,
      ⟨25,117,142⟩, ⟨26,236,262⟩, ⟨27,240,267⟩, ⟨28,218,246⟩, ⟨29,213,242⟩, ⟨30,150,180⟩,
      ⟨31,131,162⟩, ⟨32,106,138⟩, ⟨33,123,156⟩, ⟨34,209,243⟩, ⟨35,133,168⟩, ⟨36,237,273⟩,
      ⟨37,234,271⟩, ⟨38,227,265⟩, ⟨39,160,199⟩, ⟨40,229,269⟩, ⟨41,225,266⟩, ⟨42,221,263⟩,
      ⟨43,147,190⟩, ⟨44,158,202⟩, ⟨45,109,154⟩, ⟨46,164,210⟩, ⟨47,228,275⟩, ⟨48,136,184⟩,
      ⟨49,200,249⟩, ⟨50,125,175⟩, ⟨51,196,247⟩, ⟨52,189,241⟩, ⟨53,195,248⟩, ⟨54,165,219⟩,
      ⟨55,222,277⟩, ⟨56,205,261⟩, ⟨57,146,203⟩, ⟨58,173,231⟩, ⟨59,161,220⟩, ⟨60,116,176⟩,
      ⟨61,110,171⟩, ⟨62,108,170⟩, ⟨63,211,274⟩, ⟨64,113,177⟩, ⟨65,120,185⟩, ⟨66,151,217⟩,
      ⟨67,107,174⟩, ⟨68,118,186⟩, ⟨69,112,181⟩, ⟨70,102,172⟩, ⟨71,153,224⟩, ⟨72,121,193⟩,
      ⟨73,159,232⟩, ⟨74,105,179⟩, ⟨75,197,272⟩, ⟨76,111,187⟩, ⟨77,101,178⟩, ⟨78,128,206⟩,
      ⟨79,119,198⟩, ⟨80,114,194⟩, ⟨81,134,215⟩, ⟨82,122,204⟩, ⟨83,129,212⟩, ⟨84,124,208⟩,
      ⟨85,145,230⟩, ⟨86,140,226⟩, ⟨87,127,214⟩, ⟨88,169,257⟩, ⟨89,99,188⟩, ⟨90,126,216⟩,
      ⟨91,132,223⟩, ⟨92,100,192⟩, ⟨93,98,191⟩, ⟨94,166,260⟩, ⟨95,157,252⟩, ⟨96,155,251⟩],[],[⟨103,104⟩]⟩
  | _ => ⟨[],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bounded6 (t : ℕ) (enough : t=0 ∨ 2*6-4<t) (small : ¬ grows 6 t) : Base 6 t := by
  have list : t=0 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=22 ∨ t=23 ∨ t=24 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=38 ∨ t=39 ∨ t=40 ∨ t=42 ∨ t=43 ∨ t=44 ∨ t=46 ∨ t=47 ∨ t=48 ∨ t=50 ∨ t=51 ∨ t=52 ∨ t=54 ∨ t=55 ∨ t=56 ∨ t=58 ∨ t=59 ∨ t=60 ∨ t=62 ∨ t=63 ∨ t=64 ∨ t=66 ∨ t=67 ∨ t=68 ∨ t=70 ∨ t=71 ∨ t=72 ∨ t=74 ∨ t=75 ∨ t=76 ∨ t=78 ∨ t=79 ∨ t=82 ∨ t=83 ∨ t=86 ∨ t=90 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  refine ⟨prefix6 t,MixedPlan.valid_of_check ?_⟩
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.Base w t := by
      apply MixedTable.extend_to_all _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.bounded6 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.realizes odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
end ChildH2
namespace ChildH3
/-! The odd-order two-Hamilton construction. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

theorem join_complement [Fintype V] [DecidableEq V] {m r : Multiset ℕ}
    (a : Realizes G m) (b : Realizes Gᶜ r) : Realizes (completeGraph V) (m + r) := by
  apply join (K := completeGraph V) le_top le_top _ a b
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    change u ≠ v at he
    exact and_iff_right he

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_quads {n a : ℕ} [NeZero n] (pos : 1 ≤ a) (bound : 2*(a+3) < n) :
    Realizes (Circulant n (Finset.Icc a (a+3))) (Multiset.replicate n 4) := by
  let S := Finset.Icc a (a+3)
  let G := Circulant n S
  let u : Fin n := a
  let v : Fin n := (2*a+3 : ℕ)
  let w : Fin n := (a+2 : ℕ)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    omega
  have eq1 : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eq2 : s(u,v) = stepEdge u (a+3) := by simp [stepEdge,u,v,two_mul,add_assoc]
  have eq3 : s(v,w) = stepEdge w (a+1) := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    unfold stepEdge
    congr 1
    change ((_ : ℕ) : Fin n) = ((a+2 : ℕ) : Fin n) + ((a+1 : ℕ) : Fin n)
    rw [← Nat.cast_add, show 2*a+3 = (a+2)+(a+1) by omega]
  have eq4 : s(w,(0 : Fin n)) = stepEdge 0 (a+2) := by simp [w,stepEdge]
  have adj (x y p : Fin n) (d : ℕ) (hd : d ∈ S) (eq : s(x,y) = stepEdge p d) : G.Adj x y :=
    (circulant_edge_iff short _).mpr ⟨d,hd,p,eq⟩
  let p : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq1)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq2)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq3)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq4) .nil)))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have uv : u.val = a := Nat.mod_eq_of_lt (by omega)
    have vv : v.val = 2*a+3 := Nat.mod_eq_of_lt (by omega)
    have wv : w.val = a+2 := Nat.mod_eq_of_lt (by omega)
    simp [p, Fin.ext_iff,uv,vv,wv]
    omega
  let c : Cycle G := ⟨0,p,hc⟩
  let o := fun d : ℕ => if d = a+3 then u else if d = a+1 then w else 0
  apply develop short c o
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq1,eq2,eq3,eq4]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+3,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+1,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+2,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    rcases (show d=a ∨ d=a+3 ∨ d=a+1 ∨ d=a+2 by omega) with rfl|rfl|rfl|rfl <;> simp [o]

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private def triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj w u) : Cycle G where
  base := u
  walk := .cons a (.cons b (.cons c .nil))
  isCycle := by
    have uv := a.ne
    have vw := b.ne
    have wu := c.ne
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp [Walk.edges_cons, Walk.support_cons, *]
    tauto

theorem difference_triple {n a b c : ℕ} [NeZero n] (short : Short n {a,b,c})
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (u v w A B C : Fin n)
    (ea : s(u,v) = stepEdge A a) (eb : s(v,w) = stepEdge B b)
    (ec : s(w,u) = stepEdge C c) :
    Realizes (Circulant n {a,b,c}) (Multiset.replicate n 3) := by
  let G := Circulant n {a,b,c}
  have uv : G.Adj u v := (circulant_edge_iff short _).mpr ⟨a,by simp,A,ea⟩
  have vw : G.Adj v w := (circulant_edge_iff short _).mpr ⟨b,by simp,B,eb⟩
  have wu : G.Adj w u := (circulant_edge_iff short _).mpr ⟨c,by simp,C,ec⟩
  let orig := fun d : ℕ => if d = a then A else if d = b then B else C
  apply develop short (triangle uv vw wu) orig
  intro e
  change e ∈ [s(u,v),s(v,w),s(w,u)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [ea, eb, ec, orig]
  grind

theorem additive_triple {n a b : ℕ} [NeZero n] (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hs : 2*(a+b) < n) :
    Realizes (Circulant n {a,b,a+b}) (Multiset.replicate n 3) := by
  have short : Short n {a,b,a+b} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact difference_triple short ab (by omega) (by omega)
    0 a (a+b : ℕ) 0 a 0 (by simp [stepEdge]) (by simp [stepEdge])
    (by simp [stepEdge])

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

theorem hamTail_of_coprime (odd : Odd n) {w h : ℕ} (total : w+h = n/2)
    (coprime : ∀ d, w < d → d ≤ n/2 → d.Coprime n) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← complement_interval w (by omega)]
  let S := Finset.Icc (w+1) (n/2)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have card : S.card = h := by simp [S]; omega
  rw [← card]
  exact coprime_hams S short fun d hd => coprime d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

theorem hamTail_of_pairs (odd : Odd n) (pairs : ConsecutivePairs n) {w h : ℕ}
    (total : w+h = n/2) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← complement_interval w (by omega)]
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    obtain ⟨k,hk⟩ := odd
    have half : n/2 = k := by omega
    by_cases hz : h = 0
    · have empty : Finset.Icc (w+1) (n/2) = ∅ := by
        apply Finset.Icc_eq_empty_of_lt; omega
      rw [empty,hz]
      simpa using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
    by_cases one : h = 1
    · have single : Finset.Icc (w+1) (n/2) = {k} := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [single,one,Multiset.replicate_one]
      have unit : k.Coprime n := by
        rw [hk, Nat.coprime_mul_right_add_right]
        exact Nat.coprime_one_right _
      exact single_ham (by omega) unit
    let A : Finset ℕ := {w+1,w+2}
    let B := Finset.Icc (w+3) (n/2)
    have union : A ∪ B = Finset.Icc (w+1) (n/2) := by
      ext d; simp only [A,B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro d da db
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at da
      have := (Finset.mem_Icc.mp db).1
      change w+3 ≤ d at this
      omega
    have short : Short n (A ∪ B) := by
      rw [union]
      intro d hd
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
      omega
    have pair := pairs (w+1) (by omega) (by omega)
    have rest := ih (h-2) (by omega) (w := w+2) (by omega)
    have both := join_jumps short disj pair rest
    rw [union, ← Multiset.replicate_add, show 2+(h-2) = h by omega] at both
    exact both

theorem hamTail_prime (odd : Odd n) (prime : Nat.Prime n) {w h : ℕ} (total : w+h = n/2) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) :=
  hamTail_of_coprime odd total fun _ lo hi =>
    (Nat.coprime_of_lt_prime (by omega) (by have := prime.pos; omega) prime).symm

theorem all_hamilton_prime (odd : Odd n) (prime : Nat.Prime n) :
    Realizes (completeGraph (Fin n)) (Multiset.replicate (n/2) n) := by
  have g : Circulant n (Finset.Icc 1 0) = ⊥ := by
    ext; simp [Circulant]
  simpa only [g, compl_bot, completeGraph_eq_top] using hamTail_prime odd prime (w := 0) (h := n/2) (by omega)

theorem one_triangle_orbit_prime (odd : Odd n) (prime : Nat.Prime n) (hn : 11 ≤ n) :
    Realizes (completeGraph (Fin n))
      (Multiset.replicate n 3 + Multiset.replicate (n/2-3) n) := by
  have eq : ({1,2,3} : Finset ℕ) = Finset.Icc 1 3 := by decide
  apply join_complement (G := Circulant n {1,2,3})
  · exact additive_triple (a := 1) (b := 2) (by decide) (by decide) (by decide) (by omega)
  · rw [eq]
    exact hamTail_prime odd prime (by omega)

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- Starters -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

def rawSteps (S : Finset ℕ) (o : ℕ → ℕ) :=
  S.image fun d => s(o d,o d+d)

theorem develop_window {k n : ℕ} [NeZero n] {S : Finset ℕ}
    (hk : k ≤ n) (short : Short n S) (c : Cycle (completeGraph (Fin k))) (o : ℕ → ℕ)
    (table : c.edges.toFinset.image (Sym2.map Fin.val) = rawSteps S o) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  let f : completeGraph (Fin k) →g completeGraph (Fin n) := {
    toFun := Fin.castLE hk
    map_rel' := fun h e => h (Fin.ext (congrArg (Fin.val (n := n)) e)) }
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)
  let p := c.walk.map f
  have castEdge (a : Sym2 (Fin k)) :
      Sym2.map (fun x : ℕ => (x : Fin n)) (Sym2.map Fin.val a) = Sym2.map f a := by
    induction a using Sym2.ind with
    | h u v =>
      have cast_eq (i : Fin k) : (i.val : Fin n) = f i :=
        Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_le hk))
      simp only [Sym2.map_mk,cast_eq]
  have castStep (d : ℕ) :
      Sym2.map (fun x : ℕ => (x : Fin n)) s(o d,o d+d) = stepEdge (o d : Fin n) d := by
    simp [stepEdge]
  have edges (e : Sym2 (Fin n)) :
      e ∈ p.edges ↔ ∃ d ∈ S, e = stepEdge (o d : Fin n) d := by
    change e ∈ (c.walk.map f).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      have mem : Sym2.map Fin.val a ∈ rawSteps S o :=
        table ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp mem
      exact ⟨d,hd,(castEdge a).symm.trans ((congrArg _ eq.symm).trans (castStep d))⟩
    · rintro ⟨d,hd,rfl⟩
      have mem : s(o d,o d+d) ∈ c.edges.toFinset.image (Sym2.map Fin.val) :=
        table.symm ▸ Finset.mem_image_of_mem _ hd
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp mem
      exact ⟨a,List.mem_toFinset.mp ha,(castEdge a).symm.trans ((congrArg _ eq).trans (castStep d))⟩
  let G := Circulant n S
  have allEdges : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨d,hd,h⟩ := (edges e).mp he
    exact (circulant_edge_iff short _).mpr ⟨d,hd,_,h⟩
  let starter : Cycle G := ⟨_,p.transfer G allEdges,(c.isCycle.map inj).transfer allEdges⟩
  have len : starter.length = c.length := (p.length_transfer _).trans (c.walk.length_map f)
  rw [← len]
  apply develop short starter (fun d => (o d : Fin n))
  intro e
  change e ∈ (p.transfer G allEdges).edges ↔ _
  simpa only [Walk.edges_transfer] using edges e

private def square : Cycle (completeGraph (Fin 6)) :=
  (Table.cycle? _ [0,1,5,3]).get (by decide)

theorem unit_square_orbit {n : ℕ} [NeZero n] (hn : 9 ≤ n) :
    Realizes (Circulant n {1,2,3,4}) (Multiset.replicate n 4) := by
  let o : ℕ → ℕ := fun d => if d = 2 then 3 else if d = 4 then 1 else 0
  have short : Short n {1,2,3,4} := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  exact develop_window (by omega : 6 ≤ n) short square o (by dsimp [o]; decide)

private def pentagon : Cycle (completeGraph (Fin 9)) :=
  (Table.cycle? _ [0,6,8,7,4]).get (by decide)

theorem unit_pentagon_orbit {n : ℕ} [NeZero n] (hn : 13 ≤ n) :
    Realizes (Circulant n {1,2,3,4,6}) (Multiset.replicate n 5) := by
  let o : ℕ → ℕ := fun d => if d = 1 then 7 else if d = 2 then 6 else if d = 3 then 4 else 0
  have short : Short n {1,2,3,4,6} := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  exact develop_window (by omega : 9 ≤ n) short pentagon o (by dsimp [o]; decide)

end TwoHams
end

/- OrbitFamilies -/
section
open SimpleGraph

namespace TwoHams

theorem complete_by_units {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) (units : ∀ d ∈ Finset.Icc 1 (n/2) \ S, d.Coprime n)
    {m : Multiset ℕ} (base : Realizes (Circulant n S) m) :
    Realizes (completeGraph (Fin n)) (m + Multiset.replicate (n/2-S.card) n) := by
  let U := Finset.Icc 1 (n/2)
  have full : Circulant n U = completeGraph (Fin n) := by
    have eq := complement_interval (n := n) 0 (Nat.zero_le _)
    have empty : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : Short n U := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have union : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset sub
  have sh : Short n (U \ S) := fun d hd => short d (Finset.mem_sdiff.mp hd).1
  have add := join_jumps (union.symm ▸ short) Finset.disjoint_sdiff
    base (coprime_hams (U \ S) sh units)
  rw [union,full,Finset.card_sdiff_of_subset sub] at add
  simpa [U] using add

theorem one_square_orbit_prime {n : ℕ} [NeZero n] (odd : Odd n) (hp : Nat.Prime n) (hn : 15 ≤ n) :
    Realizes (completeGraph (Fin n))
      (Multiset.replicate n 4 + Multiset.replicate (n/2-4) n) := by
  have hu (d : ℕ) (hd : d ∈ Finset.Icc 1 (n/2) \ {1,2,3,4}) : d.Coprime n := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have sub : {1,2,3,4} ⊆ Finset.Icc 1 (n/2) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    apply Finset.mem_Icc.mpr
    omega
  simpa only [show ({1,2,3,4} : Finset ℕ).card = 4 by decide] using
    complete_by_units odd _ sub hu (unit_square_orbit (by omega))

theorem one_pentagon_orbit_prime {n : ℕ} [NeZero n] (odd : Odd n) (hp : Nat.Prime n) (hn : 15 ≤ n) :
    Realizes (completeGraph (Fin n))
      (Multiset.replicate n 5 + Multiset.replicate (n/2-5) n) := by
  have hu (d : ℕ) (hd : d ∈ Finset.Icc 1 (n/2) \ {1,2,3,4,6}) : d.Coprime n := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have sub : {1,2,3,4,6} ⊆ Finset.Icc 1 (n/2) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    apply Finset.mem_Icc.mpr
    omega
  simpa only [show ({1,2,3,4,6} : Finset ℕ).card = 5 by decide] using
    complete_by_units odd _ sub hu (unit_pentagon_orbit (by omega))

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

theorem normal_form {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) :
    a = parts (a.count 3) (a.count 4) (a.count 5) + middle n a + rep (a.count n) n := by
  ext x
  simp only [parts, rep, middle, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_filter]
  by_cases hx : x ∈ a
  · obtain ⟨lo, hi⟩ := bounds x hx
    split_ifs <;> grind
  · have h := Multiset.count_eq_zero.mpr hx
    split_ifs <;> simp_all

theorem middle_sum_lt {n : ℕ} {a : Multiset ℕ} (hn : 0 < n)
    (h : (middle n a).card ≤ 1) : (middle n a).sum < n := by
  rcases Nat.eq_zero_or_pos (middle n a).card with hz | hp
  · simp_all
  · obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp (show (middle n a).card = 1 by omega)
    have hmem : k ∈ middle n a := by simp [hk]
    have hlt := (Multiset.mem_filter.mp hmem).2.2
    simpa [hk] using hlt

theorem choose_two_odd {n : ℕ} (hn : Odd n) : n.choose 2 = n * (n / 2) := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.choose_two_right]
  have h : 2 * k + 1 - 1 = k * 2 := by omega
  rw [h, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  congr 1
  omega

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

theorem residual_width {n : ℕ} {a : Multiset ℕ} (ho : Odd n) (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2)
    (anc : Ancestor n a) :
    ∃ w : ℕ, 3 * (a.count 3 % n) + 4 * (a.count 4 % n) + 5 * (a.count 5 % n) +
      (middle n a).sum = w * n ∧ w ≤ 8 ∧ (a.count 5 ≤ 2 → w ≤ 7) := by
  have h := congrArg Multiset.sum (normal_form hn bounds)
  simp only [Multiset.sum_add, sum_parts, rep, Multiset.sum_replicate, smul_eq_mul,
    total, choose_two_odd ho] at h
  let c := fun i => a.count i
  change n * (n / 2) = 3*c 3 + 4*c 4 + 5*c 5 + (middle n a).sum + c n*n at h
  let e := 3*(c 3 % n) + 4*(c 4 % n) + 5*(c 5 % n) + (middle n a).sum
  let b := 3*(c 3 / n) + 4*(c 4 / n) + 5*(c 5 / n) + c n
  have splitSum : n * (n / 2) = e + n*b := by
    rw [h]
    dsimp [e, b]
    have h3 := Nat.mod_add_div (c 3) n
    have h4 := Nat.mod_add_div (c 4) n
    have h5 := Nat.mod_add_div (c 5) n
    nlinarith only [h3, h4, h5]
  have hdvd : n ∣ e := (Nat.dvd_add_iff_left (Nat.dvd_mul_right n b)).mpr
    (splitSum ▸ Nat.dvd_mul_right n (n / 2))
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨w, hw.trans (Nat.mul_comm ..), ?_⟩
  have pos : 0 < n := by omega
  have h3 := Nat.mod_lt (c 3) pos
  have h4 := Nat.mod_lt (c 4) pos
  have h5 := Nat.mod_lt (c 5) pos
  have l3 := Nat.mod_le (c 3) n
  have l4 := Nat.mod_le (c 4) n
  have l5 := Nat.mod_le (c 5) n
  have small := middle_sum_lt pos anc.1
  obtain ⟨_, A, B, C, _, _⟩ := anc
  change 3 ≤ c 5 → 2*c 4+6 ≤ n at A
  change 2 ≤ c 5 → 3*c 3+10 ≤ n at B
  change 1 ≤ c 4 → 1 ≤ c 5 → 3*c 3+9 ≤ n at C
  have low (hl : c 5 ≤ 2) : e < n * 8 := by dsimp [e]; omega
  have high : e < n * 9 := by
    by_cases hl : c 5 ≤ 2
    · have := low hl; omega
    · dsimp [e]; omega
  constructor
  · rw [hw] at high
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left high)
  · intro hl
    have hlow := low hl
    rw [hw] at hlow
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlow)

end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other

theorem select_blocks {w p q r d : ℕ} {few other : Prop}
    (hw : w ≤ 8) (hlow : few → w ≤ 7) (hd : 2 ≤ d)
    (types : (few → r = 0) ∧ (¬ few → p = 0 ∧ q = 0))
    (nontri : q = 0 → r = 0 → other)
    (pos : other → 0 < w) (triWidth : ¬ other → w ≤ 2) :
    Nonempty (Selection w p q r d few other) := by
  classical
  obtain ⟨rf, pq⟩ := types
  by_cases big : 4 ≤ w
  · refine ⟨⟨0,0,0,0,p,q,r,d,by omega,by omega,by omega,by omega,w,by omega,
      by omega,hlow,?_,?_,?_,⟨rf,pq⟩,?_⟩⟩
    all_goals grind
  by_cases hq : 0 < q
  · refine ⟨⟨0,1,0,0,p,q-1,r,d,by omega,by omega,by omega,by omega,w+4,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  by_cases hr : 0 < r
  · refine ⟨⟨0,0,1,0,p,q,r-1,d,by omega,by omega,by omega,by omega,w+5,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  have ho := nontri (by omega) (by omega)
  have hpw := pos ho
  by_cases hp : 0 < p
  · refine ⟨⟨1,0,0,0,p-1,q,r,d,by omega,by omega,by omega,by omega,w+3,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  by_cases addHam : w ≤ 2
  · refine ⟨⟨0,0,0,1,p,q,r,d-1,by omega,by omega,by omega,by omega,w+1,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  · refine ⟨⟨0,0,0,0,p,q,r,d,by omega,by omega,by omega,by omega,w,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

private theorem count_split (c n i t : ℕ) (ht : c / n = i + t) :
    c = (c % n + i*n) + t*n := by
  have := Nat.mod_add_div c n
  rw [ht, Nat.mul_add] at this
  simpa [Nat.mul_comm, Nat.add_assoc] using this.symm

private theorem reassemble (n x y z d i j k l t q r h : ℕ) (E : Multiset ℕ)
    (A : x = x % n + i*n + t*n) (B : y = y % n + j*n + q*n)
    (C : z = z % n + k*n + r*n) (D : d = l+h) :
    parts x y z + E + rep d n =
    smallList n (x%n+i*n) (y%n+j*n) (z%n+k*n) l E + bulk n t q r h := by
  unfold parts smallList bulk
  unfold parts
  nth_rw 1 [A]
  nth_rw 1 [B]
  nth_rw 1 [C]
  rw [D]
  simp only [rep, Multiset.replicate_add]
  abel

private theorem middle_zero {n : ℕ} {a : Multiset ℕ} (h : (middle n a).card ≤ 1)
    (hs : (middle n a).sum = 0) : middle n a = 0 := by
  by_contra hn
  have hc : (middle n a).card ≠ 0 := by simpa using hn
  obtain ⟨v, hv⟩ := Multiset.card_eq_one.mp (show (middle n a).card = 1 by omega)
  have hm : v ∈ middle n a := by simp [hv]
  have := (Multiset.mem_filter.mp hm).2.1
  simp [hv] at hs
  omega

theorem msLemma {n : ℕ} {a : Multiset ℕ} (ho : Odd n) (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2)
    (hams : 2 ≤ a.count n) (anc : Ancestor n a)
    (nonpure : ¬ ∃ x d, a = rep x 3 + rep d n) : Nonempty (Partition n a) := by
  let c := fun i => a.count i
  let E := middle n a
  let other := 0 < c 4 % n + c 5 % n + E.sum
  have posN : 0 < n := by omega
  obtain ⟨w, hw, hwidth, hfew⟩ := residual_width ho hn bounds total anc
  change 3*(c 3 % n)+4*(c 4 % n)+5*(c 5 % n)+E.sum = w*n at hw
  have types : (c 5 ≤ 2 → c 5 / n = 0) ∧ (¬ c 5 ≤ 2 → c 3 / n = 0 ∧ c 4 / n = 0) := by
    obtain ⟨_, A, B, _, _, _⟩ := anc
    change 3 ≤ c 5 → 2*c 4+6 ≤ n at A
    change 2 ≤ c 5 → 3*c 3+10 ≤ n at B
    exact ⟨fun _ => Nat.div_eq_of_lt (by omega), fun _ =>
      ⟨Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)⟩⟩
  have nontri (hq : c 4 / n = 0) (hr : c 5 / n = 0) : other := by
    by_contra! hf
    change ¬ 0 < c 4 % n + c 5 % n + E.sum at hf
    have A := Nat.mod_add_div (c 4) n
    have B := Nat.mod_add_div (c 5) n
    rw [hq, Nat.mul_zero] at A
    rw [hr, Nat.mul_zero] at B
    have h4 : a.count 4 = 0 := show c 4 = 0 by omega
    have h5 : a.count 5 = 0 := show c 5 = 0 by omega
    have he := middle_zero anc.1 (show E.sum = 0 by omega)
    exact nonpure ⟨a.count 3, a.count n, (normal_form hn bounds).trans (by simp [parts, h4, h5, he, rep])⟩
  have pos (h : other) : 0 < w := by
    change 0 < c 4 % n + c 5 % n + E.sum at h
    by_contra! hz
    have : w = 0 := by omega
    simp [this] at hw
    omega
  have triWidth (h : ¬ other) : w ≤ 2 := by
    change ¬ 0 < c 4 % n + c 5 % n + E.sum at h
    have : w*n < 3*n := by have := Nat.mod_lt (c 3) posN; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
  obtain ⟨s⟩ := select_blocks hwidth hfew hams types nontri pos triWidth
  refine ⟨⟨c 3 % n + s.i*n, c 4 % n + s.j*n, c 5 % n + s.k*n, s.l,
    s.t, s.u, s.v, s.h, s.size, ?_, ?_, s.range, s.low, s.tiny, s.two,
    s.large, s.types, ?_⟩⟩
  · exact (normal_form hn bounds).trans (reassemble _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (count_split _ _ _ _ s.p_eq) (count_split _ _ _ _ s.q_eq)
      (count_split _ _ _ _ s.r_eq) s.d_eq)
  · simp only [smallList, Multiset.sum_add, sum_parts, rep, Multiset.sum_replicate,
      smul_eq_mul, s.width]
    change 3 * _ + 4 * _ + 5 * _ + E.sum + _ = _
    nlinarith only [hw]
  · intro hs
    rcases s.exception hs with hj | hk | he
    · have := Nat.mul_pos hj posN; omega
    · have := Nat.mul_pos hk posN; omega
    · change 0 < c 4 % n + c 5 % n + E.sum at he
      change 0 < _ + _ + E.sum
      omega

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

def SmallConstruction (n : ℕ) [NeZero n] : Prop :=
  ∀ (w x y z : ℕ) (E : Multiset ℕ), 3 ≤ w → w ≤ 8 → 2*w+1 ≤ n →
    E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w = 5 → 0 < y+z+E.sum) →
    (smallList n x y z 0 E).sum = w*n →
    Realizes (Circulant n (jumps w)) (smallList n x y z 0 E)

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem square_blocks {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q))) (rep (q*n) 4) := by
  induction q with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ q ih =>
    have rest := ih (by omega)
    let lo := b+4*q+1
    have sq := consecutive_quads (n := n) (a := lo) (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc lo (lo+3) =
        Finset.Icc (b+1) (b+4*(q+1)) := by ext d; simp [lo]; omega
    have short : Short n (Finset.Icc (b+1) (b+4*(q+1))) := by
      intro d hd; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd; omega
    have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc lo (lo+3)) := by
      rw [Finset.disjoint_left]
      intro d h h'
      have := (Finset.mem_Icc.mp h).2
      have := (Finset.mem_Icc.mp h').1
      dsimp [lo] at this
      omega
    have both := join_jumps (union.symm ▸ short) disj rest sq
    rw [union] at both
    rw [show (q+1)*n = q*n+n by ring, rep, Multiset.replicate_add]
    exact both

theorem available_graph {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) :
    Circulant n (Finset.Icc 1 (n/2) \ S) = (Circulant n S)ᶜ := by
  let U := Finset.Icc 1 (n/2)
  have full : Circulant n U = completeGraph (Fin n) := by
    have eq := complement_interval (n := n) 0 (Nat.zero_le _)
    have empty : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : Short n U := by
    intro d hd
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have sh := fun d (hd : d ∈ U \ S) => short d (Finset.mem_sdiff.mp hd).1
  have ss := fun d (hd : d ∈ S) => short d (sub hd)
  ext u v
  change s(u,v) ∈ (Circulant n (U \ S)).edgeSet ↔ u ≠ v ∧ s(u,v) ∉ (Circulant n S).edgeSet
  rw [circulant_edge_iff sh,circulant_edge_iff ss]
  constructor
  · intro h
    have ha := (circulant_edge_iff sh _).mpr h
    obtain ⟨d,hd,p,eq⟩ := h
    refine ⟨(show (Circulant n (U \ S)).Adj u v from ha).ne,?_⟩
    rintro ⟨f,hf,q,eq'⟩
    have := (step_unique (sh d hd) (ss f hf) (eq.symm.trans eq')).2
    exact (Finset.mem_sdiff.mp hd).2 (this ▸ hf)
  · rintro ⟨hne,hn⟩
    have ha : (Circulant n U).Adj u v := full ▸ hne
    obtain ⟨d,hd,p,eq⟩ := (circulant_edge_iff short s(u,v)).mp ha
    exact ⟨d,Finset.mem_sdiff.mpr ⟨hd,fun ds => hn ⟨d,ds,p,eq⟩⟩,p,eq⟩

theorem prime_square_complement {n w q h : ℕ} [NeZero n] (odd : Odd n) (prime : Nat.Prime n)
    (hw : 4 ≤ w) (hh : 2 ≤ h) (total : w+4*q+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 q 0 h) := by
  let S := jumps w
  let U := Finset.Icc 1 (n/2)
  let Q := Finset.Icc (w+h+1) (w+h+4*q)
  have bounds (d : ℕ) (hd : d ∈ S) : 1 ≤ d ∧ d ≤ w+1 := by
    dsimp [S,jumps] at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sc : S.card = w := by
    dsimp [S,jumps]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
      simp; omega
    · simp
  have su : S ⊆ U := by intro d hd; have := bounds d hd; apply Finset.mem_Icc.mpr; omega
  let T := U \ S
  have qt : Q ⊆ T := by
    intro d dq
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp dq
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro ds
    have := bounds d ds
    omega
  have qc : Q.card = 4*q := by simp [Q]
  have hc : (T \ Q).card = h := by
    rw [Finset.card_sdiff_of_subset qt,qc,show T.card = U.card-S.card from Finset.card_sdiff_of_subset su,sc]
    simp [U]; omega
  have union : Q ∪ (T \ Q) = T := Finset.union_sdiff_of_subset qt
  have short : Short n T := by
    intro d dt
    obtain ⟨_,hi⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp dt).1
    obtain ⟨k,hk⟩ := odd
    omega
  have qs : Realizes (Circulant n Q) (rep (q*n) 4) := square_blocks _ _ (by obtain ⟨k,hk⟩ := odd; omega)
  have hs := coprime_hams (T \ Q)
    (fun d hd => short d (Finset.mem_sdiff.mp hd).1) (fun d hd => by
      have bd := short d (Finset.mem_sdiff.mp hd).1
      exact (Nat.coprime_of_lt_prime (by omega) (by omega) prime).symm)
  have both := join_jumps (union.symm ▸ short) Finset.disjoint_sdiff qs hs
  rw [union, hc, show Circulant n T = (Circulant n S)ᶜ from available_graph odd S su] at both
  simpa [bulk,parts,rep,S] using both

end TwoHams
end

/- PairComplements -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_pairs_prime {n : ℕ} [NeZero n] (hp : n.Prime) : ConsecutivePairs n := by
  intro d pos room
  have sh : Short n {d,d+1} := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    omega
  have units := coprime_hams {d,d+1} sh (fun x hx => by
    obtain ⟨a,b⟩ := sh x hx
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm)
  rwa [Finset.card_pair (by omega : d ≠ d+1)] at units

private theorem pair_adj {n a b : ℕ} [NeZero n] (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (x y : Fin n) : (Circulant n {a,b}).Adj x y ↔
    (x-y = ↑a ∨ x-y = ↑b) ∨ (y-x = ↑a ∨ y-x = ↑b) := by
  change (x ≠ y ∧ _) ↔ _
  have av : ((a : Fin n)).val = a := Nat.mod_eq_of_lt ha.2
  have bv : ((b : Fin n)).val = b := Nat.mod_eq_of_lt hb.2
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,av,bv]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp only [sub_self,Fin.val_zero] at h
  omega

theorem distance_two_pair {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (a : ℕ) (pos : 0 < a) (room : 2*(a+2) < n) :
    Realizes (Circulant n {a,a+2}) (rep 2 n) := by
  have unit : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  let f (x : Fin n) := 2*x
  have fi : Function.Injective f := by
    intro x y h
    have modEq : 2*x.val ≡ 2*y.val [MOD n] := by
      have h' := congrArg Fin.val h
      simpa [f,Nat.ModEq,Fin.val_mul,show (2 : Fin n).val = 2 from Nat.mod_eq_of_lt (show 2 < n by omega)] using h'
    exact Fin.ext ((modEq.cancel_left_of_coprime unit.symm).eq_of_lt_of_lt x.isLt y.isLt)
  have mul (d u v : ℕ) (hd : 0 < d) (bd : 2*(d+1) < n)
      (uv : {u,v} = ({a,a+2} : Finset ℕ))
      (hu : 0 < u ∧ u < n) (hv : 0 < v ∧ v < n)
      (sign : (f (d : Fin n) = ↑u ∧ f ((d+1 : ℕ) : Fin n) = ↑v) ∨
        (f (d : Fin n) = -↑u ∧ f ((d+1 : ℕ) : Fin n) = -↑v)) :
      Realizes (Circulant n {a,a+2}) (rep 2 n) := by
    rw [← uv]
    have diff (x y : Fin n) : f x - f y = f (x-y) := (mul_sub ..).symm
    apply relabel (G := Circulant n {d,d+1}) _ (pairs d hd bd)
    refine { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), map_rel_iff' := ?_ }
    intro x y
    change (Circulant n {u,v}).Adj (f x) (f y) ↔ _
    rw [pair_adj hu hv,pair_adj (by omega) (by omega),diff,diff]
    rcases sign with ⟨ua,va⟩|⟨ua,va⟩
    · simp only [← ua,← va,fi.eq_iff]
    · have fd (x y : Fin n) (k b : ℕ) (eq : f (k : Fin n) = -↑b) :
          f (x-y) = ↑b ↔ y-x = ↑k := by
        rw [← fi.eq_iff (a := y-x) (b := (k : Fin n)),eq,← diff,← diff]
        rw [← neg_sub (f x) (f y), neg_inj]
      rw [fd _ _ _ _ ua,fd _ _ _ _ va,fd _ _ _ _ ua,fd _ _ _ _ va,or_comm]
  have cast (t : ℕ) : f (t : Fin n) = ((2*t : ℕ) : Fin n) := by
    apply Fin.ext
    simp [f,Fin.val_mul,Fin.val_natCast]
  obtain ⟨k,hk⟩ := odd
  by_cases even : a%2=0
  · apply mul (a/2) a (a+2) (by omega) (by omega) rfl (by omega) (by omega)
    left
    constructor <;> rw [cast] <;> congr 1 <;> omega
  · let d := (n-(a+2))/2
    have u : 2*d+(a+2) = n := by dsimp [d]; omega
    have v : 2*(d+1)+a = n := by omega
    apply mul d (a+2) a (by dsimp [d]; omega) (by omega) (Finset.pair_comm ..) (by omega) (by omega)
    right
    constructor
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,u,Fin.natCast_self]
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,v,Fin.natCast_self]

variable {n : ℕ} [NeZero n]

theorem squares_then_hams (odd : Odd n) (pairs : ConsecutivePairs n)
    (b q h : ℕ) (total : b+4*q+h = n/2) :
    Realizes (Circulant n (Finset.Icc (b+1) (n/2))) (rep (q*n) 4 + rep h n) := by
  obtain ⟨k,hk⟩ := odd
  have sq := square_blocks (n := n) b q (by omega)
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs total
  rw [← complement_interval _ (by omega)] at tail
  have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc (b+4*q+1) (n/2) =
      Finset.Icc (b+1) (n/2) := by ext; simp; omega
  have short : Short n (Finset.Icc (b+1) (n/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc (b+4*q+1) (n/2)) := by
    rw [Finset.disjoint_left]; intro j hj hj'
    have := Finset.mem_Icc.mp hj
    have := Finset.mem_Icc.mp hj'
    omega
  exact union ▸ join_jumps (union.symm ▸ short) disj sq tail

theorem squares_of_pairs (odd : Odd n) (pairs : ConsecutivePairs n)
    (w q h : ℕ) (hw : 4 ≤ w) (hh : 2 ≤ h) (total : w+4*q+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 q 0 h) := by
  by_cases gap : w=5 ∨ w=6
  · obtain ⟨k,hk⟩ := odd
    let U := Finset.Icc 1 (n/2)
    let A : Finset ℕ := {w,w+2}
    let B := Finset.Icc (w+2+1) (n/2)
    have sub : jumps w ⊆ U := by
      intro d hd
      simp only [jumps,if_pos gap,Finset.mem_insert,Finset.mem_Icc] at hd
      apply Finset.mem_Icc.mpr; omega
    have un : A ∪ B = U \ jumps w := by
      ext d
      simp only [A,B,U,jumps,if_pos gap,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,
        Finset.mem_singleton,Finset.mem_Icc]
      omega
    have sh : Short n (U \ jumps w) := by
      intro d hd
      have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
      omega
    have disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro d da db
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at da
      have := (Finset.mem_Icc.mp db).1
      omega
    have front := distance_two_pair ⟨k,hk⟩ pairs w (by omega) (by omega)
    have rest := squares_then_hams ⟨k,hk⟩ pairs (w+2) q (h-2) (by omega)
    have both := join_jumps (un.symm ▸ sh) disj front rest
    rw [un,show Circulant n (U \ jumps w) = (Circulant n (jumps w))ᶜ from available_graph ⟨k,hk⟩ _ sub] at both
    rw [show rep 2 n + (rep (q*n) 4 + rep (h-2) n) = rep (q*n) 4 + (rep 2 n + rep (h-2) n) by ac_rfl] at both
    simpa only [bulk,parts,Nat.zero_mul,rep,Multiset.replicate_zero,zero_add,add_zero,
      ← Multiset.replicate_add,show 2+(h-2)=h by omega] using both
  · rw [jumps,if_neg gap,← complement_interval w (by omega)]
    simpa only [bulk,parts,Nat.zero_mul,rep,Multiset.replicate_zero,zero_add,add_zero] using
      squares_then_hams odd pairs w q h total

end TwoHams
end

/- MixedRows -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleRow where
  a : ℕ
  b : ℕ
  c : ℕ

structure SquareRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure HamiltonRow where
  a : ℕ
  b : ℕ

def TriangleRow.labels (R : TriangleRow) := [R.a,R.b,R.c]
def SquareRow.labels (R : SquareRow) := [R.a,R.b,R.c,R.d]
def HamiltonRow.labels (R : HamiltonRow) := if R.b = 0 then [R.a] else [R.a,R.b]

def TriangleRow.valid (R : TriangleRow) (N : ℕ) := R.a+R.b=R.c ∨ R.a+R.b+R.c=N
def SquareRow.valid (R : SquareRow) := R.a+R.b=R.c+R.d
def HamiltonRow.valid (R : HamiltonRow) (N : ℕ) :=
  if R.b=0 then R.a.Coprime N else R.b=R.a+1 ∨ R.b=R.a+2 ∨ R.a.Coprime N ∧ R.b.Coprime N

instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by unfold TriangleRow.valid; infer_instance
instance SquareRow.decidableValid (R : SquareRow) : Decidable R.valid := by unfold SquareRow.valid; infer_instance
instance HamiltonRow.decidableValid (R : HamiltonRow) (N : ℕ) : Decidable (R.valid N) := by unfold HamiltonRow.valid; split <;> infer_instance

variable {n : ℕ} [NeZero n]

theorem TriangleRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (R : TriangleRow) (ok : R.valid N)
    (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep n 3) := by
  rcases R with ⟨a,b,c⟩
  simp [labels] at nd sh ⊢
  have sa := sh a (by simp)
  have sb := sh b (by simp)
  have sc := sh c (by simp)
  rcases ok with eq|eq
  · change a+b=c at eq
    subst c
    exact additive_triple sa.1 sb.1 nd.1.1 sc.2
  · change a+b+c=N at eq
    have sum : a+b+c=n := by omega
    have cycle := difference_triple sh nd.1.1 nd.2 nd.1.2 (0 : Fin n) a (a+b : ℕ) 0 a (a+b : ℕ)
      (by simp [stepEdge]) (by simp [stepEdge]) (by
        have h : ((a+b : ℕ) : Fin n)+(c : Fin n)=0 := by rw [← Nat.cast_add,sum,Fin.natCast_self]
        simp only [stepEdge,h])
    exact cycle

theorem SquareRow.realizes (R : SquareRow) (ok : R.valid) (nd : R.labels.Nodup)
    (sh : Short n R.labels.toFinset) : Realizes (Circulant n R.labels.toFinset) (rep n 4) := by
  rcases R with ⟨a,b,c,d⟩
  change a+b=c+d at ok
  simp [labels] at nd sh ⊢
  let S : Finset ℕ := {a,b,c,d}
  let G := Circulant n S
  let u : Fin n := ↑a
  let v : Fin n := ↑(a+b)
  let w : Fin n := ↑c
  have ea : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eb : s(u,v) = stepEdge u b := by simp [u,v,stepEdge]
  have ec : s(w,(0 : Fin n)) = stepEdge 0 c := by simp [w,stepEdge]
  have ed : s(v,w) = stepEdge w d := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    change s(w,((a+b : ℕ) : Fin n)) = s(w,((c : Fin n)+(d : Fin n)))
    rw [← Nat.cast_add,ok]
  have adj (x y p : Fin n) (k : ℕ) (hk : k ∈ S) (e : s(x,y) = stepEdge p k) : G.Adj x y :=
    (circulant_edge_iff sh s(x,y)).mpr ⟨k,hk,p,e⟩
  let path : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (by simp [S]) ea) (.cons (adj _ _ _ _ (by simp [S]) eb)
      (.cons (adj _ _ _ _ (by simp [S]) ed) (.cons (adj _ _ _ _ (by simp [S]) ec) .nil)))
  have cyc : path.IsCycle := by
    have ha := sh a (by simp)
    have hb := sh b (by simp)
    have hc := sh c (by simp)
    have hd := sh d (by simp)
    have va : u.val=a := Nat.mod_eq_of_lt (show a<n by omega)
    have vb : v.val=a+b := Nat.mod_eq_of_lt (show a+b<n by omega)
    have vc : w.val=c := Nat.mod_eq_of_lt (show c<n by omega)
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    simp [path,Fin.ext_iff,va,vb,vc]
    omega
  let cycle : Cycle G := ⟨_,path,cyc⟩
  let origin (k : ℕ) : Fin n := if k=b then u else if k=d then w else 0
  apply develop sh cycle origin
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,ea,eb,ec,ed,Finset.mem_insert,Finset.mem_singleton]
  simp only [origin]
  grind

theorem HamiltonRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (odd : Odd n) (pairs : ConsecutivePairs n)
    (R : HamiltonRow) (ok : R.valid N) (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep R.labels.length n) := by
  rcases R with ⟨a,b⟩
  have unit (x : ℕ) (h : x.Coprime N) : x.Coprime n := by
    rcases order with rfl|rfl
    · simpa using (show x=1 by simpa using h) ▸ Nat.coprime_one_left n
    · exact h
  by_cases z : b=0
  · simp [valid,z] at ok
    simp [labels,z,rep] at sh ⊢
    exact single_ham (sh a (by simp)) (unit a ok)
  · simp [valid,labels,z] at ok sh nd ⊢
    rcases ok with eq|eq|⟨ha,hb⟩
    · subst b
      exact pairs a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact distance_two_pair odd pairs a (sh a (by simp)).1 (sh (a+2) (by simp)).2
    · have both := coprime_hams {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

end TwoHams
end

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem closed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = stepEdge (o i) (d i)) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := Circulant n S
  have sh : Short n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (circulant_edge_iff sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : stepEdge (o i) (d i) = stepEdge (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (step_unique (short i) (short (i+1)) he).2
    exact (by decide : ∀ j : Fin 5, j ≠ j+1) i bad
  let p : G.Walk (x 0) (x 0) :=
    .cons (adj 0) (.cons (adj 1) (.cons (adj 2) (.cons (adj 3) (.cons (adj 4) .nil))))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have h01 := one 0
    have h12 := one 1
    have h23 := one 2
    have h34 := one 3
    have h40 := one 4
    have h02 := two 0
    have h13 := two 1
    have h24 := two 2
    have h30 := two 3
    have h41 := two 4
    change x 4 ≠ x 0 at h40
    change x 3 ≠ x 0 at h30
    change x 4 ≠ x 1 at h41
    constructor
    · change [x 1,x 2,x 3,x 4,x 0].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil]
      grind
    · exact (by decide : 3 ≤ 5)
  let c : Cycle G := ⟨_,p,hc⟩
  let start := fun k => o (Function.invFun d k)
  apply develop sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = stepEdge (start k) k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨d i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by
        simpa only [start, Function.leftInverse_invFun di i] using hi.trans (step i)⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i,by simpa only [start,Function.leftInverse_invFun di i, step] using he⟩
  rw [← src]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

theorem signed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply closed_quintuple d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]

end TwoHams
end

/- PentagonPlans -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure PentagonRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace PentagonRow

def labels (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def balanced (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.balanced := inferInstanceAs (Decidable (_ = _))

theorem realizes {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.balanced)
    (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.labels := by fin_cases i <;> simp [d,labels]
  have distinct : Function.Injective d := by
    simp [labels] at nd
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let positive : Fin 5 → Bool := ![true,true,true,false,false]
  let v (i : Fin 5) : Fin n := if positive i then ↑(d i) else -↑(d i)
  have bal := congrArg (fun t : ℕ => (t : Fin n)) ok
  change ((P.a+P.b+P.c : ℕ) : Fin n) = ((P.d+P.e : ℕ) : Fin n) at bal
  push_cast at bal
  have sum : v 0+v 1+v 2+v 3+v 4 = 0 := by
    change (P.a : Fin n)+P.b+P.c+-P.d+-P.e = 0
    rw [bal]; abel
  have S : Finset.univ.image d = P.labels.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ signed_quintuple d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem pentagon_rows {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.balanced) (nd : (L.flatMap PentagonRow.labels).Nodup)
    (sh : Short n (L.flatMap PentagonRow.labels).toFinset) :
    Realizes (Circulant n (L.flatMap PentagonRow.labels).toFinset) (rep (L.length*n) 5) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.realizes (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.labels.toFinset (L.flatMap PentagonRow.labels).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,rep,Multiset.replicate_add]
    exact join_jumps sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ jumps w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

theorem PentagonPlan.realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (P : PentagonPlan) (w r h : ℕ) (ok : P.Valid w r) (hw : 4 ≤ w) (hh : 2 ≤ h)
    (total : w+5*r+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  let H := Finset.Icc (B+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have frontUnion : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have bounded (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ B := by
    unfold jumps at hd
    dsimp [B]
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := fun {d} hd => by
    have := bounded d hd
    dsimp [B] at this
    apply Finset.mem_Icc.mpr; omega
  have union : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have b := bounded d hd
      simp [hd]; omega
    · dsimp [B]
      simp [hd]; omega
  have short : Short n (U \ jumps w) := by
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  have shA : Short n A := fun d hd => short d (union ▸ Finset.mem_union_left H hd)
  have shQD : Short n (Q ∪ D) := frontUnion.symm ▸ shA
  have dq : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro d hd dd
    have h := (List.nodup_append.mp nd).2.2
    apply h _ (List.mem_toFinset.mp hd) d _ rfl
    simpa [D] using dd
  have front := pentagon_rows P.rows balanced (List.nodup_append.mp nd).1
    (fun d hd => shQD d (Finset.mem_union_left D hd))
  have su := shQD P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := shQD P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have pair : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa only [D,eq] using pairs P.u su.1 (by omega : 2*(P.u+1)<n)
    · simpa only [D,eq] using distance_two_pair ⟨k,hk⟩ pairs P.u su.1 (by omega : 2*(P.u+2)<n)
  have packed := join_jumps shQD dq front pair
  rw [frontUnion,len] at packed
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs (w:=B) (h:=h-2) (by dsimp [B]; omega)
  rw [← complement_interval _ (by dsimp [B]; omega)] at tail
  have disj : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro d da dh
    have a := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp da).1).2
    have b := (Finset.mem_Icc.mp dh).1
    omega
  have full := join_jumps (union.symm ▸ short) disj packed tail
  rw [union,available_graph ⟨k,hk⟩ _ sub] at full
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_assoc,
    ← Multiset.replicate_add,show 2+(h-2)=h by omega] using full

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

end TwoHams
end

/- LangfordTriangles -/
section
namespace TwoHams

def TriangleBlock (d m : ℕ) : Prop := ∃ L : List TriangleRow,
  L.length = m ∧ (∀ P ∈ L, P.a+P.b=P.c) ∧ (L.flatMap TriangleRow.labels).Nodup ∧
    (L.flatMap TriangleRow.labels).toFinset = Finset.Icc (d+1) (d+3*m)

theorem LangfordBands.triangleBlock {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands (d+1) m b) :
    TriangleBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : TriangleRow :=
    let z := (b i.1).diff i.2
    ⟨z,d+m+(b i.1).lo i.2,d+m+(b i.1).hi i.2⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.a+P.b=P.c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [row,PairBand.diff] at *
    omega
  have nd : (L.flatMap TriangleRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp [TriangleRow.labels,row]; omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List TriangleRow) : (A.flatMap TriangleRow.labels).length = 3*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [TriangleRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

theorem odd_langford_triangles {d m : ℕ} (hd : 4 ≤ d+1) (room : 2*(d+1)-1 ≤ m)
    (cong : m%4 = (2*(d+1)-1)%4) : TriangleBlock d m := by
  obtain ⟨b,cert⟩ := odd_langford_bands hd room cong
  exact cert.triangleBlock

end TwoHams
end

/- MixedPlans -/
section
open SimpleGraph

namespace TwoHams

private theorem assemble_rows {n : ℕ} [NeZero n] {α : Type} (lab : α → List ℕ)
    (weight : α → ℕ) (k : ℕ) (L : List α)
    (one : ∀ a ∈ L, (lab a).Nodup → Short n (lab a).toFinset →
      Realizes (Circulant n (lab a).toFinset) (rep (weight a) k))
    (nd : (L.flatMap lab).Nodup) (sh : Short n (L.flatMap lab).toFinset) :
    Realizes (Circulant n (L.flatMap lab).toFinset) (rep (L.map weight).sum k) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons a L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append'] at nd
    have front := one a List.mem_cons_self nd.1 (fun x hx => sh _ (Finset.mem_union_left _ hx))
    have rest := ih (fun b h => one b (List.mem_cons_of_mem _ h)) nd.2.1
      (fun x hx => sh _ (Finset.mem_union_right _ hx))
    have disjoint : Disjoint (lab a).toFinset (L.flatMap lab).toFinset :=
      Finset.disjoint_left.mpr fun _ h h' => nd.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
    simpa only [List.map_cons,List.sum_cons,rep,Multiset.replicate_add] using join_jumps sh disjoint front rest

structure MixedPlan where
  triangles : List TriangleRow
  squares : List SquareRow
  hams : List HamiltonRow

def MixedPlan.labels (P : MixedPlan) :=
  P.triangles.flatMap TriangleRow.labels ++
    (P.squares.flatMap SquareRow.labels ++ P.hams.flatMap HamiltonRow.labels)

def MixedPlan.Valid (P : MixedPlan) (N w t q h : ℕ) :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum = h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    P.labels.Nodup ∧ P.labels.toFinset = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w

instance MixedPlan.decidableValid (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.Valid N w t q h) := by
  unfold MixedPlan.Valid
  infer_instance

private theorem sum_const {α : Type} (L : List α) (n : ℕ) :
    (L.map fun _ => n).sum = L.length*n := by induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem MixedPlan.prefix_graph {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    {N w t q h : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q h)
    (room : 2*(w+3*t+4*q+h)<n) :
    Realizes (Circulant n (Finset.Icc 1 (w+3*t+4*q+h) \ jumps w)) (bulk n t q 0 h) := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := ok
  let A := (P.triangles.flatMap TriangleRow.labels).toFinset
  let B := (P.squares.flatMap SquareRow.labels).toFinset
  let C := (P.hams.flatMap HamiltonRow.labels).toFinset
  have un : A ∪ (B ∪ C) = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w := by
    simpa [labels,A,B,C] using cov
  have sh : Short n (A ∪ (B ∪ C)) := by
    rw [un]
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  simp only [labels,List.nodup_append'] at nd
  have sa : Short n A := fun d hd => sh _ (Finset.mem_union_left _ hd)
  have sbc : Short n (B ∪ C) := fun d hd => sh _ (Finset.mem_union_right _ hd)
  have da : Disjoint A (B ∪ C) := by
    apply Finset.disjoint_left.mpr
    intro d hd h
    apply nd.2.2 (List.mem_toFinset.mp hd)
    simpa only [List.mem_append,Finset.mem_union,B,C,List.mem_toFinset] using h
  have db : Disjoint B C := Finset.disjoint_left.mpr fun _ h h' =>
    nd.2.1.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  have tri := assemble_rows TriangleRow.labels (fun _ => n) 3 P.triangles
    (fun a ha => a.realizes order (tv a ha)) nd.1 sa
  have sq := assemble_rows SquareRow.labels (fun _ => n) 4 P.squares
    (fun a ha => a.realizes (qv a ha)) nd.2.1.1 (fun d hd => sbc _ (Finset.mem_union_left _ hd))
  have ham := assemble_rows HamiltonRow.labels (fun a => a.labels.length) n P.hams
    (fun a ha => a.realizes order odd pairs (hv a ha)) nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := join_jumps sh da tri (join_jumps sbc db sq ham)
  rw [un,nh,sum_const,sum_const,nt,nq] at all
  simpa [bulk,parts,rep,add_assoc] using all

theorem MixedPlan.complete {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    {N w t q h q₀ h₀ : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (dq : q₀ ≤ q) (dh : h₀ ≤ h) (total : w+3*t+4*q+h = n/2) (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  let b := w+3*t+4*q₀+h₀
  obtain ⟨z,hz⟩ := odd
  have base := P.prefix_graph ⟨z,hz⟩ pairs order ok (by omega)
  have rest := squares_then_hams ⟨z,hz⟩ pairs b (q-q₀) (h-h₀) (by dsimp [b]; omega)
  let A := Finset.Icc 1 b \ jumps w
  let H := Finset.Icc (b+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have bound (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ b := by
    unfold jumps at hd; dsimp [b]; split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := by intro d hd; have := bound d hd; apply Finset.mem_Icc.mpr; dsimp [b] at this; omega
  have un : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have := bound d hd
      simp [hd]; omega
    · dsimp [b]; simp [hd]; omega
  have sh : Short n (U \ jumps w) := by intro d hd; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1; omega
  have dis : Disjoint A H := by
    rw [Finset.disjoint_left]; intro j ja jh
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ja).1).2
    have := (Finset.mem_Icc.mp jh).1
    omega
  have full := join_jumps (un.symm ▸ sh) dis base rest
  rw [un,available_graph ⟨z,hz⟩ _ sub] at full
  simp only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,add_zero] at full ⊢
  rw [show q*n=q₀*n+(q-q₀)*n by rw [← Nat.add_mul]; congr 1; omega,
    show h=h₀+(h-h₀) by omega,Multiset.replicate_add,Multiset.replicate_add]
  convert full using 1; ac_rfl

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- MixedExtend -/
section
namespace TwoHams

def MixedPlan.check (P : MixedPlan) (N w t q h : ℕ) : Prop :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum=h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    sameLabels P.labels (availableLabels w (w+3*t+4*q+h))

instance MixedPlan.decidableCheck (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.check N w t q h) := by unfold MixedPlan.check; infer_instance

theorem MixedPlan.valid_of_check {P : MixedPlan} {N w t q h : ℕ} (test : P.check N w t q h) :
    P.Valid N w t q h := by
  obtain ⟨nt,nq,nh,tv,qv,hv,sorted⟩ := test
  obtain ⟨nd,eq⟩ := verified_labels sorted
  exact ⟨nt,nq,nh,tv,qv,hv,nd,eq⟩

theorem MixedPlan.with_triangle_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2)
    (block : TriangleBlock (w+3*s+2) m) : ∃ Q : MixedPlan, Q.Valid 0 w (s+m) 0 2 := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := old
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : MixedPlan := { P with triangles := L ++ P.triangles }
  have labels : Q.labels = L.flatMap TriangleRow.labels ++ P.labels := by
    simp [Q,MixedPlan.labels,List.append_assoc]
  have oldB (x : ℕ) (hx : x ∈ P.labels) : x ≤ w+3*s+2 := by
    have t := List.mem_toFinset.mpr hx
    rw [cov] at t
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp t).1).2
    omega
  have newB (x : ℕ) (hx : x ∈ L.flatMap TriangleRow.labels) : w+3*s+2 < x := by
    have t := List.mem_toFinset.mpr hx
    rw [cover] at t
    exact (Finset.mem_Icc.mp t).1
  refine ⟨Q,?_,nq,nh,?_,qv,hv,?_,?_⟩
  · simp [Q,nt,ll,Nat.add_comm]
  · intro r hr
    rcases List.mem_append.mp hr with rL|rP
    · exact Or.inl (balanced r rL)
    · exact tv r rP
  · rw [labels,List.nodup_append']
    exact ⟨fresh,nd,fun x hx h' => (Nat.not_lt.mpr (oldB x h')) (newB x hx)⟩
  · rw [labels,List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

end TwoHams
end

namespace TwoHams

def Exceptional (n w t h : ℕ) : Prop :=
  w = 7 ∧ h = 2 ∧ ((n = 25 ∧ t = 1) ∨ (n = 31 ∧ t = 2))

end TwoHams

/- MixedSmallCases -/
section
open SimpleGraph
namespace TwoHams.MixedSmall

private theorem from_certificate {n N w t q h a b : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (cert : ∃ P : MixedPlan, P.Valid N w t a b) (order : N=0 ∨ N=n)
    (qa : a ≤ q) (hb : b ≤ h) (total : w+3*t+4*q+h=n/2) (room : w+1 ≤ w+3*t+4*a+b) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  obtain ⟨P,ok⟩ := cert
  exact P.complete odd pairs order ok qa hb total room

private theorem c7_1_2_2_0 : ∃ P : MixedPlan, P.Valid 0 7 1 2 2 := by
  refine ⟨⟨[⟨8,12,20⟩],
      [⟨9,19,10,18⟩, ⟨11,17,13,15⟩],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_8_0 : ∃ P : MixedPlan, P.Valid 0 7 1 0 8 := by
  refine ⟨⟨[⟨8,9,17⟩],
      [],
      [⟨10,11⟩, ⟨12,13⟩, ⟨14,15⟩, ⟨16,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_3_27 : ∃ P : MixedPlan, P.Valid 27 7 1 0 3 := by
  refine ⟨⟨[⟨8,9,10⟩],
      [],
      [⟨11,12⟩, ⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_4_29 : ∃ P : MixedPlan, P.Valid 29 7 1 0 4 := by
  refine ⟨⟨[⟨8,9,12⟩],
      [],
      [⟨10,11⟩, ⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_5_31 : ∃ P : MixedPlan, P.Valid 31 7 1 0 5 := by
  refine ⟨⟨[⟨8,9,14⟩],
      [],
      [⟨10,11⟩, ⟨12,13⟩, ⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_6_33 : ∃ P : MixedPlan, P.Valid 33 7 1 0 6 := by
  refine ⟨⟨[⟨8,9,16⟩],
      [],
      [⟨10,11⟩, ⟨12,13⟩, ⟨14,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_7_35 : ∃ P : MixedPlan, P.Valid 35 7 1 0 7 := by
  refine ⟨⟨[⟨8,9,17⟩],
      [],
      [⟨10,11⟩, ⟨12,13⟩, ⟨14,15⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_4_0 : ∃ P : MixedPlan, P.Valid 0 7 1 1 4 := by
  refine ⟨⟨[⟨8,9,17⟩],
      [⟨10,13,11,12⟩],
      [⟨14,15⟩, ⟨16,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_2_33 : ∃ P : MixedPlan, P.Valid 33 7 1 1 2 := by
  refine ⟨⟨[⟨8,9,16⟩],
      [⟨10,13,11,12⟩],
      [⟨14,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_3_35 : ∃ P : MixedPlan, P.Valid 35 7 1 1 3 := by
  refine ⟨⟨[⟨8,9,17⟩],
      [⟨10,13,11,12⟩],
      [⟨14,15⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_2_2_0 : ∃ P : MixedPlan, P.Valid 0 7 2 2 2 := by
  refine ⟨⟨[⟨8,15,23⟩, ⟨9,13,22⟩],
      [⟨10,21,11,20⟩, ⟨12,19,14,17⟩],
      [⟨16,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_8_0 : ∃ P : MixedPlan, P.Valid 0 7 2 0 8 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩],
      [],
      [⟨12,13⟩, ⟨14,15⟩, ⟨16,18⟩, ⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_3_33 : ∃ P : MixedPlan, P.Valid 33 7 2 0 3 := by
  refine ⟨⟨[⟨8,9,16⟩, ⟨10,11,12⟩],
      [],
      [⟨13,15⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_4_35 : ∃ P : MixedPlan, P.Valid 35 7 2 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,14⟩],
      [],
      [⟨12,13⟩, ⟨15,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_5_37 : ∃ P : MixedPlan, P.Valid 37 7 2 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,16⟩],
      [],
      [⟨12,13⟩, ⟨14,15⟩, ⟨18,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_6_39 : ∃ P : MixedPlan, P.Valid 39 7 2 0 6 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,18⟩],
      [],
      [⟨12,13⟩, ⟨14,15⟩, ⟨16,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_7_41 : ∃ P : MixedPlan, P.Valid 41 7 2 0 7 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,20⟩],
      [],
      [⟨12,13⟩, ⟨14,15⟩, ⟨16,18⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_4_0 : ∃ P : MixedPlan, P.Valid 0 7 2 1 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩],
      [⟨12,15,13,14⟩],
      [⟨16,18⟩, ⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_2_39 : ∃ P : MixedPlan, P.Valid 39 7 2 1 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,18⟩],
      [⟨12,15,13,14⟩],
      [⟨16,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_3_41 : ∃ P : MixedPlan, P.Valid 41 7 2 1 3 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,20⟩],
      [⟨12,15,13,14⟩],
      [⟨16,18⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 3 1 2 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [⟨14,17,15,16⟩],
      [⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 3 0 6 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [],
      [⟨14,16⟩, ⟨15,17⟩, ⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_2_37 : ∃ P : MixedPlan, P.Valid 37 7 3 0 2 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,13,15⟩, ⟨11,12,14⟩],
      [],
      [⟨16,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_3_39 : ∃ P : MixedPlan, P.Valid 39 7 3 0 3 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,18⟩, ⟨12,13,14⟩],
      [],
      [⟨15,16⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_4_41 : ∃ P : MixedPlan, P.Valid 41 7 3 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,20⟩, ⟨12,13,16⟩],
      [],
      [⟨14,15⟩, ⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_5_43 : ∃ P : MixedPlan, P.Valid 43 7 3 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,18⟩],
      [],
      [⟨14,15⟩, ⟨16,19⟩, ⟨20,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 4 1 2 := by
  refine ⟨⟨[⟨8,17,25⟩, ⟨9,13,22⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [⟨15,19,16,18⟩],
      [⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 4 0 6 := by
  refine ⟨⟨[⟨8,17,25⟩, ⟨9,13,22⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [],
      [⟨15,16⟩, ⟨18,19⟩, ⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_2_43 : ∃ P : MixedPlan, P.Valid 43 7 4 0 2 := by
  refine ⟨⟨[⟨8,13,21⟩, ⟨9,11,20⟩, ⟨10,14,19⟩, ⟨12,15,16⟩],
      [],
      [⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_3_45 : ∃ P : MixedPlan, P.Valid 45 7 4 0 3 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,20⟩, ⟨14,15,16⟩],
      [],
      [⟨18,19⟩, ⟨22,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_4_47 : ∃ P : MixedPlan, P.Valid 47 7 4 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,22⟩, ⟨14,15,18⟩],
      [],
      [⟨16,19⟩, ⟨20,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_5_49 : ∃ P : MixedPlan, P.Valid 49 7 4 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,24⟩, ⟨14,15,20⟩],
      [],
      [⟨16,18⟩, ⟨19,22⟩, ⟨23,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 5 1 2 := by
  refine ⟨⟨[⟨8,20,28⟩, ⟨9,18,27⟩, ⟨10,14,24⟩, ⟨11,15,26⟩, ⟨12,13,25⟩],
      [⟨16,23,17,22⟩],
      [⟨19,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 5 0 6 := by
  refine ⟨⟨[⟨8,20,28⟩, ⟨9,18,27⟩, ⟨10,14,24⟩, ⟨11,15,26⟩, ⟨12,13,25⟩],
      [],
      [⟨16,17⟩, ⟨19,21⟩, ⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_2_49 : ∃ P : MixedPlan, P.Valid 49 7 5 0 2 := by
  refine ⟨⟨[⟨8,16,24⟩, ⟨9,14,23⟩, ⟨10,12,22⟩, ⟨11,18,20⟩, ⟨13,15,21⟩],
      [],
      [⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_3_51 : ∃ P : MixedPlan, P.Valid 51 7 5 0 3 := by
  refine ⟨⟨[⟨8,17,25⟩, ⟨9,15,24⟩, ⟨10,18,23⟩, ⟨12,19,20⟩, ⟨14,16,21⟩],
      [],
      [⟨11,13⟩, ⟨22,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_4_53 : ∃ P : MixedPlan, P.Valid 53 7 5 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,25⟩, ⟨14,15,24⟩, ⟨16,18,19⟩],
      [],
      [⟨20,22⟩, ⟨23,26⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_5_55 : ∃ P : MixedPlan, P.Valid 55 7 5 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,25⟩, ⟨14,15,26⟩, ⟨16,19,20⟩],
      [],
      [⟨18,23⟩, ⟨22,24⟩, ⟨27,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 6 1 2 := by
  refine ⟨⟨[⟨8,23,31⟩, ⟨9,21,30⟩, ⟨10,19,29⟩, ⟨11,15,26⟩, ⟨12,16,28⟩, ⟨13,14,27⟩],
      [⟨17,25,18,24⟩],
      [⟨20,22⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 6 0 6 := by
  refine ⟨⟨[⟨8,23,31⟩, ⟨9,21,30⟩, ⟨10,19,29⟩, ⟨11,15,26⟩, ⟨12,16,28⟩, ⟨13,14,27⟩],
      [],
      [⟨17,18⟩, ⟨20,22⟩, ⟨24,25⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_2_55 : ∃ P : MixedPlan, P.Valid 55 7 6 0 2 := by
  refine ⟨⟨[⟨8,19,27⟩, ⟨9,17,26⟩, ⟨10,15,25⟩, ⟨11,20,24⟩, ⟨12,21,22⟩, ⟨14,18,23⟩],
      [],
      [⟨13,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_3_57 : ∃ P : MixedPlan, P.Valid 57 7 6 0 3 := by
  refine ⟨⟨[⟨8,20,28⟩, ⟨9,18,27⟩, ⟨10,16,26⟩, ⟨11,14,25⟩, ⟨12,21,24⟩, ⟨15,19,23⟩],
      [],
      [⟨13,22⟩, ⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_4_59 : ∃ P : MixedPlan, P.Valid 59 7 6 0 4 := by
  refine ⟨⟨[⟨8,21,29⟩, ⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,15,26⟩, ⟨12,13,25⟩, ⟨16,20,23⟩],
      [],
      [⟨14,24⟩, ⟨18,22⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_5_61 : ∃ P : MixedPlan, P.Valid 61 7 6 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,25⟩, ⟨14,15,29⟩, ⟨16,18,27⟩, ⟨19,20,22⟩],
      [],
      [⟨23,24⟩, ⟨26,28⟩, ⟨30,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 7 1 2 := by
  refine ⟨⟨[⟨8,26,34⟩, ⟨9,24,33⟩, ⟨10,22,32⟩, ⟨11,20,31⟩, ⟨12,16,28⟩, ⟨13,17,30⟩, ⟨14,15,29⟩],
      [⟨21,27,23,25⟩],
      [⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 7 0 4 := by
  refine ⟨⟨[⟨8,19,27⟩, ⟨9,17,26⟩, ⟨10,21,31⟩, ⟨11,18,29⟩, ⟨12,20,32⟩, ⟨13,15,28⟩, ⟨14,16,30⟩],
      [],
      [⟨22,24⟩, ⟨23,25⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_2_61 : ∃ P : MixedPlan, P.Valid 61 7 7 0 2 := by
  refine ⟨⟨[⟨8,22,30⟩, ⟨9,20,29⟩, ⟨10,18,28⟩, ⟨11,23,27⟩, ⟨12,14,26⟩, ⟨16,21,24⟩, ⟨17,19,25⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_3_63 : ∃ P : MixedPlan, P.Valid 63 7 7 0 3 := by
  refine ⟨⟨[⟨8,23,31⟩, ⟨9,21,30⟩, ⟨10,19,29⟩, ⟨11,17,28⟩, ⟨12,15,27⟩, ⟨13,24,26⟩, ⟨18,20,25⟩],
      [],
      [⟨14,16⟩, ⟨22,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 8 1 2 := by
  refine ⟨⟨[⟨8,29,37⟩, ⟨9,27,36⟩, ⟨10,25,35⟩, ⟨11,23,34⟩, ⟨12,21,33⟩, ⟨13,17,30⟩, ⟨14,18,32⟩, ⟨15,16,31⟩],
      [⟨22,28,24,26⟩],
      [⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 8 0 4 := by
  refine ⟨⟨[⟨8,24,32⟩, ⟨9,25,34⟩, ⟨10,21,31⟩, ⟨11,19,30⟩, ⟨12,16,28⟩, ⟨13,20,33⟩, ⟨14,15,29⟩, ⟨17,18,35⟩],
      [],
      [⟨22,23⟩, ⟨26,27⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_2_67 : ∃ P : MixedPlan, P.Valid 67 7 8 0 2 := by
  refine ⟨⟨[⟨8,25,33⟩, ⟨9,23,32⟩, ⟨10,21,31⟩, ⟨11,19,30⟩, ⟨12,14,26⟩, ⟨13,16,29⟩, ⟨15,24,28⟩, ⟨18,22,27⟩],
      [],
      [⟨17,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_3_69 : ∃ P : MixedPlan, P.Valid 69 7 8 0 3 := by
  refine ⟨⟨[⟨8,26,34⟩, ⟨9,24,33⟩, ⟨10,22,32⟩, ⟨11,20,31⟩, ⟨12,18,30⟩, ⟨13,16,29⟩, ⟨14,27,28⟩, ⟨21,23,25⟩],
      [],
      [⟨15,17⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 9 1 2 := by
  refine ⟨⟨[⟨8,32,40⟩, ⟨9,30,39⟩, ⟨10,28,38⟩, ⟨11,26,37⟩, ⟨12,24,36⟩, ⟨13,18,31⟩, ⟨14,21,35⟩, ⟨15,19,34⟩, ⟨16,17,33⟩],
      [⟨20,25,22,23⟩],
      [⟨27,29⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 9 0 4 := by
  refine ⟨⟨[⟨8,30,38⟩, ⟨9,27,36⟩, ⟨10,21,31⟩, ⟨11,18,29⟩, ⟨12,20,32⟩, ⟨13,22,35⟩, ⟨14,23,37⟩, ⟨15,19,34⟩, ⟨16,17,33⟩],
      [],
      [⟨24,25⟩, ⟨26,28⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_2_73 : ∃ P : MixedPlan, P.Valid 73 7 9 0 2 := by
  refine ⟨⟨[⟨8,28,36⟩, ⟨9,26,35⟩, ⟨10,24,34⟩, ⟨11,22,33⟩, ⟨12,20,32⟩, ⟨13,14,27⟩, ⟨15,16,31⟩, ⟨18,25,30⟩, ⟨21,23,29⟩],
      [],
      [⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_3_75 : ∃ P : MixedPlan, P.Valid 75 7 9 0 3 := by
  refine ⟨⟨[⟨8,29,37⟩, ⟨9,27,36⟩, ⟨10,25,35⟩, ⟨11,23,34⟩, ⟨12,21,33⟩, ⟨13,15,28⟩, ⟨14,18,32⟩, ⟨19,26,30⟩, ⟨20,24,31⟩],
      [],
      [⟨17,22⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 10 1 2 := by
  refine ⟨⟨[⟨8,35,43⟩, ⟨9,33,42⟩, ⟨10,31,41⟩, ⟨11,29,40⟩, ⟨12,27,39⟩, ⟨13,21,34⟩, ⟨14,24,38⟩, ⟨15,17,32⟩, ⟨16,20,36⟩, ⟨18,19,37⟩],
      [⟨22,26,23,25⟩],
      [⟨28,30⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 10 0 4 := by
  refine ⟨⟨[⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,26,36⟩, ⟨11,21,32⟩, ⟨12,23,35⟩, ⟨13,24,37⟩, ⟨14,16,30⟩, ⟨15,19,34⟩, ⟨17,22,39⟩, ⟨18,20,38⟩],
      [],
      [⟨25,27⟩, ⟨28,29⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_2_79 : ∃ P : MixedPlan, P.Valid 79 7 10 0 2 := by
  refine ⟨⟨[⟨8,19,27⟩, ⟨9,26,35⟩, ⟨10,21,31⟩, ⟨11,18,29⟩, ⟨12,24,36⟩, ⟨13,25,38⟩, ⟨14,28,37⟩, ⟨15,17,32⟩, ⟨16,30,33⟩, ⟨22,23,34⟩],
      [],
      [⟨20,39⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_3_81 : ∃ P : MixedPlan, P.Valid 81 7 10 0 3 := by
  refine ⟨⟨[⟨8,17,25⟩, ⟨9,15,24⟩, ⟨10,28,38⟩, ⟨11,26,37⟩, ⟨12,27,39⟩, ⟨13,33,35⟩, ⟨14,22,36⟩, ⟨16,18,34⟩, ⟨19,30,32⟩, ⟨21,29,31⟩],
      [],
      [⟨20,40⟩, ⟨23,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short7_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 1 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 2 ≤ q
  · exact from_certificate odd pairs c7_1_2_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
  · by_cases tails : 8 ≤ h
    · exact from_certificate odd pairs c7_1_0_8_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
    rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (exc ⟨rfl,by omega,by obtain ⟨z,hz⟩ := odd; omega⟩).elim
    · exact from_certificate odd pairs c7_1_0_3_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_0_4_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_0_5_31 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_0_6_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_0_7_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · by_cases tails : 4 ≤ h
    · exact from_certificate odd pairs c7_1_1_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
    rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
    · exact from_certificate odd pairs c7_1_1_2_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_1_3_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 2 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 2 ≤ q
  · exact from_certificate odd pairs c7_2_2_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
  · by_cases tails : 8 ≤ h
    · exact from_certificate odd pairs c7_2_0_8_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
    rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (exc ⟨rfl,by omega,by obtain ⟨z,hz⟩ := odd; omega⟩).elim
    · exact from_certificate odd pairs c7_2_0_3_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_0_4_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_0_5_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_0_6_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_0_7_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · by_cases tails : 4 ≤ h
    · exact from_certificate odd pairs c7_2_1_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
    rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
    · exact from_certificate odd pairs c7_2_1_2_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_1_3_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 3 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c7_3_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c7_3_0_2_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_3_0_3_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_3_0_4_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_3_0_5_43 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 4 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c7_4_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c7_4_0_2_43 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_4_0_3_45 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_4_0_4_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_4_0_5_49 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_5 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*5+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 5 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 5 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_5_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c7_5_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c7_5_0_2_49 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_5_0_3_51 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_5_0_4_53 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_5_0_5_55 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_6 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*6+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 6 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 6 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_6_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c7_6_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c7_6_0_2_55 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_6_0_3_57 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_6_0_4_59 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_6_0_5_61 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_7 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*7+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 7 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 7≠1 ∧ 7≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 7 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_7_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c7_7_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c7_7_0_2_61 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_7_0_3_63 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_8 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*8+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 8 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 8≠1 ∧ 8≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 8 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_8_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c7_8_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c7_8_0_2_67 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_8_0_3_69 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_9 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*9+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 9 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 9≠1 ∧ 9≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 9 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_9_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c7_9_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c7_9_0_2_73 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_9_0_3_75 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_10 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*10+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 10 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 10≠1 ∧ 10≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 10 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_10_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c7_10_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c7_10_0_2_79 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_10_0_3_81 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

theorem realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w t q h : ℕ) (hw : 7 ≤ w) (up : w ≤ 7) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ Exceptional n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact short7_1 odd pairs q h hh total exc extra
    · exact short7_2 odd pairs q h hh total exc extra
    · exact short7_3 odd pairs q h hh total exc extra
    · exact short7_4 odd pairs q h hh total exc extra
    · exact short7_5 odd pairs q h hh total exc extra
    · exact short7_6 odd pairs q h hh total exc extra
    · exact short7_7 odd pairs q h hh total exc extra
    · exact short7_8 odd pairs q h hh total exc extra
    · exact short7_9 odd pairs q h hh total exc extra
    · exact short7_10 odd pairs q h hh total exc extra

end TwoHams.MixedSmall
end

/- MixedSchedule -/
section
namespace TwoHams.MixedTable

def seed (w t : ℕ) :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then 0 else a+1+(v+3-a%4)%4

def grows (w t : ℕ) :=
  let s := seed w t
  s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s

def Base (w t : ℕ) := ∃ P : MixedPlan, P.Valid 0 w t 0 2

theorem extend_to_all {w : ℕ} (lookup : ∀ t, 4 ≤ w → w ≤ 8 → (t=0 ∨ 2*w-4<t) → ¬ grows w t → Base w t)
    {t : ℕ} (hw : 4 ≤ w) (up : w ≤ 8) (ht : t=0 ∨ 2*w-4<t) : Base w t := by
  by_cases large : grows w t
  · let s := seed w t
    have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := large
    have span : s=0 ∨ 2*w-4<s := by dsimp [s,seed]; split_ifs <;> omega
    have le : s ≤ 2*w := by dsimp [s,seed]; split_ifs <;> omega
    have early : ¬ grows w s := by unfold grows; omega
    obtain ⟨P,ok⟩ := lookup _ hw up span early
    have cong : (t-s)%4 = (2*((w+3*s+2)+1)-1)%4 := by
      dsimp [s,seed] at room ⊢
      split_ifs at room ⊢ <;> omega
    have block := odd_langford_triangles (by omega : 4 ≤ w+3*s+2+1) room.2 cong
    obtain ⟨Q,hQ⟩ := MixedPlan.with_triangle_block ok block
    exact ⟨Q,by simpa only [Nat.add_sub_of_le room.1] using hQ⟩
  · exact lookup t hw up ht large

end TwoHams.MixedTable
end

/- MixedPrefix7 -/
section
namespace TwoHams.MixedTable

private def unpackPrefixTriangle (code : ℕ) : TriangleRow :=
  ⟨code/512,code%512,code/512+code%512⟩

private def plan7_0 : MixedPlan := ⟨([] : List ℕ).map unpackPrefixTriangle,[],[⟨8,9⟩]⟩

private theorem prefixBase7_0 : Base 7 0 :=
  ⟨plan7_0,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_11 : MixedPlan := ⟨([4120, 4634, 5148, 5661, 6171, 6676, 7190, 7699, 8213, 8729, 9239] : List ℕ).map unpackPrefixTriangle,[],[⟨30,31⟩]⟩

private theorem prefixBase7_11 : Base 7 11 :=
  ⟨plan7_11,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_12 : MixedPlan := ⟨([4123, 4630, 5146, 5666, 6169, 6686, 7196, 7709, 8215, 8728, 9236, 9749] : List ℕ).map unpackPrefixTriangle,[],[⟨32,33⟩]⟩

private theorem prefixBase7_12 : Base 7 12 :=
  ⟨plan7_12,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_13 : MixedPlan := ⟨([4129, 4634, 5148, 5652, 6178, 6688, 7197, 7707, 8216, 8723, 9246, 10775, 11289] : List ℕ).map unpackPrefixTriangle,[],[⟨37,39⟩]⟩

private theorem prefixBase7_13 : Base 7 13 :=
  ⟨plan7_13,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_14 : MixedPlan := ⟨([4138, 4646, 5147, 5660, 6175, 6689, 7203, 7710, 8212, 8728, 9242, 9749, 11293, 11801] : List ℕ).map unpackPrefixTriangle,[],[⟨32,34⟩]⟩

private theorem prefixBase7_14 : Base 7 14 :=
  ⟨plan7_14,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_15 : MixedPlan := ⟨([4136, 4624, 5156, 5665, 6179, 6693, 7197, 7707, 8738, 9247, 9754, 10261, 11296, 11806, 12316] : List ℕ).map unpackPrefixTriangle,[],[⟨38,39⟩]⟩

private theorem prefixBase7_15 : Base 7 15 :=
  ⟨plan7_15,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_16 : MixedPlan := ⟨([4120, 4638, 5162, 5675, 6188, 6681, 7199, 7715, 8229, 8738, 9245, 9755, 10268, 10788, 11297, 11802] : List ℕ).map unpackPrefixTriangle,[],[⟨40,41⟩]⟩

private theorem prefixBase7_16 : Base 7 16 :=
  ⟨plan7_16,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_17 : MixedPlan := ⟨([4124, 4656, 5155, 5658, 6190, 6698, 7197, 7724, 8226, 8743, 9247, 9769, 10273, 10782, 11296, 11800,
    12827] : List ℕ).map unpackPrefixTriangle,[],[⟨38,40⟩]⟩

private theorem prefixBase7_17 : Base 7 17 :=
  ⟨plan7_17,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_18 : MixedPlan := ⟨([4138, 4648, 5153, 5669, 6188, 6701, 7192, 7727, 8217, 8739, 9244, 9764, 10279, 10784, 11293, 11807,
    13346, 13854] : List ℕ).map unpackPrefixTriangle,[],[⟨61,63⟩]⟩

private theorem prefixBase7_18 : Base 7 18 :=
  ⟨plan7_18,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_20 : MixedPlan := ⟨([4156, 4648, 5179, 5667, 6197, 6698, 7204, 7732, 8223, 8738, 9261, 9757, 10281, 10795, 11308, 11815,
    12320, 12833, 13340, 13854] : List ℕ).map unpackPrefixTriangle,[],[⟨37,38⟩]⟩

private theorem prefixBase7_20 : Base 7 20 :=
  ⟨plan7_20,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_21 : MixedPlan := ⟨([4137, 4644, 5158, 5690, 6200, 6710, 7220, 7712, 8222, 8759, 9269, 9779, 10284, 10781, 11307, 11813,
    12327, 12834, 13343, 13859, 14369] : List ℕ).map unpackPrefixTriangle,[],[⟨40,42⟩]⟩

private theorem prefixBase7_21 : Base 7 21 :=
  ⟨plan7_21,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_22 : MixedPlan := ⟨([4140, 4646, 5183, 5686, 6203, 6713, 7223, 7716, 8224, 8762, 9247, 9781, 10270, 10795, 11310, 11809,
    12325, 12841, 13346, 13859, 14375, 14893] : List ℕ).map unpackPrefixTriangle,[],[⟨40,42⟩]⟩

private theorem prefixBase7_22 : Base 7 22 :=
  ⟨plan7_22,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_24 : MixedPlan := ⟨([4128, 4646, 5164, 5696, 6199, 6722, 7227, 7726, 8257, 8767, 9269, 9767, 10292, 10788, 11298, 11827,
    12333, 12835, 13362, 13867, 14385, 14881, 15408, 15909] : List ℕ).map unpackPrefixTriangle,[],[⟨41,42⟩]⟩

private theorem prefixBase7_24 : Base 7 24 :=
  ⟨plan7_24,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_25 : MixedPlan := ⟨([4172, 4682, 5192, 5682, 6188, 6698, 7216, 7717, 8251, 8757, 9249, 9786, 10300, 10797, 11310, 11817,
    12345, 12854, 13359, 13860, 14379, 14897, 15399, 15906, 16419] : List ℕ).map unpackPrefixTriangle,[],[⟨38,40⟩]⟩

private theorem prefixBase7_25 : Base 7 25 :=
  ⟨plan7_25,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_26 : MixedPlan := ⟨([4175, 4658, 5191, 5707, 6188, 6692, 7230, 7734, 8249, 8771, 9251, 9789, 10286, 10799, 11302, 11816,
    12346, 12845, 13363, 13861, 14391, 14891, 15408, 15906, 16426, 16948] : List ℕ).map unpackPrefixTriangle,[],[⟨39,41⟩]⟩

private theorem prefixBase7_26 : Base 7 26 :=
  ⟨plan7_26,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_28 : MixedPlan := ⟨([4133, 4684, 5174, 5711, 6185, 6699, 7241, 7735, 8251, 8769, 9255, 9795, 10298, 10800, 11313, 11814,
    12332, 12866, 13374, 13860, 14382, 14908, 15410, 15924, 16424, 16947, 17455, 17962] : List ℕ).map unpackPrefixTriangle,[],[⟨92,93⟩]⟩

private theorem prefixBase7_28 : Base 7 28 :=
  ⟨plan7_28,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_29 : MixedPlan := ⟨([4183, 4661, 5204, 5714, 6224, 6708, 7218, 7731, 8246, 8772, 9255, 9776, 10311, 10807, 11320, 11813,
    12360, 12861, 13355, 13887, 14382, 14907, 15407, 15930, 16425, 16938, 17457, 17964, 18477] : List ℕ).map unpackPrefixTriangle,[],[⟨38,40⟩]⟩

private theorem prefixBase7_29 : Base 7 29 :=
  ⟨plan7_29,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_30 : MixedPlan := ⟨([4149, 4697, 5207, 5717, 6227, 6737, 7247, 7732, 8266, 8775, 9262, 9772, 10289, 10807, 11302, 11818,
    12342, 12848, 13363, 13867, 14376, 14910, 15416, 15913, 16434, 16962, 17466, 17965, 18471, 18991] : List ℕ).map unpackPrefixTriangle,[],[⟨57,59⟩]⟩

private theorem prefixBase7_30 : Base 7 30 :=
  ⟨plan7_30,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_32 : MixedPlan := ⟨([4137, 4695, 5167, 5720, 6211, 6746, 7208, 7769, 8254, 8750, 9299, 9794, 10315, 10808, 11315, 11818,
    12369, 12845, 13386, 13888, 14380, 14901, 15410, 15943, 16445, 16939, 17460, 17979, 18480, 18999, 19516, 20026] : List ℕ).map unpackPrefixTriangle,[],[⟨68,69⟩]⟩

private theorem prefixBase7_32 : Base 7 32 :=
  ⟨plan7_32,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_33 : MixedPlan := ⟨([4155, 4663, 5163, 5726, 6236, 6746, 7256, 7766, 8253, 8755, 9298, 9778, 10298, 10818, 11305, 11849,
    12353, 12849, 13356, 13878, 14416, 14890, 15406, 15920, 16459, 16948, 17480, 17976, 18479, 19006, 19516, 20013,
    20537] : List ℕ).map unpackPrefixTriangle,[],[⟨93,95⟩]⟩

private theorem prefixBase7_33 : Base 7 33 :=
  ⟨plan7_33,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_34 : MixedPlan := ⟨([4197, 4707, 5181, 5689, 6239, 6749, 7259, 7769, 8250, 8770, 9271, 9778, 10330, 10808, 11317, 11864,
    12334, 12872, 13372, 13900, 14388, 14913, 15422, 15939, 16448, 16950, 17452, 17967, 18480, 18986, 19499, 20031,
    20525, 21051] : List ℕ).map unpackPrefixTriangle,[],[⟨49,51⟩]⟩

private theorem prefixBase7_34 : Base 7 34 :=
  ⟨plan7_34,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_36 : MixedPlan := ⟨([4162, 4664, 5193, 5737, 6195, 6705, 7265, 7775, 8284, 8800, 9307, 9788, 10334, 10837, 11319, 11820,
    12342, 12857, 13362, 13869, 14395, 14909, 15429, 15953, 16452, 16967, 17472, 18000, 18485, 19014, 19502, 20015,
    20528, 21044, 21579, 22074] : List ℕ).map unpackPrefixTriangle,[],[⟨102,103⟩]⟩

private theorem prefixBase7_36 : Base 7 36 :=
  ⟨plan7_36,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_37 : MixedPlan := ⟨([4192, 4709, 5172, 5734, 6230, 6704, 7260, 7737, 8287, 8804, 9305, 9792, 10287, 10843, 11327, 11834,
    12372, 12855, 13405, 13875, 14381, 14918, 15420, 15918, 16449, 16945, 17461, 17979, 18501, 19010, 19506, 20047,
    20555, 21060, 21578, 22087, 22604] : List ℕ).map unpackPrefixTriangle,[],[⟨54,56⟩]⟩

private theorem prefixBase7_37 : Base 7 37 :=
  ⟨plan7_37,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_38 : MixedPlan := ⟨([4153, 4704, 5170, 5735, 6254, 6735, 7216, 7788, 8280, 8758, 9280, 9829, 10320, 10804, 11358, 11865,
    12355, 12868, 13370, 13875, 14421, 14909, 15416, 15947, 16461, 16962, 17495, 17966, 18515, 19014, 19515, 20031,
    20535, 21068, 21573, 22088, 22602, 23093] : List ℕ).map unpackPrefixTriangle,[],[⟨47,49⟩]⟩

private theorem prefixBase7_38 : Base 7 38 :=
  ⟨plan7_38,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_40 : MixedPlan := ⟨([4217, 4684, 5184, 5747, 6216, 6767, 7277, 7793, 8296, 8767, 9314, 9823, 10302, 10825, 11364, 11846,
    12342, 12850, 13363, 13915, 14415, 14907, 15427, 15928, 16441, 16988, 17491, 17975, 18497, 19012, 19537, 20039,
    20546, 21078, 21564, 22085, 22580, 23098, 23605, 24125] : List ℕ).map unpackPrefixTriangle,[],[⟨48,49⟩]⟩

private theorem prefixBase7_40 : Base 7 40 :=
  ⟨plan7_40,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_41 : MixedPlan := ⟨([4220, 4730, 5230, 5706, 6209, 6729, 7225, 7743, 8299, 8768, 9288, 9826, 10345, 10861, 11360, 11832,
    12348, 12858, 13362, 13891, 14429, 14945, 15459, 15923, 16471, 16991, 17474, 18000, 18502, 18998, 19545, 20017,
    20532, 21067, 21565, 22084, 22597, 23099, 23614, 24119, 24629] : List ℕ).map unpackPrefixTriangle,[],[⟨112,114⟩]⟩

private theorem prefixBase7_41 : Base 7 41 :=
  ⟨plan7_41,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_42 : MixedPlan := ⟨([4164, 4733, 5228, 5703, 6196, 6773, 7240, 7793, 8302, 8811, 9320, 9794, 10329, 10864, 11356, 11833,
    12348, 12863, 13379, 13918, 14414, 14909, 15429, 15922, 16435, 16958, 17506, 18020, 18487, 19023, 19529, 20026,
    20545, 21066, 21563, 22069, 22615, 23115, 23629, 24120, 24630, 25158] : List ℕ).map unpackPrefixTriangle,[],[⟨127,129⟩]⟩

private theorem prefixBase7_42 : Base 7 42 :=
  ⟨plan7_42,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_44 : MixedPlan := ⟨([4170, 4666, 5191, 5691, 6262, 6776, 7285, 7744, 8245, 8759, 9320, 9804, 10306, 10806, 11370, 11869,
    12401, 12914, 13413, 13886, 14443, 14960, 15451, 15977, 16476, 16959, 17468, 18010, 18515, 19017, 19533, 20052,
    20537, 21091, 21560, 22084, 22593, 23127, 23632, 24125, 24628, 25173, 25688, 26190] : List ℕ).map unpackPrefixTriangle,[],[⟨102,103⟩]⟩

private theorem prefixBase7_44 : Base 7 44 :=
  ⟨plan7_44,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_45 : MixedPlan := ⟨([4225, 4735, 5251, 5760, 6202, 6767, 7264, 7742, 8309, 8802, 9301, 9792, 10312, 10809, 11329, 11832,
    12348, 12881, 13383, 13877, 14424, 14957, 15451, 15940, 16466, 17003, 17469, 18020, 18518, 19033, 19560, 20022,
    20570, 21094, 21567, 22085, 22604, 23113, 23607, 24130, 24651, 25147, 25694, 26186, 26691] : List ℕ).map unpackPrefixTriangle,[],[⟨132,134⟩]⟩

private theorem prefixBase7_45 : Base 7 45 :=
  ⟨plan7_45,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_46 : MixedPlan := ⟨([4211, 4676, 5255, 5704, 6201, 6764, 7229, 7805, 8314, 8823, 9283, 9841, 10304, 10859, 11338, 11877,
    12343, 12893, 13378, 13940, 14434, 14918, 15442, 15932, 16438, 17010, 17505, 18026, 18542, 19044, 19551, 20046,
    20545, 21054, 21591, 22075, 22604, 23129, 23615, 24144, 24632, 25169, 25694, 26200, 26714, 27194] : List ℕ).map unpackPrefixTriangle,[],[⟨71,73⟩]⟩

private theorem prefixBase7_46 : Base 7 46 :=
  ⟨plan7_46,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_48 : MixedPlan := ⟨([4160, 4722, 5260, 5760, 6279, 6733, 7241, 7813, 8251, 8829, 9278, 9847, 10338, 10830, 11374, 11839,
    12345, 12866, 13416, 13926, 14401, 14960, 15452, 15948, 16473, 16997, 17469, 17994, 18545, 19044, 19514, 20074,
    20564, 21097, 21573, 22076, 22599, 23122, 23622, 24143, 24659, 25156, 25694, 26197, 26680, 27203, 27745, 28248] : List ℕ).map unpackPrefixTriangle,[],[⟨152,153⟩]⟩

private theorem prefixBase7_48 : Base 7 48 :=
  ⟨plan7_48,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_49 : MixedPlan := ⟨([4244, 4667, 5254, 5694, 6204, 6783, 7262, 7757, 8259, 8836, 9277, 9842, 10365, 10862, 11330, 11851,
    12400, 12930, 13375, 13917, 14458, 14932, 15456, 15936, 16499, 16966, 17465, 17996, 18519, 19061, 19560, 20068,
    20549, 21057, 21603, 22094, 22608, 23141, 23634, 24169, 24647, 25146, 25685, 26214, 26710, 27226, 27745, 28234,
    28753] : List ℕ).map unpackPrefixTriangle,[],[⟨116,118⟩]⟩

private theorem prefixBase7_49 : Base 7 49 :=
  ⟨plan7_49,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_50 : MixedPlan := ⟨([4156, 4678, 5228, 5769, 6208, 6715, 7261, 7764, 8270, 8779, 9283, 9814, 10362, 10813, 11380, 11889,
    12399, 12865, 13440, 13955, 14417, 14974, 15426, 15987, 16508, 16954, 17533, 18024, 18546, 19047, 19551, 20039,
    20592, 21081, 21591, 22118, 22625, 23138, 23629, 24164, 24649, 25171, 25669, 26218, 26725, 27210, 27728, 28222,
    28760, 29247] : List ℕ).map unpackPrefixTriangle,[],[⟨149,151⟩]⟩

private theorem prefixBase7_50 : Base 7 50 :=
  ⟨plan7_50,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_52 : MixedPlan := ⟨([4176, 4702, 5271, 5729, 6216, 6803, 7313, 7823, 8332, 8841, 9350, 9859, 10368, 10877, 11386, 11895,
    12405, 12861, 13381, 13898, 14423, 14923, 15437, 15990, 16514, 16989, 17472, 17990, 18492, 19036, 19583, 20031,
    20546, 21104, 21582, 22089, 22595, 23116, 23641, 24126, 24661, 25153, 25713, 26193, 26695, 27219, 27758, 28260,
    28740, 29266, 29795, 30287] : List ℕ).map unpackPrefixTriangle,[],[⟨90,91⟩]⟩

private theorem prefixBase7_52 : Base 7 52 :=
  ⟨plan7_52,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_53 : MixedPlan := ⟨([4160, 4741, 5270, 5698, 6213, 6743, 7317, 7764, 8322, 8842, 9350, 9860, 10322, 10823, 11395, 11838,
    12368, 12886, 13401, 13885, 14404, 14967, 15470, 16008, 16447, 17010, 17530, 18011, 18535, 19051, 19546, 20086,
    20585, 21075, 21597, 22094, 22604, 23138, 23668, 24158, 24651, 25205, 25708, 26186, 26737, 27242, 27721, 28269,
    28784, 29281, 29775, 30278, 30821] : List ℕ).map unpackPrefixTriangle,[],[⟨65,67⟩]⟩

private theorem prefixBase7_53 : Base 7 53 :=
  ⟨plan7_53,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_54 : MixedPlan := ⟨([4169, 4764, 5274, 5698, 6250, 6796, 7236, 7815, 8322, 8808, 9357, 9800, 10391, 10816, 11389, 11847,
    12408, 12875, 13382, 13935, 14410, 14958, 15427, 15996, 16510, 17012, 17486, 18047, 18515, 19006, 19561, 20037,
    20569, 21079, 21584, 22106, 22629, 23126, 23675, 24159, 24664, 25153, 25684, 26221, 26739, 27215, 27711, 28253,
    28779, 29297, 29799, 30306, 30812, 31308] : List ℕ).map unpackPrefixTriangle,[],[⟨166,168⟩]⟩

private theorem prefixBase7_54 : Base 7 54 :=
  ⟨plan7_54,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_56 : MixedPlan := ⟨([4174, 4775, 5200, 5724, 6225, 6738, 7297, 7837, 8344, 8853, 9362, 9811, 10380, 10902, 11419, 11915,
    12355, 12864, 13396, 13956, 14455, 14935, 15465, 15978, 16483, 17038, 17504, 18046, 18505, 19019, 19554, 20044,
    20581, 21089, 21615, 22129, 22642, 23119, 23669, 24168, 24698, 25159, 25694, 26182, 26690, 27208, 27748, 28228,
    28749, 29272, 29803, 30277, 30794, 31340, 31809, 32341] : List ℕ).map unpackPrefixTriangle,[],[⟨173,174⟩]⟩

private theorem prefixBase7_56 : Base 7 56 :=
  ⟨plan7_56,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_57 : MixedPlan := ⟨([4225, 4763, 5288, 5725, 6214, 6818, 7328, 7838, 8307, 8778, 9328, 9863, 10346, 10911, 11405, 11923,
    12356, 12942, 13451, 13907, 14480, 14924, 15432, 15950, 16498, 17020, 17487, 17986, 18512, 19029, 19551, 20056,
    20551, 21059, 21600, 22144, 22635, 23161, 23651, 24167, 24660, 25157, 25690, 26237, 26741, 27217, 27746, 28254,
    28759, 29304, 29761, 30305, 30839, 31332, 31830, 32329, 32857] : List ℕ).map unpackPrefixTriangle,[],[⟨75,77⟩]⟩

private theorem prefixBase7_57 : Base 7 57 :=
  ⟨plan7_57,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_58 : MixedPlan := ⟨([4271, 4778, 5288, 5779, 6313, 6817, 7277, 7790, 8264, 8859, 9369, 9824, 10310, 10895, 11404, 11913,
    12385, 12932, 13442, 13890, 14409, 14919, 15435, 16014, 16458, 17014, 17494, 17988, 18508, 19061, 19540, 20055,
    20588, 21116, 21573, 22132, 22622, 23144, 23647, 24162, 24656, 25221, 25727, 26211, 26701, 27249, 27729, 28239,
    28779, 29266, 29774, 30293, 30812, 31351, 31858, 32339, 32835, 33382] : List ℕ).map unpackPrefixTriangle,[],[⟨89,91⟩]⟩

private theorem prefixBase7_58 : Base 7 58 :=
  ⟨plan7_58,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_60 : MixedPlan := ⟨([4274, 4787, 5286, 5704, 6317, 6727, 7343, 7753, 8363, 8871, 9297, 9886, 10322, 10829, 11397, 11889,
    12420, 12939, 13455, 13978, 14414, 14937, 15446, 15972, 16480, 17008, 17557, 18031, 18570, 19079, 19570, 20058,
    20560, 21101, 21596, 22121, 22603, 23157, 23659, 24159, 24652, 25198, 25687, 26182, 26732, 27263, 27741, 28275,
    28757, 29309, 29764, 30312, 30811, 31301, 31847, 32350, 32865, 33359, 33866, 34405] : List ℕ).map unpackPrefixTriangle,[],[⟨122,123⟩]⟩

private theorem prefixBase7_60 : Base 7 60 :=
  ⟨plan7_60,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_61 : MixedPlan := ⟨([4248, 4780, 5261, 5706, 6323, 6826, 7342, 7845, 8291, 8791, 9314, 9819, 10321, 10913, 11428, 11866,
    12382, 12923, 13394, 13929, 14429, 14987, 15506, 15960, 16454, 17052, 17480, 18044, 18521, 19019, 19589, 20065,
    20618, 21109, 21615, 22087, 22668, 23182, 23683, 24209, 24703, 25167, 25707, 26234, 26727, 27209, 27724, 28252,
    28750, 29293, 29773, 30303, 30803, 31361, 31844, 32342, 32848, 33400, 33876, 34400, 34885] : List ℕ).map unpackPrefixTriangle,[],[⟨167,169⟩]⟩

private theorem prefixBase7_61 : Base 7 61 :=
  ⟨plan7_61,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_62 : MixedPlan := ⟨([4263, 4793, 5292, 5798, 6246, 6821, 7344, 7789, 8284, 8815, 9301, 9889, 10403, 10920, 11364, 11924,
    12437, 12944, 13405, 13907, 14434, 14924, 15522, 16027, 16456, 17008, 17489, 18015, 18549, 19050, 19534, 20120,
    20581, 21138, 21636, 22115, 22602, 23134, 23629, 24154, 24712, 25168, 25720, 26225, 26703, 27243, 27773, 28293,
    28756, 29254, 29831, 30305, 30841, 31366, 31832, 32352, 32855, 33362, 33883, 34375, 34902, 35417] : List ℕ).map unpackPrefixTriangle,[],[⟨73,75⟩]⟩

private theorem prefixBase7_62 : Base 7 62 :=
  ⟨plan7_62,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_64 : MixedPlan := ⟨([4205, 4773, 5206, 5714, 6223, 6828, 7252, 7842, 8351, 8860, 9293, 9803, 10398, 10832, 11349, 11916,
    12375, 12961, 13404, 13897, 14414, 14985, 15509, 15953, 16467, 16986, 17544, 18061, 18504, 19094, 19566, 20110,
    20594, 21111, 21608, 22173, 22652, 23191, 23626, 24216, 24692, 25233, 25705, 26200, 26756, 27274, 27737, 28293,
    28769, 29328, 29818, 30338, 30855, 31361, 31865, 32390, 32896, 33382, 33919, 34435, 34919, 35441, 35939, 36428] : List ℕ).map unpackPrefixTriangle,[],[⟨125,126⟩]⟩

private theorem prefixBase7_64 : Base 7 64 :=
  ⟨plan7_64,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_65 : MixedPlan := ⟨([4188, 4779, 5250, 5805, 6220, 6741, 7263, 7814, 8362, 8889, 9395, 9886, 10339, 10921, 11347, 11884,
    12375, 12974, 13390, 13978, 14418, 15013, 15444, 16008, 16475, 17035, 17487, 18053, 18528, 19103, 19553, 20057,
    20644, 21144, 21625, 22097, 22629, 23187, 23672, 24179, 24688, 25195, 25703, 26239, 26770, 27238, 27789, 28308,
    28766, 29302, 29776, 30350, 30842, 31358, 31873, 32393, 32893, 33366, 33909, 34394, 34909, 35402, 35946, 36425,
    36980] : List ℕ).map unpackPrefixTriangle,[],[⟨75,77⟩]⟩

private theorem prefixBase7_65 : Base 7 65 :=
  ⟨plan7_65,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_66 : MixedPlan := ⟨([4174, 4693, 5314, 5820, 6233, 6838, 7251, 7770, 8336, 8843, 9357, 9875, 10417, 10850, 11449, 11951,
    12381, 12899, 13491, 13989, 14459, 14954, 15513, 16044, 16548, 16970, 17516, 18007, 18523, 19107, 19552, 20122,
    20630, 21112, 21592, 22164, 22642, 23120, 23627, 24195, 24704, 25245, 25736, 26228, 26753, 27254, 27732, 28292,
    28784, 29276, 29778, 30351, 30815, 31308, 31844, 32382, 32877, 33384, 33871, 34407, 34949, 35405, 35950, 36433,
    36966, 37487] : List ℕ).map unpackPrefixTriangle,[],[⟨113,115⟩]⟩

private theorem prefixBase7_66 : Base 7 66 :=
  ⟨plan7_66,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_68 : MixedPlan := ⟨([4208, 4778, 5198, 5830, 6227, 6833, 7264, 7872, 8298, 8812, 9398, 9843, 10424, 10844, 11381, 11952,
    12453, 12880, 13460, 13983, 14439, 14933, 15510, 15962, 16539, 17007, 17571, 18027, 18604, 19044, 19554, 20070,
    20642, 21161, 21647, 22100, 22680, 23200, 23634, 24211, 24652, 25220, 25761, 26199, 26747, 27240, 27797, 28278,
    28807, 29293, 29826, 30327, 30806, 31325, 31877, 32357, 32897, 33371, 33932, 34420, 34893, 35417, 35921, 36449,
    36963, 37470, 37967, 38526] : List ℕ).map unpackPrefixTriangle,[],[⟨212,213⟩]⟩

private theorem prefixBase7_68 : Base 7 68 :=
  ⟨plan7_68,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_69 : MixedPlan := ⟨([4273, 4704, 5288, 5802, 6258, 6784, 7274, 7863, 8294, 8814, 9402, 9920, 10333, 10940, 11376, 11960,
    12479, 12989, 13449, 14003, 14466, 15035, 15533, 15963, 16564, 16974, 17512, 18008, 18521, 19038, 19542, 20065,
    20579, 21084, 21657, 22119, 22683, 23200, 23700, 24207, 24721, 25247, 25751, 26228, 26774, 27215, 27790, 28277,
    28781, 29303, 29804, 30323, 30807, 31353, 31851, 32357, 32917, 33415, 33887, 34381, 34945, 35413, 35980, 36433,
    36954, 37474, 37971, 38500, 38992] : List ℕ).map unpackPrefixTriangle,[],[⟨82,84⟩]⟩

private theorem prefixBase7_69 : Base 7 69 :=
  ⟨plan7_69,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_70 : MixedPlan := ⟨([4301, 4688, 5327, 5742, 6266, 6737, 7284, 7764, 8395, 8903, 9404, 9924, 10392, 10834, 11440, 11859,
    12459, 12890, 13478, 14015, 14448, 14975, 15453, 15950, 16491, 17000, 17554, 18099, 18573, 19082, 19592, 20137,
    20594, 21112, 21672, 22108, 22616, 23189, 23657, 24206, 24739, 25241, 25695, 26243, 26722, 27283, 27761, 28278,
    28773, 29339, 29781, 30327, 30845, 31329, 31872, 32358, 32901, 33424, 33909, 34430, 34912, 35407, 35940, 36443,
    36951, 37484, 37974, 38529, 39023, 39548] : List ℕ).map unpackPrefixTriangle,[],[⟨184,186⟩]⟩

private theorem prefixBase7_70 : Base 7 70 :=
  ⟨plan7_70,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_72 : MixedPlan := ⟨([4244, 4697, 5327, 5834, 6256, 6769, 7251, 7760, 8401, 8798, 9297, 9812, 10438, 10947, 11364, 11862,
    12445, 12974, 13441, 14002, 14477, 14964, 15465, 16031, 16490, 17050, 17560, 18082, 18581, 19108, 19638, 20072,
    20598, 21102, 21684, 22187, 22615, 23205, 23634, 24225, 24739, 25173, 25773, 26229, 26751, 27283, 27736, 28293,
    28762, 29303, 29832, 30340, 30843, 31392, 31897, 32370, 32893, 33419, 33893, 34412, 34918, 35465, 35936, 36473,
    37004, 37506, 38038, 38544, 39032, 39531, 40051, 40541] : List ℕ).map unpackPrefixTriangle,[],[⟨91,92⟩]⟩

private theorem prefixBase7_72 : Base 7 72 :=
  ⟨plan7_72,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_73 : MixedPlan := ⟨([4290, 4725, 5277, 5727, 6226, 6787, 7290, 7888, 8395, 8901, 9423, 9839, 10431, 10940, 11366, 11894,
    12402, 12971, 13487, 13996, 14506, 15041, 15449, 15957, 16544, 17079, 17516, 18106, 18609, 19065, 19546, 20049,
    20589, 21099, 21591, 22201, 22710, 23132, 23651, 24176, 24755, 25243, 25684, 26225, 26728, 27233, 27794, 28329,
    28763, 29317, 29811, 30369, 30823, 31355, 31871, 32388, 32919, 33368, 33944, 34402, 34902, 35471, 35980, 36487,
    36960, 37469, 37988, 38501, 39017, 39534, 40075, 40531, 41085] : List ℕ).map unpackPrefixTriangle,[],[⟨178,180⟩]⟩

private theorem prefixBase7_73 : Base 7 73 :=
  ⟨plan7_73,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_74 : MixedPlan := ⟨([4187, 4723, 5333, 5746, 6279, 6873, 7380, 7772, 8403, 8907, 9403, 9864, 10442, 10900, 11458, 11972,
    12495, 13004, 13500, 13998, 14479, 14951, 15528, 16069, 16469, 17056, 17564, 18093, 18548, 19088, 19567, 20063,
    20593, 21142, 21683, 22179, 22612, 23162, 23635, 24242, 24658, 25176, 25765, 26202, 26711, 27282, 27766, 28264,
    28778, 29304, 29789, 30335, 30814, 31363, 31877, 32382, 32870, 33376, 33890, 34446, 34905, 35429, 35980, 36464,
    36950, 37485, 37998, 38505, 39012, 39532, 40033, 40593, 41098, 41591] : List ℕ).map unpackPrefixTriangle,[],[⟨121,123⟩]⟩

private theorem prefixBase7_74 : Base 7 74 :=
  ⟨plan7_74,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_76 : MixedPlan := ⟨([4197, 4754, 5345, 5832, 6284, 6747, 7385, 7785, 8404, 8814, 9310, 9931, 10363, 10855, 11458, 11967,
    12484, 12998, 13496, 14012, 14515, 15020, 15534, 16006, 16473, 17076, 17556, 18112, 18591, 19039, 19549, 20161,
    20566, 21181, 21612, 22135, 22635, 23125, 23730, 24177, 24675, 25229, 25776, 26269, 26759, 27250, 27738, 28302,
    28787, 29313, 29794, 30383, 30865, 31324, 31831, 32378, 32874, 33376, 33894, 34420, 34985, 35461, 35951, 36510,
    37028, 37512, 38013, 38488, 39009, 39524, 40064, 40602, 41099, 41609, 42068, 42634] : List ℕ).map unpackPrefixTriangle,[],[⟨117,118⟩]⟩

private theorem prefixBase7_76 : Base 7 76 :=
  ⟨plan7_76,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_77 : MixedPlan := ⟨([4213, 4787, 5338, 5848, 6266, 6746, 7388, 7891, 8308, 8925, 9303, 9847, 10445, 10960, 11370, 11977,
    12397, 12989, 13499, 13938, 14454, 14961, 15537, 16033, 16588, 17008, 17593, 18084, 18532, 19130, 19557, 20091,
    20566, 21119, 21697, 22212, 22668, 23190, 23689, 24184, 24728, 25279, 25748, 26293, 26719, 27234, 27750, 28254,
    28760, 29344, 29853, 30329, 30863, 31342, 31855, 32415, 32857, 33409, 33916, 34467, 34924, 35424, 35944, 36459,
    36994, 37473, 38023, 38531, 39005, 39578, 40091, 40606, 41052, 41557, 42099, 42595, 43099] : List ℕ).map unpackPrefixTriangle,[],[⟨210,212⟩]⟩

private theorem prefixBase7_77 : Base 7 77 :=
  ⟨plan7_77,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_78 : MixedPlan := ⟨([4290, 4841, 5351, 5720, 6273, 6881, 7282, 7901, 8337, 8919, 9428, 9937, 10446, 10955, 11350, 11883,
    12381, 12992, 13502, 13979, 14442, 14951, 15484, 16076, 16557, 17083, 17560, 18032, 18521, 19107, 19592, 20108,
    20571, 21089, 21599, 22108, 22723, 23134, 23735, 24228, 24703, 25236, 25743, 26274, 26744, 27282, 27750, 28328,
    28782, 29328, 29814, 30330, 30887, 31322, 31901, 32377, 32918, 33433, 33897, 34474, 34958, 35493, 35966, 36450,
    36951, 37525, 38021, 38516, 39013, 39535, 40036, 40567, 41069, 41576, 42142, 42656, 43104, 43643] : List ℕ).map unpackPrefixTriangle,[],[⟨113,115⟩]⟩

private theorem prefixBase7_78 : Base 7 78 :=
  ⟨plan7_78,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_80 : MixedPlan := ⟨([4302, 4806, 5294, 5841, 6368, 6874, 7397, 7852, 8424, 8856, 9348, 9856, 10465, 10879, 11368, 11954,
    12384, 13013, 13417, 13918, 14445, 14937, 15473, 15960, 16487, 16987, 17537, 18132, 18642, 19066, 19557, 20145,
    20625, 21200, 21706, 22126, 22620, 23195, 23748, 24175, 24767, 25232, 25699, 26295, 26775, 27243, 27829, 28328,
    28787, 29357, 29875, 30303, 30882, 31397, 31846, 32381, 32861, 33414, 33967, 34404, 34930, 35474, 36010, 36508,
    37025, 37514, 38018, 38517, 39002, 39566, 40034, 40564, 41066, 41612, 42107, 42593, 43141, 43632, 44140, 44685] : List ℕ).map unpackPrefixTriangle,[],[⟨189,190⟩]⟩

private theorem prefixBase7_80 : Base 7 80 :=
  ⟨plan7_80,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_81 : MixedPlan := ⟨([4210, 4849, 5238, 5737, 6247, 6836, 7370, 7861, 8407, 8939, 9322, 9920, 10337, 10974, 11459, 11880,
    12508, 12912, 13485, 13917, 14533, 14940, 15539, 16062, 16478, 17067, 17506, 18010, 18632, 19045, 19569, 20070,
    20686, 21126, 21640, 22116, 22710, 23135, 23694, 24203, 24779, 25223, 25777, 26295, 26780, 27244, 27781, 28334,
    28771, 29328, 29785, 30318, 30905, 31389, 31894, 32347, 32927, 33429, 33968, 34400, 34980, 35457, 36007, 36500,
    37022, 37541, 38054, 38553, 39084, 39594, 40082, 40579, 41071, 41640, 42091, 42626, 43131, 43629, 44151, 44696,
    45201] : List ℕ).map unpackPrefixTriangle,[],[⟨160,162⟩]⟩

private theorem prefixBase7_81 : Base 7 81 :=
  ⟨plan7_81,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_82 : MixedPlan := ⟨([4218, 4849, 5348, 5753, 6267, 6890, 7405, 7892, 8422, 8920, 9437, 9855, 10446, 10976, 11465, 11887,
    12483, 13004, 13438, 14049, 14469, 14993, 15524, 16090, 16583, 17020, 17536, 18040, 18609, 19142, 19554, 20182,
    20571, 21199, 21664, 22157, 22699, 23142, 23702, 24234, 24682, 25230, 25758, 26271, 26812, 27236, 27757, 28298,
    28767, 29292, 29806, 30298, 30816, 31357, 31860, 32396, 32871, 33395, 33981, 34491, 34933, 35435, 36013, 36456,
    37003, 37469, 37993, 38497, 39056, 39516, 40048, 40561, 41089, 41573, 42102, 42610, 43107, 43657, 44151, 44638,
    45204, 45711] : List ℕ).map unpackPrefixTriangle,[],[⟨242,244⟩]⟩

private theorem prefixBase7_82 : Base 7 82 :=
  ⟨plan7_82,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_84 : MixedPlan := ⟨([4326, 4769, 5359, 5755, 6389, 6765, 7409, 7800, 8333, 8937, 9310, 9955, 10403, 10898, 11484, 11901,
    12501, 13010, 13538, 13940, 14539, 14956, 15510, 16038, 16608, 17002, 17596, 18113, 18655, 19039, 19573, 20163,
    20584, 21110, 21604, 22184, 22728, 23248, 23723, 24242, 24730, 25184, 25710, 26308, 26737, 27315, 27834, 28359,
    28769, 29385, 29789, 30313, 30822, 31343, 31874, 32380, 32889, 33409, 33907, 34453, 34923, 35480, 35968, 36499,
    37053, 37477, 37991, 38573, 39045, 39538, 40094, 40584, 41086, 41610, 42153, 42627, 43184, 43647, 44130, 44700,
    45175, 45708, 46172, 46691] : List ℕ).map unpackPrefixTriangle,[],[⟨204,205⟩]⟩

private theorem prefixBase7_84 : Base 7 84 :=
  ⟨plan7_84,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_85 : MixedPlan := ⟨([4237, 4746, 5303, 5882, 6254, 6799, 7398, 7876, 8318, 8807, 9445, 9952, 10465, 10972, 11501, 12004,
    12393, 13035, 13494, 14043, 14570, 14973, 15582, 16081, 16590, 17090, 17631, 18037, 18529, 19139, 19554, 20113,
    20611, 21143, 21636, 22123, 22623, 23226, 23671, 24172, 24735, 25192, 25760, 26325, 26735, 27245, 27812, 28304,
    28796, 29382, 29887, 30321, 30877, 31347, 31945, 32426, 32862, 33376, 33965, 34479, 34984, 35456, 36028, 36537,
    36970, 37469, 38028, 38512, 39089, 39526, 40073, 40617, 41083, 41607, 42083, 42617, 43126, 43647, 44146, 44711,
    45157, 45684, 46180, 46722, 47238] : List ℕ).map unpackPrefixTriangle,[],[⟨146,148⟩]⟩

private theorem prefixBase7_85 : Base 7 85 :=
  ⟨plan7_85,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_86 : MixedPlan := ⟨([4204, 4866, 5240, 5791, 6268, 6788, 7379, 7921, 8441, 8924, 9319, 9961, 10470, 10979, 11488, 11870,
    12507, 12912, 13417, 14060, 14461, 15080, 15501, 16062, 16583, 17092, 17602, 18024, 18636, 19130, 19603, 20176,
    20591, 21105, 21623, 22150, 22737, 23137, 23740, 24197, 24703, 25226, 25755, 26227, 26772, 27250, 27776, 28286,
    28855, 29362, 29854, 30409, 30863, 31416, 31839, 32355, 32864, 33432, 33948, 34450, 34966, 35525, 35984, 36487,
    37004, 37565, 38052, 38569, 39091, 39573, 40034, 40611, 41078, 41601, 42093, 42664, 43131, 43692, 44205, 44650,
    45163, 45733, 46254, 46693, 47214, 47738] : List ℕ).map unpackPrefixTriangle,[],[⟨100,102⟩]⟩

private theorem prefixBase7_86 : Base 7 86 :=
  ⟨plan7_86,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_88 : MixedPlan := ⟨([4200, 4707, 5231, 5735, 6334, 6911, 7363, 7790, 8445, 8949, 9458, 9967, 10476, 11003, 11494, 12003,
    12410, 13022, 13532, 14041, 14487, 14967, 15570, 16002, 16595, 17003, 17608, 18117, 18650, 19136, 19689, 20155,
    20636, 21088, 21639, 22133, 22641, 23160, 23670, 24232, 24678, 25220, 25726, 26213, 26765, 27291, 27797, 28342,
    28886, 29331, 29879, 30347, 30848, 31399, 31867, 32356, 32927, 33377, 33950, 34428, 34961, 35466, 35971, 36530,
    36991, 37519, 37986, 38573, 39048, 39553, 40089, 40563, 41069, 41626, 42168, 42638, 43188, 43654, 44203, 44730,
    45189, 45684, 46249, 46766, 47279, 47786, 48272, 48806] : List ℕ).map unpackPrefixTriangle,[],[⟨105,106⟩]⟩

private theorem prefixBase7_88 : Base 7 88 :=
  ⟨plan7_88,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_89 : MixedPlan := ⟨([4349, 4825, 5334, 5897, 6400, 6894, 7278, 7866, 8294, 8801, 9455, 9860, 10480, 10989, 11399, 11895,
    12389, 13042, 13533, 13963, 14463, 14953, 15573, 16113, 16587, 16994, 17623, 18061, 18642, 19052, 19681, 20088,
    20620, 21222, 21626, 22142, 22680, 23139, 23705, 24276, 24750, 25201, 25820, 26249, 26754, 27285, 27781, 28338,
    28864, 29331, 29867, 30401, 30892, 31437, 31900, 32356, 32938, 33470, 33899, 34501, 35022, 35457, 35998, 36458,
    37000, 37514, 37999, 38509, 39072, 39528, 40053, 40576, 41103, 41618, 42096, 42644, 43197, 43635, 44200, 44719,
    45159, 45729, 46259, 46746, 47287, 47732, 48278, 48761, 49275] : List ℕ).map unpackPrefixTriangle,[],[⟨165,167⟩]⟩

private theorem prefixBase7_89 : Base 7 89 :=
  ⟨plan7_89,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_90 : MixedPlan := ⟨([4347, 4842, 5376, 5894, 6251, 6790, 7422, 7821, 8335, 8962, 9444, 9864, 10398, 10875, 11514, 12029,
    12394, 13027, 13553, 13966, 14497, 15005, 15567, 15974, 16617, 16995, 17511, 18020, 18570, 19055, 19595, 20128,
    20710, 21141, 21698, 22124, 22710, 23255, 23770, 24248, 24752, 25250, 25805, 26318, 26846, 27237, 27873, 28345,
    28836, 29396, 29836, 30388, 30851, 31415, 31911, 32366, 32892, 33450, 33945, 34469, 35019, 35473, 35945, 36498,
    36979, 37496, 38059, 38522, 39078, 39549, 40136, 40616, 41141, 41570, 42179, 42605, 43134, 43683, 44159, 44661,
    45206, 45680, 46198, 46764, 47208, 47744, 48257, 48761, 49265, 49816] : List ℕ).map unpackPrefixTriangle,[],[⟨114,116⟩]⟩

private theorem prefixBase7_90 : Base 7 90 :=
  ⟨plan7_90,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_92 : MixedPlan := ⟨([4361, 4785, 5223, 5781, 6317, 6904, 7405, 7924, 8442, 8926, 9454, 9834, 10466, 10966, 11516, 11903,
    12513, 12910, 13428, 13945, 14591, 15082, 15553, 16119, 16576, 17028, 17512, 18032, 18539, 19118, 19601, 20197,
    20599, 21146, 21747, 22204, 22726, 23151, 23785, 24178, 24758, 25203, 25720, 26213, 26763, 27336, 27803, 28286,
    28818, 29306, 29814, 30317, 30924, 31433, 31959, 32413, 32876, 33382, 34008, 34482, 35028, 35534, 35980, 36489,
    37033, 37573, 38054, 38544, 39063, 39623, 40125, 40601, 41093, 41596, 42120, 42630, 43131, 43704, 44149, 44715,
    45252, 45673, 46180, 46755, 47284, 47744, 48315, 48781, 49327, 49795, 50338, 50846] : List ℕ).map unpackPrefixTriangle,[],[⟨129,130⟩]⟩

private theorem prefixBase7_92 : Base 7 92 :=
  ⟨plan7_92,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_93 : MixedPlan := ⟨([4325, 4723, 5267, 5866, 6255, 6787, 7409, 7952, 8321, 8944, 9344, 9926, 10370, 11015, 11528, 11889,
    12511, 13036, 13562, 14080, 14450, 15058, 15609, 16094, 16516, 17001, 17526, 18162, 18535, 19102, 19597, 20111,
    20665, 21126, 21611, 22142, 22668, 23150, 23687, 24183, 24790, 25285, 25771, 26339, 26745, 27303, 27796, 28268,
    28846, 29288, 29876, 30424, 30931, 31415, 31950, 32358, 32962, 33433, 34000, 34463, 35015, 35547, 36055, 36524,
    37040, 37538, 38065, 38517, 39068, 39575, 40061, 40634, 41149, 41673, 42162, 42683, 43204, 43708, 44200, 44650,
    45168, 45669, 46271, 46714, 47224, 47732, 48265, 48749, 49322, 49791, 50330, 50848, 51333] : List ℕ).map unpackPrefixTriangle,[],[⟨205,207⟩]⟩

private theorem prefixBase7_93 : Base 7 93 :=
  ⟨plan7_93,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_94 : MixedPlan := ⟨([4214, 4872, 5223, 5743, 6415, 6917, 7417, 7801, 8464, 8915, 9482, 9832, 10472, 10921, 11366, 11892,
    12395, 12937, 13429, 14002, 14441, 15012, 15495, 16128, 16617, 17004, 17616, 18130, 18600, 19164, 19658, 20218,
    20600, 21140, 21689, 22231, 22643, 23191, 23781, 24194, 24703, 25213, 25766, 26338, 26752, 27250, 27845, 28396,
    28854, 29375, 29850, 30396, 30919, 31415, 31905, 32474, 32938, 33497, 33950, 34413, 34961, 35438, 36046, 36502,
    37006, 37570, 38044, 38603, 39104, 39556, 40089, 40629, 41160, 41578, 42157, 42682, 43203, 43721, 44181, 44696,
    45190, 45725, 46243, 46763, 47302, 47760, 48275, 48752, 49281, 49810, 50348, 50843, 51319, 51896] : List ℕ).map unpackPrefixTriangle,[],[⟨138,140⟩]⟩

private theorem prefixBase7_94 : Base 7 94 :=
  ⟨plan7_94,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_97 : MixedPlan := ⟨([4248, 4866, 5265, 5921, 6405, 6821, 7437, 7796, 8463, 8967, 9357, 10006, 10367, 10870, 11510, 11998,
    12399, 12943, 13582, 14031, 14445, 14981, 15587, 16012, 16494, 17042, 17638, 18069, 18552, 19158, 19658, 20112,
    20610, 21142, 21677, 22197, 22769, 23272, 23664, 24273, 24814, 25274, 25843, 26335, 26775, 27375, 27860, 28404,
    28801, 29403, 29859, 30444, 30909, 31461, 31849, 32472, 32963, 33462, 33930, 34427, 34990, 35553, 35962, 36569,
    36972, 37563, 38096, 38513, 39036, 39578, 40113, 40641, 41178, 41641, 42103, 42694, 43123, 43641, 44157, 44719,
    45188, 45675, 46274, 46706, 47265, 47788, 48325, 48797, 49269, 49800, 50304, 50864, 51348, 51865, 52350, 52870,
    53354] : List ℕ).map unpackPrefixTriangle,[],[⟨164,166⟩]⟩

private theorem prefixBase7_97 : Base 7 97 :=
  ⟨plan7_97,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_98 : MixedPlan := ⟨([4368, 4783, 5308, 5921, 6431, 6830, 7430, 7798, 8442, 8979, 9493, 9997, 10488, 11015, 11393, 11962,
    12420, 12930, 13446, 14071, 14446, 14995, 15542, 15995, 16619, 17087, 17667, 18026, 18657, 19065, 19696, 20161,
    20625, 21173, 21733, 22140, 22637, 23285, 23677, 24315, 24822, 25204, 25749, 26316, 26783, 27369, 27867, 28275,
    28844, 29353, 29891, 30315, 30912, 31349, 31872, 32370, 32887, 33517, 33986, 34447, 35013, 35448, 36013, 36582,
    36999, 37594, 38084, 38561, 39118, 39560, 40115, 40592, 41097, 41618, 42205, 42627, 43209, 43684, 44180, 44657,
    45183, 45718, 46232, 46703, 47309, 47819, 48290, 48803, 49320, 49821, 50298, 50827, 51308, 51852, 52366, 52916,
    53360, 53886] : List ℕ).map unpackPrefixTriangle,[],[⟨279,281⟩]⟩

private theorem prefixBase7_98 : Base 7 98 :=
  ⟨plan7_98,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_101 : MixedPlan := ⟨([4206, 4796, 5418, 5772, 6421, 6909, 7448, 7855, 8426, 8817, 9490, 9851, 10510, 10902, 11409, 12057,
    12422, 12944, 13433, 13950, 14555, 15130, 15476, 16084, 16636, 17018, 17573, 18076, 18557, 19190, 19680, 20222,
    20739, 21119, 21759, 22130, 22784, 23177, 23775, 24226, 24803, 25304, 25779, 26272, 26873, 27313, 27885, 28353,
    28887, 29415, 29899, 30382, 30832, 31457, 31910, 32385, 32877, 33524, 34031, 34424, 34949, 35469, 36080, 36495,
    37077, 37561, 38077, 38632, 39112, 39552, 40154, 40565, 41075, 41658, 42138, 42615, 43144, 43714, 44249, 44725,
    45194, 45700, 46228, 46796, 47253, 47796, 48291, 48823, 49358, 49775, 50300, 50840, 51364, 51871, 52394, 52920,
    53379, 53967, 54411, 54919, 55494] : List ℕ).map unpackPrefixTriangle,[],[⟨176,178⟩]⟩

private theorem prefixBase7_101 : Base 7 101 :=
  ⟨plan7_101,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_102 : MixedPlan := ⟨([4287, 4892, 5392, 5899, 6340, 6822, 7413, 7923, 8349, 8991, 9409, 9863, 10511, 11032, 11387, 11897,
    12477, 13077, 13454, 13955, 14470, 14970, 15512, 16137, 16647, 17024, 17668, 18136, 18579, 19136, 19581, 20229,
    20689, 21125, 21617, 22256, 22654, 23180, 23666, 24203, 24790, 25344, 25819, 26334, 26842, 27375, 27758, 28415,
    28791, 29296, 29917, 30452, 30831, 31482, 31996, 32459, 32952, 33412, 33972, 34511, 35033, 35565, 35960, 36519,
    37090, 37611, 38113, 38601, 39077, 39583, 40060, 40676, 41110, 41625, 42211, 42633, 43124, 43692, 44210, 44690,
    45183, 45683, 46278, 46769, 47222, 47804, 48257, 48834, 49288, 49820, 50325, 50864, 51412, 51842, 52419, 52923,
    53386, 53941, 54420, 54901, 55501, 56014] : List ℕ).map unpackPrefixTriangle,[],[⟨141,143⟩]⟩

private theorem prefixBase7_102 : Base 7 102 :=
  ⟨plan7_102,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_105 : MixedPlan := ⟨([4245, 4854, 5428, 5906, 6268, 6960, 7474, 7828, 8330, 8838, 9372, 10018, 10439, 11036, 11422, 12054,
    12564, 13098, 13432, 14092, 14549, 15111, 15621, 16130, 16527, 17149, 17529, 18049, 18572, 19103, 19595, 20206,
    20715, 21265, 21734, 22243, 22690, 23190, 23674, 24281, 24821, 25299, 25765, 26264, 26891, 27252, 27897, 28341,
    28881, 29371, 29921, 30408, 30970, 31360, 31915, 32387, 32951, 33394, 33978, 34525, 34958, 35451, 35975, 36537,
    36989, 37618, 38125, 38526, 39027, 39561, 40080, 40567, 41192, 41660, 42204, 42700, 43248, 43751, 44240, 44756,
    45216, 45695, 46241, 46758, 47274, 47757, 48300, 48866, 49284, 49846, 50360, 50911, 51318, 51865, 52402, 52929,
    53415, 53962, 54479, 54974, 55469, 55938, 56453, 56945, 57461] : List ℕ).map unpackPrefixTriangle,[],[⟨145,147⟩]⟩

private theorem prefixBase7_105 : Base 7 105 :=
  ⟨plan7_105,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_106 : MixedPlan := ⟨([4353, 4752, 5292, 5934, 6447, 6955, 7406, 7897, 8474, 8982, 9411, 10014, 10500, 10938, 11511, 11927,
    12580, 13094, 13461, 14107, 14612, 15144, 15508, 16043, 16633, 17140, 17542, 18077, 18596, 19216, 19741, 20137,
    20731, 21271, 21770, 22132, 22802, 23201, 23820, 24314, 24839, 25323, 25727, 26383, 26755, 27256, 27842, 28281,
    28786, 29427, 29841, 30368, 30966, 31355, 31879, 32394, 32894, 33427, 34033, 34462, 34935, 35495, 35980, 36574,
    37082, 37556, 38030, 38614, 39157, 39552, 40088, 40589, 41089, 41589, 42172, 42652, 43197, 43656, 44272, 44683,
    45235, 45690, 46265, 46788, 47266, 47779, 48271, 48772, 49383, 49829, 50342, 50818, 51333, 51866, 52423, 52861,
    53403, 53897, 54390, 54965, 55411, 56023, 56444, 56982, 57490, 58060] : List ℕ).map unpackPrefixTriangle,[],[⟨191,193⟩]⟩

private theorem prefixBase7_106 : Base 7 106 :=
  ⟨plan7_106,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_109 : MixedPlan := ⟨([4422, 4821, 5420, 5891, 6461, 6916, 7472, 7970, 8511, 9000, 9509, 10011, 10528, 11067, 11556, 11909,
    12476, 12993, 13444, 13947, 14485, 15051, 15558, 16010, 16659, 17098, 17600, 18215, 18708, 19159, 19750, 20206,
    20771, 21145, 21711, 22294, 22785, 23191, 23697, 24207, 24782, 25234, 25856, 26232, 26888, 27258, 27917, 28285,
    28799, 29451, 29947, 30438, 30982, 31353, 32010, 32464, 32947, 33461, 33955, 34423, 34989, 35470, 35984, 36491,
    37032, 37512, 38062, 38530, 39036, 39578, 40062, 40667, 41159, 41688, 42136, 42697, 43205, 43660, 44163, 44777,
    45221, 45716, 46235, 46751, 47251, 47778, 48257, 48806, 49336, 49900, 50336, 50852, 51385, 51879, 52396, 52877,
    53409, 53980, 54493, 54901, 55474, 55926, 56509, 57008, 57514, 57990, 58496, 59037, 59579] : List ℕ).map unpackPrefixTriangle,[],[⟨135,137⟩]⟩

private theorem prefixBase7_109 : Base 7 109 :=
  ⟨plan7_109,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_113 : MixedPlan := ⟨([4279, 4760, 5454, 5957, 6280, 6948, 7489, 7980, 8483, 9018, 9536, 10056, 10400, 11071, 11439, 12069,
    12561, 13099, 13582, 13986, 14612, 14995, 15524, 16037, 16638, 17050, 17575, 18075, 18578, 19196, 19587, 20240,
    20648, 21122, 21763, 22261, 22650, 23275, 23691, 24191, 24854, 25209, 25863, 26268, 26856, 27260, 27877, 28400,
    28939, 29341, 29932, 30439, 30848, 31458, 31907, 32437, 33050, 33500, 34007, 34483, 34948, 35523, 36088, 36629,
    36990, 37578, 38153, 38593, 39115, 39596, 40160, 40714, 41113, 41699, 42176, 42682, 43186, 43693, 44183, 44728,
    45185, 45777, 46220, 46735, 47262, 47826, 48367, 48773, 49373, 49823, 50301, 50811, 51341, 51923, 52369, 52942,
    53486, 53897, 54476, 54983, 55515, 55942, 56470, 56976, 57493, 57994, 58584, 59022, 59605, 60109, 60551, 61146,
    61652] : List ℕ).map unpackPrefixTriangle,[],[⟨341,343⟩]⟩

private theorem prefixBase7_113 : Base 7 113 :=
  ⟨plan7_113,MixedPlan.valid_of_check (by decide +kernel)⟩

theorem bounded7 (t : ℕ) (enough : t=0 ∨ 2*7-4<t) (small : ¬ grows 7 t) : Base 7 t := by
  have bound : t < 121 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  have enumerate : ∀ k : Fin 121, (k.val=0 ∨ 10<k.val) → ¬ grows 7 k.val → k.val ∈ [0, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 88, 89, 90, 92, 93, 94, 97, 98, 101, 102, 105, 106, 109, 113] := by
    simp only [grows,seed]
    decide +kernel
  have list : t ∈ [0, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 88, 89, 90, 92, 93, 94, 97, 98, 101, 102, 105, 106, 109, 113] := enumerate ⟨t,bound⟩ enough small
  simp only [List.mem_cons, List.not_mem_nil, or_false] at list
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prefixBase7_0
  · exact prefixBase7_11
  · exact prefixBase7_12
  · exact prefixBase7_13
  · exact prefixBase7_14
  · exact prefixBase7_15
  · exact prefixBase7_16
  · exact prefixBase7_17
  · exact prefixBase7_18
  · exact prefixBase7_20
  · exact prefixBase7_21
  · exact prefixBase7_22
  · exact prefixBase7_24
  · exact prefixBase7_25
  · exact prefixBase7_26
  · exact prefixBase7_28
  · exact prefixBase7_29
  · exact prefixBase7_30
  · exact prefixBase7_32
  · exact prefixBase7_33
  · exact prefixBase7_34
  · exact prefixBase7_36
  · exact prefixBase7_37
  · exact prefixBase7_38
  · exact prefixBase7_40
  · exact prefixBase7_41
  · exact prefixBase7_42
  · exact prefixBase7_44
  · exact prefixBase7_45
  · exact prefixBase7_46
  · exact prefixBase7_48
  · exact prefixBase7_49
  · exact prefixBase7_50
  · exact prefixBase7_52
  · exact prefixBase7_53
  · exact prefixBase7_54
  · exact prefixBase7_56
  · exact prefixBase7_57
  · exact prefixBase7_58
  · exact prefixBase7_60
  · exact prefixBase7_61
  · exact prefixBase7_62
  · exact prefixBase7_64
  · exact prefixBase7_65
  · exact prefixBase7_66
  · exact prefixBase7_68
  · exact prefixBase7_69
  · exact prefixBase7_70
  · exact prefixBase7_72
  · exact prefixBase7_73
  · exact prefixBase7_74
  · exact prefixBase7_76
  · exact prefixBase7_77
  · exact prefixBase7_78
  · exact prefixBase7_80
  · exact prefixBase7_81
  · exact prefixBase7_82
  · exact prefixBase7_84
  · exact prefixBase7_85
  · exact prefixBase7_86
  · exact prefixBase7_88
  · exact prefixBase7_89
  · exact prefixBase7_90
  · exact prefixBase7_92
  · exact prefixBase7_93
  · exact prefixBase7_94
  · exact prefixBase7_97
  · exact prefixBase7_98
  · exact prefixBase7_101
  · exact prefixBase7_102
  · exact prefixBase7_105
  · exact prefixBase7_106
  · exact prefixBase7_109
  · exact prefixBase7_113

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.Base w t := by
      apply MixedTable.extend_to_all _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.bounded7 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.realizes odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
end ChildH3
namespace ChildH4
open SharedTwoHams SharedTwoHams.TwoHams AlspachConjecture
/- MixedSmallCases -/
section
open SimpleGraph
namespace TwoHams.MixedSmall

private theorem from_certificate {n N w t q h a b : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (cert : ∃ P : MixedPlan, P.Valid N w t a b) (order : N=0 ∨ N=n)
    (qa : a ≤ q) (hb : b ≤ h) (total : w+3*t+4*q+h=n/2) (room : w+1 ≤ w+3*t+4*a+b) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  obtain ⟨P,ok⟩ := cert
  exact P.complete odd pairs order ok qa hb total room

private theorem c8_3_0_2_39 : ∃ P : MixedPlan, P.Valid 39 8 3 0 2 := by
  refine ⟨⟨[⟨9,13,17⟩, ⟨10,14,15⟩, ⟨11,12,16⟩],
      [],
      [⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_4_0_2_45 : ∃ P : MixedPlan, P.Valid 45 8 4 0 2 := by
  refine ⟨⟨[⟨9,13,22⟩, ⟨10,14,21⟩, ⟨11,15,19⟩, ⟨12,16,17⟩],
      [],
      [⟨18,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_5_0_2_51 : ∃ P : MixedPlan, P.Valid 51 8 5 0 2 := by
  refine ⟨⟨[⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩, ⟨13,18,20⟩, ⟨15,17,19⟩],
      [],
      [⟨21,22⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_6_0_2_57 : ∃ P : MixedPlan, P.Valid 57 8 6 0 2 := by
  refine ⟨⟨[⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,20,26⟩, ⟨12,13,25⟩, ⟨14,21,22⟩, ⟨15,18,24⟩],
      [],
      [⟨16,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_7_0_2_63 : ∃ P : MixedPlan, P.Valid 63 8 7 0 2 := by
  refine ⟨⟨[⟨9,22,31⟩, ⟨10,20,30⟩, ⟨11,18,29⟩, ⟨12,23,28⟩, ⟨14,24,25⟩, ⟨16,21,26⟩, ⟨17,19,27⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_8_0_2_69 : ∃ P : MixedPlan, P.Valid 69 8 8 0 2 := by
  refine ⟨⟨[⟨9,25,34⟩, ⟨10,23,33⟩, ⟨11,21,32⟩, ⟨12,19,31⟩, ⟨13,26,30⟩, ⟨14,15,29⟩, ⟨17,24,28⟩, ⟨20,22,27⟩],
      [],
      [⟨16,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_9_0_2_75 : ∃ P : MixedPlan, P.Valid 75 8 9 0 2 := by
  refine ⟨⟨[⟨9,28,37⟩, ⟨10,26,36⟩, ⟨11,24,35⟩, ⟨12,22,34⟩, ⟨13,20,33⟩, ⟨14,16,30⟩, ⟨18,25,32⟩, ⟨19,27,29⟩, ⟨21,23,31⟩],
      [],
      [⟨15,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_10_0_2_81 : ∃ P : MixedPlan, P.Valid 81 8 10 0 2 := by
  refine ⟨⟨[⟨9,31,40⟩, ⟨10,29,39⟩, ⟨11,27,38⟩, ⟨12,25,37⟩, ⟨13,23,36⟩, ⟨14,16,30⟩, ⟨15,17,32⟩, ⟨20,28,33⟩, ⟨21,26,34⟩, ⟨22,24,35⟩],
      [],
      [⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_11_0_2_87 : ∃ P : MixedPlan, P.Valid 87 8 11 0 2 := by
  refine ⟨⟨[⟨9,33,42⟩, ⟨10,34,43⟩, ⟨11,30,41⟩, ⟨12,14,26⟩, ⟨13,27,40⟩, ⟨15,16,31⟩, ⟨17,18,35⟩, ⟨19,32,36⟩, ⟨20,28,39⟩, ⟨21,29,37⟩, ⟨24,25,38⟩],
      [],
      [⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c8_12_0_2_93 : ∃ P : MixedPlan, P.Valid 93 8 12 0 2 := by
  refine ⟨⟨[⟨9,28,37⟩, ⟨10,32,42⟩, ⟨11,33,44⟩, ⟨12,35,46⟩, ⟨14,29,43⟩, ⟨15,23,38⟩, ⟨16,18,34⟩, ⟨17,19,36⟩, ⟨20,25,45⟩, ⟨21,31,41⟩, ⟨24,30,39⟩, ⟨26,27,40⟩],
      [],
      [⟨13,22⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short8_1 {n : ℕ} [NeZero n] (_odd : Odd n) (_pairs : ConsecutivePairs n)
    (q h : ℕ) (_hh : 2 ≤ h) (_total : 8+3*1+4*q+h=n/2)
    (_exc : ¬ Exceptional n 8 1 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 1 q 0 h) := by
  have := extra rfl; omega
private theorem short8_2 {n : ℕ} [NeZero n] (_odd : Odd n) (_pairs : ConsecutivePairs n)
    (q h : ℕ) (_hh : 2 ≤ h) (_total : 8+3*2+4*q+h=n/2)
    (_exc : ¬ Exceptional n 8 2 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 2 q 0 h) := by
  have := extra rfl; omega
private theorem short8_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 3 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 3 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_3_0_2_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 4 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 4 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_4_0_2_45 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_5 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*5+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 5 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 5 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_5_0_2_51 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_6 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*6+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 6 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 6 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_6_0_2_57 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_7 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*7+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 7 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 7≠1 ∧ 7≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 7 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_7_0_2_63 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_8 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*8+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 8 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 8≠1 ∧ 8≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 8 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_8_0_2_69 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_9 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*9+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 9 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 9≠1 ∧ 9≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 9 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_9_0_2_75 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_10 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*10+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 10 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 10≠1 ∧ 10≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 10 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_10_0_2_81 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_11 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*11+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 11 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 11≠1 ∧ 11≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 11 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_11_0_2_87 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem short8_12 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*12+4*q+h=n/2)
    (exc : ¬ Exceptional n 8 12 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 12≠1 ∧ 12≠2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 12 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact from_certificate odd pairs c8_12_0_2_93 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
theorem realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w t q h : ℕ) (hw : 8 ≤ w) (up : w ≤ 8) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ Exceptional n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact short8_1 odd pairs q h hh total exc extra
    · exact short8_2 odd pairs q h hh total exc extra
    · exact short8_3 odd pairs q h hh total exc extra
    · exact short8_4 odd pairs q h hh total exc extra
    · exact short8_5 odd pairs q h hh total exc extra
    · exact short8_6 odd pairs q h hh total exc extra
    · exact short8_7 odd pairs q h hh total exc extra
    · exact short8_8 odd pairs q h hh total exc extra
    · exact short8_9 odd pairs q h hh total exc extra
    · exact short8_10 odd pairs q h hh total exc extra
    · exact short8_11 odd pairs q h hh total exc extra
    · exact short8_12 odd pairs q h hh total exc extra

end TwoHams.MixedSmall
end

/- MixedSchedule -/
section
namespace TwoHams.MixedTable

def seed (w t : ℕ) :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then 0 else a+1+(v+3-a%4)%4

def grows (w t : ℕ) :=
  let s := seed w t
  s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s

def Base (w t : ℕ) := ∃ P : MixedPlan, P.Valid 0 w t 0 2

theorem extend_to_all {w : ℕ} (lookup : ∀ t, 4 ≤ w → w ≤ 8 → (t=0 ∨ 2*w-4<t) → ¬ grows w t → Base w t)
    {t : ℕ} (hw : 4 ≤ w) (up : w ≤ 8) (ht : t=0 ∨ 2*w-4<t) : Base w t := by
  by_cases large : grows w t
  · let s := seed w t
    have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := large
    have span : s=0 ∨ 2*w-4<s := by dsimp [s,seed]; split_ifs <;> omega
    have le : s ≤ 2*w := by dsimp [s,seed]; split_ifs <;> omega
    have early : ¬ grows w s := by unfold grows; omega
    obtain ⟨P,ok⟩ := lookup _ hw up span early
    have cong : (t-s)%4 = (2*((w+3*s+2)+1)-1)%4 := by
      dsimp [s,seed] at room ⊢
      split_ifs at room ⊢ <;> omega
    have block := odd_langford_triangles (by omega : 4 ≤ w+3*s+2+1) room.2 cong
    obtain ⟨Q,hQ⟩ := MixedPlan.with_triangle_block ok block
    exact ⟨Q,by simpa only [Nat.add_sub_of_le room.1] using hQ⟩
  · exact lookup t hw up ht large

end TwoHams.MixedTable
end

/- MixedPrefix8A -/
section
namespace TwoHams.MixedTable

private def unpackPrefixTriangle (code : ℕ) : TriangleRow :=
  ⟨code/512,code%512,code/512+code%512⟩

private def row8_0 : MixedPlan := ⟨([] : List ℕ).map unpackPrefixTriangle,[],[⟨9,10⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_0 : Base 8 0 :=
  ⟨row8_0,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_13 : MixedPlan := ⟨([4642, 5149, 5658, 6177, 6684, 7192, 7705, 8223, 8736, 9246, 9755, 10262, 10775] : List ℕ).map unpackPrefixTriangle,[],[⟨35,36⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_13 : Base 8 13 :=
  ⟨row8_13,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_14 : MixedPlan := ⟨([4641, 5150, 5659, 6173, 6695, 7205, 7715, 8223, 8736, 9244, 9752, 10265, 10775, 11290] : List ℕ).map unpackPrefixTriangle,[],[⟨34,36⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_14 : Base 8 14 :=
  ⟨row8_14,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_15 : MixedPlan := ⟨([4643, 5156, 5674, 6171, 6680, 7209, 7710, 8225, 8735, 9241, 9760, 10274, 10778, 11292, 11805] : List ℕ).map unpackPrefixTriangle,[],[⟨38,40⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_15 : Base 8 15 :=
  ⟨row8_15,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_16 : MixedPlan := ⟨([4644, 5147, 5665, 6190, 6682, 7209, 7712, 8230, 8744, 9246, 9762, 10271, 10787, 11292, 11805, 12313] : List ℕ).map unpackPrefixTriangle,[],[⟨42,43⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_16 : Base 8 16 :=
  ⟨row8_16,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_17 : MixedPlan := ⟨([4660, 5160, 5669, 6185, 6688, 7212, 7719, 8219, 8733, 9258, 9756, 10271, 10790, 11298, 11802, 12321,
    12830] : List ℕ).map unpackPrefixTriangle,[],[⟨35,36⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_17 : Base 8 17 :=
  ⟨row8_17,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_18 : MixedPlan := ⟨([4643, 5158, 5683, 6193, 6703, 7209, 7707, 8228, 8733, 9261, 9768, 10273, 10795, 11292, 11807, 12322,
    12832, 13342] : List ℕ).map unpackPrefixTriangle,[],[⟨37,39⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_18 : Base 8 18 :=
  ⟨row8_18,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_19 : MixedPlan := ⟨([4644, 5151, 5671, 6198, 6699, 7212, 7732, 8240, 8750, 9263, 9758, 10282, 10784, 11293, 11813, 12321,
    12834, 13347, 13852] : List ℕ).map unpackPrefixTriangle,[],[⟨38,40⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_19 : Base 8 19 :=
  ⟨row8_19,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_20 : MixedPlan := ⟨([4663, 5159, 5689, 6184, 6690, 7200, 7731, 8246, 8754, 9259, 9757, 10285, 10787, 11300, 11806, 12326,
    12844, 13349, 13857, 14367] : List ℕ).map unpackPrefixTriangle,[],[⟨41,42⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_20 : Base 8 20 :=
  ⟨row8_20,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_22 : MixedPlan := ⟨([4658, 5176, 5663, 6208, 6714, 7228, 7716, 8244, 8749, 9253, 9763, 10273, 10798, 11311, 11814, 12337,
    12832, 13351, 13872, 14380, 14882, 15400] : List ℕ).map unpackPrefixTriangle,[],[⟨41,43⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_22 : Base 8 22 :=
  ⟨row8_22,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_23 : MixedPlan := ⟨([4652, 5180, 5700, 6186, 6699, 7205, 7714, 8254, 8751, 9256, 9766, 10286, 10802, 11319, 11828, 12333,
    12848, 13345, 13860, 14375, 14880, 15395, 15913] : List ℕ).map unpackPrefixTriangle,[],[⟨74,76⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_23 : Base 8 23 :=
  ⟨row8_23,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_24 : MixedPlan := ⟨([4645, 5161, 5693, 6212, 6718, 7235, 7724, 8234, 8737, 9271, 9766, 10296, 10805, 11324, 11830, 12328,
    12845, 13355, 13876, 14371, 14897, 15396, 15906, 16423] : List ℕ).map unpackPrefixTriangle,[],[⟨47,48⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_24 : Base 8 24 :=
  ⟨row8_24,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_26 : MixedPlan := ⟨([4656, 5159, 5673, 6217, 6727, 7237, 7747, 8257, 8746, 9262, 9789, 10295, 10808, 11304, 11839, 12338,
    12835, 13365, 13875, 14380, 14906, 15396, 15909, 16422, 16939, 17462] : List ℕ).map unpackPrefixTriangle,[],[⟨45,47⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_26 : Base 8 26 :=
  ⟨row8_26,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_27 : MixedPlan := ⟨([4686, 5161, 5676, 6189, 6699, 7204, 7754, 8260, 8770, 9274, 9800, 10282, 10811, 11324, 11839, 12335,
    12852, 13350, 13870, 14373, 14909, 15409, 15911, 16437, 16944, 17462, 17960] : List ℕ).map unpackPrefixTriangle,[],[⟨67,69⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_27 : Base 8 27 :=
  ⟨row8_27,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_28 : MixedPlan := ⟨([4693, 5203, 5713, 6223, 6696, 7227, 7734, 8263, 8764, 9260, 9776, 10285, 10820, 11316, 11825, 12325,
    12863, 13350, 13863, 14394, 14889, 15406, 15923, 16427, 16943, 17458, 17975, 18474] : List ℕ).map unpackPrefixTriangle,[],[⟨56,57⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_28 : Base 8 28 :=
  ⟨row8_28,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_30 : MixedPlan := ⟨([4671, 5167, 5677, 6217, 6698, 7212, 7763, 8276, 8753, 9275, 9804, 10300, 10795, 11329, 11846, 12342,
    12874, 13383, 13876, 14376, 14915, 15399, 15933, 16446, 16944, 17449, 17971, 18478, 18997, 19506] : List ℕ).map unpackPrefixTriangle,[],[⟨89,91⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_30 : Base 8 30 :=
  ⟨row8_30,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_31 : MixedPlan := ⟨([4651, 5180, 5695, 6191, 6746, 7212, 7766, 8245, 8787, 9300, 9801, 10315, 10824, 11320, 11847, 12343,
    12841, 13374, 13888, 14390, 14899, 15427, 15940, 16441, 16961, 17450, 17981, 18477, 18984, 19505, 20014] : List ℕ).map unpackPrefixTriangle,[],[⟨48,50⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_31 : Base 8 31 :=
  ⟨row8_31,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_32 : MixedPlan := ⟨([4705, 5161, 5689, 6223, 6745, 7217, 7758, 8275, 8785, 9269, 9803, 10287, 10804, 11319, 11838, 12338,
    12844, 13382, 13884, 14392, 14891, 15406, 15936, 16442, 16955, 17462, 17965, 18497, 19010, 19504, 20029, 20522] : List ℕ).map unpackPrefixTriangle,[],[⟨104,105⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_32 : Base 8 32 :=
  ⟨row8_32,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_34 : MixedPlan := ⟨([4669, 5221, 5731, 6241, 6751, 7261, 7771, 8281, 8771, 9263, 9809, 10306, 10814, 11320, 11825, 12351,
    12851, 13365, 13872, 14388, 14917, 15424, 15915, 16429, 16967, 17462, 17988, 18478, 18999, 19514, 20041, 20530,
    21036, 21564] : List ℕ).map unpackPrefixTriangle,[],[⟨57,59⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_34 : Base 8 34 :=
  ⟨row8_34,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_35 : MixedPlan := ⟨([4714, 5224, 5734, 6244, 6701, 7224, 7745, 8251, 8794, 9299, 9820, 10318, 10840, 11327, 11837, 12341,
    12849, 13391, 13890, 14380, 14895, 15433, 15927, 16448, 16944, 17468, 17982, 18478, 18994, 19507, 20020, 20548,
    21046, 21561, 22083] : List ℕ).map unpackPrefixTriangle,[],[⟨69,71⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_35 : Base 8 35 :=
  ⟨row8_35,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_36 : MixedPlan := ⟨([4657, 5194, 5707, 6189, 6759, 7214, 7730, 8288, 8791, 9311, 9806, 10292, 10846, 11315, 11838, 12369,
    12876, 13379, 13887, 14418, 14928, 15421, 15943, 16452, 16955, 17462, 18003, 18485, 19021, 19535, 20037, 20546,
    21062, 21560, 22080, 22583] : List ℕ).map unpackPrefixTriangle,[],[⟨47,48⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_36 : Base 8 36 :=
  ⟨row8_36,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_38 : MixedPlan := ⟨([4660, 5177, 5738, 6253, 6721, 7266, 7783, 8251, 8767, 9312, 9779, 10330, 10839, 11361, 11830, 12337,
    12858, 13365, 13908, 14424, 14914, 15452, 15922, 16456, 16964, 17463, 17967, 18501, 19030, 19520, 20053, 20540,
    21066, 21575, 22072, 22604, 23102, 23600] : List ℕ).map unpackPrefixTriangle,[],[⟨91,93⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_38 : Base 8 38 :=
  ⟨row8_38,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_39 : MixedPlan := ⟨([4679, 5171, 5742, 6198, 6735, 7223, 7791, 8250, 8804, 9318, 9784, 10308, 10855, 11358, 11849, 12350,
    12881, 13376, 13919, 14395, 14933, 15457, 15950, 16467, 16968, 17478, 17969, 18509, 19026, 19516, 20020, 20547,
    21040, 21580, 22066, 22585, 23103, 23605, 24129] : List ℕ).map unpackPrefixTriangle,[],[⟨123,125⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_39 : Base 8 39 :=
  ⟨row8_39,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_40 : MixedPlan := ⟨([4661, 5174, 5737, 6259, 6769, 7279, 7789, 8283, 8772, 9318, 9798, 10299, 10818, 11354, 11828, 12374,
    12863, 13379, 13875, 14437, 14917, 15433, 15933, 16434, 16977, 17480, 17980, 18515, 19015, 19512, 20033, 20557,
    21050, 21559, 22073, 22602, 23116, 23636, 24113, 24656] : List ℕ).map unpackPrefixTriangle,[],[⟨122,123⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_40 : Base 8 40 :=
  ⟨row8_40,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_42 : MixedPlan := ⟨([4670, 5245, 5755, 6264, 6739, 7285, 7737, 8305, 8815, 9306, 9827, 10342, 10811, 11329, 11834, 12342,
    12863, 13368, 13921, 14413, 14952, 15433, 15948, 16452, 16947, 17463, 18006, 18506, 19008, 19554, 20059, 20533,
    21067, 21589, 22068, 22598, 23107, 23612, 24143, 24637, 25154, 25669] : List ℕ).map unpackPrefixTriangle,[],[⟨92,94⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_42 : Base 8 42 :=
  ⟨row8_42,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_43 : MixedPlan := ⟨([4673, 5222, 5684, 6235, 6778, 7288, 7748, 8308, 8818, 9327, 9836, 10298, 10824, 11361, 11860, 12352,
    12869, 13425, 13886, 14389, 14914, 15440, 15942, 16438, 16955, 17507, 18002, 18492, 19044, 19546, 20044, 20565,
    21049, 21571, 22103, 22589, 23119, 23629, 24135, 24649, 25143, 25656, 26187] : List ℕ).map unpackPrefixTriangle,[],[⟨136,138⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_43 : Base 8 43 :=
  ⟨row8_43,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_44 : MixedPlan := ⟨([4736, 5231, 5694, 6204, 6770, 7292, 7761, 8315, 8820, 9269, 9811, 10296, 10871, 11339, 11858, 12405,
    12878, 13376, 13912, 14403, 14913, 15421, 15972, 16458, 16962, 17492, 17974, 18530, 19036, 19526, 20055, 20549,
    21071, 21584, 22074, 22596, 23125, 23638, 24121, 24653, 25181, 25663, 26171, 26679] : List ℕ).map unpackPrefixTriangle,[],[⟨135,136⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_44 : Base 8 44 :=
  ⟨row8_44,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_46 : MixedPlan := ⟨([4664, 5232, 5720, 6203, 6787, 7241, 7807, 8317, 8827, 9336, 9845, 10354, 10815, 11336, 11850, 12390,
    12875, 13395, 13879, 14421, 14943, 15451, 15978, 16442, 16964, 17470, 17977, 18525, 19054, 19522, 20075, 20556,
    21059, 21581, 22076, 22589, 23110, 23641, 24128, 24656, 25157, 25698, 26193, 26702, 27222, 27727] : List ℕ).map unpackPrefixTriangle,[],[⟨143,145⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_46 : Base 8 46 :=
  ⟨row8_46,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_47 : MixedPlan := ⟨([4738, 5189, 5691, 6268, 6717, 7236, 7796, 8248, 8790, 9299, 9819, 10304, 10869, 11354, 11887, 12409,
    12915, 13435, 13882, 14441, 14946, 15480, 15929, 16459, 16956, 17502, 18017, 18540, 19058, 19518, 20072, 20553,
    21073, 21603, 22079, 22593, 23142, 23641, 24159, 24653, 25168, 25687, 26179, 26720, 27202, 27740, 28231] : List ℕ).map unpackPrefixTriangle,[],[⟨76,78⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_47 : Base 8 47 :=
  ⟨row8_47,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_48 : MixedPlan := ⟨([4704, 5263, 5773, 6283, 6735, 7303, 7813, 8323, 8773, 9342, 9851, 10360, 10869, 11396, 11848, 12358,
    12858, 13374, 13899, 14399, 14930, 15436, 15971, 16465, 17000, 17467, 18000, 18521, 19008, 19564, 20039, 20547,
    21065, 21591, 22100, 22606, 23140, 23642, 24167, 24637, 25173, 25674, 26189, 26690, 27204, 27713, 28217, 28732] : List ℕ).map unpackPrefixTriangle,[],[⟨97,98⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_48 : Base 8 48 :=
  ⟨row8_48,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_50 : MixedPlan := ⟨([4684, 5180, 5700, 6215, 6715, 7271, 7749, 8270, 8843, 9356, 9850, 10370, 10867, 11396, 11902, 12389,
    12864, 13432, 13906, 14413, 14954, 15427, 15937, 16500, 16982, 17516, 18032, 18507, 19036, 19570, 20063, 20568,
    21055, 21595, 22096, 22615, 23140, 23650, 24138, 24666, 25198, 25693, 26174, 26723, 27243, 27721, 28262, 28753,
    29245, 29762] : List ℕ).map unpackPrefixTriangle,[],[⟨153,155⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_50 : Base 8 50 :=
  ⟨row8_50,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_51 : MixedPlan := ⟨([4762, 5272, 5782, 6205, 6802, 7233, 7822, 8262, 8772, 9320, 9839, 10369, 10840, 11400, 11896, 12420,
    12926, 13378, 13891, 14408, 14922, 15465, 15954, 16499, 16956, 17499, 18003, 18527, 19024, 19555, 20039, 20567,
    21099, 21568, 22117, 22603, 23136, 23630, 24172, 24673, 25178, 25684, 26201, 26700, 27199, 27717, 28258, 28749,
    29265, 29798, 30270] : List ℕ).map unpackPrefixTriangle,[],[⟨112,114⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_51 : Base 8 51 :=
  ⟨row8_51,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_52 : MixedPlan := ⟨([4692, 5275, 5698, 6205, 6759, 7239, 7744, 8262, 8776, 9361, 9796, 10345, 10890, 11362, 11903, 12425,
    12897, 13418, 13936, 14419, 14911, 15474, 16001, 16514, 17003, 17525, 18051, 18531, 19054, 19582, 20087, 20589,
    21059, 21605, 22129, 22632, 23128, 23642, 24138, 24651, 25157, 25691, 26207, 26700, 27198, 27748, 28262, 28750,
    29280, 29790, 30273, 30802] : List ℕ).map unpackPrefixTriangle,[],[⟨80,81⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_52 : Base 8 52 :=
  ⟨row8_52,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_54 : MixedPlan := ⟨([4692, 5264, 5764, 6242, 6809, 7256, 7746, 8270, 8776, 9327, 9867, 10392, 10844, 11332, 11840, 12424,
    12946, 13454, 13964, 14407, 14966, 15480, 15948, 16501, 16987, 17505, 17994, 18566, 19029, 19559, 20037, 20596,
    21120, 21599, 22099, 22629, 23154, 23667, 24129, 24651, 25158, 25680, 26216, 26697, 27218, 27727, 28256, 28778,
    29284, 29759, 30313, 30787, 31309, 31830] : List ℕ).map unpackPrefixTriangle,[],[⟨163,165⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_54 : Base 8 54 :=
  ⟨row8_54,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_55 : MixedPlan := ⟨([4749, 5255, 5704, 6219, 6727, 7326, 7814, 8262, 8826, 9362, 9797, 10387, 10820, 11342, 11908, 12417,
    12926, 13430, 13890, 14476, 14930, 15425, 15979, 16517, 17038, 17531, 17999, 18506, 19035, 19554, 20098, 20557,
    21072, 21589, 22097, 22627, 23165, 23625, 24154, 24689, 25155, 25704, 26213, 26720, 27245, 27750, 28236, 28736,
    29287, 29801, 30323, 30826, 31344, 31841, 32364] : List ℕ).map unpackPrefixTriangle,[],[⟨92,94⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_55 : Base 8 55 :=
  ⟨row8_55,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_56 : MixedPlan := ⟨([4694, 5250, 5793, 6309, 6733, 7311, 7839, 8347, 8843, 9366, 9800, 10384, 10868, 11402, 11911, 12362,
    12929, 13400, 13890, 14477, 14967, 15438, 15954, 16453, 16969, 17476, 18012, 18511, 19033, 19543, 20039, 20616,
    21075, 21632, 22136, 22633, 23137, 23628, 24134, 24680, 25184, 25703, 26193, 26747, 27216, 27760, 28267, 28737,
    29278, 29805, 30283, 30838, 31317, 31855, 32340, 32835] : List ℕ).map unpackPrefixTriangle,[],[⟨99,100⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_56 : Base 8 56 :=
  ⟨row8_56,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_58 : MixedPlan := ⟨([4781, 5275, 5733, 6295, 6803, 7318, 7826, 8348, 8794, 9309, 9887, 10378, 10844, 11339, 11867, 12358,
    12881, 13389, 13895, 14416, 15000, 15500, 15995, 16456, 17025, 17484, 18016, 18505, 19026, 19534, 20070, 20608,
    21117, 21604, 22121, 22658, 23174, 23651, 24200, 24697, 25223, 25689, 26232, 26739, 27210, 27770, 28248, 28796,
    29302, 29775, 30275, 30837, 31315, 31839, 32325, 32853, 33348, 33879] : List ℕ).map unpackPrefixTriangle,[],[⟨84,86⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_58 : Base 8 58 :=
  ⟨row8_58,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_59 : MixedPlan := ⟨([4716, 5199, 5708, 6315, 6825, 7246, 7760, 8336, 8785, 9382, 9816, 10395, 10836, 11333, 11914, 12363,
    12885, 13431, 13970, 14494, 14987, 15487, 16026, 16516, 17044, 17504, 18041, 18547, 19079, 19565, 20094, 20580,
    21075, 21605, 22110, 22618, 23137, 23665, 24167, 24650, 25192, 25712, 26189, 26697, 27206, 27781, 28246, 28786,
    29290, 29767, 30301, 30840, 31350, 31860, 32324, 32840, 33382, 33903, 34386] : List ℕ).map unpackPrefixTriangle,[],[⟨174,176⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_59 : Base 8 59 :=
  ⟨row8_59,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_60 : MixedPlan := ⟨([4768, 5194, 5788, 6316, 6778, 7319, 7850, 8315, 8777, 9331, 9804, 10339, 10918, 11339, 11867, 12432,
    12964, 13465, 13960, 14429, 14927, 15456, 15966, 16455, 16965, 17490, 18068, 18569, 19089, 19561, 20046, 20614,
    21062, 21642, 22114, 22641, 23127, 23694, 24141, 24683, 25200, 25728, 26242, 26724, 27254, 27752, 28280, 28778,
    29313, 29797, 30280, 30800, 31318, 31836, 32383, 32853, 33361, 33902, 34387, 34925] : List ℕ).map unpackPrefixTriangle,[],[⟨88,89⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_60 : Base 8 60 :=
  ⟨row8_60,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_62 : MixedPlan := ⟨([4776, 5223, 5731, 6326, 6827, 7340, 7845, 8350, 8805, 9304, 9887, 10318, 10912, 11418, 11928, 12399,
    12877, 13393, 13906, 14493, 14988, 15523, 15957, 16522, 16980, 17479, 18064, 18569, 19068, 19568, 20072, 20631,
    21085, 21577, 22137, 22650, 23148, 23648, 24158, 24724, 25171, 25686, 26191, 26721, 27250, 27720, 28260, 28761,
    29258, 29771, 30288, 30807, 31361, 31869, 32376, 32896, 33371, 33915, 34399, 34943, 35447, 35916] : List ℕ).map unpackPrefixTriangle,[],[⟨90,92⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_62 : Base 8 62 :=
  ⟨row8_62,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_63 : MixedPlan := ⟨([4689, 5215, 5803, 6329, 6730, 7335, 7858, 8314, 8776, 9302, 9896, 10396, 10914, 11342, 11855, 12405,
    12950, 13460, 13969, 14411, 14988, 15507, 16007, 16460, 16995, 17500, 18021, 18516, 19035, 19609, 20056, 20639,
    21143, 21619, 22153, 22680, 23150, 23666, 24147, 24670, 25170, 25739, 26205, 26770, 27216, 27755, 28269, 28770,
    29261, 29808, 30314, 30833, 31329, 31868, 32377, 32853, 33405, 33921, 34400, 34927, 35447, 35913, 36475] : List ℕ).map unpackPrefixTriangle,[],[⟨116,118⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_63 : Base 8 63 :=
  ⟨row8_63,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_64 : MixedPlan := ⟨([4781, 5306, 5793, 6236, 6734, 7339, 7830, 8276, 8882, 9386, 9822, 10326, 10921, 11401, 11884, 12417,
    12927, 13401, 13914, 14411, 14929, 15494, 16040, 16532, 16970, 17488, 18061, 18594, 19091, 19595, 20084, 20562,
    21125, 21587, 22117, 22607, 23158, 23625, 24166, 24664, 25193, 25696, 26221, 26769, 27266, 27745, 28284, 28810,
    29269, 29839, 30336, 30818, 31364, 31884, 32368, 32861, 33415, 33918, 34403, 34937, 35415, 35951, 36472, 36959] : List ℕ).map unpackPrefixTriangle,[],[⟨76,77⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_64 : Base 8 64 :=
  ⟨row8_64,MixedPlan.valid_of_check (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bounded8A (t : ℕ) (enough : t=0 ∨ 12<t) (small : ¬ grows 8 t) (piece : t<65) : Base 8 t := by
  have bound : t < 141 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  have enumerate : ∀ k : Fin 141, (k.val=0 ∨ 12<k.val) → ¬ grows 8 k.val → (k.val<65) → k.val ∈ [0, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64] := by
    simp only [grows,seed]
    decide +kernel
  have vals : t ∈ [0, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64] := enumerate ⟨t,bound⟩ enough small piece
  simp only [List.mem_cons, List.not_mem_nil, or_false] at vals
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact base8_0
  · exact base8_13
  · exact base8_14
  · exact base8_15
  · exact base8_16
  · exact base8_17
  · exact base8_18
  · exact base8_19
  · exact base8_20
  · exact base8_22
  · exact base8_23
  · exact base8_24
  · exact base8_26
  · exact base8_27
  · exact base8_28
  · exact base8_30
  · exact base8_31
  · exact base8_32
  · exact base8_34
  · exact base8_35
  · exact base8_36
  · exact base8_38
  · exact base8_39
  · exact base8_40
  · exact base8_42
  · exact base8_43
  · exact base8_44
  · exact base8_46
  · exact base8_47
  · exact base8_48
  · exact base8_50
  · exact base8_51
  · exact base8_52
  · exact base8_54
  · exact base8_55
  · exact base8_56
  · exact base8_58
  · exact base8_59
  · exact base8_60
  · exact base8_62
  · exact base8_63
  · exact base8_64

end TwoHams.MixedTable
end

/- MixedPrefix8B -/
section
namespace TwoHams.MixedTable

private def row8_66 : MixedPlan := ⟨([4692, 5225, 5825, 6272, 6741, 7353, 7790, 8287, 8893, 9396, 9815, 10427, 10925, 11432, 11941, 12450,
    12959, 13468, 13978, 14487, 14997, 15496, 16016, 16476, 17059, 17488, 18028, 18531, 19045, 19539, 20071, 20571,
    21069, 21617, 22176, 22689, 23129, 23659, 24154, 24673, 25236, 25758, 26235, 26741, 27230, 27726, 28235, 28792,
    29284, 29815, 30320, 30824, 31371, 31823, 32365, 32895, 33361, 33918, 34420, 34918, 35461, 35922, 36448, 36993,
    37498, 37964] : List ℕ).map unpackPrefixTriangle,[],[⟨86,88⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_66 : Base 8 66 :=
  ⟨row8_66,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_67 : MixedPlan := ⟨([4767, 5207, 5715, 6311, 6846, 7263, 7862, 8338, 8790, 9306, 9824, 10403, 10906, 11364, 11948, 12453,
    12918, 13425, 13909, 14488, 15029, 15536, 15951, 16554, 17067, 17565, 18094, 18510, 19026, 19587, 20070, 20641,
    21085, 21602, 22097, 22677, 23191, 23644, 24175, 24701, 25189, 25716, 26260, 26700, 27269, 27754, 28237, 28760,
    29283, 29785, 30343, 30837, 31358, 31867, 32398, 32888, 33407, 33937, 34425, 34946, 35412, 35977, 36481, 37000,
    37467, 37992, 38480] : List ℕ).map unpackPrefixTriangle,[],[⟨105,107⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_67 : Base 8 67 :=
  ⟨row8_67,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_68 : MixedPlan := ⟨([4785, 5203, 5833, 6236, 6774, 7363, 7873, 8312, 8799, 9376, 9909, 10319, 10834, 11438, 11947, 12471,
    12965, 13474, 13904, 14422, 15003, 15535, 15960, 16543, 17006, 17572, 18064, 18519, 19111, 19610, 20068, 20596,
    21086, 21594, 22113, 22636, 23141, 23679, 24227, 24700, 25241, 25711, 26246, 26729, 27249, 27732, 28275, 28774,
    29275, 29785, 30286, 30805, 31360, 31895, 32373, 32918, 33357, 33913, 34413, 34897, 35458, 35981, 36450, 36960,
    37509, 38017, 38522, 39018] : List ℕ).map unpackPrefixTriangle,[],[⟨125,126⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_68 : Base 8 68 :=
  ⟨row8_68,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_70 : MixedPlan := ⟨([4815, 5278, 5726, 6235, 6756, 7373, 7878, 8385, 8793, 9371, 9824, 10403, 10922, 11352, 11938, 12387,
    12907, 13481, 14012, 14429, 14935, 15461, 15958, 16474, 17071, 17526, 18097, 18592, 19074, 19564, 20048, 20660,
    21125, 21665, 22152, 22648, 23184, 23634, 24217, 24725, 25215, 25692, 26271, 26750, 27284, 27745, 28297, 28781,
    29341, 29794, 30287, 30832, 31316, 31825, 32397, 32870, 33409, 33916, 34387, 34950, 35413, 35987, 36487, 37003,
    37490, 38013, 38511, 39007, 39528, 40076] : List ℕ).map unpackPrefixTriangle,[],[⟨182,184⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_70 : Base 8 70 :=
  ⟨row8_70,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_71 : MixedPlan := ⟨([4780, 5235, 5715, 6241, 6846, 7275, 7771, 8288, 8804, 9392, 9813, 10418, 10948, 11461, 11975, 12468,
    12977, 13396, 14011, 14438, 14943, 15446, 16061, 16557, 17071, 17560, 18091, 18525, 19102, 19603, 20048, 20633,
    21118, 21632, 22134, 22620, 23163, 23640, 24196, 24687, 25257, 25714, 26243, 26746, 27271, 27785, 28259, 28823,
    29271, 29801, 30306, 30860, 31333, 31847, 32338, 32917, 33430, 33938, 34393, 34971, 35470, 35979, 36465, 36984,
    37524, 38015, 38508, 39002, 39557, 40074, 40529] : List ℕ).map unpackPrefixTriangle,[],[⟨141,143⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_71 : Base 8 71 :=
  ⟨row8_71,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_72 : MixedPlan := ⟨([4709, 5332, 5818, 6337, 6759, 7344, 7882, 8284, 8835, 9360, 9929, 10329, 10843, 11366, 11928, 12392,
    12963, 13419, 13910, 14519, 14930, 15511, 16054, 16548, 17055, 17495, 18014, 18522, 19116, 19598, 20066, 20576,
    21145, 21609, 22122, 22653, 23213, 23640, 24242, 24699, 25265, 25739, 26280, 26780, 27282, 27818, 28259, 28790,
    29342, 29861, 30353, 30847, 31332, 31837, 32399, 32883, 33418, 33911, 34444, 34948, 35425, 35954, 36502, 36959,
    37498, 38005, 38541, 38993, 39507, 40056, 40583, 41090] : List ℕ).map unpackPrefixTriangle,[],[⟨84,85⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_72 : Base 8 72 :=
  ⟨row8_72,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_74 : MixedPlan := ⟨([4696, 5254, 5748, 6352, 6758, 7329, 7895, 8389, 8903, 9355, 9833, 10333, 10902, 11432, 11962, 12493,
    12887, 13403, 14015, 14510, 15033, 15456, 15983, 16544, 17074, 17502, 18023, 18527, 19050, 19565, 20105, 20580,
    21144, 21686, 22204, 22657, 23220, 23733, 24153, 24660, 25174, 25753, 26284, 26773, 27234, 27804, 28337, 28838,
    29339, 29866, 30366, 30824, 31378, 31903, 32397, 32867, 33398, 33893, 34424, 34946, 35438, 35932, 36435, 36986,
    37509, 38033, 38525, 39031, 39531, 40084, 40538, 41045, 41580, 42098] : List ℕ).map unpackPrefixTriangle,[],[⟨121,123⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_74 : Base 8 74 :=
  ⟨row8_74,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_75 : MixedPlan := ⟨([4699, 5335, 5825, 6360, 6841, 7388, 7790, 8298, 8890, 9309, 9817, 10324, 10868, 11415, 11964, 12387,
    12888, 13410, 13909, 14422, 14938, 15475, 15967, 16562, 17085, 17550, 18094, 18619, 19053, 19590, 20109, 20608,
    21122, 21683, 22178, 22703, 23197, 23718, 24165, 24728, 25182, 25756, 26294, 26716, 27275, 27825, 28300, 28830,
    29317, 29799, 30313, 30841, 31368, 31851, 32376, 32928, 33382, 33910, 34436, 34966, 35424, 35999, 36507, 36993,
    37473, 38005, 38538, 38999, 39555, 40085, 40601, 41087, 41626, 42119, 42643] : List ℕ).map unpackPrefixTriangle,[],[⟨194,196⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_75 : Base 8 75 :=
  ⟨row8_75,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_76 : MixedPlan := ⟨([4698, 5228, 5733, 6362, 6748, 7263, 7840, 8292, 8840, 9319, 9931, 10454, 10846, 11397, 11882, 12497,
    12976, 13416, 13949, 14520, 14967, 15553, 16031, 16579, 16983, 17574, 18116, 18615, 19124, 19553, 20061, 20568,
    21177, 21661, 22143, 22691, 23219, 23698, 24205, 24743, 25277, 25731, 26226, 26709, 27281, 27810, 28334, 28758,
    29338, 29874, 30310, 30846, 31403, 31851, 32428, 32932, 33420, 33930, 34393, 34950, 35472, 35938, 36491, 36974,
    37523, 38001, 38522, 39061, 39541, 40079, 40606, 41071, 41568, 42075, 42619, 43132] : List ℕ).map unpackPrefixTriangle,[],[⟨150,151⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_76 : Base 8 76 :=
  ⟨row8_76,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_78 : MixedPlan := ⟨([4822, 5236, 5743, 6338, 6881, 7370, 7788, 8388, 8930, 9326, 9843, 10352, 10871, 11378, 11975, 12493,
    12963, 13432, 14034, 14521, 15030, 15481, 16002, 16587, 17105, 17589, 18009, 18523, 19104, 19543, 20058, 20635,
    21084, 21597, 22112, 22682, 23187, 23683, 24250, 24759, 25229, 25757, 26282, 26776, 27284, 27813, 28332, 28816,
    29272, 29846, 30379, 30896, 31399, 31838, 32357, 32863, 33377, 33894, 34403, 34989, 35503, 36009, 36465, 36970,
    37494, 37988, 38543, 39029, 39527, 40078, 40601, 41097, 41570, 42142, 42600, 43113, 43669, 44170] : List ℕ).map unpackPrefixTriangle,[],[⟨107,109⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_78 : Base 8 78 :=
  ⟨row8_78,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_79 : MixedPlan := ⟨([4842, 5258, 5867, 6241, 6748, 7288, 7910, 8288, 8802, 9341, 9928, 10361, 10859, 11471, 11980, 12508,
    12998, 13495, 13998, 14550, 14948, 15545, 15995, 16564, 17000, 17579, 18093, 18602, 19060, 19570, 20104, 20591,
    21098, 21683, 22211, 22616, 23198, 23646, 24206, 24715, 25207, 25763, 26300, 26737, 27238, 27805, 28249, 28848,
    29353, 29797, 30390, 30810, 31363, 31906, 32359, 32935, 33406, 33973, 34465, 34988, 35461, 35964, 36445, 36991,
    37493, 37998, 38522, 39072, 39569, 40054, 40594, 41090, 41628, 42119, 42591, 43157, 43628, 44123, 44643] : List ℕ).map unpackPrefixTriangle,[],[⟨216,218⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_79 : Base 8 79 :=
  ⟨row8_79,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_80 : MixedPlan := ⟨([4747, 5330, 5773, 6359, 6889, 7399, 7909, 8318, 8929, 9377, 9947, 10332, 10965, 11364, 11983, 12492,
    13023, 13443, 13951, 14474, 14955, 15465, 16058, 16602, 17045, 17586, 18096, 18526, 19150, 19626, 20076, 20645,
    21094, 21701, 22117, 22618, 23135, 23720, 24233, 24673, 25198, 25721, 26287, 26796, 27234, 27752, 28341, 28771,
    29317, 29805, 30396, 30897, 31392, 31869, 32402, 32953, 33399, 33929, 34432, 34948, 35452, 35969, 36475, 37014,
    37538, 38006, 38489, 39032, 39587, 40049, 40601, 41063, 41565, 42075, 42602, 43104, 43676, 44147, 44655, 45170] : List ℕ).map unpackPrefixTriangle,[],[⟨116,117⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_80 : Base 8 80 :=
  ⟨row8_80,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_82 : MixedPlan := ⟨([4774, 5225, 5875, 6377, 6825, 7338, 7819, 8431, 8806, 9326, 9962, 10353, 10979, 11384, 11990, 12382,
    12897, 13433, 14039, 14548, 15048, 15554, 16069, 16573, 16989, 17522, 18023, 18628, 19048, 19554, 20140, 20660,
    21202, 21703, 22208, 22693, 23132, 23755, 24219, 24729, 25188, 25773, 26247, 26770, 27245, 27799, 28255, 28799,
    29308, 29855, 30342, 30864, 31396, 31856, 32388, 32864, 33403, 33932, 34483, 34979, 35444, 35946, 36459, 37022,
    37519, 38040, 38561, 39003, 39569, 40035, 40616, 41071, 41629, 42092, 42621, 43137, 43691, 44133, 44675, 45212,
    45698, 46197] : List ℕ).map unpackPrefixTriangle,[],[⟨250,252⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_82 : Base 8 82 :=
  ⟨row8_82,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_83 : MixedPlan := ⟨([4737, 5324, 5832, 6250, 6878, 7268, 7820, 8422, 8803, 9313, 9862, 10351, 10861, 11384, 12002, 12509,
    12898, 13522, 13916, 14503, 15063, 15503, 16084, 16565, 17056, 17510, 18079, 18633, 19079, 19603, 20080, 20669,
    21096, 21720, 22137, 22737, 23243, 23647, 24255, 24759, 25290, 25805, 26215, 26799, 27302, 27817, 28284, 28848,
    29323, 29790, 30356, 30828, 31345, 31845, 32373, 32861, 33412, 33914, 34429, 34981, 35499, 36022, 36479, 37048,
    37520, 38038, 38533, 39061, 39601, 40092, 40555, 41086, 41650, 42130, 42633, 43166, 43625, 44193, 44714, 45218,
    45678, 46208, 46688] : List ℕ).map unpackPrefixTriangle,[],[⟨239,241⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_83 : Base 8 83 :=
  ⟨row8_83,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_84 : MixedPlan := ⟨([4707, 5352, 5753, 6306, 6896, 7413, 7906, 8301, 8797, 9312, 9832, 10463, 10859, 11379, 11977, 12468,
    12948, 13442, 14032, 14569, 15017, 15523, 15996, 16596, 17063, 17539, 18145, 18653, 19158, 19652, 20079, 20585,
    21130, 21616, 22134, 22687, 23231, 23761, 24183, 24670, 25186, 25757, 26300, 26767, 27320, 27823, 28277, 28767,
    29389, 29832, 30395, 30898, 31418, 31902, 32395, 32894, 33433, 33932, 34464, 34916, 35513, 35986, 36529, 36984,
    37520, 38064, 38581, 39025, 39557, 40088, 40597, 41095, 41573, 42154, 42612, 43137, 43684, 44129, 44715, 45190,
    45690, 46221, 46698, 47231] : List ℕ).map unpackPrefixTriangle,[],[⟨102,103⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_84 : Base 8 84 :=
  ⟨row8_84,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_86 : MixedPlan := ⟨([4753, 5363, 5740, 6388, 6905, 7274, 7827, 8439, 8894, 9368, 9843, 10474, 10983, 11492, 12001, 12404,
    12897, 13528, 14038, 14575, 15057, 15596, 16047, 16613, 17095, 17604, 18130, 18623, 19133, 19642, 20187, 20605,
    21172, 21599, 22151, 22635, 23153, 23701, 24167, 24702, 25220, 25755, 26217, 26765, 27305, 27777, 28262, 28784,
    29280, 29898, 30372, 30820, 31371, 31880, 32457, 32886, 33407, 33938, 34434, 34915, 35476, 35941, 36518, 37051,
    37480, 37986, 38510, 39056, 39562, 40115, 40557, 41074, 41631, 42157, 42659, 43192, 43648, 44149, 44665, 45179,
    45744, 46241, 46734, 47247, 47727, 48252] : List ℕ).map unpackPrefixTriangle,[],[⟨131,133⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_86 : Base 8 86 :=
  ⟨row8_86,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_87 : MixedPlan := ⟨([4745, 5250, 5889, 6285, 6777, 7420, 7934, 8440, 8837, 9326, 9845, 10375, 11002, 11495, 11958, 12513,
    13022, 13531, 14064, 14550, 15060, 15472, 16079, 16588, 17119, 17607, 18117, 18591, 19136, 19645, 20077, 20596,
    21202, 21601, 22118, 22745, 23163, 23696, 24230, 24739, 25274, 25758, 26321, 26778, 27311, 27756, 28274, 28796,
    29385, 29811, 30340, 30884, 31410, 31843, 32374, 32869, 33402, 33905, 34455, 34968, 35433, 35966, 36540, 37035,
    37479, 37984, 38519, 39039, 39617, 40042, 40595, 41143, 41576, 42104, 42668, 43168, 43669, 44161, 44655, 45233,
    45725, 46211, 46717, 47242, 47723, 48271, 48807] : List ℕ).map unpackPrefixTriangle,[],[⟨98,100⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_87 : Base 8 87 :=
  ⟨row8_87,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_88 : MixedPlan := ⟨([4825, 5309, 5812, 6379, 6792, 7409, 7793, 8346, 8814, 9443, 9857, 10355, 10855, 11500, 12022, 12538,
    13032, 13554, 14062, 14575, 15082, 15493, 16097, 16516, 17022, 17524, 18051, 18573, 19074, 19593, 20152, 20702,
    21106, 21735, 22125, 22686, 23201, 23772, 24245, 24710, 25276, 25810, 26218, 26836, 27334, 27756, 28320, 28877,
    29367, 29803, 30325, 30913, 31385, 31882, 32402, 32872, 33431, 33970, 34496, 35002, 35470, 35939, 36524, 36965,
    37499, 37993, 38597, 39057, 39595, 40110, 40588, 41081, 41615, 42096, 42621, 43128, 43664, 44179, 44642, 45158,
    45686, 46177, 46731, 47215, 47772, 48247, 48740, 49274] : List ℕ).map unpackPrefixTriangle,[],[⟨270,271⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_88 : Base 8 88 :=
  ⟨row8_88,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_90 : MixedPlan := ⟨([4770, 5371, 5894, 6409, 6923, 7432, 7918, 8332, 8848, 9368, 9844, 10379, 11007, 11513, 12019, 12462,
    13031, 13540, 14003, 14472, 15077, 15477, 16088, 16537, 17029, 17644, 18142, 18664, 19109, 19697, 20117, 20582,
    21096, 21731, 22128, 22710, 23207, 23743, 24269, 24773, 25313, 25722, 26218, 26832, 27304, 27844, 28314, 28891,
    29360, 29811, 30421, 30823, 31351, 31871, 32456, 32952, 33449, 33901, 34496, 34947, 35446, 36000, 36462, 36978,
    37481, 38031, 38528, 39019, 39554, 40035, 40580, 41094, 41592, 42095, 42633, 43166, 43658, 44156, 44652, 45207,
    45694, 46180, 46705, 47252, 47717, 48269, 48769, 49302, 49785, 50322] : List ℕ).map unpackPrefixTriangle,[],[⟨123,125⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_90 : Base 8 90 :=
  ⟨row8_90,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_91 : MixedPlan := ⟨([4747, 5226, 5735, 6387, 6767, 7437, 7924, 8395, 8910, 9455, 9961, 10501, 10981, 11368, 11876, 12410,
    13028, 13517, 14060, 14582, 14969, 15473, 16029, 16489, 16998, 17528, 18072, 18557, 19063, 19638, 20113, 20689,
    21233, 21640, 22167, 22738, 23257, 23701, 24181, 24808, 25218, 25792, 26277, 26836, 27350, 27818, 28331, 28812,
    29395, 29829, 30309, 30828, 31436, 31856, 32365, 32941, 33395, 33933, 34503, 34950, 35536, 36017, 36470, 36992,
    37543, 38015, 38598, 39071, 39577, 40080, 40603, 41070, 41604, 42181, 42634, 43139, 43683, 44139, 44729, 45239,
    45697, 46266, 46761, 47270, 47774, 48290, 48815, 49294, 49845, 50323, 50864] : List ℕ).map unpackPrefixTriangle,[],[⟨225,227⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_91 : Base 8 91 :=
  ⟨row8_91,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_92 : MixedPlan := ⟨([4746, 5330, 5861, 6415, 6913, 7435, 7945, 8455, 8965, 9480, 9845, 10492, 10883, 11510, 12019, 12399,
    13037, 13457, 14056, 14458, 15096, 15605, 16094, 16513, 17119, 17516, 18132, 18645, 19048, 19625, 20170, 20679,
    21140, 21746, 22247, 22651, 23249, 23742, 24245, 24702, 25315, 25734, 26282, 26726, 27275, 27810, 28324, 28784,
    29312, 29803, 30332, 30839, 31388, 31862, 32386, 32919, 33412, 33964, 34462, 34959, 35441, 35965, 36507, 37027,
    37536, 38015, 38501, 39032, 39561, 40076, 40557, 41166, 41578, 42105, 42611, 43118, 43695, 44176, 44730, 45202,
    45734, 46194, 46725, 47220, 47773, 48319, 48789, 49325, 49767, 50329, 50847, 51305] : List ℕ).map unpackPrefixTriangle,[],[⟨177,178⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_92 : Base 8 92 :=
  ⟨row8_92,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_94 : MixedPlan := ⟨([4767, 5372, 5903, 6413, 6804, 7422, 7842, 8443, 8862, 9441, 9834, 10481, 11001, 11520, 11886, 12471,
    12913, 13550, 14084, 14493, 15077, 15514, 16042, 16496, 17061, 17530, 18162, 18536, 19160, 19573, 20208, 20725,
    21097, 21628, 22125, 22750, 23190, 23694, 24297, 24695, 25270, 25703, 26336, 26744, 27315, 27840, 28331, 28890,
    29418, 29812, 30422, 30838, 31401, 31855, 32399, 32895, 33480, 33941, 34464, 35005, 35548, 35979, 36480, 37068,
    37540, 38064, 38580, 39120, 39610, 40117, 40580, 41101, 41635, 42194, 42603, 43137, 43707, 44163, 44740, 45170,
    45691, 46195, 46789, 47298, 47746, 48273, 48748, 49303, 49857, 50297, 50825, 51335, 51859, 52350] : List ℕ).map unpackPrefixTriangle,[],[⟨134,136⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_94 : Base 8 94 :=
  ⟨row8_94,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_95 : MixedPlan := ⟨([4886, 5399, 5909, 6285, 6895, 7449, 7918, 8449, 8970, 9491, 9991, 10481, 10880, 11513, 12045, 12536,
    13051, 13532, 13981, 14552, 15049, 15620, 16099, 16508, 17028, 17543, 18051, 18547, 19163, 19568, 20081, 20588,
    21134, 21727, 22159, 22778, 23187, 23737, 24223, 24802, 25232, 25754, 26251, 26794, 27262, 27823, 28318, 28812,
    29309, 29870, 30429, 30836, 31365, 31915, 32370, 32946, 33477, 33980, 34410, 34962, 35483, 35957, 36470, 37062,
    37506, 38049, 38562, 39079, 39592, 40065, 40628, 41165, 41582, 42193, 42641, 43171, 43647, 44141, 44725, 45179,
    45704, 46200, 46703, 47276, 47738, 48233, 48800, 49256, 49785, 50295, 50825, 51334, 51819, 52362, 52900] : List ℕ).map unpackPrefixTriangle,[],[⟨284,286⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_95 : Base 8 95 :=
  ⟨row8_95,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_96 : MixedPlan := ⟨([4717, 5225, 5899, 6317, 6940, 7294, 7857, 8320, 8821, 9322, 9981, 10496, 11018, 11394, 12026, 12562,
    13071, 13544, 14049, 14496, 14955, 15539, 16004, 16594, 17034, 17656, 18047, 18643, 19077, 19576, 20194, 20729,
    21117, 21615, 22124, 22729, 23177, 23697, 24211, 24809, 25327, 25829, 26329, 26793, 27352, 27855, 28360, 28896,
    29305, 29846, 30439, 30879, 31389, 31857, 32478, 32974, 33456, 33960, 34491, 34945, 35523, 35954, 36464, 37020,
    37589, 38077, 38561, 39035, 39622, 40150, 40589, 41095, 41674, 42148, 42618, 43154, 43675, 44206, 44716, 45172,
    45722, 46247, 46778, 47307, 47758, 48271, 48789, 49283, 49829, 50372, 50827, 51393, 51902, 52334, 52884, 53367] : List ℕ).map unpackPrefixTriangle,[],[⟨180,181⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_96 : Base 8 96 :=
  ⟨row8_96,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_98 : MixedPlan := ⟨([4730, 5287, 5792, 6388, 6763, 7315, 7955, 8341, 8990, 9418, 9873, 10349, 10888, 11522, 11892, 12398,
    12938, 13503, 14093, 14584, 14975, 15567, 16112, 16622, 17131, 17641, 18055, 18660, 19170, 19699, 20161, 20695,
    21120, 21636, 22268, 22665, 23248, 23678, 24204, 24718, 25339, 25816, 26334, 26748, 27251, 27789, 28271, 28795,
    29429, 29910, 30431, 30872, 31456, 31874, 32455, 32997, 33442, 33976, 34502, 35046, 35441, 36074, 36485, 36981,
    37597, 38074, 38543, 39097, 39634, 40132, 40628, 41111, 41675, 42143, 42705, 43221, 43632, 44146, 44745, 45174,
    45762, 46226, 46750, 47223, 47770, 48276, 48784, 49302, 49772, 50297, 50866, 51325, 51865, 52379, 52924, 53423,
    53933, 54455] : List ℕ).map unpackPrefixTriangle,[],[⟨299,301⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_98 : Base 8 98 :=
  ⟨row8_98,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_99 : MixedPlan := ⟨([4745, 5416, 5926, 6436, 6946, 7456, 7966, 8476, 8986, 9372, 9858, 10355, 11022, 11531, 12040, 12408,
    13046, 13538, 14077, 14586, 14989, 15605, 16110, 16624, 17024, 17651, 18153, 18656, 19172, 19681, 20133, 20671,
    21208, 21685, 22132, 22671, 23212, 23801, 24185, 24743, 25242, 25835, 26263, 26784, 27291, 27757, 28289, 28825,
    29323, 29807, 30430, 30838, 31359, 31867, 32469, 32904, 33457, 33982, 34466, 34940, 35453, 35971, 36478, 37039,
    37562, 38021, 38580, 39025, 39546, 40109, 40666, 41094, 41584, 42195, 42679, 43172, 43630, 44180, 44684, 45188,
    45718, 46188, 46711, 47286, 47821, 48275, 48782, 49318, 49821, 50314, 50833, 51379, 51918, 52395, 52894, 53365,
    53874, 54424, 54960] : List ℕ).map unpackPrefixTriangle,[],[⟨230,232⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_99 : Base 8 99 :=
  ⟨row8_99,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_100 : MixedPlan := ⟨([4865, 5238, 5917, 6261, 6775, 7328, 7851, 8434, 8975, 9392, 10017, 10397, 11013, 11387, 12057, 12429,
    12926, 13532, 14087, 14451, 14985, 15469, 16081, 16606, 17032, 17570, 18169, 18706, 19055, 19572, 20163, 20679,
    21141, 21635, 22266, 22719, 23257, 23687, 24315, 24829, 25228, 25829, 26224, 26751, 27270, 27874, 28310, 28816,
    29392, 29911, 30321, 30936, 31346, 31927, 32488, 32987, 33518, 34035, 34429, 34958, 35492, 36061, 36485, 37067,
    37600, 38055, 38555, 39123, 39649, 40089, 40636, 41166, 41619, 42196, 42681, 43188, 43679, 44153, 44757, 45166,
    45786, 46282, 46748, 47282, 47800, 48248, 48801, 49334, 49822, 50314, 50858, 51352, 51834, 52370, 52860, 53416,
    53961, 54465, 54914, 55493] : List ℕ).map unpackPrefixTriangle,[],[⟨259,260⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_100 : Base 8 100 :=
  ⟨row8_100,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_102 : MixedPlan := ⟨([4750, 5305, 5768, 6363, 6800, 7462, 7817, 8451, 8911, 9375, 10021, 10359, 11014, 11414, 12039, 12553,
    12921, 13588, 14108, 14604, 15126, 15475, 16141, 16640, 17137, 17634, 18175, 18557, 19060, 19573, 20221, 20658,
    21126, 21706, 22206, 22660, 23158, 23779, 24281, 24764, 25259, 25830, 26240, 26839, 27269, 27797, 28326, 28798,
    29431, 29944, 30440, 30861, 31472, 31856, 32502, 32888, 33407, 33915, 34433, 34959, 35488, 36065, 36595, 37069,
    37500, 38042, 38531, 39135, 39582, 40116, 40648, 41074, 41706, 42106, 42663, 43178, 43701, 44244, 44727, 45265,
    45766, 46242, 46783, 47234, 47780, 48276, 48796, 49317, 49877, 50363, 50799, 51416, 51825, 52393, 52871, 53416,
    53968, 54471, 54922, 55469, 55948, 56513] : List ℕ).map unpackPrefixTriangle,[],[⟨237,239⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_102 : Base 8 102 :=
  ⟨row8_102,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_103 : MixedPlan := ⟨([4918, 5428, 5938, 6448, 6958, 7468, 7978, 8341, 8980, 9493, 9873, 10444, 10927, 11525, 12042, 12506,
    13045, 13576, 13957, 14458, 14962, 15614, 16106, 16637, 17174, 17683, 18167, 18664, 19193, 19608, 20107, 20679,
    21263, 21695, 22260, 22651, 23221, 23807, 24183, 24712, 25275, 25726, 26232, 26755, 27276, 27766, 28330, 28883,
    29322, 29811, 30387, 30861, 31353, 31901, 32381, 32912, 33466, 33969, 34496, 35051, 35517, 35972, 36479, 37091,
    37523, 38094, 38546, 39109, 39639, 40099, 40582, 41128, 41672, 42114, 42644, 43161, 43723, 44169, 44679, 45273,
    45719, 46242, 46797, 47262, 47733, 48241, 48814, 49313, 49823, 50385, 50817, 51316, 51840, 52336, 52930, 53390,
    53915, 54396, 54940, 55450, 55993, 56489, 57012] : List ℕ).map unpackPrefixTriangle,[],[⟨272,274⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_103 : Base 8 103 :=
  ⟨row8_103,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_104 : MixedPlan := ⟨([4921, 5252, 5759, 6290, 6948, 7471, 7846, 8461, 8980, 9333, 9896, 10531, 10952, 11403, 11999, 12429,
    13081, 13582, 13972, 14451, 15113, 15483, 16130, 16583, 17033, 17526, 18117, 18682, 19187, 19696, 20206, 20660,
    21123, 21749, 22288, 22785, 23217, 23826, 24317, 24721, 25252, 25864, 26272, 26797, 27266, 27904, 28414, 28805,
    29402, 29843, 30333, 30928, 31381, 31926, 32492, 33020, 33517, 33968, 34444, 34960, 35577, 36054, 36515, 37043,
    37497, 38135, 38528, 39028, 39626, 40165, 40610, 41184, 41646, 42106, 42646, 43243, 43633, 44241, 44739, 45185,
    45694, 46251, 46749, 47238, 47794, 48297, 48828, 49368, 49865, 50366, 50879, 51359, 51908, 52430, 52872, 53372,
    53874, 54439, 54904, 55450, 55959, 56476, 56951, 57499] : List ℕ).map unpackPrefixTriangle,[],[⟨185,186⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_104 : Base 8 104 :=
  ⟨row8_104,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_106 : MixedPlan := ⟨([4739, 5284, 5928, 6421, 6823, 7474, 7812, 8329, 8826, 9331, 9911, 10448, 11050, 11528, 12058, 12446,
    12978, 13457, 14003, 14528, 15033, 15634, 16006, 16503, 17057, 17653, 18193, 18699, 19082, 19619, 20152, 20696,
    21113, 21639, 22139, 22781, 23165, 23830, 24319, 24809, 25334, 25849, 26371, 26740, 27370, 27920, 28365, 28937,
    29438, 29826, 30465, 30988, 31380, 31982, 32456, 32980, 33530, 33996, 34499, 34989, 35568, 36092, 36496, 37010,
    37574, 38127, 38518, 39068, 39583, 40183, 40661, 41203, 41682, 42126, 42727, 43199, 43670, 44173, 44751, 45253,
    45737, 46256, 46752, 47329, 47765, 48314, 48764, 49339, 49860, 50304, 50877, 51317, 51841, 52344, 52862, 53405,
    53903, 54493, 54995, 55432, 55989, 56447, 57022, 57516, 58055, 58523] : List ℕ).map unpackPrefixTriangle,[],[⟨152,154⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_106 : Base 8 106 :=
  ⟨row8_106,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_107 : MixedPlan := ⟨([4734, 5414, 5795, 6312, 6802, 7437, 7956, 8352, 8977, 9497, 9894, 10402, 10883, 11530, 11948, 12453,
    12939, 13483, 14098, 14604, 15003, 15630, 16139, 16554, 17020, 17585, 18052, 18554, 19061, 19606, 20102, 20633,
    21257, 21765, 22278, 22665, 23187, 23681, 24207, 24836, 25249, 25857, 26371, 26751, 27252, 27792, 28377, 28887,
    29439, 29852, 30460, 30940, 31435, 31940, 32507, 32997, 33401, 34005, 34424, 34956, 35574, 36093, 36570, 37070,
    37623, 38116, 38600, 39155, 39569, 40180, 40678, 41205, 41677, 42226, 42690, 43209, 43727, 44263, 44669, 45295,
    45704, 46306, 46796, 47342, 47764, 48365, 48874, 49343, 49888, 50375, 50871, 51323, 51939, 52440, 52854, 53457,
    53911, 54450, 55003, 55424, 55949, 56450, 56970, 57486, 57975, 58517, 59013] : List ℕ).map unpackPrefixTriangle,[],[⟨233,235⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_107 : Base 8 107 :=
  ⟨row8_107,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_110 : MixedPlan := ⟨([4763, 5401, 5769, 6426, 6823, 7443, 7963, 8349, 8980, 9368, 9951, 10504, 10908, 11572, 11934, 12554,
    12944, 13598, 14097, 14501, 15118, 15607, 16015, 16655, 17045, 17695, 18070, 18657, 19199, 19594, 20113, 20737,
    21113, 21657, 22162, 22714, 23291, 23678, 24192, 24730, 25218, 25863, 26379, 26896, 27368, 27777, 28416, 28814,
    29415, 29859, 30477, 30985, 31391, 31883, 32383, 32892, 33519, 34042, 34444, 35010, 35586, 36089, 36485, 36983,
    37499, 38019, 38659, 39072, 39559, 40180, 40647, 41094, 41698, 42145, 42723, 43261, 43761, 44251, 44695, 45178,
    45781, 46326, 46807, 47291, 47861, 48294, 48868, 49330, 49835, 50373, 50922, 51435, 51912, 52461, 52953, 53373,
    53907, 54480, 54925, 55428, 56014, 56542, 57050, 57512, 57976, 58571, 59096, 59616, 60096, 60552] : List ℕ).map unpackPrefixTriangle,[],[⟨209,211⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_110 : Base 8 110 :=
  ⟨row8_110,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_111 : MixedPlan := ⟨([4788, 5441, 5773, 6425, 6968, 7456, 7856, 8431, 9015, 9348, 10008, 10379, 11027, 11452, 11902, 12439,
    12931, 13628, 14130, 14643, 15033, 15490, 16025, 16509, 17078, 17532, 18094, 18569, 19231, 19604, 20147, 20618,
    21287, 21704, 22281, 22810, 23292, 23749, 24347, 24777, 25284, 25727, 26390, 26770, 27377, 27937, 28432, 28806,
    29441, 29866, 30373, 30997, 31480, 31997, 32428, 32967, 33520, 34024, 34440, 35087, 35515, 35962, 36487, 37095,
    37569, 38035, 38545, 39120, 39670, 40119, 40661, 41214, 41691, 42222, 42617, 43203, 43767, 44265, 44761, 45258,
    45819, 46291, 46814, 47237, 47787, 48294, 48867, 49272, 49858, 50388, 50856, 51329, 51873, 52366, 52859, 53429,
    53923, 54416, 54951, 55458, 55936, 56527, 57062, 57508, 58061, 58523, 59103, 59535, 60073, 60556, 61082] : List ℕ).map unpackPrefixTriangle,[],[⟨234,236⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_111 : Base 8 111 :=
  ⟨row8_111,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_114 : MixedPlan := ⟨([4781, 5429, 5755, 6270, 6788, 7333, 7834, 8322, 8854, 9480, 9867, 10376, 10938, 11434, 12098, 12462,
    12960, 13452, 14111, 14652, 15068, 15611, 16040, 16702, 17039, 17561, 18170, 18651, 19169, 19733, 20222, 20611,
    21286, 21757, 22279, 22787, 23201, 23819, 24340, 24731, 25390, 25861, 26300, 26768, 27388, 27785, 28438, 28853,
    29463, 29986, 30332, 30992, 31380, 31965, 32503, 32930, 33427, 33970, 34561, 35032, 35597, 36111, 36582, 37072,
    37634, 38016, 38549, 39127, 39690, 40093, 40721, 41150, 41666, 42194, 42631, 43273, 43721, 44280, 44777, 45298,
    45710, 46231, 46830, 47268, 47768, 48342, 48781, 49352, 49827, 50399, 50863, 51404, 51845, 52419, 52865, 53432,
    53953, 54494, 55024, 55525, 55967, 56537, 57060, 57549, 58069, 58579, 59077, 59519, 60076, 60605, 61155, 61620,
    62077, 62641] : List ℕ).map unpackPrefixTriangle,[],[⟨340,342⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_114 : Base 8 114 :=
  ⟨row8_114,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_115 : MixedPlan := ⟨([4764, 5260, 5765, 6299, 6998, 7363, 7838, 8522, 8857, 9550, 9905, 10454, 11070, 11579, 11955, 12597,
    12963, 13473, 14125, 14634, 15141, 15528, 16044, 16666, 17182, 17574, 18111, 18693, 19220, 19604, 20241, 20767,
    21167, 21767, 22273, 22786, 23216, 23677, 24248, 24718, 25387, 25842, 26244, 26771, 27374, 27938, 28426, 28831,
    29320, 29900, 30489, 30980, 31467, 32029, 32496, 32957, 33560, 34021, 34554, 35052, 35602, 36111, 36487, 37143,
    37587, 38057, 38580, 39090, 39569, 40146, 40594, 41230, 41744, 42233, 42633, 43235, 43659, 44213, 44789, 45257,
    45697, 46265, 46784, 47242, 47833, 48302, 48899, 49312, 49916, 50325, 50812, 51351, 51917, 52457, 52949, 53467,
    53924, 54504, 54918, 55524, 55938, 56517, 56958, 57526, 57987, 58562, 59042, 59600, 60116, 60623, 61055, 61568,
    62109, 62607, 63117] : List ℕ).map unpackPrefixTriangle,[],[⟨152,154⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_115 : Base 8 115 :=
  ⟨row8_115,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_118 : MixedPlan := ⟨([4941, 5292, 5874, 6341, 6963, 7513, 7890, 8355, 9045, 9552, 10056, 10563, 11079, 11572, 12105, 12465,
    12944, 13478, 14134, 14670, 14995, 15646, 16172, 16698, 17061, 17700, 18210, 18563, 19229, 19774, 20230, 20655,
    21262, 21668, 22312, 22712, 23304, 23867, 24213, 24775, 25241, 25874, 26360, 26929, 27271, 27810, 28294, 28896,
    29378, 29828, 30487, 30937, 31432, 31896, 32537, 32987, 33491, 34090, 34524, 35019, 35485, 35982, 36547, 37051,
    37598, 38163, 38660, 39082, 39580, 40149, 40653, 41103, 41599, 42215, 42753, 43212, 43741, 44180, 44698, 45241,
    45798, 46258, 46738, 47333, 47766, 48301, 48905, 49311, 49803, 50313, 50843, 51345, 51863, 52360, 52865, 53416,
    54018, 54455, 54917, 55457, 55948, 56527, 57025, 57583, 58037, 58586, 59021, 59520, 60090, 60576, 61102, 61570,
    62143, 62644, 63203, 63646, 64138, 64683] : List ℕ).map unpackPrefixTriangle,[],[⟨353,355⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_118 : Base 8 118 :=
  ⟨row8_118,MixedPlan.valid_of_check (by decide +kernel)⟩

private def row8_122 : MixedPlan := ⟨([4740, 5376, 5806, 6488, 6979, 7506, 7833, 8451, 9015, 9367, 9887, 10456, 10923, 11431, 11993, 12422,
    12957, 13633, 14046, 14508, 15133, 15679, 16022, 16578, 17036, 17604, 18122, 18629, 19231, 19740, 20124, 20793,
    21323, 21687, 22181, 22825, 23355, 23694, 24240, 24831, 25398, 25900, 26437, 26810, 27311, 27934, 28358, 28984,
    29492, 29964, 30339, 30989, 31534, 32033, 32526, 32907, 33586, 34042, 34464, 35115, 35465, 35994, 36635, 37074,
    37677, 38092, 38691, 39166, 39623, 40069, 40712, 41172, 41752, 42272, 42759, 43163, 43739, 44273, 44731, 45303,
    45775, 46285, 46821, 47385, 47768, 48371, 48817, 49287, 49865, 50320, 50850, 51462, 51905, 52497, 52879, 53395,
    53973, 54456, 55016, 55505, 55957, 56568, 56998, 57601, 58100, 58514, 59044, 59528, 60119, 60607, 61076, 61654,
    62186, 62684, 63146, 63709, 64180, 64657, 65162, 65715, 66283, 66778] : List ℕ).map unpackPrefixTriangle,[],[⟨161,163⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base8_122 : Base 8 122 :=
  ⟨row8_122,MixedPlan.valid_of_check (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bounded8B (t : ℕ) (enough : t=0 ∨ 12<t) (small : ¬ grows 8 t) (piece : 65 ≤ t ∧ t≠108) : Base 8 t := by
  have bound : t < 141 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  have enumerate : ∀ k : Fin 141, (k.val=0 ∨ 12<k.val) → ¬ grows 8 k.val → (65 ≤ k.val ∧ k.val≠108) → k.val ∈ [66, 67, 68, 70, 71, 72, 74, 75, 76, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 95, 96, 98, 99, 100, 102, 103, 104, 106, 107, 110, 111, 114, 115, 118, 122] := by
    simp only [grows,seed]
    decide +kernel
  have vals : t ∈ [66, 67, 68, 70, 71, 72, 74, 75, 76, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 95, 96, 98, 99, 100, 102, 103, 104, 106, 107, 110, 111, 114, 115, 118, 122] := enumerate ⟨t,bound⟩ enough small piece
  simp only [List.mem_cons, List.not_mem_nil, or_false] at vals
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact base8_66
  · exact base8_67
  · exact base8_68
  · exact base8_70
  · exact base8_71
  · exact base8_72
  · exact base8_74
  · exact base8_75
  · exact base8_76
  · exact base8_78
  · exact base8_79
  · exact base8_80
  · exact base8_82
  · exact base8_83
  · exact base8_84
  · exact base8_86
  · exact base8_87
  · exact base8_88
  · exact base8_90
  · exact base8_91
  · exact base8_92
  · exact base8_94
  · exact base8_95
  · exact base8_96
  · exact base8_98
  · exact base8_99
  · exact base8_100
  · exact base8_102
  · exact base8_103
  · exact base8_104
  · exact base8_106
  · exact base8_107
  · exact base8_110
  · exact base8_111
  · exact base8_114
  · exact base8_115
  · exact base8_118
  · exact base8_122

end TwoHams.MixedTable
end

/- MixedPrefix8C -/
section
namespace TwoHams.MixedTable

private def dataC : ℕ → MixedPlan
  | 108 => ⟨[⟨9,276,285⟩, ⟨10,313,323⟩, ⟨11,300,311⟩, ⟨12,161,173⟩, ⟨13,252,265⟩, ⟨14,291,305⟩,
      ⟨15,312,327⟩, ⟨16,247,263⟩, ⟨17,302,319⟩, ⟨18,150,168⟩, ⟨19,307,326⟩, ⟨20,120,140⟩,
      ⟨21,130,151⟩, ⟨22,136,158⟩, ⟨23,137,160⟩, ⟨24,118,142⟩, ⟨25,157,182⟩, ⟨26,178,204⟩,
      ⟨27,298,325⟩, ⟨28,146,174⟩, ⟨29,243,272⟩, ⟨30,280,310⟩, ⟨31,134,165⟩, ⟨32,260,292⟩,
      ⟨33,170,203⟩, ⟨34,290,324⟩, ⟨35,149,184⟩, ⟨36,144,180⟩, ⟨37,159,196⟩, ⟨38,139,177⟩,
      ⟨39,255,294⟩, ⟨40,169,209⟩, ⟨41,138,179⟩, ⟨42,222,264⟩, ⟨43,279,322⟩, ⟨44,195,239⟩,
      ⟨45,236,281⟩, ⟨46,283,329⟩, ⟨47,215,262⟩, ⟨48,153,201⟩, ⟨49,237,286⟩, ⟨50,253,303⟩,
      ⟨51,257,308⟩, ⟨52,145,197⟩, ⟨53,275,328⟩, ⟨54,122,176⟩, ⟨55,147,202⟩, ⟨56,233,289⟩,
      ⟨57,244,301⟩, ⟨58,125,183⟩, ⟨59,223,282⟩, ⟨60,213,273⟩, ⟨61,133,194⟩, ⟨62,186,248⟩,
      ⟨63,234,297⟩, ⟨64,267,331⟩, ⟨65,241,306⟩, ⟨66,254,320⟩, ⟨67,152,219⟩, ⟨68,210,278⟩,
      ⟨69,143,212⟩, ⟨70,181,251⟩, ⟨71,198,269⟩, ⟨72,121,193⟩, ⟨73,167,240⟩, ⟨74,126,200⟩,
      ⟨75,191,266⟩, ⟨76,185,261⟩, ⟨77,207,284⟩, ⟨78,192,270⟩, ⟨79,217,296⟩, ⟨80,208,288⟩,
      ⟨81,154,235⟩, ⟨82,227,309⟩, ⟨83,238,321⟩, ⟨84,141,225⟩, ⟨85,171,256⟩, ⟨86,230,316⟩,
      ⟨87,155,242⟩, ⟨88,128,216⟩, ⟨89,229,318⟩, ⟨90,187,277⟩, ⟨91,123,214⟩, ⟨92,166,258⟩,
      ⟨93,131,224⟩, ⟨94,156,250⟩, ⟨95,164,259⟩, ⟨96,175,271⟩, ⟨97,124,221⟩, ⟨98,232,330⟩,
      ⟨99,127,226⟩, ⟨100,199,299⟩, ⟨101,148,249⟩, ⟨102,129,231⟩, ⟨103,117,220⟩, ⟨104,189,293⟩,
      ⟨105,163,268⟩, ⟨106,211,317⟩, ⟨107,188,295⟩, ⟨108,206,314⟩, ⟨109,119,228⟩, ⟨110,205,315⟩,
      ⟨111,135,246⟩, ⟨112,162,274⟩, ⟨113,132,245⟩, ⟨114,190,304⟩, ⟨115,172,287⟩, ⟨116,218,334⟩],[],[⟨332,333⟩]⟩
  | _ => ⟨[],[],[]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bounded8C : Base 8 108 := by
  exact ⟨dataC 108,MixedPlan.valid_of_check (by decide +kernel)⟩

end TwoHams.MixedTable
end

/- MixedPrefix8 -/
section
namespace TwoHams.MixedTable

theorem bounded8 (t : ℕ) (enough : t=0 ∨ 12<t) (small : ¬ grows 8 t) : Base 8 t := by
  by_cases low : t<65
  · exact bounded8A t enough small low
  by_cases eq : t=108
  · exact eq ▸ bounded8C
  exact bounded8B t enough small (by omega)

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.Base w t := by
      apply MixedTable.extend_to_all _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.bounded8 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.realizes odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
end ChildH4

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1.H2 :=
  OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.main ChildH1.solution ChildH2.solution ChildH3.solution ChildH4.solution

import OMAReductions.R_opg_friendly_partitions_R2

/-!
# Friendly partitions by odd degree, isolating degree seven

This reduction gives the seven-regular case its own target. The other
hypothesis only concerns odd degrees distinct from seven.

For each even r, enlarge an arbitrary sufficiently large r-regular graph
to an (r+1)-regular one. Each original vertex gets exactly one new
neighbor. New vertices have at most one new neighbor each. Both sides of
a friendly partition therefore meet the original graph and still have
the required internal degree after restriction. This works for either
parity of the original order.
-/

namespace OMA.R_opg_friendly_partitions_R2_H2_R1

open Finset OMA.S_opg_friendly_partitions

def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree 7 →
    ∃ A : Finset V, IsFriendlyPartition G A

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → Odd r → r ≠ 7 →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
      ∃ A : Finset V, IsFriendlyPartition G A

/-- Divide a large set into blocks of size r+1 and paired blocks of size r. -/
theorem star_sizes {n r : ℕ} (hr : 3 ≤ r) (ev : Even r) (big : 2*r*(r+1) ≤ n) :
    ∃ a b : ℕ, n = a*(r+1) + b*2*r := by
  obtain ⟨k, hk⟩ := ev
  let b := (n*k) % (r+1)
  let c := (n*k) / (r+1)
  have eq : b + (r+1)*c = n*k := Nat.mod_add_div _ _
  have lt : b < r+1 := Nat.mod_lt _ (by omega)
  have fit : b*2*r ≤ n := calc
    b*2*r = 2*r*b := by ring
    _ ≤ 2*r*(r+1) := Nat.mul_le_mul_left _ lt.le
    _ ≤ n := big
  have full : n + (r+1)*(n*(r-1)) = b*2*r + (r+1)*(c*2*r) := by
    calc
      _ = n*r*r := by
        have split : r = (r-1)+1 := by omega
        generalize h : r-1 = z
        have rz : r = z+1 := by omega
        rw [rz]
        ring
      _ = (n*k)*2*r := by rw [hk]; ring
      _ = (b + (r+1)*c)*2*r := by rw [eq]
      _ = _ := by ring
  have dv : r+1 ∣ n-b*2*r := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (r+1) (n*(r-1)))).mpr
    exact ⟨c*2*r,by omega⟩
  obtain ⟨a,ha⟩ := dv
  refine ⟨a,b,?_⟩
  rw [Nat.mul_comm a]
  omega

/-- Assign each old vertex a new neighbor. An isolated new vertex receives
r+1 old vertices. Each endpoint of a new matching edge receives r. -/
theorem stars {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    (ev : Even r) (big : 2*r*(r+1) ≤ Fintype.card V) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (f : V → U)
      (J : SimpleGraph U) (_ : DecidableRel J.Adj), ∀ u : U, J.degree u ≤ 1 ∧
        (Finset.univ.filter (fun v => f v = u)).card + J.degree u = r+1 := by
  classical
  obtain ⟨a,b,parts⟩ := star_sizes hr ev big
  let U := Fin a ⊕ (Fin b × Bool)
  let X := (Fin a × Fin (r+1)) ⊕ ((Fin b × Bool) × Fin r)
  have size : Fintype.card V = Fintype.card X := by simp [X,parts]
  let e : V ≃ X := Fintype.equivOfCardEq size
  let f : V → U := fun v => Sum.map Prod.fst Prod.fst (e v)
  let R : U → U → Prop := fun u v => match u,v with
    | Sum.inr i, Sum.inr j => i.1 = j.1 ∧ i.2 ≠ j.2
    | _, _ => False
  let J : SimpleGraph U := {
    Adj := R
    symm := ⟨by
      intro u v h
      cases u <;> cases v <;> simp [R] at h ⊢
      exact ⟨h.1.symm, Ne.symm h.2⟩⟩
    loopless := ⟨by
      intro u
      cases u <;> simp [R]⟩
  }
  let _ : DecidableRel J.Adj := Classical.decRel _
  refine ⟨U,inferInstance,inferInstance,f,J,inferInstance,?_⟩
  intro u
  cases u with
  | inl i =>
    have nb : J.neighborFinset (Sum.inl i) = ∅ := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      change R (Sum.inl i) v ↔ _
      cases v <;> simp [R]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nb, card_empty, Nat.add_zero]
    refine ⟨by decide,?_⟩
    symm
    rw [← Fintype.card_fin (r+1), ← card_univ]
    apply card_bij (fun j _ => e.symm (Sum.inl (i,j)))
    · intro j _
      simp [f]
    · intro j _ k _ h
      simpa [X] using e.symm.injective h
    · intro v hv
      have h := (mem_filter.mp hv).2
      unfold f at h
      rcases he : e v with ⟨i',j⟩ | w
      · simp [he,U] at h
        subst i'
        exact ⟨j,mem_univ _,by rw [← he, e.symm_apply_apply]⟩
      · simp [he,U] at h
  | inr i =>
    rcases i with ⟨i,s⟩
    have nb : J.neighborFinset (Sum.inr (i,s)) = {Sum.inr (i,!s)} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      change R (Sum.inr (i,s)) v ↔ _
      rcases v with j | ⟨j,t⟩
      · simp [R]
      · cases s <;> cases t <;> simp [R, U, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nb, card_singleton]
    refine ⟨le_rfl,congrArg (fun v : ℕ => v+1) ?_⟩
    symm
    rw [← Fintype.card_fin r, ← card_univ]
    apply card_bij (fun j _ => e.symm (Sum.inr ((i,s),j)))
    · intro j _
      simp [f]
    · intro j _ k _ h
      simpa [X] using e.symm.injective h
    · intro v hv
      have h := (mem_filter.mp hv).2
      unfold f at h
      rcases he : e v with w | ⟨i',j⟩
      · simp [he,U] at h
      · simp [he,U] at h
        subst i'
        exact ⟨j,mem_univ _,by rw [← he, e.symm_apply_apply]⟩

/-- Discarding all added vertices loses at most one neighbor at each old
vertex. No nonempty friendly shore can consist entirely of added vertices. -/
theorem descend {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    {r : ℕ} (hr : 3 ≤ r) (ev : Even r)
    (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree r)
    (f : V → U) (J : SimpleGraph U) [DecidableRel J.Adj]
    (starsizes : ∀ u, J.degree u ≤ 1 ∧
      (univ.filter (fun v => f v = u)).card + J.degree u = r+1)
    {N : ℕ} (big : N ≤ Fintype.card V)
    (oddCase : ∀ (X : Type) [Fintype X] [DecidableEq X] (K : SimpleGraph X)
      [DecidableRel K.Adj], N ≤ Fintype.card X → K.IsRegularOfDegree (r+1) →
      ∃ S : Finset X, IsFriendlyPartition K S) :
    ∃ A : Finset V, IsFriendlyPartition G A := by
  classical
  let R : V ⊕ U → V ⊕ U → Prop
    | .inl v, .inl w => G.Adj v w
    | .inl v, .inr u => f v = u
    | .inr u, .inl v => f v = u
    | .inr u, .inr t => J.Adj u t
  let H : SimpleGraph (V ⊕ U) := {
    Adj := R
    symm := by
      constructor
      intro x y h
      cases x <;> cases y
      · exact G.symm.symm _ _ h
      · exact h
      · exact h
      · exact J.symm.symm _ _ h
    loopless := by
      constructor
      intro x
      cases x with
      | inl v => exact G.loopless.irrefl v
      | inr u => exact J.loopless.irrefl u }
  let _ : DecidableRel H.Adj := Classical.decRel _
  have old (v : V) : H.neighborFinset (.inl v) =
      (G.neighborFinset v).disjSum {f v} := by
    ext y
    cases y <;> simp [H, R, eq_comm]
  have added (u : U) : H.neighborFinset (.inr u) =
      (univ.filter (fun v => f v = u)).disjSum (J.neighborFinset u) := by
    ext y
    cases y <;> simp [H, R]
  have hreg : H.IsRegularOfDegree (r+1) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases x with
    | inl v => rw [old,card_disjSum,card_singleton,SimpleGraph.card_neighborFinset_eq_degree,reg v]
    | inr u =>
      rw [added,card_disjSum,SimpleGraph.card_neighborFinset_eq_degree]
      exact (starsizes u).2
  obtain ⟨S, yes, no, happy⟩ := oddCase _ H (by rw [Fintype.card_sum]; omega) hreg
  have half (x : V ⊕ U) : r + 1 ≤
      2*((H.neighborFinset x).filter (fun w => w ∈ S ↔ x ∈ S)).card := by
    have h := happy x
    have c := card_filter_add_card_filter_not (s := H.neighborFinset x)
      (fun w => w ∈ S ↔ x ∈ S)
    rw [SimpleGraph.card_neighborFinset_eq_degree,hreg x] at c
    omega
  have representative (x : V ⊕ U) : ∃ v : V, Sum.inl v ∈ S ↔ x ∈ S := by
    cases x with
    | inl v => exact ⟨v,Iff.rfl⟩
    | inr u =>
      by_contra fail
      have small : ((H.neighborFinset (.inr u)).filter
          (fun w => w ∈ S ↔ Sum.inr u ∈ S)) ⊆
          (∅ : Finset V).disjSum (J.neighborFinset u) := by
        intro w hw
        obtain ⟨hn,hs⟩ := mem_filter.mp hw
        rw [added] at hn
        cases w with
        | inl v => exact (fail ⟨v,hs⟩).elim
        | inr a => exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp hn)
      have c := card_le_card small
      rw [card_disjSum,card_empty,SimpleGraph.card_neighborFinset_eq_degree] at c
      have d := (starsizes u).1
      have h := half (.inr u)
      omega
  let A := univ.filter (fun v : V => Sum.inl v ∈ S)
  have mem (v : V) : v ∈ A ↔ Sum.inl v ∈ S := by simp [A]
  obtain ⟨x,hx⟩ := yes
  obtain ⟨y,hy⟩ := no
  obtain ⟨a,ha⟩ := representative x
  obtain ⟨b,hb⟩ := representative y
  refine ⟨A, ⟨a,(mem a).2 (ha.mpr hx)⟩,
    ⟨b,mem_compl.mpr (fun H' => mem_compl.mp hy (hb.mp ((mem b).1 H')))⟩, ?_⟩
  intro v
  have small : ((H.neighborFinset (.inl v)).filter
      (fun w => w ∈ S ↔ Sum.inl v ∈ S)) ⊆
      ((G.neighborFinset v).filter (fun w => w ∈ A ↔ v ∈ A)).disjSum {f v} := by
    intro w hw
    obtain ⟨hn,hs⟩ := mem_filter.mp hw
    rw [old] at hn
    cases w with
    | inl z =>
      exact inl_mem_disjSum.mpr (mem_filter.mpr
        ⟨inl_mem_disjSum.mp hn,(mem z).trans (hs.trans (mem v).symm)⟩)
    | inr t => exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp hn)
  have h := half (.inl v)
  have c := card_le_card small
  rw [card_disjSum,card_singleton] at c
  have sum := card_filter_add_card_filter_not (s := G.neighborFinset v)
    (fun w => w ∈ A ↔ v ∈ A)
  rw [SimpleGraph.card_neighborFinset_eq_degree,reg v] at sum
  obtain ⟨k,hk⟩ := ev
  omega

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R2.H2 := by
  intro hseven hrest
  have odds : ∀ r : ℕ, 3 ≤ r → Odd r →
      ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
        ∃ A : Finset V, IsFriendlyPartition G A := by
    intro r hr odd
    by_cases hs : r = 7
    · subst r
      exact hseven
    · exact hrest r hr odd hs
  intro r hr
  rcases Nat.even_or_odd r with ev | odd
  · have succ : Odd (r+1) := by
      obtain ⟨k,hk⟩ := ev
      exact ⟨k,by omega⟩
    obtain ⟨N,sol⟩ := odds (r+1) (by omega) succ
    refine ⟨max N (2*r*(r+1)), ?_⟩
    intro V _ _ G _ big reg
    obtain ⟨U,hf,hd,f,J,hj,sizes⟩ :=
      stars (V:=V) hr ev (le_trans (le_max_right _ _) big)
    exact descend hr ev G reg f J sizes (le_trans (le_max_left _ _) big) sol
  · exact odds r hr odd

end OMA.R_opg_friendly_partitions_R2_H2_R1

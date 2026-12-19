import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1

/-!
# Ordinary class products and obstructions to intransitivity

A nontransitive product-one triple has a common invariant subset of size
at most half the degree. The cycle multisets on that subset have the same
sum and the product-one condition forces a parity constraint on their
lengths. Thus when no such numerically compatible cut exists, any solution
to the ordinary class product problem is automatically transitive.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R2
open OMA.S_aist_zieve_conjecture_three_branch_points Equiv Equiv.Perm
open scoped Classical

/-- Ordinary factorization in three conjugacy classes. -/
def H1 : Prop :=
  ∀ (d : ℕ), 7 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 4 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧
      fullCycleType ((x*y)⁻¹) = c

/-- On numerically compatible orbit cuts, establish a transitive realization
after an ordinary realization has been supplied. -/
def H2 : Prop :=
  ∀ (d : ℕ), 7 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 4 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    (∃ t : ℕ, 0 < t ∧ 2*t ≤ d ∧ ∃ A ≤ a, ∃ B ≤ b, ∃ C ≤ c,
      A.sum=t ∧ B.sum=t ∧ C.sum=t ∧ Even (t+A.card+B.card+C.card)) →
    (∃ x y : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧
      fullCycleType ((x*y)⁻¹) = c) →
    ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧
      fullCycleType z = c ∧ x*y*z=1 ∧ Transitive x y z

/-- The full type on an invariant subset is a submultiset of the full
type on the ambient set, including all fixed points. -/
theorem restricted_type {d : ℕ} (p : Perm (Fin d)) (s : Finset (Fin d))
    (hs : ∀ i, p i ∈ s ↔ i ∈ s) :
    let u := p.subtypePerm hs
    u.cycleType + Multiset.replicate (s.card-u.cycleType.sum) 1 ≤ fullCycleType p := by
  let u := p.subtypePerm hs
  let v := p.subtypePerm (p := fun i => i∉s) (fun i => not_congr (hs i))
  have eq : p = ofSubtype u * ofSubtype v := by
    ext i
    by_cases hi : i ∈ s
    · simp [mul_apply,ofSubtype_apply_of_not_mem v (not_not.mpr hi),
        ofSubtype_apply_of_mem u hi,u]
    · have hv : (v ⟨i,hi⟩ : Fin d) ∉ s := (hs i).not.mpr hi
      rw [mul_apply,ofSubtype_apply_of_mem v hi,ofSubtype_apply_of_not_mem u hv]
      rfl
  have dis : Disjoint (ofSubtype u) (ofSubtype v) := by
    apply disjoint_iff_eq_or_eq.mpr
    intro i
    by_cases hi : i∈s
    · exact Or.inr (ofSubtype_apply_of_not_mem v (not_not.mpr hi))
    · exact Or.inl (ofSubtype_apply_of_not_mem u hi)
  have ct : p.cycleType = u.cycleType+v.cycleType := by
    conv_lhs => rw [eq, dis.cycleType_mul,cycleType_ofSubtype,cycleType_ofSubtype]
  have hu := sum_cycleType_le u
  have hv := sum_cycleType_le v
  change u.cycleType.sum ≤ Fintype.card {i // i∈s} at hu
  change v.cycleType.sum ≤ Fintype.card {i // ¬i∈s} at hv
  rw [Fintype.card_subtype_compl] at hv
  simp only [Fintype.card_coe, Fintype.card_fin] at hu hv
  have bound (U V S D : ℕ) (hu : U ≤ S) (hv : V ≤ D-S) (hs : S ≤ D) : S-U ≤ D-(U+V) := by omega
  have hs' : s.card ≤ d := by simpa using Finset.card_le_univ s
  change u.cycleType+Multiset.replicate (s.card-u.cycleType.sum) 1 ≤ _
  simp only [fullCycleType,ct,Multiset.sum_add]
  apply add_le_add (by exact le_self_add) ((Multiset.replicate_le_replicate _).mpr (bound _ _ _ _ hu hv hs'))

/-- Size and sign of the block type are determined by its parts. -/
theorem block_sign {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) :
    let a := p.cycleType+Multiset.replicate (Fintype.card α-p.cycleType.sum) 1
    a.sum = Fintype.card α ∧ p.sign = (-1 : ℤˣ)^(Fintype.card α+a.card) := by
  have h := p.sum_cycleType_le
  simp only [Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one,
    Multiset.card_add,Multiset.card_replicate,Nat.add_sub_of_le h, true_and]
  rw [sign_of_cycleType]
  have e : Fintype.card α+(p.cycleType.card+(Fintype.card α-p.cycleType.sum)) =
      p.cycleType.sum+p.cycleType.card+2*(Fintype.card α-p.cycleType.sum) := by omega
  rw [e,pow_add _ _ (2*_),pow_mul]; simp

/-- Choose the smaller side of an orbit cut. The complement may contain
several orbits, which suffices for the parity argument. -/
theorem small_invariant {d : ℕ} {x y z : Perm (Fin d)} (ht : ¬ Transitive x y z) :
    ∃ s : Finset (Fin d), 0 < s.card ∧ 2*s.card ≤ d ∧
      (∀ i, x i ∈ s ↔ i ∈ s) ∧ (∀ i, y i ∈ s ↔ i ∈ s) ∧ (∀ i, z i ∈ s ↔ i ∈ s) := by
  classical
  let G := Subgroup.closure ({x,y,z} : Set (Perm (Fin d)))
  change ¬ ∀ i j : Fin d, ∃ g ∈ G, g i=j at ht
  push Not at ht
  obtain ⟨i,j,hj⟩ := ht
  let s := Finset.univ.filter fun v : Fin d => ∃ g ∈ G, g i=v
  have mem (v : Fin d) : v∈s ↔ ∃ g∈G, g i=v := by simp [s]
  have si : i∈s := (mem i).mpr ⟨1,G.one_mem,rfl⟩
  have sj : j∉s := fun h => by obtain ⟨g,hg,e⟩ := (mem j).mp h; exact hj g hg e
  have stable (p : Perm (Fin d)) (hp : p∈G) (v : Fin d) : p v∈s ↔ v∈s := by
    rw [mem,mem]
    constructor
    · rintro ⟨g,hg,e⟩
      exact ⟨p⁻¹*g,G.mul_mem (G.inv_mem hp) hg,by simp [mul_apply,e]⟩
    · rintro ⟨g,hg,e⟩
      exact ⟨p*g,G.mul_mem hp hg,by simp [mul_apply,e]⟩
  have hx : x∈G := Subgroup.subset_closure (by simp)
  have hy : y∈G := Subgroup.subset_closure (by simp)
  have hz : z∈G := Subgroup.subset_closure (by simp)
  by_cases h : 2*s.card ≤ d
  · exact ⟨s,Finset.card_pos.mpr ⟨i,si⟩,h,stable x hx,stable y hy,stable z hz⟩
  · refine ⟨sᶜ,Finset.card_pos.mpr ⟨j,Finset.mem_compl.mpr sj⟩,?_,?_,?_,?_⟩
    · rw [Finset.card_compl,Fintype.card_fin]; omega
    all_goals intro v; simp only [Finset.mem_compl]; apply not_congr
    · exact stable x hx v
    · exact stable y hy v
    · exact stable z hz v

/-- Product one on the full set restricts to product one on a common
invariant subset. The three restricted signs multiply to one. -/
theorem compatible_cut {d : ℕ} {x y z : Perm (Fin d)} (hp : x*y*z=1) (ht : ¬ Transitive x y z) :
    ∃ t : ℕ, 0<t ∧ 2*t≤d ∧ ∃ A ≤ fullCycleType x, ∃ B ≤ fullCycleType y,
      ∃ C ≤ fullCycleType z, A.sum=t ∧ B.sum=t ∧ C.sum=t ∧ Even (t+A.card+B.card+C.card) := by
  obtain ⟨s,sp,small,hx,hy,hz⟩ := small_invariant ht
  let u := x.subtypePerm hx
  let v := y.subtypePerm hy
  let w := z.subtypePerm hz
  have eq : u*v*w=1 := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrArg (fun p : Perm (Fin d) => p i) hp
  let part (g : Perm {i // i∈s}) := g.cycleType+Multiset.replicate (s.card-g.cycleType.sum) 1
  have spec (g : Perm {i // i∈s}) : (part g).sum=s.card ∧
      g.sign = (-1 : ℤˣ)^(s.card+(part g).card) := by
    simpa [part] using block_sign g
  refine ⟨s.card,sp,small,part u,restricted_type x s hx,part v,restricted_type y s hy,
    part w,restricted_type z s hz,(spec u).1,(spec v).1,(spec w).1,?_⟩
  have sign := congrArg Equiv.Perm.sign eq
  rw [map_mul,map_mul,map_one,(spec u).2,(spec v).2,(spec w).2,←pow_add,←pow_add] at sign
  by_contra! odd
  have e : s.card+(part u).card+(s.card+(part v).card)+(s.card+(part w).card) =
      2*((s.card+(part u).card+(part v).card+(part w).card)/2+s.card)+1 := by
    rw [Nat.even_iff] at odd
    omega
  rw [e,pow_succ,pow_mul] at sign
  norm_num at sign


/-- A degree-eight genus-zero passport. All three profiles admit a block
of size two, but its projected cycle counts are 2, 1, 2. Their sum has the
wrong parity. Ordinary factorization therefore certifies transitivity. -/
theorem degree_eight :
    ∃ x y z : Perm (Fin 8), fullCycleType x = {1,1,6} ∧ fullCycleType y = {2,3,3} ∧
      fullCycleType z = {1,1,1,5} ∧ x*y*z=1 ∧ Transitive x y z := by
  let x := ([0,1,2,3,4,5] : List (Fin 8)).formPerm
  let r := ([0,1] : List (Fin 8)).formPerm
  let s := ([2,4,3] : List (Fin 8)).formPerm
  let t := ([5,6,7] : List (Fin 8)).formPerm
  let y := (r*s)*t
  let z := (x*y)⁻¹
  have cyc (l : List (Fin 8)) (nd : l.Nodup) (len : 2 ≤ l.length) (v : ℕ)
      (support : l.formPerm.support.card=v) : l.formPerm.cycleType={v} := by
    rw [(List.isCycle_formPerm nd len).cycleType,support]
  have hx : fullCycleType x={1,1,6} := by
    rw [fullCycleType,show x.cycleType={6} from cyc _ (by decide) (by decide) 6 (by decide)]
    decide
  have hy : fullCycleType y={2,3,3} := by
    have rs : Equiv.Perm.Disjoint r s := disjoint_iff_eq_or_eq.mpr (by decide)
    have st : Equiv.Perm.Disjoint (r*s) t := disjoint_iff_eq_or_eq.mpr (by decide)
    unfold y fullCycleType
    rw [st.cycleType_mul,rs.cycleType_mul,
      show r.cycleType={2} from cyc _ (by decide) (by decide) 2 (by decide),
      show s.cycleType={3} from cyc _ (by decide) (by decide) 3 (by decide),
      show t.cycleType={3} from cyc _ (by decide) (by decide) 3 (by decide)]
    decide
  have hz : fullCycleType z={1,1,1,5} := by
    have e : x*y=([0,2,5,6,7] : List (Fin 8)).formPerm := by decide
    unfold z
    rw [OMA.R_aist_zieve_conjecture_three_branch_points_R1.fullCycleType_inv,e,fullCycleType,
      cyc _ (by decide) (by decide) 5 (by decide)]
    decide
  have prod : x*y*z=1 := mul_inv_cancel _
  refine ⟨x,y,z,hx,hy,hz,prod,?_⟩
  by_contra ht
  obtain ⟨e,ep,ed,A,ha,B,hb,C,hc,hA,hB,hC,par⟩ := compatible_cut prod ht
  rw [hx] at ha
  rw [hy] at hb
  rw [hz] at hc
  let a : Multiset ℕ := {1,1,6}
  let b : Multiset ℕ := {2,3,3}
  let c : Multiset ℕ := {1,1,1,5}
  have exclude : ∀ A : ↥a.powerset.toFinset, ∀ B : ↥b.powerset.toFinset,
    ∀ C : ↥c.powerset.toFinset, 0 < A.val.sum → 2*A.val.sum ≤ 8 →
    B.val.sum=A.val.sum → C.val.sum=A.val.sum →
      ¬ Even (A.val.sum+A.val.card+B.val.card+C.val.card) := by decide
  have no := exclude ⟨A,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ha)⟩
    ⟨B,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hb)⟩
    ⟨C,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hc)⟩
  exact no (by simpa [hA]) (by simpa [hA]) (by simpa [hA]) (by simpa [hA]) (by simpa [hA])


theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1.H1 := by
  intro ordinary repair d hd a b c ha hb hc h3 hab hbc hsum hdef la lb lc he
  have ex := ordinary d hd a b c ha hb hc h3 hab hbc hsum hdef la lb lc he
  obtain ⟨x,y,hx,hy,hz⟩ := ex
  let z := (x*y)⁻¹
  have prod : x*y*z=1 := mul_inv_cancel _
  by_cases ht : Transitive x y z
  · exact ⟨x,y,z,hx,hy,hz,prod,ht⟩
  · have cut := compatible_cut prod ht
    change fullCycleType z = c at hz
    rw [hx,hy,hz] at cut
    exact repair d hd a b c ha hb hc h3 hab hbc hsum hdef la lb lc he cut ⟨x,y,hx,hy,hz⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R2

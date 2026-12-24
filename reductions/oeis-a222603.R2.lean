import OMAStatements.S_oeis_a222603

-- Reduction oeis-a222603.R2 of Sun's practical-number graph conjecture.
-- Credit: @jmillertasirio

/-!
On the practical numbers in [k²,3k²) we ask two finite questions.

H1. Can we bound the sum of the k largest displacements by less than k²?
Use any practical splits, with a common allowance t plus individual extras e p.
For the exact displacements the best t is the kth largest one, or zero if
there are fewer than k entries.

H2. Must every partition with more than k vertices on each side have
a crossing edge inside the interval? Small isolated pieces are allowed.

Every increasing path entering the interval from below lands below 2k².
It must visit more than k vertices in order to cross, by H1. Two distinct
components from below would therefore give a forbidden partition in H2.
One interval passing both tests connects every start below its left end.
The tests make no assumption about what happens above the right end.

The earlier proposal in #226426 uses vertices which no edge jumps over.
The present tests allow every vertex in the block to be jumped over.
-/

namespace OMA.R_oeis_a222603_R2

open OMA.S_oeis_a222603 (IsPractical h H)
open scoped Classical

/-- Practical splits with a bound on the sum of the largest k jumps. -/
def H1 : Prop :=
  ∃ K, ∀ k : ℕ, K ≤ k →
    let V := (Finset.Ico (k^2) (3*k^2)).filter IsPractical
    ∃ (t : ℕ) (e : ℕ → ℕ), k*t + (∑ p ∈ V, e p) < k^2 ∧
      ∀ p ∈ V, ∃ x y : ℕ, IsPractical x ∧ IsPractical y ∧
        x+y = 2*(p+1) ∧ x ≤ p+t+e p ∧ y ≤ p+t+e p

/-- Unboundedly many blocks have no partition into two large parts
without a crossing step internal to the block. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k, K ≤ k ∧
    let V := (Finset.Ico (k^2) (3*k^2)).filter IsPractical
    ∀ A ⊆ V, k < A.card → k < (V \ A).card →
      ∃ p ∈ V, h p ∈ V ∧ ¬(p ∈ A ↔ h p ∈ A)

/-- Doubling a practical number keeps it practical. Double the
divisors for the quotient, and use 1 for an odd remainder. -/
lemma twice {p : ℕ} (hp : IsPractical p) : IsPractical (2*p) := by
  have pos : 0 < 2*p := by have := hp.1; omega
  refine ⟨pos, fun n hn => ?_⟩
  obtain ⟨s,sub,eq⟩ := hp.2 (n/2) (by omega)
  let d := s.image (fun i => 2*i)
  have sd : d ⊆ (2*p).divisors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (sub hi)), pos.ne'⟩
  have sum : d.sum id = 2*(n/2) := by
    unfold d
    rw [Finset.sum_image (by intro x _ y _ he; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)]
    change ∑ x ∈ s, 2*id x = _
    rw [← Finset.mul_sum, eq]
  by_cases ev : n%2 = 0
  · exact ⟨d,sd,by omega⟩
  have one : 1 ∉ d := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    omega
  refine ⟨insert 1 d, Finset.insert_subset
    (Nat.mem_divisors.mpr ⟨one_dvd _, pos.ne'⟩) sd, ?_⟩
  rw [Finset.sum_insert one, id_eq, sum]
  omega

lemma two : IsPractical 2 := by
  have one : IsPractical 1 := by
    refine ⟨by decide,fun n le => ?_⟩
    interval_cases n
    · exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
    exact ⟨{1},by simp,by simp⟩
  exact twice one

/-- An exhibited pair gives an upper bound on the least choice. -/
lemma compare {p x y : ℕ} (hx : IsPractical x) (hy : IsPractical y)
    (sum : x+y = 2*(p+1)) :
    p < h p ∧ IsPractical (h p) ∧ h p ≤ max x y := by
  let C := {u | p < u ∧ IsPractical u ∧ ∃ v, IsPractical v ∧ u+v = 2*(p+1)}
  have pair : max x y ∈ C := by
    rcases le_total x y with l|l
    · rw [max_eq_right l]
      exact ⟨by omega,hy,x,hx,by omega⟩
    rw [max_eq_left l]
    exact ⟨by omega,hx,y,hy,sum⟩
  have least : h p ∈ C := Nat.sInf_mem ⟨_,pair⟩
  exact ⟨least.1,least.2.1,Nat.sInf_le pair⟩

lemma step {p : ℕ} (hp : IsPractical p) :
    p < h p ∧ IsPractical (h p) ∧ h p ≤ 2*p := by
  have := hp.1
  simpa only [max_eq_left (by omega : 2 ≤ 2*p)] using
    compare (p := p) (twice hp) two (by omega)

lemma edge {p : ℕ} (hp : IsPractical p) : H.Adj p (h p) := by
  obtain ⟨lt,pr,_⟩ := step hp
  exact ⟨lt.ne,Or.inl ⟨hp,pr,lt,rfl⟩⟩

lemma tail_mono {x y : ℕ} (hxy : x ≤ y) (S : Finset ℕ) (w : ℕ → ℕ) :
    (∑ p ∈ S.filter (y ≤ ·), w p) ≤ (∑ p ∈ S.filter (x ≤ ·), w p) := by
  apply Finset.sum_le_sum_of_subset
  intro p hp
  have h := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h.1,hxy.trans h.2⟩

lemma tail_step {x y : ℕ} {S : Finset ℕ} (hxy : x < y) (hx : x ∈ S)
    (w : ℕ → ℕ) : w x + (∑ p ∈ S.filter (y ≤ ·), w p) ≤ (∑ p ∈ S.filter (x ≤ ·), w p) := by
  have ne : x ∉ S.filter (y ≤ ·) := fun a => hxy.not_ge (Finset.mem_filter.mp a).2
  rw [← Finset.sum_insert ne]
  apply Finset.sum_le_sum_of_subset
  apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hx,le_rfl⟩)
  intro p hp
  have u := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨u.1,hxy.le.trans u.2⟩

/-- A path entering below B lands below 2B. Once it is in the block, it
cannot exit by jumping only from members of S unless they contribute B
in total displacement. The last jump is counted in full. -/
lemma escape_aux {B : ℕ} (S : Finset ℕ) (w : ℕ → ℕ)
    (bound : ∀ p ∈ S, h p ≤ p+w p) (x : ℕ) (hx : IsPractical x)
    (room : max (2*B) x + (∑ p ∈ S.filter (x ≤ ·), w p) < 3*B) :
    ∃ y, B ≤ y ∧ y < 3*B ∧ IsPractical y ∧ y ∉ S ∧ H.Reachable x y := by
  have lt : x < 3*B := by omega
  by_cases done : B ≤ x ∧ x ∉ S
  · exact ⟨x,done.1,lt,hx,done.2,SimpleGraph.Reachable.refl _⟩
  obtain ⟨inc,good,twice_le⟩ := step hx
  have room' : max (2*B) (h x) + (∑ p ∈ S.filter ((h x) ≤ ·), w p) < 3*B := by
    have := tail_mono inc.le S w
    by_cases big : B ≤ x
    · have mem : x ∈ S := Classical.byContradiction fun bad => done ⟨big,bad⟩
      have cost := tail_step inc mem w
      have jump := bound x mem
      omega
    omega
  obtain ⟨y,lo,hi,py,ne,path⟩ := escape_aux S w bound (h x) good room'
  exact ⟨y,lo,hi,py,ne,(edge hx).reachable.trans path⟩
termination_by 3*B-x
decreasing_by omega

/-- No family of k or fewer exceptional vertices can carry a path
across this interval. -/
lemma avoid {k t : ℕ} {e : ℕ → ℕ} {V : Finset ℕ}
    (members : ∀ p : ℕ, p ∈ V ↔ k^2 ≤ p ∧ p < 3*k^2 ∧ IsPractical p)
    (cost : k*t + (∑ p ∈ V, e p) < k^2)
    (pairs : ∀ p ∈ V, ∃ x y : ℕ, IsPractical x ∧ IsPractical y ∧
      x+y = 2*(p+1) ∧ x ≤ p+t+e p ∧ y ≤ p+t+e p)
    {x : ℕ} (hx : IsPractical x) (sx : x < k^2) {A : Finset ℕ}
    (sub : A ⊆ V) (few : A.card ≤ k) :
    ∃ y ∈ V, y ∉ A ∧ H.Reachable x y := by
  have bound : ∀ p ∈ A, h p ≤ p+(t+e p) := by
    intro p hp
    obtain ⟨u,v,hu,hv,eq,lu,lv⟩ := pairs p (sub hp)
    have := (compare hu hv eq).2.2
    omega
  have sum : ∑ p ∈ A, (t+e p) < k^2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right t few)
      (Finset.sum_le_sum_of_subset sub)) cost
  have le : ∑ p ∈ A.filter (x ≤ ·), (t+e p) ≤ ∑ p ∈ A, (t+e p) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  obtain ⟨y,low,high,py,out,reach⟩ :=
    escape_aux (B := k^2) A (fun p => t+e p) bound x hx (by omega)
  exact ⟨y,(members y).mpr ⟨low,high,py⟩,out,reach⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222603.main := by
  rintro ⟨K,test⟩ cross x y px py
  obtain ⟨k,big,mix⟩ := cross (K+x+y+1)
  obtain ⟨t,e,cost,pairs⟩ := test k (by omega)
  have kk : k ≤ k^2 := Nat.le_self_pow (by decide) _
  let V := (Finset.Ico (k^2) (3*k^2)).filter IsPractical
  have members (p : ℕ) : p ∈ V ↔ k^2 ≤ p ∧ p < 3*k^2 ∧ IsPractical p := by
    simp only [V, Finset.mem_filter, Finset.mem_Ico, and_assoc]
  by_contra dis
  let A := V.filter (H.Reachable x)
  have sub : A ⊆ V := Finset.filter_subset _ _
  have reach {p : ℕ} (hp : p ∈ V) : p ∈ A ↔ H.Reachable x p :=
    ⟨fun hm => (Finset.mem_filter.mp hm).2,fun r => Finset.mem_filter.mpr ⟨hp,r⟩⟩
  have left : k < A.card := by
    by_contra! few
    obtain ⟨p,hp,out,r⟩ := avoid members cost pairs px (by omega) sub few
    exact out ((reach hp).mpr r)
  have right : k < (V \ A).card := by
    by_contra! few
    obtain ⟨p,hp,out,r⟩ := avoid members cost pairs py (by omega) Finset.sdiff_subset few
    exact out (Finset.mem_sdiff.mpr ⟨hp,fun mem => dis (((reach hp).mp mem).trans r.symm)⟩)
  obtain ⟨p,hp,hq,bad⟩ := mix A sub left right
  have link := (edge ((members p).mp hp).2.2).reachable
  apply bad
  rw [reach hp,reach hq]
  exact ⟨fun r => r.trans link,fun r => r.trans link.symm⟩

end OMA.R_oeis_a222603_R2

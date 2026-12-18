import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1
-- adapted from proofs/AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H4.R1.H2.R1.H2.lean by @tharunekam
section RedScope
namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
def H1:Prop :=
  ∀ (n:ℕ),15 ≤ n →
    let realizes:=fun (k:ℕ) (m:Multiset ℕ) =>
      (Odd k → ∃ C:Multiset (Cycle (completeGraph (Fin k))),IsCycleDecomposition _ C∧lengths C=m) ∧
      (Even k → ∀ I:(completeGraph (Fin k)).Subgraph,I.IsPerfectMatching →
        ∃ C:Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)),IsCycleDecomposition _ C∧lengths C=m)
    let holds:=fun k:ℕ=>∀ m:Multiset ℕ,(∀ x∈m,3 ≤ x∧x ≤ k) →
      m.sum=(if Odd k then k.choose 2 else k.choose 2 - k / 2) → realizes k m
    holds (n - 1) → holds (n - 2) → holds (n - 3) →
    ∀ a:Multiset ℕ,(∀ x∈a,3 ≤ x∧x ≤ n) →
      a.sum=(if Odd n then n.choose 2 else n.choose 2 - n / 2) → a.count n ≤ 1 →
      ((a.filter (fun x=>6 ≤ x∧x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4+6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3+10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3+9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x:ℕ,n ≤ x+2 → x < n → a.count x=0) ∧
       (1 ≤ a.count 5 → ∀ x:ℕ,n ≤ x+4 → x < n → a.count x=0)) →
      (a.count n=1∧(n∈([15,16,17,18,19,20,22,24,26]:List ℕ)∧3 ≤ a.count 5∧(n=24 → 2 ≤ a.count 4))) → 20 < n → n=22 → realizes n a
def H2:Prop :=
  ∀ (n:ℕ),15 ≤ n →
    let realizes:=fun (k:ℕ) (m:Multiset ℕ) =>
      (Odd k → ∃ C:Multiset (Cycle (completeGraph (Fin k))),IsCycleDecomposition _ C∧lengths C=m) ∧
      (Even k → ∀ I:(completeGraph (Fin k)).Subgraph,I.IsPerfectMatching →
        ∃ C:Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)),IsCycleDecomposition _ C∧lengths C=m)
    let holds:=fun k:ℕ=>∀ m:Multiset ℕ,(∀ x∈m,3 ≤ x∧x ≤ k) →
      m.sum=(if Odd k then k.choose 2 else k.choose 2 - k / 2) → realizes k m
    holds (n - 1) → holds (n - 2) → holds (n - 3) →
    ∀ a:Multiset ℕ,(∀ x∈a,3 ≤ x∧x ≤ n) →
      a.sum=(if Odd n then n.choose 2 else n.choose 2 - n / 2) → a.count n ≤ 1 →
      ((a.filter (fun x=>6 ≤ x∧x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4+6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3+10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3+9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x:ℕ,n ≤ x+2 → x < n → a.count x=0) ∧
       (1 ≤ a.count 5 → ∀ x:ℕ,n ≤ x+4 → x < n → a.count x=0)) →
      (a.count n=1∧(n∈([15,16,17,18,19,20,22,24,26]:List ℕ)∧3 ≤ a.count 5∧(n=24 → 2 ≤ a.count 4))) → 20 < n → n=24 → realizes n a
def H3:Prop :=
  ∀ (n:ℕ),15 ≤ n →
    let realizes:=fun (k:ℕ) (m:Multiset ℕ) =>
      (Odd k → ∃ C:Multiset (Cycle (completeGraph (Fin k))),IsCycleDecomposition _ C∧lengths C=m) ∧
      (Even k → ∀ I:(completeGraph (Fin k)).Subgraph,I.IsPerfectMatching →
        ∃ C:Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)),IsCycleDecomposition _ C∧lengths C=m)
    let holds:=fun k:ℕ=>∀ m:Multiset ℕ,(∀ x∈m,3 ≤ x∧x ≤ k) →
      m.sum=(if Odd k then k.choose 2 else k.choose 2 - k / 2) → realizes k m
    holds (n - 1) → holds (n - 2) → holds (n - 3) →
    ∀ a:Multiset ℕ,(∀ x∈a,3 ≤ x∧x ≤ n) →
      a.sum=(if Odd n then n.choose 2 else n.choose 2 - n / 2) → a.count n ≤ 1 →
      ((a.filter (fun x=>6 ≤ x∧x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4+6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3+10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3+9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x:ℕ,n ≤ x+2 → x < n → a.count x=0) ∧
       (1 ≤ a.count 5 → ∀ x:ℕ,n ≤ x+4 → x < n → a.count x=0)) →
      (a.count n=1∧(n∈([15,16,17,18,19,20,22,24,26]:List ℕ)∧3 ≤ a.count 5∧(n=24 → 2 ≤ a.count 4))) → 20 < n → n=26 → realizes n a
theorem main:H1 → H2 → H3 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1.H2:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1.H2]
  intro a22 a24 a26 n hn h1 h2 h3 a hb ht hc ha hs cut
  have member:=hs.2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  obtain h | h | h:n=22∨n=24∨n=26:=by omega
  · exact a22 n hn h1 h2 h3 a hb ht hc ha hs cut h
  · exact a24 n hn h1 h2 h3 a hb ht hc ha hs cut h
  · exact a26 n hn h1 h2 h3 a hb ht hc ha hs cut h
end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1
end RedScope
namespace ChildH1
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
def liftCycle (f:G →g H) (hf:Function.Injective f) (c:Cycle G):Cycle H where
  base:=f c.base
  walk:=c.walk.map f
  isCycle:=(Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle
theorem lengths_lift (f:G →g H) (hf:Function.Injective f) (C:Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf))=lengths C:=by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _=>Walk.length_map f c.walk
open Classical in
noncomputable def coverage (C:Multiset (Cycle G)) (e:Sym2 V):ℕ :=
  (C.filter fun c=>e∈c.edges).card
theorem change_decomposition_instances {f₁ f₂:Fintype V} {d₁ d₂:DecidableEq V}
    {r₁ r₂:DecidableRel G.Adj} {C:Multiset (Cycle G)}
    (h:@IsCycleDecomposition V f₁ d₁ G r₁ C):@IsCycleDecomposition V f₂ d₂ G r₂ C:=by
  have hf:f₂=f₁:=Subsingleton.elim _ _
  have hd:d₂=d₁:=Subsingleton.elim _ _
  have hr:r₂=r₁:=Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h
theorem decomposition_iff_coverage [Fintype V] [dv:DecidableEq V] [DecidableRel G.Adj]
    (C:Multiset (Cycle G)):IsCycleDecomposition G C ↔
      ∀ e∈G.edgeFinset,coverage C e=1:=by
  have h:dv=(fun x y=>Classical.propDecidable (x=y)):=Subsingleton.elim _ _
  subst dv
  rfl
open Classical in
theorem coverage_cons (c:Cycle G) (C:Multiset (Cycle G)) (e:Sym2 V) :
    coverage (c ::ₘ C) e=(if e∈c.edges then 1 else 0)+coverage C e:=by
  classical
  by_cases h:e∈c.edges <;> simp [coverage,h,Nat.add_comm]
theorem coverage_add (C D:Multiset (Cycle G)) (e:Sym2 V) :
    coverage (C+D) e=coverage C e+coverage D e:=by
  classical simp [coverage]
theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f:G →g H) (hf:Function.Injective f) {C:Multiset (Cycle G)}
    (hC:IsCycleDecomposition G C) (e:Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d∈G.edgeSet,d.map f=e then 1 else 0):=by
  classical
  rw [coverage,Multiset.filter_map,Multiset.card_map]
  split_ifs with he
  · obtain ⟨d,hd,rfl⟩:=he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges,liftCycle,Walk.edges_map,Sym2.map.injective hf]
  · suffices h:(C.filter ((fun c=>e∈c.edges) ∘ liftCycle f hf))=0 by rw [h];rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e∈(c.walk.map f).edges at hc
    rw [Walk.edges_map,List.mem_map] at hc
    obtain ⟨d,hd,rfl⟩:=hc
    exact he ⟨d,c.walk.edges_subset_edgeSet hd,rfl⟩
open Classical in
noncomputable def indexedFamily {ι:Type*} [Fintype ι] (f:ι → Cycle G) :
    Multiset (Cycle G):=Finset.univ.val.map f
open Classical in
theorem coverage_indexed {ι:Type*} [Fintype ι] (f:ι → Cycle G) (e:Sym2 V) :
    coverage (indexedFamily f) e=(Finset.univ.filter (fun i=>e∈(f i).edges)).card:=by
  simp [coverage,indexedFamily,Multiset.filter_map,Finset.card]
theorem lengths_indexed {ι:Type*} [Fintype ι] (f:ι → Cycle G) {k:ℕ}
    (h:∀ i,(f i).length=k) :
    lengths (indexedFamily f)=Multiset.replicate (Fintype.card ι) k:=by
  classical
  simp [lengths,indexedFamily,Multiset.map_map,h]
open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r:V ≃ W)
    (hr:∀ x y,G.Adj x y↔H.Adj (r x) (r y))
    {a:Multiset ℕ} {C:Multiset (Cycle G)} (hc:IsCycleDecomposition G C)
    (hl:lengths C=a) :
    ∃ D:Multiset (Cycle H),IsCycleDecomposition H D∧lengths D=a:=by
  classical
  let f:G →g H:=⟨r,fun {x y} h=>(hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective),?_,(lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc,if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y),(hr _ _).mpr ?_,?_⟩
    · simpa using (mem_edgeFinset.mp he:H.Adj x y)
    · change s(r (r.symm x),r (r.symm y))=_
      simp
end BHP
end
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
def walkTo (base:V):(u:V) → List V → Option (G.Walk u base)
  | u,[]=>if h:G.Adj u base then some (.cons h .nil) else none
  | u,v :: vs=>if h:G.Adj u v then (walkTo base v vs).map (.cons h) else none
def readCycle:List V → Option (Cycle G)
  | []=>none
  | u :: vs=>do
    let w ← walkTo G u u vs
    if h:w.edges.Nodup∧0 < w.length∧w.support.tail.Nodup then
      return ⟨u,w,(Walk.isCycle_def w).mpr ⟨⟨h.1⟩,fun eq=>by simp [eq] at h,h.2.2⟩⟩
    else none
def family (rows:List (List V)):Multiset (Cycle G):=↑(rows.filterMap (readCycle G))
def Covers (C:Multiset (Cycle G)):Prop :=
  ∀ x y:V,G.Adj x y → (C.filter fun c=>s(x,y)∈c.edges).card=1
instance [Fintype V] (C:Multiset (Cycle G)):Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y:V,G.Adj x y → (C.filter fun c=>s(x,y)∈c.edges).card=1))
theorem decompose [Fintype V] {C:Multiset (Cycle G)} (hc:Covers G C) :
    IsCycleDecomposition G C:=by
  intro e
  induction e using Sym2.ind with
  | h x y=>exact fun he=>hc x y (mem_edgeFinset.mp he)
end BHP.Certificate
end
section
namespace BHP
open SimpleGraph AlspachConjecture
def edgeBudget (n:ℕ):=if Odd n then n.choose 2 else n.choose 2 - n / 2
open Classical in
def Realizes (n:ℕ) (a:Multiset ℕ):Prop :=
  (Odd n → ∃ C:Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C∧lengths C=a) ∧
  (Even n → ∀ I:(completeGraph (Fin n)).Subgraph,I.IsPerfectMatching →
    ∃ C:Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C∧lengths C=a)
def AlspachHolds (n:ℕ):Prop :=
  ∀ a:Multiset ℕ,(∀ x∈a,3 ≤ x∧x ≤ n) → a.sum=edgeBudget n → Realizes n a
structure IsAncestorList (n:ℕ) (a:Multiset ℕ):Prop where
  bounds:∀ x∈a,3 ≤ x∧x ≤ n
  total:a.sum=edgeBudget n
  middle:(a.filter (fun x=>6 ≤ x∧x < n)).card ≤ 1
  fives_fours:3 ≤ a.count 5 → 2 * a.count 4+6 ≤ n
  fives_threes:2 ≤ a.count 5 → 3 * a.count 3+10 ≤ n
  mixed:1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3+9 ≤ n
  four_gap:1 ≤ a.count 4 → ∀ x,n ≤ x+2 → x < n → a.count x=0
  five_gap:1 ≤ a.count 5 → ∀ x,n ≤ x+4 → x < n → a.count x=0
def middleSum (n:ℕ) (a:Multiset ℕ) :=
  (a.filter (fun x=>6 ≤ x∧x < n)).sum
theorem sum_by_length {n:ℕ} (hn:6 ≤ n) (a:Multiset ℕ)
    (hb:∀ x∈a,3 ≤ x∧x ≤ n) :
    a.sum=3*a.count 3+4*a.count 4+5*a.count 5+middleSum n a+n*a.count n:=by
  induction a using Multiset.induction_on with
  | empty=>simp [middleSum]
  | cons x a ih =>
    have h:=hb x (by simp)
    have hsum:=ih (fun y hy=>hb y (by simp [hy]))
    simp only [Multiset.sum_cons,middleSum,Multiset.filter_cons,
      Multiset.count_cons] at *
    split_ifs <;> simp_all only [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one,
      Nat.add_zero] <;> omega
theorem middleSum_le {n:ℕ} {a:Multiset ℕ} (ha:IsAncestorList n a)
    {d:ℕ} (hd:∀ x∈a,6 ≤ x → x < n → x ≤ d):middleSum n a ≤ d:=by
  let s:=a.filter (fun x=>6 ≤ x∧x < n)
  have hs:s.card ≤ 1:=ha.middle
  change s.sum ≤ d
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Multiset.card_eq_zero.mp h]
  · obtain ⟨x,hx⟩:=Multiset.card_eq_one.mp (show s.card=1 by omega)
    have hm:x∈s:=by simp [hx]
    obtain ⟨hm,hl,hu⟩:=Multiset.mem_filter.mp hm
    simpa [hx] using hd x hm hl hu
end BHP
end
section
namespace BHP
def shape (n t f p k:ℕ):Multiset ℕ :=
  Multiset.replicate t 3+Multiset.replicate f 4+Multiset.replicate p 5 +
    (if k=0 then 0 else {k})+{n}
theorem one_ham_shape {n:ℕ} (hn:15 ≤ n) {a:Multiset ℕ}
    (ha:IsAncestorList n a) (hh:a.count n=1) :
    ∃ k,(k=0∨6 ≤ k∧k < n∧k∈a) ∧
      a=shape n (a.count 3) (a.count 4) (a.count 5) k:=by
  let s:=a.filter (fun x=>6 ≤ x∧x < n)
  have hs:s.card ≤ 1:=ha.middle
  have hshape:a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5+s+{n}:=by
    ext x
    simp only [s,Multiset.count_add,Multiset.count_replicate,Multiset.count_filter,
      Multiset.count_singleton]
    have hb:=ha.bounds x
    by_cases hm:x∈a
    · have h:=hb hm
      split_ifs <;> simp_all <;> omega
    · have hz:=Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩:=Multiset.card_eq_one.mp (show s.card=1 by omega)
    have hmem:k∈s:=by simp [hk]
    obtain ⟨hm,hl,hu⟩:=Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k≠0 by omega] using hshape⟩
theorem triangles_and_one_length {n:ℕ} (hn:15 ≤ n) {a:Multiset ℕ}
    (ha:IsAncestorList n a) (hh:a.count n=1) (ht:2 ≤ a.count 3)
    (hf:a.count 4=0) (hp:a.count 5=0) :
    ∃ t k,0 < t∧3 ≤ k∧k < n∧a=Multiset.replicate t 3+{k}+{n}:=by
  obtain ⟨k,hk,he⟩:=one_ham_shape hn ha hh
  rcases hk with rfl|⟨hl,hu,_⟩
  · refine ⟨a.count 3 - 1,3,by omega,by decide,by omega,?_⟩
    have hc:Multiset.replicate (a.count 3) 3=Multiset.replicate (a.count 3-1) 3+{3}:=by
      rw [← Multiset.replicate_one (a:=3),← Multiset.replicate_add]
      congr 1
      omega
    simpa [shape,hf,hp,hc] using he
  · exact ⟨a.count 3,k,by omega,by omega,hu,by simpa [shape,hf,hp,show k≠0 by omega] using he⟩
end BHP
end
section
namespace BHP
open SimpleGraph
def pairMatching {m k:ℕ} (q:Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts:=Set.univ
  Adj x y:=(q x).1=(q y).1∧(q x).2≠(q y).2
  adj_sub:=by intro x y h he;subst y;exact h.2 rfl
  edge_vert:=by simp
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
theorem pairMatching_perfect {m k:ℕ} (q:Fin m ≃ Fin k × Bool) :
    (pairMatching q).IsPerfectMatching:=by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1,!(q x).2),?_,?_⟩
  · change (q x).1=_∧(q x).2≠_
    simp
  · intro y hy
    change (q x).1=(q y).1∧(q x).2≠(q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h:(q x).2 <;> cases h':(q y).2 <;> simp_all)
theorem matching_coordinates {n:ℕ} (I:(completeGraph (Fin n)).Subgraph)
    (hI:I.IsPerfectMatching) :
    ∃ e:Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q,I.Adj (e p) (e q)↔p.1=q.1∧p.2≠q.2:=by
  classical
  let mate (u:Fin n):=(Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u):I.Adj u (mate u):=(Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u):mate (mate u)=u:=hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u):u≠mate u:=I.adj_sub (hm u)
  let R:={u:Fin n // u < mate u}
  let label:R × Bool → Fin n:=fun (u,b)=>if b then mate u else u
  have inject:Function.Injective label:=by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    have hu:=u.property
    have hv:=v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h,hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h,hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject:Function.Surjective label:=by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩,false),rfl⟩
    · exact ⟨(⟨mate u,by rwa [hi]⟩,true),hi u⟩
  let e:=Equiv.ofBijective label ⟨inject,surject⟩
  have hcard:=Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  let r:Fin (n/2) ≃ R:=Fintype.equivOfCardEq (by simp only [Fintype.card_fin];omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e,?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c))↔i=j∧b≠c
  have other:mate (label (r i,b))=label (r i,!b):=by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h':=hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha:=@inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha),by
      have:=congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl,h⟩
    have hb:c=!b:=by cases b <;> cases c <;> simp_all
    rw [hb,← other]
    exact hm _
end BHP
end
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture
def graph (n:ℕ):SimpleGraph (Fin n) where
  Adj x y:=x≠y∧(n % 2=1∨x.val / 2≠y.val / 2)
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.imp id Ne.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
instance (n:ℕ):DecidableRel (graph n).Adj :=
  fun x y=>inferInstanceAs (Decidable (x≠y∧(n % 2=1∨x.val/2≠y.val/2)))
def code {n:ℕ}:Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b=>Nat.pair (min a.val b.val) (max a.val b.val),
    fun a b=>by dsimp;rw [min_comm a.val,max_comm a.val]⟩
private theorem code_inj {n:ℕ}:Function.Injective (@code n):=by
  intro e d h
  induction e using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h c d =>
      change Nat.pair (min a.val b.val) (max a.val b.val) =
        Nat.pair (min c.val d.val) (max c.val d.val) at h
      rw [Nat.pair_eq_pair] at h
      rw [Sym2.eq_iff]
      simp only [Fin.ext_iff]
      omega
private def pathOK {n} (b:Fin n):Fin n → List (Fin n) → Prop
  | u,[]=>(graph n).Adj u b
  | u,v :: vs=>(graph n).Adj u v∧pathOK b v vs
private instance {n} (b u:Fin n) (vs:List (Fin n)):Decidable (pathOK b u vs):=by
  induction vs generalizing u with
  | nil=>exact inferInstanceAs (Decidable ((graph n).Adj u b))
  | cons v vs ih =>
    letI:=ih v
    exact inferInstanceAs (Decidable ((graph n).Adj u v∧pathOK b v vs))
private def path {n} (b:Fin n):(u:Fin n) → (vs:List (Fin n)) →
    pathOK b u vs → (graph n).Walk u b
  | _,[],h=>.cons h .nil
  | _,v::vs,h=>.cons h.1 (path b v vs h.2)
private def edgeList {n} (b:Fin n):Fin n → List (Fin n) → List (Sym2 (Fin n))
  | u,[]=>[s(u,b)]
  | u,v::vs=>s(u,v) :: edgeList b v vs
private theorem path_edges {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).edges=edgeList b u vs:=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
private theorem path_support {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).support=u :: (vs ++ [b]):=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
def codes {n}:List (Fin n) → List ℕ
  | []=>[]
  | u :: vs=>(edgeList u u vs).map code
def valid {n} (row:List (Fin n)):Bool :=
  match row with
  | []=>false
  | u :: vs=>decide (pathOK u u vs∧(vs ++ [u]).Nodup∧(codes (u::vs)).Nodup)
private theorem row_cycle {n} (row:List (Fin n)) (h:valid row=true) :
    ∃ c:Cycle (graph n),c.length=row.length∧c.edges.map code=codes row:=by
  cases row with
  | nil=>contradiction
  | cons u vs =>
    obtain ⟨ha,hv,he⟩:=of_decide_eq_true h
    let w:=path u u vs ha
    have hs:w.support=u :: (vs ++ [u]):=path_support ..
    have hw:w.edges=edgeList u u vs:=path_edges ..
    have hl:=w.length_support
    simp only [hs,List.length_cons,List.length_append,List.length_nil] at hl
    refine ⟨⟨u,w,Walk.isCycle_def w |>.mpr ⟨⟨?_⟩,?_,?_⟩⟩,?_,?_⟩
    · rw [hw]
      exact List.Nodup.of_map _ he
    · intro hn
      simp [hn] at hl
    · simpa only [hs,List.tail_cons] using hv
    · change w.length=vs.length+1
      omega
    · exact congrArg _ hw
def expected (n:ℕ):List ℕ :=
  (List.range n).flatMap fun j =>
    ((List.range j).filter fun i=>n % 2 == 1 || i/2 != j/2).map fun i=>Nat.pair i j
private theorem expected_count {n} {u v:Fin n} (h:(graph n).Adj u v) :
    (expected n).count (code s(u,v))=1:=by
  have aux (x y:ℕ) (hy:y < n) (hxy:x < y) (ha:n%2=1∨x/2≠y/2) :
      (expected n).count (Nat.pair x y)=1:=by
    rw [expected,List.count_flatMap]
    have step (j:ℕ):List.count (Nat.pair x y)
        (((List.range j).filter fun i=>n%2 == 1 || i/2 != j/2).map fun i=>Nat.pair i j) =
          if j=y then 1 else 0:=by
      split_ifs with hj
      · subst j
        apply List.count_eq_one_of_mem
        · exact (List.nodup_range.filter _).map (fun _ _ eq=>(Nat.pair_eq_pair.mp eq).1)
        · simp [List.mem_map,Nat.pair_eq_pair,hxy,ha]
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map,Nat.pair_eq_pair,hj]
    simp only [Function.comp_def,step]
    have flags (xs:List ℕ) :
        (xs.map (fun j=>(if j=y then 1 else 0:ℕ))).sum=xs.count y:=by
      induction xs with
      | nil=>rfl
      | cons u us ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq]
        omega
    rw [flags]
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hy)
  change (expected n).count (Nat.pair (min u.val v.val) (max u.val v.val))=1
  rcases lt_trichotomy u.val v.val with hu|hu|hu
  · simpa [min_eq_left hu.le,max_eq_right hu.le] using aux _ _ v.isLt hu h.2
  · exact (h.1 (Fin.ext hu)).elim
  · simpa [min_eq_right hu.le,max_eq_left hu.le] using aux _ _ u.isLt hu (h.2.imp id Ne.symm)
private theorem family_of_rows {n} (rows:List (List (Fin n)))
    (h:∀ r∈rows,valid r=true) :
    ∃ C:Multiset (Cycle (graph n)),lengths C=↑(rows.map List.length) ∧
      ∀ e,coverage C e=(rows.flatMap codes).count (code e):=by
  classical
  induction rows with
  | nil=>exact ⟨0,rfl,by simp [coverage]⟩
  | cons r rs ih =>
    obtain ⟨c,hl,he⟩:=row_cycle r (h _ (by simp))
    obtain ⟨D,hD,hc⟩:=ih (fun s hs=>h s (by simp [hs]))
    refine ⟨c ::ₘ D,?_,fun e=>?_⟩
    · simp only [lengths,Multiset.map_cons,List.map_cons,hl]
      exact congrArg (Multiset.cons r.length) hD
    · rw [coverage_cons,hc,List.flatMap_cons,List.count_append,← he,
        List.count_map_of_injective _ _ code_inj]
      split_ifs with hm
      · rw [List.count_eq_one_of_mem (l:=c.edges) c.isCycle.edges_nodup hm]
      · rw [List.count_eq_zero_of_not_mem hm]
private def mask:List ℕ → ℕ
  | []=>0
  | x :: xs=>(1 <<< x) ||| mask xs
private theorem mem_mask (xs:List ℕ) (e:ℕ) :
    (mask xs).testBit e=true↔e∈xs:=by
  induction xs with
  | nil=>simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl
private def consume:ℕ → List ℕ → Bool
  | m,[]=>m == 0
  | m,x :: xs=>m.testBit x && consume (m ^^^ (1 <<< x)) xs
private theorem count_consume {xs:List ℕ} {m:ℕ} (h:consume m xs=true) (e:ℕ) :
    xs.count e=if m.testBit e then 1 else 0:=by
  induction xs generalizing m with
  | nil =>
    have hm:m=0:=by simpa [consume] using h
    simp [hm]
  | cons x xs ih =>
    simp only [consume,Bool.and_eq_true] at h
    obtain ⟨hx,rest⟩:=h
    have hc:=ih rest
    by_cases he:x=e
    · subst x
      simp [Nat.testBit_xor,Nat.one_shiftLeft,hx] at hc ⊢
      exact hc
    · simp [Nat.testBit_xor,Nat.one_shiftLeft,he] at hc ⊢
      exact hc
theorem certified {n} (rows:List (List (Fin n)))
    (hv:rows.all valid=true)
    (hc:consume (mask (expected n)) (rows.flatMap codes)=true) :
    ∃ C:Multiset (Cycle (graph n)),IsCycleDecomposition _ C∧lengths C=↑(rows.map List.length):=by
  obtain ⟨C,hL,hE⟩:=family_of_rows rows (List.all_eq_true.mp hv)
  refine ⟨C,(decomposition_iff_coverage _).mpr ?_,hL⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hm:(mask (expected n)).testBit (code s(u,v))=true :=
      (mem_mask _ _).2 (List.count_pos_iff.mp (by rw [expected_count (mem_edgeFinset.mp he)];decide))
    rw [hE,count_consume hc,hm]
    rfl
end BHP.SmallishVerifier
end
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture
private def pairCoordinates {n:ℕ} (h:Even n):Fin n ≃ Fin (n/2) × Bool where
  toFun x:=(⟨x.val / 2,by obtain ⟨k,hk⟩:=h;omega⟩,decide (x.val % 2=1))
  invFun:=fun (i,b)=>⟨2*i.val+b.toNat,by cases b <;> simp <;> omega⟩
  left_inv:=by
    intro x
    apply Fin.ext
    by_cases hx:x.val % 2=1 <;> simp [hx] <;> omega
  right_inv:=by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]
    omega
private theorem transfer {n:ℕ} {a:Multiset ℕ} {C:Multiset (Cycle (graph n))}
    (hC:IsCycleDecomposition _ C) (hL:lengths C=a):Realizes n a:=by
  classical
  constructor
  · intro ho
    refine transport_decomposition (Equiv.refl _) ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨_))↔u≠v
    simp [Nat.odd_iff.mp ho]
  · intro he I hI
    obtain ⟨r,hr⟩:=matching_coordinates I hI
    let q:=pairCoordinates he
    let g:=q.trans r
    refine transport_decomposition g ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨u.val/2≠v.val/2)) ↔
      g u≠g v∧¬ I.Adj (r (q u)) (r (q v))
    rw [hr,g.injective.ne_iff]
    have hp:(q u).1=(q v).1↔u.val/2=v.val/2:=Fin.ext_iff
    have hn:n%2≠1:=by obtain ⟨k,hk⟩:=he;omega
    simp only [hn,false_or]
    constructor
    · exact fun h=>⟨h.1,fun hh=>h.2 (hp.mp hh.1)⟩
    · rintro ⟨hne,hm⟩
      exact ⟨hne,fun h=>hm ⟨hp.mpr h,fun hs=>hne (q.injective (Prod.ext (hp.mpr h) hs))⟩⟩
structure Key where
  t:ℕ
  f:ℕ
  p:ℕ
  k:ℕ
  deriving DecidableEq,BEq,Repr
def Key.lengths (v:Key) (n:ℕ):List ℕ :=
  List.replicate v.t 3 ++ List.replicate v.f 4 ++ List.replicate v.p 5 ++
    (if v.k=0 then [] else [v.k]) ++ [n]
private theorem shape_eq (v:Key) (n:ℕ) :
    (v.lengths n:Multiset ℕ)=shape n v.t v.f v.p v.k:=by
  by_cases h:v.k=0 <;> simp only [Key.lengths,shape,h,if_true,if_false,← Multiset.coe_add,
    Multiset.coe_replicate,Multiset.coe_singleton]
  rfl
private def unpack (n:ℕ) [NeZero n]:ℕ → ℕ → List (Fin n)
  | 0,_=>[]
  | l+1,w=>Fin.ofNat n (w%32) :: unpack n l (w/32)
def verify (n:ℕ) [NeZero n] (v:Key) (words:List ℕ):Bool :=
  let rows:=(v.lengths n).zipWith (unpack n) words
  rows.all valid && consume (mask (expected n)) (rows.flatMap codes) &&
    rows.map List.length == v.lengths n
theorem verify_sound (n:ℕ) [NeZero n] (v:Key) (words:List ℕ)
    (h:verify n v words=true):Realizes n (shape n v.t v.f v.p v.k):=by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨C,hC,hL⟩:=certified _ h.1.1 h.1.2
  exact transfer hC (hL.trans ((congrArg (fun l:List ℕ=>(l:Multiset ℕ)) h.2).trans (shape_eq v n)))
end BHP.SmallishVerifier
end
section
namespace BHP
private theorem tangent (n t:ℕ):2*t*n ≤ n*n+t*t:=by
  have h:2*(t:ℤ)*n ≤ (n:ℤ)*n+(t:ℤ)*t:=by nlinarith [sq_nonneg ((n:ℤ)-t)]
  exact_mod_cast h
private theorem odd_budget {n:ℕ} (h:Odd n) :
    2 * edgeBudget n+n=n*n:=by
  obtain ⟨k,rfl⟩:=h
  rw [edgeBudget,if_pos (show Odd (2*k+1) from ⟨k,rfl⟩),Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  rw [show (2*k+1)*(2*k)=((2*k+1)*k)*2 by ring,Nat.mul_div_cancel _ (by decide)]
  ring
private theorem even_budget {n:ℕ} (hn:1 ≤ n) (h:Even n) :
    2 * edgeBudget n+2*n=n*n:=by
  obtain ⟨k,rfl⟩:=h
  rw [edgeBudget,if_neg (show ¬ Odd (k+k) by grind),Nat.choose_two_right]
  rw [show (k+k)*(k+k-1)=(k*(k+k-1))*2 by ring,Nat.mul_div_cancel _ (by decide)]
  have h1:1 ≤ k+k-1:=by omega
  have h2:k ≤ k*(k+k-1):=by simpa using Nat.mul_le_mul_left k h1
  have h3:k*(k+k-1)+k=k*(k+k):=by
    rw [← Nat.mul_succ];congr 1;omega
  have h4:(k+k)*(k+k)=2*(k*(k+k)):=by ring
  omega
private theorem middle_bounds {n:ℕ} {a:Multiset ℕ} (ha:IsAncestorList n a) :
    middleSum n a ≤ n-1 ∧
    (1 ≤ a.count 4 → middleSum n a ≤ n-3) ∧
    (1 ≤ a.count 5 → middleSum n a ≤ n-5):=by
  refine ⟨middleSum_le ha (by intros;omega),?_,?_⟩
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp:=Multiset.count_pos.mpr hx
    have:=ha.four_gap h x
    omega
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp:=Multiset.count_pos.mpr hx
    have:=ha.five_gap h x
    omega
theorem zero_odd_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (ho:Odd n) (ha:IsAncestorList n a) (hh:a.count n=0) :
    (n-1)/2 ≤ a.count 3∨(n+1)/2 ≤ a.count 4∨(n-1)/2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_zero,Nat.add_zero,ha.total] at hs
  have he:=odd_budget ho
  have hk:=(middle_bounds ha).1
  have ht:=tangent n 15
  obtain ⟨k,hk'⟩:=ho
  omega
theorem zero_even_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (he:Even n) (ha:IsAncestorList n a) (hh:a.count n=0) :
    (n-2)/2 ≤ a.count 3∨(n-2)/2 ≤ a.count 4∨n-2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_zero,Nat.add_zero,ha.total] at hs
  have hb:=even_budget (by omega) he
  obtain ⟨hk,_,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 16
  obtain ⟨k,hk'⟩:=he
  omega
def Smallish (n fours fives:ℕ):Prop :=
  (n∈([15,16,17,18,19,20,22,24,26]:List ℕ)) ∧
    3 ≤ fives∧(n=24 → 2 ≤ fours)
theorem one_odd_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (ho:Odd n) (ha:IsAncestorList n a) (hh:a.count n=1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (n-5)/2 ≤ a.count 3∨(n-3)/2 ≤ a.count 4∨(3*n-11)/2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_one,ha.total] at hs
  have hb:=odd_budget ho
  obtain ⟨hk,hk4,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 15
  have ht':=tangent n 21
  obtain ⟨k,hk'⟩:=ho
  by_cases hsml:3 ≤ a.count 5∧n ≤ 19
  · left
    simp only [Smallish,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · right
    omega
theorem one_even_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (he:Even n) (ha:IsAncestorList n a) (hh:a.count n=1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (3*n-14)/2 ≤ a.count 3∨(n-2)/2 ≤ a.count 4∨2*n-9 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_one,ha.total] at hs
  have hb:=even_budget (by omega) he
  obtain ⟨hk,hk4,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 16
  have ht':=tangent n 24
  have ht'':=tangent n 28
  obtain ⟨k,hk'⟩:=he
  by_cases hsml:3 ≤ a.count 5∧n ≤ 26∧(n=24 → 2 ≤ a.count 4)
  · left
    simp only [Smallish,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · right
    omega
end BHP
end
section
namespace BHP.SmallishVerifier
def keys (n:ℕ):List Key :=
  (List.range ((n-10)/3+1)).flatMap fun t =>
  (List.range ((n-6)/2+1)).flatMap fun f =>
  (List.range (n-4)).flatMap fun k =>
  let p:=(edgeBudget n - (n+3*t+4*f+k))/5
  if (k=0∨6 ≤ k)∧(n=24 → 2 ≤ f)∧3 ≤ p ∧
      3*t+4*f+5*p+k+n=edgeBudget n then
    [⟨t,f,p,k⟩]
  else []
theorem smallish_key {n:ℕ} {a:Multiset ℕ} (hn:17 ≤ n)
    (ha:IsAncestorList n a) (hh:a.count n=1) (hs:Smallish n (a.count 4) (a.count 5)) :
    ∃ v∈keys n,a=shape n v.t v.f v.p v.k:=by
  obtain ⟨k,hk,he⟩:=one_ham_shape (by omega) ha hh
  obtain ⟨_,hp,h24⟩:=hs
  have ht:=ha.fives_threes (by omega:2 ≤ a.count 5)
  have hf:=ha.fives_fours hp
  have hkm:k ≤ n-5:=by
    rcases hk with rfl | ⟨_,hku,hkm⟩
    · omega
    · have:=ha.five_gap (by omega) k
      have:=Multiset.count_pos.mpr hkm
      omega
  have hsum:=(congrArg Multiset.sum he).symm.trans ha.total
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at hsum
  have ht':3*a.count 3+4*a.count 4+5*a.count 5+k+n=edgeBudget n:=by
    split_ifs at hsum <;> simp only [Multiset.sum_zero,Multiset.sum_singleton] at hsum <;> omega
  have heq:(edgeBudget n - (n+3*a.count 3+4*a.count 4+k))/5=a.count 5:=by omega
  refine ⟨⟨_,_,_,k⟩,?_,he⟩
  simp only [keys,List.mem_flatMap,List.mem_range]
  refine ⟨a.count 3,by omega,a.count 4,by omega,k,by omega,?_⟩
  rw [heq,if_pos ⟨hk.imp id (fun h=>h.1),h24,hp,ht'⟩]
  exact List.mem_singleton_self _
end BHP.SmallishVerifier
end
section
namespace BHP.SmallishVerifier.Order22
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0:{ ws:List ℕ // verify 22 ⟨0,0,38,8⟩ ws=true } :=
  ⟨[11836003,3312260,13636930,22185267,6982257,15869254,11147649,11796977,11618414,
   19374221,15833365,22040977,21337513,14331976,1160562,22497552,4570338,16351476,
   8849953,7607489,13076690,12058919,14266602,7450933,1180112,13839982,17367597,
   7884429,1549780,9971715,1524915,20268615,16060816,12223552,3485876,3711632,
   5837353,6437040,363633817992,186666089727136441468807941792848],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0:Realizes 22 (shape 22 0 0 38 8) :=
  verify_sound 22 ⟨0,0,38,8⟩ words0.val words0.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1:{ ws:List ℕ // verify 22 ⟨0,0,37,13⟩ ws=true } :=
  ⟨[14930955,4542697,17022574,17438387,21251264,2462197,1356910,15778193,4400531,
   11085442,18056366,14132742,6695026,16858373,407810,11750947,6620547,12036275,
   12848357,7777970,1253745,494899,13642000,4308999,20589858,10917070,3816000,
   13779540,1745517,11052720,2691077,19283115,1120932,4277900,7687211,19386504,
   472753,9489826639481452621,616872021113718610087475890172272],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1:Realizes 22 (shape 22 0 0 37 13) :=
  verify_sound 22 ⟨0,0,37,13⟩ words1.val words1.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2:{ ws:List ℕ // verify 22 ⟨0,1,37,9⟩ ws=true } :=
  ⟨[51561,18449524,3440813,13674626,1293713,20355657,8475027,269744,5541905,
   8560272,6439013,9778850,110122,18044018,18327811,4242638,10664163,11683246,
   19408260,15073521,19375776,22495475,9996615,18940522,13915316,8882561,17182197,
   8999982,14753139,21240110,6362499,22424196,8039844,21184864,14126546,12205669,
   508230,2141395,21037171999920,835506126572088835099967265112489],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2:Realizes 22 (shape 22 0 1 37 9) :=
  verify_sound 22 ⟨0,1,37,9⟩ words2.val words2.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3:{ ws:List ℕ // verify 22 ⟨0,1,36,14⟩ ws=true } :=
  ⟨[239757,17370248,22029491,11050657,6338154,14010932,22233196,17911174,66670,
   11832494,6886628,15250633,2405868,20066609,17836117,19184910,22612175,21562675,
   5605876,14924906,19115652,16954643,8003756,19144202,13713706,502162,10129479,
   21069985,536934,16818196,4241931,8475093,17930415,19927521,3523765,20395691,
   10765716,230982166251103043726,8934379649726800907044924082667],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3:Realizes 22 (shape 22 0 1 36 14) :=
  verify_sound 22 ⟨0,1,36,14⟩ words3.val words3.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4:{ ws:List ℕ // verify 22 ⟨0,2,38,0⟩ ws=true } :=
  ⟨[593218,313395,13977255,22123776,4500659,2302350,9048650,9033163,9932885,
   6831373,7517538,8966564,19105136,18273458,14897232,4236529,10526825,20427884,
   10007053,12637447,13245442,4406613,2730433,16815317,12878191,19271919,5263724,
   21447777,3291723,18889830,6854154,7671827,20035600,12596821,17438152,2609477,
   21269043,6295049,15125863,6669793,304409048452332427747567023180419],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4:Realizes 22 (shape 22 0 2 38 0) :=
  verify_sound 22 ⟨0,2,38,0⟩ words4.val words4.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5:{ ws:List ℕ // verify 22 ⟨0,2,36,10⟩ ws=true } :=
  ⟨[238773,590004,8896834,5756108,10031732,19335816,3615211,9078083,9949585,
   12193075,9459118,2111120,3342689,1708048,672815,7968163,13766183,17020964,
   17214028,2662867,15839495,2464934,14271659,2149637,10127952,6852687,11935313,
   20263376,19080237,9765131,4457706,233772,20625542,19579073,14854790,11993205,
   19251363,2506285,621375047246026,181993332993674882873639940961483],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5:Realizes 22 (shape 22 0 2 36 10) :=
  verify_sound 22 ⟨0,2,36,10⟩ words5.val words5.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6:{ ws:List ℕ // verify 22 ⟨0,2,35,15⟩ ws=true } :=
  ⟨[53392,703721,17409154,104900,22645158,312976,2608690,14231662,1557739,
   22393024,13666705,3278224,21600781,3316051,5844084,1356968,10729068,5710215,
   22428834,15840624,20288520,21269906,10933698,4554822,22585554,3410145,14931113,
   8535691,5294218,21205376,7977608,1616405,18032133,18885288,10041679,16091782,
   20071872,11084234932394447670827,102698593096148908000101795254601],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6:Realizes 22 (shape 22 0 2 35 15) :=
  verify_sound 22 ⟨0,2,35,15⟩ words6.val words6.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7:{ ws:List ℕ // verify 22 ⟨0,3,36,6⟩ ws=true } :=
  ⟨[545318,427123,138766,5770707,6466212,6605075,11120814,20057428,14210663,
   6993217,4459009,2413010,19412263,21170853,16028234,12814805,13179204,19369184,
   15894097,17957515,379310,7713034,3579953,22386696,21367335,15998412,6794531,
   18099657,1515636,22516233,11605264,111141,428657,2768384,3507445,22615329,
   10880624,21402980,399791,83460394,145314603264266478340904700656869],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7:Realizes 22 (shape 22 0 3 36 6) :=
  verify_sound 22 ⟨0,3,36,6⟩ words7.val words7.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0:List Key:=[⟨0,0,38,8⟩,⟨0,0,37,13⟩,⟨0,1,37,9⟩,⟨0,1,36,14⟩,⟨0,2,38,0⟩,⟨0,2,36,10⟩,⟨0,2,35,15⟩,⟨0,3,36,6⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0:∀ v∈keys0,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0,(List.forall_mem_cons.mpr ⟨case1,(List.forall_mem_cons.mpr ⟨case2,(List.forall_mem_cons.mpr ⟨case3,(List.forall_mem_cons.mpr ⟨case4,(List.forall_mem_cons.mpr ⟨case5,(List.forall_mem_cons.mpr ⟨case6,(List.forall_mem_cons.mpr ⟨case7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8:{ ws:List ℕ // verify 22 ⟨0,3,35,11⟩ ws=true } :=
  ⟨[639662,442449,15531,17956940,3675530,5815623,22132359,20351016,632234,
   12241159,1653381,2598259,10002439,8498596,10144812,15880295,3717412,19120497,
   2568806,8588301,9449680,13081127,14320774,5687779,19057993,7388802,14958090,
   2803013,10628498,18985090,6985153,6312229,21182707,21510162,4834320,8802658,
   8736811,14144833,20668779851713830,27116540077803229564529087664389],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8:Realizes 22 (shape 22 0 3 35 11) :=
  verify_sound 22 ⟨0,3,35,11⟩ words8.val words8.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9:{ ws:List ℕ // verify 22 ⟨0,3,34,16⟩ ws=true } :=
  ⟨[230792,3246,630862,3277099,9513614,3850407,6440330,2524651,1426691,
   4696487,15801357,21147015,267666,6362720,5734957,17158252,10731729,4522060,
   11089166,14332355,18923540,22293634,13932196,3361232,9059634,6757684,1717461,
   19242549,19026543,10061347,16424547,16909513,15379051,21531216,5278321,16131408,
   17406440,663688533810617781333422,16007200117055297884363339508933],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9:Realizes 22 (shape 22 0 3 34 16) :=
  verify_sound 22 ⟨0,3,34,16⟩ words9.val words9.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10:{ ws:List ℕ // verify 22 ⟨0,4,35,7⟩ ws=true } :=
  ⟨[78024,280965,79366,699020,1283571,13074608,10098244,20234829,1423011,
   243923,12034500,17025227,5887425,13864532,10695843,1753554,434410,14990929,
   13062339,12861761,20493442,12951657,10556722,6465679,2769511,7917589,10129792,
   2139349,16254087,15769731,18001516,12239890,11538641,21210660,9878122,13741514,
   2609201,14762080,11058856,20523091976,220711426050789962931484862220885],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10:Realizes 22 (shape 22 0 4 35 7) :=
  verify_sound 22 ⟨0,4,35,7⟩ words10.val words10.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11:{ ws:List ℕ // verify 22 ⟨0,4,34,12⟩ ws=true } :=
  ⟨[201074,334856,199720,333999,6859055,13963944,12945012,15971907,15339637,
   19543232,2636021,378163,17083496,7884258,7637635,8537102,3674609,165520,
   15773709,12728904,1656429,13272398,16416840,21530984,18953767,13189314,5322955,
   13093157,12229255,3444972,22460517,19572740,16817772,5721197,20129418,15242891,
   14161515,10888226,587905126507389967,346551466443724293586915222177959],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11:Realizes 22 (shape 22 0 4 34 12) :=
  verify_sound 22 ⟨0,4,34,12⟩ words11.val words11.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12:{ ws:List ℕ // verify 22 ⟨0,4,33,17⟩ ws=true } :=
  ⟨[513424,133332,379024,301523,4396309,18465229,10571820,16103018,3278122,
   7869859,15841638,2728037,12961349,19172400,672876,18174439,14339088,12787945,
   20431876,2326864,5491370,17972514,9063661,120264,19338600,19546304,15773324,
   4502606,11608544,1222003,22253969,18913954,15009184,7676302,9916528,14234214,
   5801632,6613719623532593335947573,659235925899277365588059772850549],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12:Realizes 22 (shape 22 0 4 33 17) :=
  verify_sound 22 ⟨0,4,33,17⟩ words12.val words12.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13:{ ws:List ℕ // verify 22 ⟨0,5,34,8⟩ ws=true } :=
  ⟨[83621,394406,337422,211300,672784,19414371,19080587,8819237,17940882,
   3774538,4242602,8400403,5835117,18289963,11747604,2240967,8536149,22367648,
   19140228,7849280,6857807,13222964,502022,3586729,22557761,19970306,11573671,
   16003299,20383753,22250788,21399047,18915562,22461746,10930676,13096293,4662515,
   134835,661836,3329678,430811269123,223504008510834435904135753877952],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13:Realizes 22 (shape 22 0 5 34 8) :=
  verify_sound 22 ⟨0,5,34,8⟩ words13.val words13.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14:{ ws:List ℕ // verify 22 ⟨0,5,33,13⟩ ws=true } :=
  ⟨[589999,36463,444706,234709,542978,2279626,20260229,15975509,22062283,
   14795437,12096628,12173697,536044,18924748,4404562,16003424,17937427,13671761,
   6329768,1586542,3654662,20000036,7448752,8923157,15927764,7657068,9444709,
   1314836,13051522,2690191,7485651,22630958,22585802,20398733,22167843,21595274,
   12725514,3559656,4684047265117420849,407004278141825529277667869334031],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14:Realizes 22 (shape 22 0 5 33 13) :=
  verify_sound 22 ⟨0,5,33,13⟩ words14.val words14.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15:{ ws:List ℕ // verify 22 ⟨0,6,33,9⟩ ws=true } :=
  ⟨[173394,54825,539051,622754,413318,674082,72361,15307175,4573703,
   12589232,5746837,11710805,13940943,2674734,9847939,2244808,15381060,15768739,
   99911,611588,17057909,14302880,8423663,7747601,3353873,7655435,10956068,
   3492912,11577903,10567974,3784212,3559598,12200369,20457735,18003219,4696308,
   8784352,14259238,20624966,1548708231761,821648058592334728362005934250542],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15:Realizes 22 (shape 22 0 6 33 9) :=
  verify_sound 22 ⟨0,6,33,9⟩ words15.val words15.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1:List Key:=[⟨0,3,35,11⟩,⟨0,3,34,16⟩,⟨0,4,35,7⟩,⟨0,4,34,12⟩,⟨0,4,33,17⟩,⟨0,5,34,8⟩,⟨0,5,33,13⟩,⟨0,6,33,9⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1:∀ v∈keys1,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8,(List.forall_mem_cons.mpr ⟨case9,(List.forall_mem_cons.mpr ⟨case10,(List.forall_mem_cons.mpr ⟨case11,(List.forall_mem_cons.mpr ⟨case12,(List.forall_mem_cons.mpr ⟨case13,(List.forall_mem_cons.mpr ⟨case14,(List.forall_mem_cons.mpr ⟨case15,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16:{ ws:List ℕ // verify 22 ⟨0,6,32,14⟩ ws=true } :=
  ⟨[113973,309600,493778,106545,283853,625025,13288675,15996324,10040659,
   6404325,2804177,17027503,3682867,2271456,7376207,4665963,21119308,17222889,
   22362771,16351915,6854031,13937219,6688811,21051567,1394320,10702272,4456881,
   9634370,661060,14734470,20203748,8915082,1356052,10006147,16975019,9810516,
   539301,7613858,644486692919538254920,431249349678897787258467746188642],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16:Realizes 22 (shape 22 0 6 32 14) :=
  verify_sound 22 ⟨0,6,32,14⟩ words16.val words16.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17:{ ws:List ℕ // verify 22 ⟨0,7,34,0⟩ ws=true } :=
  ⟨[462883,664647,149876,674250,284167,184942,692781,1114282,15799411,
   5750993,12766753,21539888,13962926,13253779,6456756,6692178,3670319,22656015,
   10572806,7918958,22226482,17382761,11816132,2695179,18927877,14690576,19174624,
   4502728,13278696,18165838,8441357,2755942,22367521,12721760,9542702,14129266,
   4197922,13050415,2631821,12948899,12071207,424710558595767072841617598060201],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17:Realizes 22 (shape 22 0 7 34 0) :=
  verify_sound 22 ⟨0,7,34,0⟩ words17.val words17.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18:{ ws:List ℕ // verify 22 ⟨0,7,32,10⟩ ws=true } :=
  ⟨[267492,337475,265871,315397,116085,509379,504874,6604110,4605089,
   6660499,11974945,6994445,591394,3355300,22551624,18465412,10766901,11649287,
   4795913,19373606,2531980,2708916,2576432,14725445,15315972,2133621,12833970,
   10728595,10703440,21312683,20419979,19930213,492752,1736999,9945250,13078889,
   565708,6573135,2234379,648974500793354,747344602485800364678336836011623],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18:Realizes 22 (shape 22 0 7 32 10) :=
  verify_sound 22 ⟨0,7,32,10⟩ words18.val words18.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19:{ ws:List ℕ // verify 22 ⟨0,7,31,15⟩ ws=true } :=
  ⟨[65959,67059,598229,86477,412803,105760,198281,13942276,9050603,
   4276678,11111845,10493380,6405139,674150,19285284,693872,10045059,19317006,
   595048,1585605,16065708,14789705,18330890,12106055,4883860,20403721,5317095,
   21605898,18262595,6472944,14332257,1286825,16400962,17837224,6882626,3845249,
   22360207,12832290,16587375042240717396395,472105342547054254121413677982089],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19:Realizes 22 (shape 22 0 7 31 15) :=
  verify_sound 22 ⟨0,7,31,15⟩ words19.val words19.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20:{ ws:List ℕ // verify 22 ⟨0,8,32,6⟩ ws=true } :=
  ⟨[198053,229460,361044,300355,659017,578835,310862,83541,6829704,
   4856241,5812272,6668896,2559535,1645748,5352673,20982067,15115507,2544787,
   15243873,5849359,9848902,3781280,7685390,2635788,4528611,13899435,263721,
   7874632,9585121,4706696,20263445,3388545,12694533,16897504,11577797,12172514,
   6988868,22490378,4665554,7482860,357084749,227443418520723562026320480424994],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20:Realizes 22 (shape 22 0 8 32 6) :=
  verify_sound 22 ⟨0,8,32,6⟩ words20.val words20.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21:{ ws:List ℕ // verify 22 ⟨0,8,31,11⟩ ws=true } :=
  ⟨[247908,602662,250952,655440,432448,624676,217193,361033,3191471,
   10529896,1649165,2576655,6799363,20389355,8953171,13074724,6769313,5713129,
   14995619,3705479,1512105,4640306,7771404,4265457,13746859,8441045,19057672,
   12919878,12139557,2478700,5472938,180529,16985633,20231733,21303308,11931248,
   16070228,7416272,4471215,19339804483461556,18433069123450334973511955951782],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21:Realizes 22 (shape 22 0 8 31 11) :=
  verify_sound 22 ⟨0,8,31,11⟩ words21.val words21.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22:{ ws:List ℕ // verify 22 ⟨0,8,30,16⟩ ws=true } :=
  ⟨[208041,395568,491819,11367,373224,446083,171154,116179,18260501,
   19285251,8596065,3681408,5673482,21431813,22461505,21112428,12696910,4898033,
   12162306,21300722,14092800,20617700,17832097,13667490,18165971,9949610,12130773,
   10727445,10598536,606440,6361473,18199858,5245518,22422153,2443943,14699753,
   7815380,6424209,98308582599976368178548,790423058110447071271818025566864],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22:Realizes 22 (shape 22 0 8 30 16) :=
  verify_sound 22 ⟨0,8,30,16⟩ words22.val words22.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23:{ ws:List ℕ // verify 22 ⟨1,0,39,0⟩ ws=true } :=
  ⟨[19911,5525006,22620389,8824192,22401537,12949665,21209536,6571586,13159846,
   1609350,15059364,4603146,16943523,20324879,22157607,9908815,21111914,3182670,
   11970947,3357924,13287429,691782,14190868,1294479,19048033,17845351,5917194,
   2108458,18884270,4457777,21044239,2497897,8768658,9786996,17153574,21539265,
   13806672,3659168,6982250,15242733,100540706938623444977976463662497],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23:Realizes 22 (shape 22 1 0 39 0) :=
  verify_sound 22 ⟨1,0,39,0⟩ words23.val words23.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2:List Key:=[⟨0,6,32,14⟩,⟨0,7,34,0⟩,⟨0,7,32,10⟩,⟨0,7,31,15⟩,⟨0,8,32,6⟩,⟨0,8,31,11⟩,⟨0,8,30,16⟩,⟨1,0,39,0⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2:∀ v∈keys2,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16,(List.forall_mem_cons.mpr ⟨case17,(List.forall_mem_cons.mpr ⟨case18,(List.forall_mem_cons.mpr ⟨case19,(List.forall_mem_cons.mpr ⟨case20,(List.forall_mem_cons.mpr ⟨case21,(List.forall_mem_cons.mpr ⟨case22,(List.forall_mem_cons.mpr ⟨case23,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24:{ ws:List ℕ // verify 22 ⟨1,0,37,10⟩ ws=true } :=
  ⟨[8644,5570836,14127688,6803506,2369926,21077356,18186889,2758828,539203,
   9520321,3512752,18494499,6914340,12731040,20594920,4563059,7753041,11963792,
   3841028,19571946,21436522,8007329,18228590,8574288,2608481,18463154,599557,
   4900001,3648686,22529070,20105293,15963434,15013890,14328288,14912105,19968583,
   17281281,13772869,229333316178005,791107540725021106828193385429397],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24:Realizes 22 (shape 22 1 0 37 10) :=
  verify_sound 22 ⟨1,0,37,10⟩ words24.val words24.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25:{ ws:List ℕ // verify 22 ⟨1,0,36,15⟩ ws=true } :=
  ⟨[15751,6891040,22038669,9095699,3613839,13277642,8959599,6821537,6398131,
   21214280,8767053,21452288,22335537,2236800,11686095,2698406,5250735,12728739,
   21472266,20386916,16330957,15242320,1349191,20009065,11019345,7455123,14694034,
   3709226,18458887,4238944,3737003,1550576,11610158,2138572,7420939,5592199,
   9814668,10050382158750079374694,249112594309377107555124453057098],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25:Realizes 22 (shape 22 1 0 36 15) :=
  verify_sound 22 ⟨1,0,36,15⟩ words25.val words25.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26:{ ws:List ℕ // verify 22 ⟨1,1,37,6⟩ ws=true } :=
  ⟨[15523,233667,14825139,16041281,19005973,9087475,15026530,19081456,22511841,
   8573475,19310985,8473030,21606537,10603522,6732465,1483077,4888968,21515620,
   12013776,3278185,7766418,20172810,18076680,205893,6462543,18240800,14208203,
   2526724,14800224,18993583,12964176,5554226,16286800,18285842,5678315,20099714,
   13050915,7804424,4818575,572931339,350584749056074605854946670261774],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26:Realizes 22 (shape 22 1 1 37 6) :=
  verify_sound 22 ⟨1,1,37,6⟩ words26.val words26.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27:{ ws:List ℕ // verify 22 ⟨1,1,36,11⟩ ws=true } :=
  ⟨[18677,166305,21281826,15303920,3519976,7752977,9536106,3293361,2595157,
   16429168,22125161,3329679,9838663,12600454,21083748,14199184,2464384,4789633,
   5556591,11706417,5708941,7612555,16061447,14749707,496070,21348942,2396838,
   6818354,9635149,3193523,15091368,21299661,20165904,21544524,1361515,11077296,
   13836946,16798900,12666698565011532,410027024438492295677737343270498],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27:Realizes 22 (shape 22 1 1 36 11) :=
  verify_sound 22 ⟨1,1,36,11⟩ words27.val words27.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words28:{ ws:List ℕ // verify 22 ⟨1,1,35,16⟩ ws=true } :=
  ⟨[340,275108,10895537,9836965,19090698,8488103,9865670,10699341,7443904,
   18416141,1528912,21463457,10956291,14986659,12681387,697378,15259245,20075041,
   1396260,18059552,20451719,20337218,17928514,2340998,17046063,12125667,6659397,
   20418996,5506447,11615540,19377164,22127951,7885266,22300976,21222760,20389957,
   218692,652246943573440847914060,86657411840184422526506237496532],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case28:Realizes 22 (shape 22 1 1 35 16) :=
  verify_sound 22 ⟨1,1,35,16⟩ words28.val words28.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words29:{ ws:List ℕ // verify 22 ⟨1,2,36,7⟩ ws=true } :=
  ⟨[8309,78441,567925,12728896,4858470,14716551,21573899,1750515,699825,
   1718789,18188488,5591445,6476192,6671444,17968419,4787215,13938898,1625510,
   8560228,9618817,10619477,4898448,9936292,12959786,664898,6793635,14696657,
   10748208,15837425,11766322,9909333,2134117,6987022,342405,17186375,17052851,
   7388515,8440335,16895426,12286764256,413632464073494532476254348085522],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case29:Realizes 22 (shape 22 1 2 36 7) :=
  verify_sound 22 ⟨1,2,36,7⟩ words29.val words29.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words30:{ ws:List ℕ // verify 22 ⟨1,2,35,12⟩ ws=true } :=
  ⟨[20555,262465,74192,12601387,13642886,1710447,1525350,15024546,21399212,
   5557634,22294119,2438513,22547458,1348197,6641122,19144236,18419076,11843182,
   14829923,16354962,707911,3645637,5776974,18330113,13866531,21251273,14096911,
   22615309,9917632,10008138,14684263,1691778,4693365,9013840,3447944,16036084,
   176468,21145744,439634951937212641,367918491339215506612720077591093],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case30:Realizes 22 (shape 22 1 2 35 12) :=
  verify_sound 22 ⟨1,2,35,12⟩ words30.val words30.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words31:{ ws:List ℕ // verify 22 ⟨1,2,34,17⟩ ws=true } :=
  ⟨[16972,692549,363566,11674055,16291267,6857197,17963010,15741190,134453,
   4432916,13866570,18954772,10015818,16884297,12125794,10716372,2396647,10076660,
   21541203,4724332,5451177,1707563,6409706,17212074,14262321,11797013,5639853,
   1390733,12782069,9655343,5753376,9472171,3396050,20494752,12820564,22649874,
   13048331,9069748871130694392548786,128092465902118943410388508853568],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31:Realizes 22 (shape 22 1 2 34 17) :=
  verify_sound 22 ⟨1,2,34,17⟩ words31.val words31.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3:List Key:=[⟨1,0,37,10⟩,⟨1,0,36,15⟩,⟨1,1,37,6⟩,⟨1,1,36,11⟩,⟨1,1,35,16⟩,⟨1,2,36,7⟩,⟨1,2,35,12⟩,⟨1,2,34,17⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3:∀ v∈keys3,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24,(List.forall_mem_cons.mpr ⟨case25,(List.forall_mem_cons.mpr ⟨case26,(List.forall_mem_cons.mpr ⟨case27,(List.forall_mem_cons.mpr ⟨case28,(List.forall_mem_cons.mpr ⟨case29,(List.forall_mem_cons.mpr ⟨case30,(List.forall_mem_cons.mpr ⟨case31,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words32:{ ws:List ℕ // verify 22 ⟨1,3,35,8⟩ ws=true } :=
  ⟨[21731,575790,603182,137890,17142026,545317,7801104,8983053,21299489,
   12240482,441617,2101349,4505806,7491781,11799881,22302959,1421798,21365933,
   10558721,13742404,16813644,21600335,20465839,5873077,18202178,19071434,11178543,
   408242,267779,19104852,20384972,9930285,20197505,14853808,7655883,10001427,
   10914193,9556326,6638957,656559936917,186877269835217431755062363064847],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case32:Realizes 22 (shape 22 1 3 35 8) :=
  verify_sound 22 ⟨1,3,35,8⟩ words32.val words32.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words33:{ ws:List ℕ // verify 22 ⟨1,3,34,13⟩ ws=true } :=
  ⟨[341,282284,103818,611476,20435271,20254976,12063177,18453066,13210881,
   22520263,22484560,21441762,20301926,1159472,6665522,6753524,13649188,9946208,
   17177250,7519297,3292564,8502804,18226469,17118291,1614255,16978277,18911246,
   6724874,70863,3507817,9766082,7473424,363060,248358,5683584,9094578,
   21137069,16071211,23757659739590314379,339301185400352737859911020499238],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case33:Realizes 22 (shape 22 1 3 34 13) :=
  verify_sound 22 ⟨1,3,34,13⟩ words33.val words33.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words34:{ ws:List ℕ // verify 22 ⟨1,4,34,9⟩ ws=true } :=
  ⟨[12629,623137,71727,229544,377924,22320163,14011015,6922752,19080748,
   8959110,20436340,20390485,3319952,22228368,8723842,9846131,22102337,22492679,
   2560581,7386217,15348323,20462698,5915078,14988929,342197,19215433,5867857,
   6783274,15906404,3807648,4771904,9048171,15286476,16818187,7703121,18522499,
   11571429,21270799,16173159,9942868408879,341835329815604682710605482280131],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case34:Realizes 22 (shape 22 1 4 34 9) :=
  verify_sound 22 ⟨1,4,34,9⟩ words34.val words34.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words35:{ ws:List ℕ // verify 22 ⟨1,4,33,14⟩ ws=true } :=
  ⟨[21574,115946,576130,201379,629803,4665355,22190689,8897987,15381712,
   3297321,5656999,4270337,20623560,12113392,562594,13669856,11638226,7864523,
   8751712,7424046,1581442,10144234,9813638,19108361,12964868,13177313,18452749,
   16044371,3812783,5263891,12821584,14263690,16875858,10630598,5317065,22258218,
   19058915,18121172,671554858028459540648,217325914425320605384229108602378],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case35:Realizes 22 (shape 22 1 4 33 14) :=
  verify_sound 22 ⟨1,4,33,14⟩ words35.val words35.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words36:{ ws:List ℕ // verify 22 ⟨1,5,35,0⟩ ws=true } :=
  ⟨[5326,443470,152685,262244,658640,341230,3377825,1655123,16339300,
   7522387,17041589,4266382,2145900,1609036,3559759,16255392,5282129,6848660,
   16102985,361734,12229191,4509042,8820883,21279232,20611536,19578414,14257423,
   3520786,12100226,9612679,19933230,8010017,14292080,9653421,10731556,22265489,
   13280804,2594313,18224135,22357352,8734732,510293276971755091666547969109199],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case36:Realizes 22 (shape 22 1 5 35 0) :=
  verify_sound 22 ⟨1,5,35,0⟩ words36.val words36.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words37:{ ws:List ℕ // verify 22 ⟨1,5,33,10⟩ ws=true } :=
  ⟨[6731,209928,434820,345124,395826,166528,9031920,15914058,3587425,
   12764628,8803562,10599648,4662768,18496585,1489063,16292001,10059892,20625029,
   307686,11684910,6836268,6930485,2535086,10040646,17474914,7945475,19216400,
   8620050,6407438,10882512,18959681,12951620,12070929,3849362,16949379,22160562,
   14914099,20366572,11711779,387761062323443,608638250982658057306828396893299],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case37:Realizes 22 (shape 22 1 5 33 10) :=
  verify_sound 22 ⟨1,5,33,10⟩ words37.val words37.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words38:{ ws:List ℕ // verify 22 ⟨1,5,32,15⟩ ws=true } :=
  ⟨[586,72329,597666,633045,601518,300399,20105255,11614380,12174436,
   9449619,691397,7489836,8505986,5912880,21250733,9864263,22157738,20989415,
   15216963,15767920,18037876,1752675,18432324,18125450,16856227,22585545,12624049,
   1685833,6693344,14896139,21499983,14156943,18254862,12654258,11645384,11577585,
   12209415,13861124,3080864142700650449312,787554368676955465246524530263692],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case38:Realizes 22 (shape 22 1 5 32 15) :=
  verify_sound 22 ⟨1,5,32,15⟩ words38.val words38.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words39:{ ws:List ℕ // verify 22 ⟨1,6,33,6⟩ ws=true } :=
  ⟨[7202,241802,18470,640004,658914,264481,305840,8602956,697474,
   7605620,9842196,2479571,18425269,407923,10753266,14171443,661667,9444779,
   8816128,16889381,2444785,5584083,18070702,15208724,8946834,8920431,9645187,
   1161359,6892706,21384865,3474887,19335589,20597121,16389130,12768848,16158924,
   9906833,22168684,15106408,6801493,122932742,609034719176825942471016353746197],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case39:Realizes 22 (shape 22 1 6 33 6) :=
  verify_sound 22 ⟨1,6,33,6⟩ words39.val words39.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys4:List Key:=[⟨1,3,35,8⟩,⟨1,3,34,13⟩,⟨1,4,34,9⟩,⟨1,4,33,14⟩,⟨1,5,35,0⟩,⟨1,5,33,10⟩,⟨1,5,32,15⟩,⟨1,6,33,6⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group4:∀ v∈keys4,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case32,(List.forall_mem_cons.mpr ⟨case33,(List.forall_mem_cons.mpr ⟨case34,(List.forall_mem_cons.mpr ⟨case35,(List.forall_mem_cons.mpr ⟨case36,(List.forall_mem_cons.mpr ⟨case37,(List.forall_mem_cons.mpr ⟨case38,(List.forall_mem_cons.mpr ⟨case39,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words40:{ ws:List ℕ // verify 22 ⟨1,6,32,11⟩ ws=true } :=
  ⟨[11304,571599,395947,313610,139426,631269,177632,11751951,10958373,
   475275,2409840,1642921,13875253,7704115,18876660,16401618,15381011,11177004,
   1134605,7688809,3383700,4758537,10098062,19060331,11032035,19206389,5293315,
   1559978,18979074,5553542,14942818,17078944,14228656,15974500,15282475,14798212,
   21345473,345475,4863046,7110049134595200,350432781039726120937212200264813],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case40:Realizes 22 (shape 22 1 6 32 11) :=
  verify_sound 22 ⟨1,6,32,11⟩ words40.val words40.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words41:{ ws:List ℕ // verify 22 ⟨1,6,31,16⟩ ws=true } :=
  ⟨[13414,5191,526671,528395,471234,306849,170606,13677156,14944836,
   15224498,8638922,8425088,22226159,14192752,6955439,16092844,1219690,7736785,
   6817387,5586957,2413747,11093056,22035502,21472396,22299844,20238663,9620112,
   10014349,6326638,18482752,5775857,12758434,3318351,11938481,12191880,14257450,
   7883108,19118092,463994957429702158493896,742146575647503287027644016888838],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case41:Realizes 22 (shape 22 1 6 31 16) :=
  verify_sound 22 ⟨1,6,31,16⟩ words41.val words41.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words42:{ ws:List ℕ // verify 22 ⟨1,7,32,7⟩ ws=true } :=
  ⟨[4787,212596,113744,507912,315782,630273,362931,99398,9681461,
   7438961,20190730,13682884,14864388,12667299,12134471,4501168,12071469,21441736,
   19006819,22073667,5538477,8042799,16101701,17239188,10625600,19182821,18039395,
   20394274,13915728,8866439,19452335,16386188,6302901,3460485,2664672,13273345,
   17831105,7741796,1230090,1550542,11220827689,329128067507895908947333027693872],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case42:Realizes 22 (shape 22 1 7 32 7) :=
  verify_sound 22 ⟨1,7,32,7⟩ words42.val words42.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words43:{ ws:List ℕ // verify 22 ⟨1,7,31,12⟩ ws=true } :=
  ⟨[13653,575501,428370,530439,37108,115924,81097,146016,20482732,
   20469101,4261203,19375336,11752593,3287347,5840336,2278704,367939,8572108,
   9812050,266672,21112269,1314021,15281196,14700870,12697954,17289576,15354049,
   13108914,13682345,7411809,5550095,10112355,11030798,18075304,11058848,21045740,
   11710703,4699302,13904035,164437980828828204,654558724930623076565564493707378],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case43:Realizes 22 (shape 22 1 7 31 12) :=
  verify_sound 22 ⟨1,7,31,12⟩ words43.val words43.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words44:{ ws:List ℕ // verify 22 ⟨1,7,30,17⟩ ws=true } :=
  ⟨[12738,40405,698891,532839,235059,444875,669171,174290,8631476,
   9457710,5722667,7656852,14684467,11678002,247885,15892580,6825073,605233,
   2242895,22091027,13077841,3558408,20062800,13915302,11831628,18098210,16894511,
   364198,6555660,6915444,11113508,9478605,1458595,18059790,18256469,22517863,
   19211764,6341250,16528369699948517342204019,454377438635328029211130409229395],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case44:Realizes 22 (shape 22 1 7 30 17) :=
  verify_sound 22 ⟨1,7,30,17⟩ words44.val words44.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words45:{ ws:List ℕ // verify 22 ⟨1,8,31,8⟩ ws=true } :=
  ⟨[16619,265525,533549,40108,229932,181902,431305,627792,470211,
   17190120,19075459,12034656,16421396,8442444,4232685,2658674,6557812,14094407,
   19971082,8563153,10540102,9669666,11032007,20296166,18075786,10761865,18189997,
   10600652,21154274,18520498,12227586,1245582,3164465,15980106,13749930,2564109,
   2740584,16028273,15209760,19353072,619927982084,408684878390300397493379930507540],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case45:Realizes 22 (shape 22 1 8 31 8) :=
  verify_sound 22 ⟨1,8,31,8⟩ words45.val words45.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words46:{ ws:List ℕ // verify 22 ⟨1,8,30,13⟩ ws=true } :=
  ⟨[14696,509000,380418,427184,184770,79445,306702,494980,348742,
   210256,6702356,21470796,20611651,15075556,14123475,20581415,17185958,19339755,
   22073638,20094376,17446575,17017864,21046688,21210801,2295375,15238407,20070993,
   17072675,19930444,1430698,13751685,3451019,3617928,336067,19181829,20425257,
   4199793,4490709,1182035,7065216792416814475,697962988324979652658338319192429],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case46:Realizes 22 (shape 22 1 8 30 13) :=
  verify_sound 22 ⟨1,8,30,13⟩ words46.val words46.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words47:{ ws:List ℕ // verify 22 ⟨2,0,37,7⟩ ws=true } :=
  ⟨[16018,1483,15926567,19050154,15244460,7413778,2701556,16044236,3724339,
   10700161,2631937,9507285,15765156,16823531,3158536,12693026,4537708,16995571,
   15833264,16435565,8959079,239716,7477840,10500301,5324046,3452517,17968148,
   9899588,8835397,21517572,15313200,22655277,22086117,12864042,21338190,16787053,
   2719917,13782560,5911105,1753848113,867351721287933662248749691674816],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case47:Realizes 22 (shape 22 2 0 37 7) :=
  verify_sound 22 ⟨2,0,37,7⟩ words47.val words47.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys5:List Key:=[⟨1,6,32,11⟩,⟨1,6,31,16⟩,⟨1,7,32,7⟩,⟨1,7,31,12⟩,⟨1,7,30,17⟩,⟨1,8,31,8⟩,⟨1,8,30,13⟩,⟨2,0,37,7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group5:∀ v∈keys5,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case40,(List.forall_mem_cons.mpr ⟨case41,(List.forall_mem_cons.mpr ⟨case42,(List.forall_mem_cons.mpr ⟨case43,(List.forall_mem_cons.mpr ⟨case44,(List.forall_mem_cons.mpr ⟨case45,(List.forall_mem_cons.mpr ⟨case46,(List.forall_mem_cons.mpr ⟨case47,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words48:{ ws:List ℕ // verify 22 ⟨2,0,36,12⟩ ws=true } :=
  ⟨[11524,12367,22446695,14177459,10994736,6729153,21008396,20494532,18426917,
   5645645,109858,170055,1545523,4433552,2477332,376070,22103427,8869153,
   11174194,11752007,18168436,17042862,4793009,3287123,10506469,3688655,535944,
   2376801,15970517,9870787,9969190,5702210,18136205,14143938,20332746,10718796,
   18919573,4855374,724314728389132459,747450912016322293268128036406287],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case48:Realizes 22 (shape 22 2 0 36 12) :=
  verify_sound 22 ⟨2,0,36,12⟩ words48.val words48.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words49:{ ws:List ℕ // verify 22 ⟨2,0,35,17⟩ ws=true } :=
  ⟨[2451,21506,12134448,20224013,17174600,3187239,14833217,19441140,17905999,
   9049124,10698978,2141733,16129028,17275557,6738152,7807649,3750534,4831753,
   11996672,8040805,21347596,20122033,17975502,11158117,6869036,19139977,9819690,
   674922,22447727,17929792,13979310,5450825,12914784,10141837,19113007,8762602,
   5258349,18634657110527629431778439,324900001244894501565228905508083],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case49:Realizes 22 (shape 22 2 0 35 17) :=
  verify_sound 22 ⟨2,0,35,17⟩ words49.val words49.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words50:{ ws:List ℕ // verify 22 ⟨2,1,36,8⟩ ws=true } :=
  ⟨[14594,17730,152877,11676065,9939207,3295616,12689604,7522513,284167,
   15938219,8833580,20628911,7425198,20589127,16830886,17110316,9516192,5623041,
   16894994,2278694,15053301,1743982,16844179,1391140,2707467,15209581,3745382,
   21348613,6313044,17933651,4436288,13647403,15304164,3844331,17842484,15343974,
   2245263,15093897,19151969,735749281266,489331172829930215129575339661989],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case50:Realizes 22 (shape 22 2 1 36 8) :=
  verify_sound 22 ⟨2,1,36,8⟩ words50.val words50.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words51:{ ws:List ℕ // verify 22 ⟨2,1,35,13⟩ ws=true } :=
  ⟨[14737,292,330281,9871563,3393197,9915727,10129900,21597389,200757,
   15278480,1130024,20062535,3617810,7379469,529036,11970690,16954931,16897194,
   12725767,5742834,4313170,5442215,512520,7819808,18189362,12133440,20141416,
   13286635,14844554,2496807,16363142,11577550,20002853,21018217,5324849,12631141,
   22623374,9062723,6107429084226693800,568318591993504616186150703838280],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case51:Realizes 22 (shape 22 2 1 35 13) :=
  verify_sound 22 ⟨2,1,35,13⟩ words51.val words51.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words52:{ ws:List ℕ // verify 22 ⟨2,2,35,9⟩ ws=true } :=
  ⟨[8436,17066,382152,165936,13731076,18072210,5887089,12160145,14699556,
   16295943,19156261,11982211,13109831,398792,12658100,6831502,19285633,4280486,
   12630340,15905794,309681,9095377,15373330,2533671,22158497,19185803,12800459,
   18287273,21339823,3344741,4211122,6718698,16044370,3624576,20263183,3641968,
   8732016,20155661,1349647,19351020539202,213068525144309919965687942136874],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case52:Realizes 22 (shape 22 2 2 35 9) :=
  verify_sound 22 ⟨2,2,35,9⟩ words52.val words52.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words53:{ ws:List ℕ // verify 22 ⟨2,2,34,14⟩ ws=true } :=
  ⟨[19568,21665,688332,305762,20122985,6818196,18092419,19218726,15814898,
   1625766,505104,13739600,14261771,5755314,13092206,7702540,16919724,3812613,
   22549585,14100132,4537601,22400654,21122529,8403079,8848725,18024685,4215377,
   5906759,4401570,3743950,19940590,3646474,5261386,9848148,13194344,22447343,
   18122341,2574689,236361717220321234063,780978265558498583083317113436492],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case53:Realizes 22 (shape 22 2 2 34 14) :=
  verify_sound 22 ⟨2,2,34,14⟩ words53.val words53.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words54:{ ws:List ℕ // verify 22 ⟨2,3,36,0⟩ ws=true } :=
  ⟨[19618,2732,409641,701929,476352,13799015,12800011,4704771,6634576,
   10915123,9049642,9768427,7472396,1512083,13096146,6398099,10662352,13941329,
   21019815,22643271,428324,19022184,4575313,3386016,342288,19241993,2141864,
   15967398,13222129,279660,10104870,3757217,3624500,5789216,19049666,17277364,
   20363496,14890338,11077028,22063172,16297428,2814506865772032294550305353327],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case54:Realizes 22 (shape 22 2 3 36 0) :=
  verify_sound 22 ⟨2,3,36,0⟩ words54.val words54.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words55:{ ws:List ℕ // verify 22 ⟨2,3,34,10⟩ ws=true } :=
  ⟨[4135,13319,610671,265604,114347,15237604,14194699,20387115,14914979,
   10039456,4766946,16259219,13080115,9949795,15764134,1673521,19054688,14301266,
   6885043,477450,9011280,10894002,6368387,15011457,6732297,6477355,12892433,
   8032554,13272226,17931540,1381638,11584103,11045357,1491186,2757992,21273984,
   8836385,6635924,10635796,461803888334163,381655028981357345623923451006131],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case55:Realizes 22 (shape 22 2 3 34 10) :=
  verify_sound 22 ⟨2,3,34,10⟩ words55.val words55.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys6:List Key:=[⟨2,0,36,12⟩,⟨2,0,35,17⟩,⟨2,1,36,8⟩,⟨2,1,35,13⟩,⟨2,2,35,9⟩,⟨2,2,34,14⟩,⟨2,3,36,0⟩,⟨2,3,34,10⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group6:∀ v∈keys6,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case48,(List.forall_mem_cons.mpr ⟨case49,(List.forall_mem_cons.mpr ⟨case50,(List.forall_mem_cons.mpr ⟨case51,(List.forall_mem_cons.mpr ⟨case52,(List.forall_mem_cons.mpr ⟨case53,(List.forall_mem_cons.mpr ⟨case54,(List.forall_mem_cons.mpr ⟨case55,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words56:{ ws:List ℕ // verify 22 ⟨2,3,33,15⟩ ws=true } :=
  ⟨[15652,18469,172683,534984,185578,12715541,21081584,7801457,19021833,
   16356754,213452,22138145,6857957,14326034,17188498,17869960,20391014,4882986,
   16128579,10786944,2641322,3290762,11608496,8488143,499080,2413900,13938242,
   19339687,4765799,2610752,3157612,10093989,13258411,18528269,2346241,7612897,
   2261236,18201221,5478011050403084897826,138734200112292808532752643737061],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case56:Realizes 22 (shape 22 2 3 33 15) :=
  verify_sound 22 ⟨2,3,33,15⟩ words56.val words56.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words57:{ ws:List ℕ // verify 22 ⟨2,4,34,6⟩ ws=true } :=
  ⟨[10291,18991,336237,278915,513312,688274,2693169,2365557,9884018,
   369714,21505473,10572364,13830674,3194286,7737768,8983951,9851334,20141568,
   21306852,16073840,22064211,7450082,3312051,12227598,15277203,8530117,9948327,
   4269681,3286671,18076814,21150086,4574448,17114285,7389387,1229837,11182723,
   18022644,13222338,5615626,8959072,421181697,655977155204835967166606708155947],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case57:Realizes 22 (shape 22 2 4 34 6) :=
  verify_sound 22 ⟨2,4,34,6⟩ words57.val words57.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words58:{ ws:List ℕ // verify 22 ⟨2,4,33,11⟩ ws=true } :=
  ⟨[13838,15571,404996,408646,70857,606695,21156942,9669187,20626699,
   11121282,18034164,6903240,3158259,6824513,4412457,1524848,21341202,19242031,
   15040836,11148457,502227,11712177,10099121,21102867,15895693,3356685,22286576,
   22365668,5285996,7452981,8815732,4834706,9874476,17123635,12665877,8729093,
   2530320,21407904,8949794,9061331484903779,148755904490688324166640970907951],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case58:Realizes 22 (shape 22 2 4 33 11) :=
  verify_sound 22 ⟨2,4,33,11⟩ words58.val words58.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words59:{ ws:List ℕ // verify 22 ⟨2,4,32,16⟩ ws=true } :=
  ⟨[9325,1196,463373,495146,604847,436295,9653707,10504564,14123154,
   20486667,21578977,6474990,3414066,14332243,10685799,207923,13042961,22612106,
   7520740,8523282,10133122,7439439,2494112,578723,17896884,9916807,20233864,
   17415348,5618898,11543729,7875016,17039810,17978881,11671970,11799148,4588169,
   13673800,13076136,250407829786825140376181,46451357691483451548231336468042],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case59:Realizes 22 (shape 22 2 4 32 16) :=
  verify_sound 22 ⟨2,4,32,16⟩ words59.val words59.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words60:{ ws:List ℕ // verify 22 ⟨2,5,33,7⟩ ws=true } :=
  ⟨[21760,9319,208484,427157,142722,495621,312460,8503597,441972,
   22421097,13812113,7913035,16818805,16796296,12782112,7392576,21189860,8792178,
   17241668,1560748,7505586,20392224,13187203,1528102,7834786,2760210,1358196,
   2642478,6792781,20033030,11806769,17281485,6852234,7785640,99682,22394193,
   5819465,467435,2795661,5447754,6916062546,217130061848539766318728692964821],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case60:Realizes 22 (shape 22 2 5 33 7) :=
  verify_sound 22 ⟨2,5,33,7⟩ words60.val words60.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words61:{ ws:List ℕ // verify 22 ⟨2,5,32,12⟩ ws=true } :=
  ⟨[7445,2060,362977,105510,5169,83305,631177,16074187,15282728,
   5723248,2639885,15995437,11944404,19240169,4794433,21043747,7739716,13863595,
   14299603,11671976,3277057,12762133,8729650,9950757,21280837,6753780,15124704,
   532106,7680051,18321863,16368294,3751435,20063243,5572102,6294931,2249906,
   9490573,11129104,9786979,331671431225656976,409665931777564607110739481908270],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case61:Realizes 22 (shape 22 2 5 32 12) :=
  verify_sound 22 ⟨2,5,32,12⟩ words61.val words61.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words62:{ ws:List ℕ // verify 22 ⟨2,5,31,17⟩ ws=true } :=
  ⟨[21062,16965,501971,5394,657644,379330,460263,22139499,13287716,
   20162625,14200014,6604456,18222432,18322626,21144640,16133634,7355501,7385251,
   18462374,8858925,22349159,4898055,635469,4311360,19184833,15210644,21414217,
   4663458,21021163,1480309,20230416,10636401,17958062,3613702,9022097,4623026,
   17170691,9051714,19346401408108833221719524,415961981163441295523515816510755],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case62:Realizes 22 (shape 22 2 5 31 17) :=
  verify_sound 22 ⟨2,5,31,17⟩ words62.val words62.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words63:{ ws:List ℕ // verify 22 ⟨2,6,32,8⟩ ws=true } :=
  ⟨[20005,11879,498091,295233,78405,148140,165549,279108,9781253,
   8009920,9929810,16984495,12856433,16821319,12635398,9833521,19333741,3658126,
   9507028,5636692,7844196,22037861,9879943,2755750,7676402,5518448,11995700,
   8996276,4686101,10567284,20613550,3489320,22318698,18520650,4826570,14851108,
   22124594,6916107,4627552,17966606,263453279688,528140021324221456380563073534209],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case63:Realizes 22 (shape 22 2 6 32 8) :=
  verify_sound 22 ⟨2,6,32,8⟩ words63.val words63.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys7:List Key:=[⟨2,3,33,15⟩,⟨2,4,34,6⟩,⟨2,4,33,11⟩,⟨2,4,32,16⟩,⟨2,5,33,7⟩,⟨2,5,32,12⟩,⟨2,5,31,17⟩,⟨2,6,32,8⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group7:∀ v∈keys7,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case56,(List.forall_mem_cons.mpr ⟨case57,(List.forall_mem_cons.mpr ⟨case58,(List.forall_mem_cons.mpr ⟨case59,(List.forall_mem_cons.mpr ⟨case60,(List.forall_mem_cons.mpr ⟨case61,(List.forall_mem_cons.mpr ⟨case62,(List.forall_mem_cons.mpr ⟨case63,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words64:{ ws:List ℕ // verify 22 ⟨2,6,31,13⟩ ws=true } :=
  ⟨[12363,3474,9263,16805,316851,376244,145683,444866,11061267,
   17176020,18948144,1248625,8716757,6439150,3853385,11683118,6621682,22618124,
   9687301,21472627,13634186,11772101,8919057,18336877,10632718,12125429,13081700,
   3642890,21177490,10532053,1216011,20331047,14091399,11080775,19976369,3715296,
   21105312,3423905,12782089,23694760570494660937,290706950108125794962637524841778],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case64:Realizes 22 (shape 22 2 6 31 13) :=
  verify_sound 22 ⟨2,6,31,13⟩ words64.val words64.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words65:{ ws:List ℕ // verify 22 ⟨2,7,31,9⟩ ws=true } :=
  ⟨[6773,16562,44325,17491,110738,497703,8266,566913,563532,
   11634252,2505259,19180017,21574725,2134496,4628651,21306659,19106827,4478240,
   12788277,21052716,1679472,18458900,20035908,5492742,22625931,18170245,604245,
   14177382,9976051,14696929,13085928,14817645,4269475,14959238,15319177,20291629,
   19087586,14193317,5584096,8044140,3486897361962,663542810122586039178501145273538],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case65:Realizes 22 (shape 22 2 7 31 9) :=
  verify_sound 22 ⟨2,7,31,9⟩ words65.val words65.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words66:{ ws:List ℕ // verify 22 ⟨2,7,30,14⟩ ws=true } :=
  ⟨[21873,4145,113811,630187,200104,298543,494122,410850,576820,
   13809892,5357972,21073934,19124234,7623280,12602536,3482994,17223332,7672012,
   435782,16402689,13844852,2378804,18909324,8487413,12031363,10558117,4489451,
   2564435,17073570,5327302,15371307,15226282,18286088,18266258,8038607,14996524,
   5849105,9634983,15991148,465188803563522052618,668589135523054936547943614914917],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case66:Realizes 22 (shape 22 2 7 30 14) :=
  verify_sound 22 ⟨2,7,30,14⟩ words66.val words66.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words67:{ ws:List ℕ // verify 22 ⟨2,8,32,0⟩ ws=true } :=
  ⟨[1573,11442,632998,144935,668326,495189,81041,297636,311341,
   396655,5783116,20980302,20415057,22583312,6606945,14851650,14888227,2101290,
   16073300,232586,11783336,22659147,6424815,18489792,8000013,18206120,377293,
   10603656,12813619,21023141,19968532,10923465,16882056,312780,9087558,4598830,
   21045741,10736753,1318191,20403362,13709638,697507,328862526605594828690509994103827],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case67:Realizes 22 (shape 22 2 8 32 0) :=
  verify_sound 22 ⟨2,8,32,0⟩ words67.val words67.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words68:{ ws:List ℕ // verify 22 ⟨2,8,30,10⟩ ws=true } :=
  ⟨[21071,14960,576865,114355,172080,469170,197970,374831,575552,
   249906,4899181,17972738,22125645,22097961,238258,9846886,18065795,12855973,
   13848849,11048548,367914,21509348,9018763,2563571,20354057,4576450,10112197,
   14845536,399925,12132837,6299754,12204137,16173578,20988035,13285812,6437263,
   8865126,9507954,4229609,8825474,264210688783457,449168460303448625876389289573379],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case68:Realizes 22 (shape 22 2 8 30 10) :=
  verify_sound 22 ⟨2,8,30,10⟩ words68.val words68.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words69:{ ws:List ℕ // verify 22 ⟨2,8,29,15⟩ ws=true } :=
  ⟨[7253,3665,539875,76460,427369,525514,302629,402759,151591,
   16550,14691603,11746638,13881461,5918066,1543778,1365516,11970723,4670476,
   16307236,4507697,21431633,20976237,15995092,2308488,13900064,21509611,19964224,
   21375554,8568209,12766531,15277685,4307467,17409126,22530304,10007631,6881461,
   2247339,21269000,8623534,15514374027728086272003,579958834050955680599253610568226],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case69:Realizes 22 (shape 22 2 8 29 15) :=
  verify_sound 22 ⟨2,8,29,15⟩ words69.val words69.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words70:{ ws:List ℕ // verify 22 ⟨3,0,36,9⟩ ws=true } :=
  ⟨[16532,2611,8261,4621685,2687402,6657360,10110317,466193,4478025,
   15082081,9489024,18067073,5449968,7379401,9647570,14142627,2244142,19025295,
   3150194,19402278,20121827,2772271,17276512,6569004,5821778,10989057,7938388,
   17051091,7786752,12662435,22489094,9799715,12894629,22557011,4313489,4525542,
   15900053,13194400,4232846,9280720381485,247510838660943644384366652621300],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case70:Realizes 22 (shape 22 3 0 36 9) :=
  verify_sound 22 ⟨3,0,36,9⟩ words70.val words70.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words71:{ ws:List ℕ // verify 22 ⟨3,0,35,14⟩ ws=true } :=
  ⟨[4419,5603,14673,13682163,22350030,18432128,17125635,19210708,1572936,
   13188356,14339147,182732,10497513,13879569,17243618,11801635,4662381,2501685,
   14688677,22316367,21044486,21353648,2673893,3548757,20092931,9588103,8928908,
   18126150,9646251,18954656,7477867,22269990,19252353,3740305,7385760,15881734,
   9981581,11117645,717170557550545047168,658322238259714273218950057794125],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case71:Realizes 22 (shape 22 3 0 35 14) :=
  verify_sound 22 ⟨3,0,35,14⟩ words71.val words71.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys8:List Key:=[⟨2,6,31,13⟩,⟨2,7,31,9⟩,⟨2,7,30,14⟩,⟨2,8,32,0⟩,⟨2,8,30,10⟩,⟨2,8,29,15⟩,⟨3,0,36,9⟩,⟨3,0,35,14⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group8:∀ v∈keys8,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case64,(List.forall_mem_cons.mpr ⟨case65,(List.forall_mem_cons.mpr ⟨case66,(List.forall_mem_cons.mpr ⟨case67,(List.forall_mem_cons.mpr ⟨case68,(List.forall_mem_cons.mpr ⟨case69,(List.forall_mem_cons.mpr ⟨case70,(List.forall_mem_cons.mpr ⟨case71,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words72:{ ws:List ℕ // verify 22 ⟨3,1,37,0⟩ ws=true } :=
  ⟨[19816,18798,11456,625873,2523538,10597927,22118638,22096015,7870733,
   15205856,12893300,6344783,1332589,13095426,10139114,11936080,2562705,20094342,
   2338086,18222255,4396040,1229059,340578,9474578,3289262,20272144,314802,
   20591950,9554062,6638133,13116481,14177326,18127979,17978977,13813988,11666031,
   8898599,2378372,8006837,5814921,18108586,448956843328115071388399698989377],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case72:Realizes 22 (shape 22 3 1 37 0) :=
  verify_sound 22 ⟨3,1,37,0⟩ words72.val words72.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words73:{ ws:List ℕ // verify 22 ⟨3,1,35,10⟩ ws=true } :=
  ⟨[5571,1162,1614,238986,1586355,1427631,2151690,9508053,12170375,
   13282311,16843250,14223808,16994485,19926500,21381380,2597252,14925830,18037989,
   18463060,6718867,19184148,13059299,3852525,4767360,6604131,21245421,8825447,
   11708516,6702337,21086515,11188498,20426928,2359884,8561798,11997766,22029677,
   22270001,18170210,20030882,317880204252244,204371765646953938594188787068288],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case73:Realizes 22 (shape 22 3 1 35 10) :=
  verify_sound 22 ⟨3,1,35,10⟩ words73.val words73.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words74:{ ws:List ℕ // verify 22 ⟨3,1,34,15⟩ ws=true } :=
  ⟨[17737,18791,11366,571603,20352491,15926818,11947524,5685653,14698923,
   21431597,17432713,12242416,705671,10929260,10631335,14960963,19564005,6685826,
   11147778,5308820,9063882,2467282,8424624,19431585,8037454,7413773,10667233,
   22222223,16158912,22119010,3772807,9552211,307755,17382695,8816267,4793512,
   4853013,21567759,16974050642818289543373,54730862402476735186785576375714],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case74:Realizes 22 (shape 22 3 1 34 15) :=
  verify_sound 22 ⟨3,1,34,15⟩ words74.val words74.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words75:{ ws:List ℕ // verify 22 ⟨3,2,35,6⟩ ws=true } :=
  ⟨[4587,8256,9326,561571,108960,13290546,19115093,19074728,5612737,
   5653954,1612457,7640076,22203943,10720849,7841155,19310219,18947683,4537734,
   9453130,16297409,3428432,6914506,17053290,8425553,6835693,18137261,4212355,
   12649710,14847021,9583250,11931888,16397845,211210,702994,11587987,2302189,
   2605715,660683,22389348,10665228,151049556,868780718172093441906685620920497],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case75:Realizes 22 (shape 22 3 2 35 6) :=
  verify_sound 22 ⟨3,2,35,6⟩ words75.val words75.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words76:{ ws:List ℕ // verify 22 ⟨3,2,34,11⟩ ws=true } :=
  ⟨[13387,3684,7220,343412,698472,1323314,10104939,21500197,7411146,
   2438761,13680017,13804064,17149993,8028451,7852243,4758797,1224298,11569550,
   19420549,7782418,16045666,16960998,2363412,17242787,19256739,2632068,22616388,
   13932719,18957610,14920896,18298452,20200558,16261572,21595822,11061632,104839,
   3703956,6853860,8992832,6808847613329768,374606343262907057817405599419438],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case76:Realizes 22 (shape 22 3 2 34 11) :=
  verify_sound 22 ⟨3,2,34,11⟩ words76.val words76.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words77:{ ws:List ℕ // verify 22 ⟨3,2,33,16⟩ ws=true } :=
  ⟨[17778,18628,618,4592,393633,11028753,7810249,21203243,18527591,
   7834913,2373924,2526740,8734816,18298067,21146638,2734770,10899653,11818466,
   19547429,15935724,8924851,9439692,22219812,18922668,501255,5679747,13207078,
   5813761,5511699,3835338,1131915,15995499,5706128,8501837,2642949,10096885,
   17931684,10800783,582770195459061063159923,107957788110728183510885080518698],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case77:Realizes 22 (shape 22 3 2 33 16) :=
  verify_sound 22 ⟨3,2,33,16⟩ words77.val words77.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words78:{ ws:List ℕ // verify 22 ⟨3,3,34,7⟩ ws=true } :=
  ⟨[15507,18761,18641,184462,72044,705158,14295146,5320195,6695597,
   6831201,16394757,2631025,16109191,18124174,14796277,7775850,1606252,22657280,
   9929812,22626441,19009121,21070177,468197,5810312,19143758,18465013,3845581,
   19051648,15347120,13644433,22063172,10495142,13906498,8914210,2728128,7945633,
   16002272,12831951,18224456,4394571,5417177493,424768486845179648599733723079886],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case78:Realizes 22 (shape 22 3 3 34 7) :=
  verify_sound 22 ⟨3,3,34,7⟩ words78.val words78.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words79:{ ws:List ℕ // verify 22 ⟨3,3,33,12⟩ ws=true } :=
  ⟨[1427,20618,16524,131437,308277,328200,8815238,6391241,22383027,
   15109732,18169894,2735221,6690372,11719116,1348261,15746498,7906836,8503380,
   20230824,698821,4562447,20089419,9768519,22249926,19221513,20458612,2304169,
   7442995,21012841,5801318,21562859,8854850,10879567,5353965,8619072,16433588,
   14197318,16304551,18237891,294394803847762156,512818464009161021806138205148386],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case79:Realizes 22 (shape 22 3 3 33 12) :=
  verify_sound 22 ⟨3,3,33,12⟩ words79.val words79.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys9:List Key:=[⟨3,1,37,0⟩,⟨3,1,35,10⟩,⟨3,1,34,15⟩,⟨3,2,35,6⟩,⟨3,2,34,11⟩,⟨3,2,33,16⟩,⟨3,3,34,7⟩,⟨3,3,33,12⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group9:∀ v∈keys9,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case72,(List.forall_mem_cons.mpr ⟨case73,(List.forall_mem_cons.mpr ⟨case74,(List.forall_mem_cons.mpr ⟨case75,(List.forall_mem_cons.mpr ⟨case76,(List.forall_mem_cons.mpr ⟨case77,(List.forall_mem_cons.mpr ⟨case78,(List.forall_mem_cons.mpr ⟨case79,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words80:{ ws:List ℕ // verify 22 ⟨3,3,32,17⟩ ws=true } :=
  ⟨[20973,18900,112,465990,70319,607241,7624114,22128907,4796006,
   8568102,21202476,16306379,16986345,21517316,10794498,5254446,16125376,3453067,
   16272522,2363825,13845857,13226088,14728307,13278322,1245424,2531937,8869455,
   15212580,20097666,5899650,11075857,20251821,2692480,3582468,20235399,3364389,
   11967822,21288107,17391891552457637214403825,455292648989874388817471340557762],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case80:Realizes 22 (shape 22 3 3 32 17) :=
  verify_sound 22 ⟨3,3,32,17⟩ words80.val words80.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words81:{ ws:List ℕ // verify 22 ⟨3,4,33,8⟩ ws=true } :=
  ⟨[15669,18094,5134,177703,673831,134357,565458,12596435,2311214,
   6640876,17401908,8988173,19289198,87312,5515755,10507873,22401093,12925441,
   16340492,205987,18133130,5743060,7485871,3377291,18317572,13927907,19404928,
   6671685,15052979,17288836,16855690,18227316,1265963,17901683,17942752,20186535,
   4638799,14295394,14975335,10073415,147204522354,92957131961501299895793554145512],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case81:Realizes 22 (shape 22 3 4 33 8) :=
  verify_sound 22 ⟨3,4,33,8⟩ words81.val words81.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words82:{ ws:List ℕ // verify 22 ⟨3,4,32,13⟩ ws=true } :=
  ⟨[20020,8801,434,148738,73324,508165,667202,22235265,9933491,
   13150503,1619308,13908324,3834158,21569199,8629283,529649,15348770,18126446,
   14269678,11609190,22413490,16138920,12096899,8001802,2632885,13182086,659848,
   21503114,1713519,2103855,15732842,6608243,14723493,3680263,116398,19350122,
   6621616,6762821,9488493,22036290552434504898,262528804813459544189460409922785],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case82:Realizes 22 (shape 22 3 4 32 13) :=
  verify_sound 22 ⟨3,4,32,13⟩ words82.val words82.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words83:{ ws:List ℕ // verify 22 ⟨3,5,32,9⟩ ws=true } :=
  ⟨[4179,8656,16418,409972,479538,576713,674129,442021,15016995,
   11579857,19571940,16259331,14994661,16001106,18881153,8521037,331411,19256774,
   7909633,14817767,17413354,1744973,4623983,4528480,5330124,14163349,12648683,
   4590953,695888,5550415,19306664,9442351,8403019,3741028,3359888,17899136,
   3853489,18329613,2395316,21319023,22451995297456,245352775885614090913008623649250],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case83:Realizes 22 (shape 22 3 5 32 9) :=
  verify_sound 22 ⟨3,5,32,9⟩ words83.val words83.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words84:{ ws:List ℕ // verify 22 ⟨3,5,31,14⟩ ws=true } :=
  ⟨[15882,173,4683,120436,233576,52496,602221,563636,17414466,
   10929511,15380486,12009640,7788067,21252556,4822381,15794821,21443873,7739540,
   12730786,230478,3638528,17008908,2727078,17144393,3743401,9619505,11176081,
   5705994,6800835,5327171,12229225,11125844,20317312,6575114,1752419,9584212,
   18002407,16983520,9448490,613764400118416819797,342554193482164451334795553886701],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case84:Realizes 22 (shape 22 3 5 31 14) :=
  verify_sound 22 ⟨3,5,31,14⟩ words84.val words84.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words85:{ ws:List ℕ // verify 22 ⟨3,6,33,0⟩ ws=true } :=
  ⟨[4683,11335,20576,395952,503814,657697,361740,262227,110901,
   20618833,17441191,9588367,7851369,22164774,7801900,16057000,3320115,4662819,
   8588615,13218852,1583669,19288610,6915301,13737098,11976995,15091040,19315781,
   12077702,22199342,16796994,11189396,5538344,16299472,19208264,6334929,8764995,
   250213,428498,17963461,5294764,16916947,16961958,742385665346276287569633181182342],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case85:Realizes 22 (shape 22 3 6 33 0) :=
  verify_sound 22 ⟨3,6,33,0⟩ words85.val words85.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words86:{ ws:List ℕ // verify 22 ⟨3,6,31,10⟩ ws=true } :=
  ⟨[10883,5507,17525,381184,365232,600358,565573,77869,566692,
   132546,11752497,347171,19990159,6702099,2465450,19189003,15801362,15971692,
   14168675,19339697,22420517,15994213,14788236,2371604,1332240,6633092,5442221,
   15060625,2397796,21204176,4308018,18031050,4658703,5487282,20451655,18956557,
   9575950,11829679,10140865,17375465,709200688163218,653562438432440170504739314379818],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case86:Realizes 22 (shape 22 3 6 31 10) :=
  verify_sound 22 ⟨3,6,31,10⟩ words86.val words86.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words87:{ ws:List ℕ // verify 22 ⟨3,6,30,15⟩ ws=true } :=
  ⟨[17012,392,9665,181641,306400,209009,603759,35043,542983,
   19116517,11536867,15381738,19284117,19938594,15972454,6755595,17902759,21529153,
   10628501,3835432,22548038,17114789,18301355,6331533,14208163,5573645,9871506,
   18954634,4239540,2369584,12652755,8014291,17076712,13676194,21351566,16295124,
   21089613,17279616,10691232,223848720873670825508,427925549492975084893027093852802],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case87:Realizes 22 (shape 22 3 6 30 15) :=
  verify_sound 22 ⟨3,6,30,15⟩ words87.val words87.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys10:List Key:=[⟨3,3,32,17⟩,⟨3,4,33,8⟩,⟨3,4,32,13⟩,⟨3,5,32,9⟩,⟨3,5,31,14⟩,⟨3,6,33,0⟩,⟨3,6,31,10⟩,⟨3,6,30,15⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group10:∀ v∈keys10,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case80,(List.forall_mem_cons.mpr ⟨case81,(List.forall_mem_cons.mpr ⟨case82,(List.forall_mem_cons.mpr ⟨case83,(List.forall_mem_cons.mpr ⟨case84,(List.forall_mem_cons.mpr ⟨case85,(List.forall_mem_cons.mpr ⟨case86,(List.forall_mem_cons.mpr ⟨case87,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words88:{ ws:List ℕ // verify 22 ⟨3,7,31,6⟩ ws=true } :=
  ⟨[21615,8256,18050,179248,196749,394898,459249,598485,625673,
   662055,20469034,10100933,7605707,6687150,10618093,7963721,1359282,8559716,
   14846625,2330832,9800146,18003041,17153092,18109676,16133322,21509733,15874452,
   443531,18896486,22171980,19219811,13674601,20332564,6402229,17246215,13904043,
   10729776,9831012,12239988,19372069,19451147,523323912,653038798289230461563178976430319],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case88:Realizes 22 (shape 22 3 7 31 6) :=
  verify_sound 22 ⟨3,7,31,6⟩ words88.val words88.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words89:{ ws:List ℕ // verify 22 ⟨3,7,30,11⟩ ws=true } :=
  ⟨[4209,14645,13935,212235,179495,263458,444688,464450,701510,
   631172,13210886,8630368,13117505,13838983,12012179,12047681,3580033,11681333,
   568850,9618675,14292320,15350855,16862885,18923654,4265386,7942448,7444527,
   1224788,15073578,8865076,17902996,6857376,13995345,14684833,6830196,9653586,
   16274656,19020401,10980864,5583523,4046894595612018,202930035888491992088884221720006],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case89:Realizes 22 (shape 22 3 7 30 11) :=
  verify_sound 22 ⟨3,7,30,11⟩ words89.val words89.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words90:{ ws:List ℕ // verify 22 ⟨3,7,29,16⟩ ws=true } :=
  ⟨[17700,2478,2600,34996,41106,111817,704077,634922,496644,
   575955,8597813,10109106,20100227,3678700,1673703,10898061,106950,18074112,
   20137440,11650471,11014801,11188468,9022988,4269473,14682469,6830418,6429781,
   2709036,6622859,18896267,20349191,232489,12002837,8758501,9602538,12029105,
   1512053,1266160,9056394,203344349085093089220682,734214389371130707888542319951272],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case90:Realizes 22 (shape 22 3 7 29 16) :=
  verify_sound 22 ⟨3,7,29,16⟩ words90.val words90.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words91:{ ws:List ℕ // verify 22 ⟨3,8,30,7⟩ ws=true } :=
  ⟨[2057,3381,2516,15466,666023,343464,247850,532610,462345,
   563879,340201,1749453,16941492,12893396,22285316,5590471,20121636,18953411,
   15773906,22096461,16109188,4759715,14190949,18457806,4607658,7721249,22037547,
   20983365,8637537,16124083,6473003,6299112,3715597,19537932,13774099,11029550,
   5709903,7477296,604528,22528593,12961411,19476796585,497658627812109497858939296403493],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case91:Realizes 22 (shape 22 3 8 30 7) :=
  verify_sound 22 ⟨3,8,30,7⟩ words91.val words91.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words92:{ ws:List ℕ // verify 22 ⟨3,8,29,12⟩ ws=true } :=
  ⟨[13680,11808,16777,508533,143424,460843,306817,166497,132653,
   334483,627200,9941230,3492007,18485333,14100773,12162069,18981104,6738212,
   11684111,3839457,15339009,509165,17440366,19247727,2541574,10620111,16163143,
   21465312,5804483,2425104,10000659,12761770,1287846,19341985,2764905,11749923,
   18454696,21246506,22159442,12586401,452870330878698702,223359866437771777986049884563028],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case92:Realizes 22 (shape 22 3 8 29 12) :=
  verify_sound 22 ⟨3,8,29,12⟩ words92.val words92.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words93:{ ws:List ℕ // verify 22 ⟨3,8,28,17⟩ ws=true } :=
  ⟨[2376,12392,13588,381234,673836,367015,185967,524468,404115,
   138507,229586,2537799,16417409,12715535,22125740,1615334,20068561,14716034,
   15975083,9884883,2143755,11706371,5355082,16848329,15054001,8850768,17943594,
   18528772,1317033,2662976,6436169,16304804,445516,19285007,22268938,7638220,
   15845460,4867433,5847664,2994756684377077967962505,549171463113020734456344079309135],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case93:Realizes 22 (shape 22 3 8 28 17) :=
  verify_sound 22 ⟨3,8,28,17⟩ words93.val words93.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words94:{ ws:List ℕ // verify 22 ⟨4,0,36,6⟩ ws=true } :=
  ⟨[6829,10290,3405,3367,5525639,6634596,4542924,10067442,1248845,
   208392,13815273,12797217,1744273,7706080,8606215,20986377,22029482,4638024,
   18090304,6819858,2248012,19283221,14299744,18465455,5441836,21008866,13280616,
   16391760,8508558,22482097,15778187,11649442,19434498,12159136,9025901,18056548,
   7809538,6601139,5917121,20022357,390641842,487418671829412435169635221950083],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case94:Realizes 22 (shape 22 4 0 36 6) :=
  verify_sound 22 ⟨4,0,36,6⟩ words94.val words94.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words95:{ ws:List ℕ // verify 22 ⟨4,0,35,11⟩ ws=true } :=
  ⟨[14755,12515,3636,5521,16141611,8814817,1671534,18267362,14992528,
   16321876,8628419,1114633,20351556,11731250,10977555,2727212,15275298,22385901,
   21345857,10630353,15238324,6336655,18896084,17110133,9086434,170595,7492683,
   11181569,16976045,12851342,17270120,8725652,1752164,21499244,20389461,22485580,
   18203008,10921602,16949811,4526248544519656,258997415228292920234088239367273],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case95:Realizes 22 (shape 22 4 0 35 11) :=
  verify_sound 22 ⟨4,0,35,11⟩ words95.val words95.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys11:List Key:=[⟨3,7,31,6⟩,⟨3,7,30,11⟩,⟨3,7,29,16⟩,⟨3,8,30,7⟩,⟨3,8,29,12⟩,⟨3,8,28,17⟩,⟨4,0,36,6⟩,⟨4,0,35,11⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group11:∀ v∈keys11,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case88,(List.forall_mem_cons.mpr ⟨case89,(List.forall_mem_cons.mpr ⟨case90,(List.forall_mem_cons.mpr ⟨case91,(List.forall_mem_cons.mpr ⟨case92,(List.forall_mem_cons.mpr ⟨case93,(List.forall_mem_cons.mpr ⟨case94,(List.forall_mem_cons.mpr ⟨case95,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words96:{ ws:List ℕ // verify 22 ⟨4,0,34,16⟩ ws=true } :=
  ⟨[14758,12431,10464,14707,22253132,21210154,4305969,7776939,1756235,
   22598214,20433064,20580842,10886756,14191656,16045137,20102569,15975445,6423792,
   5261346,5687852,9983082,18092110,4492818,12630179,5910057,3648820,8896838,
   15206728,6472044,15281344,19932237,21408872,8914560,5481045,365069,20134924,
   14832908,15341639,230744063164867114796209,91713195939818990190989281759474],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case96:Realizes 22 (shape 22 4 0 34 16) :=
  verify_sound 22 ⟨4,0,34,16⟩ words96.val words96.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words97:{ ws:List ℕ // verify 22 ⟨4,1,35,7⟩ ws=true } :=
  ⟨[16852,101,3372,20838,145767,82095,4831521,19206416,17175745,
   3590216,18208010,2756705,19434092,16420481,21544361,5573012,9644450,7378602,
   7748917,7770323,7412398,17992164,9983397,20031541,11554440,1638795,14255377,
   18140428,22427716,16356592,3390832,8898662,13681908,15941642,12174797,313553,
   14166656,8410693,14684515,10792526,19571087748,654472909784169008873057005121875],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case97:Realizes 22 (shape 22 4 1 35 7) :=
  verify_sound 22 ⟨4,1,35,7⟩ words97.val words97.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words98:{ ws:List ℕ // verify 22 ⟨4,1,34,12⟩ ws=true } :=
  ⟨[20708,15025,3720,21104,599717,20486637,1215855,12815890,460134,
   12664321,20101410,13931794,22134304,10985057,13219974,8393973,19014882,301679,
   4695363,17024140,11154468,3186035,20219080,2470344,14879056,21440905,21142191,
   3361229,1656226,5679106,7770632,13244832,11048296,19103883,3615762,18100898,
   12094480,11185810,17224834,192095136988045804,814395342785156099317348263268960],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case98:Realizes 22 (shape 22 4 1 34 12) :=
  verify_sound 22 ⟨4,1,34,12⟩ words98.val words98.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words99:{ ws:List ℕ // verify 22 ⟨4,1,33,17⟩ ws=true } :=
  ⟨[19496,11651,14995,2632,119017,19023200,1364043,12039246,5741224,
   1477968,689314,15084070,15959362,3354241,8402246,18922031,4706861,5559698,
   11146803,4568257,5255302,9974306,3605045,7520515,11082340,9803443,20325859,
   8949332,19929159,17279659,14163400,12849217,242986,19567118,19305863,7480789,
   20005551,21184608,16486344383990506096951438,108289448239883153648780227650764],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case99:Realizes 22 (shape 22 4 1 33 17) :=
  verify_sound 22 ⟨4,1,33,17⟩ words99.val words99.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words100:{ ws:List ℕ // verify 22 ⟨4,2,34,8⟩ ws=true } :=
  ⟨[3688,7586,14410,12962,340081,36139,17025569,20369477,5476652,
   20074960,12727848,1743108,698795,11735603,16942560,22461810,568996,19545197,
   1642835,21616169,15249989,22565187,10033154,13048115,15903847,10133088,9980239,
   21070219,16923723,6824257,7808168,15114308,6726690,13652165,21201345,16005232,
   18978478,6800467,8399083,17191082,219565786353,451410281580523512236942453030510],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case100:Realizes 22 (shape 22 4 2 34 8) :=
  verify_sound 22 ⟨4,2,34,8⟩ words100.val words100.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words101:{ ws:List ℕ // verify 22 ⟨4,2,33,13⟩ ws=true } :=
  ⟨[14472,5328,13863,16403,493107,688777,19060143,9586150,22164785,
   18974306,5517459,22094379,6737013,3592263,5347665,14232736,9897648,12593191,
   7524914,6438227,3637708,307688,8764656,9783330,15282819,8007285,12781706,
   361734,9092402,15107458,4719915,19538032,10566829,11024739,9686469,6885393,
   15339633,1214996,12950869,13152770694408981904,348964178185008645224129442233869],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case101:Realizes 22 (shape 22 4 2 33 13) :=
  verify_sound 22 ⟨4,2,33,13⟩ words101.val words101.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words102:{ ws:List ℕ // verify 22 ⟨4,3,33,9⟩ ws=true } :=
  ⟨[19626,9453,13329,18919,610764,39268,263855,1613826,656489,
   4730984,20300910,20485127,14333971,6799469,5458260,2431246,22166576,13209248,
   5835061,4866658,12833862,17021065,6441321,10066610,18984112,18022882,13963508,
   16298027,336304,22284652,14897232,21074313,13084101,21535795,11185420,11537901,
   18169444,19350817,5483016,5683523,2452032664613,826603668175223250799048042816687],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case102:Realizes 22 (shape 22 4 3 33 9) :=
  verify_sound 22 ⟨4,3,33,9⟩ words102.val words102.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words103:{ ws:List ℕ // verify 22 ⟨4,3,32,14⟩ ws=true } :=
  ⟨[488,18929,17546,9805,577697,146473,638184,10131824,22496335,
   11768386,13114958,20035724,9636453,17249411,12649929,1579112,8946053,1449635,
   15838890,18926720,7782563,10489478,22457349,6868480,9553322,2761735,6702756,
   671829,21351437,8761941,5493229,12132425,2542830,22063376,6328389,13083882,
   12003505,19222981,13848200,452107899309123915075,332725289326984044548196233709582],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case103:Realizes 22 (shape 22 4 3 32 14) :=
  verify_sound 22 ⟨4,3,32,14⟩ words103.val words103.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys12:List Key:=[⟨4,0,34,16⟩,⟨4,1,35,7⟩,⟨4,1,34,12⟩,⟨4,1,33,17⟩,⟨4,2,34,8⟩,⟨4,2,33,13⟩,⟨4,3,33,9⟩,⟨4,3,32,14⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group12:∀ v∈keys12,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case96,(List.forall_mem_cons.mpr ⟨case97,(List.forall_mem_cons.mpr ⟨case98,(List.forall_mem_cons.mpr ⟨case99,(List.forall_mem_cons.mpr ⟨case100,(List.forall_mem_cons.mpr ⟨case101,(List.forall_mem_cons.mpr ⟨case102,(List.forall_mem_cons.mpr ⟨case103,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words104:{ ws:List ℕ // verify 22 ⟨4,4,34,0⟩ ws=true } :=
  ⟨[8843,9667,8419,18799,103986,242245,295525,415059,17107488,
   12694822,17061286,2510995,11845153,21306882,10800225,22512016,14850197,15775298,
   6344942,18031076,22614086,4555329,19535344,2118189,7474689,16163148,20424820,
   11781509,13043369,5588642,6295083,15209485,17079731,18088270,17151300,2348193,
   8867058,6891151,22400195,9012514,4664712,4641216,303101048027035992969798009540256],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case104:Realizes 22 (shape 22 4 4 34 0) :=
  verify_sound 22 ⟨4,4,34,0⟩ words104.val words104.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words105:{ ws:List ℕ // verify 22 ⟨4,4,32,10⟩ ws=true } :=
  ⟨[176,12529,1300,7317,665860,432389,75328,107649,9896048,
   1134960,6335604,18449869,10014881,4728877,8791728,9639584,5835177,3638662,
   19543144,13047412,3748181,18419723,15056487,5586307,17273170,8638477,20460900,
   16864462,19386667,15308817,3626033,7506531,15968805,20305384,6828721,6361483,
   9095403,15936096,342087,13219138,159706724415054,325000540953904121002895000978062],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case105:Realizes 22 (shape 22 4 4 32 10) :=
  verify_sound 22 ⟨4,4,32,10⟩ words105.val words105.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words106:{ ws:List ℕ // verify 22 ⟨4,4,31,15⟩ ws=true } :=
  ⟨[19722,7844,7653,1579,131760,706949,218482,306561,13666705,
   9449735,3705072,14000147,5347694,7915617,8009803,2793618,6472720,21113971,
   12702025,14921857,12206415,13977648,1549843,13046310,182723,18093492,16848491,
   9045314,13718002,20338150,598446,16296392,22354225,15318133,7442738,664685,
   17269061,10064078,6739554,10699378933550117067397,792856750311795217278156547558727],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case106:Realizes 22 (shape 22 4 4 31 15) :=
  verify_sound 22 ⟨4,4,31,15⟩ words106.val words106.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words107:{ ws:List ℕ // verify 22 ⟨4,5,32,6⟩ ws=true } :=
  ⟨[7700,9665,5554,12513,17071,234787,73745,510403,329231,
   15025380,5521038,10064199,3187076,20614410,19444035,19962439,17139716,2630291,
   4621864,15958377,22032485,212361,11979956,2408774,22487277,15217969,14296259,
   7406731,2756204,3708299,14134946,20395563,21544096,19942056,6752432,13182990,
   11704466,4856431,22333702,2446884,13272656,215306283,611745873719757159840161703700641],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case107:Realizes 22 (shape 22 4 5 32 6) :=
  verify_sound 22 ⟨4,5,32,6⟩ words107.val words107.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words108:{ ws:List ℕ // verify 22 ⟨4,5,31,11⟩ ws=true } :=
  ⟨[17420,15592,4771,6565,594543,176596,361897,598697,578789,
   4394624,8476003,16400710,9963712,12202022,10633385,10883507,11943027,6888469,
   18879853,18072139,1507650,11680176,17965103,14797205,3186284,19582218,2472553,
   17878194,21210566,3678663,2229548,7689698,16991328,18259304,16163460,22073413,
   18124110,16815372,15748297,2675021,15950048888108690,666885778243575971130197580877237],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case108:Realizes 22 (shape 22 4 5 31 11) :=
  verify_sound 22 ⟨4,5,31,11⟩ words108.val words108.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words109:{ ws:List ℕ // verify 22 ⟨4,5,30,16⟩ ws=true } :=
  ⟨[11840,15011,15753,21709,545934,334197,437523,568422,209264,
   12046387,21366306,5881384,19440774,1519785,15992485,6599695,2118916,17829461,
   3768463,12928224,17110665,19335591,10132563,20167092,3805617,9767970,3422224,
   6954304,10914945,11998441,2497675,17990867,4799920,19414356,15344017,20613644,
   19144033,15799809,10761394,6133626234724399816212,184615433532277773425066905977450],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case109:Realizes 22 (shape 22 4 5 30 16) :=
  verify_sound 22 ⟨4,5,30,16⟩ words109.val words109.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words110:{ ws:List ℕ // verify 22 ⟨4,6,31,7⟩ ws=true } :=
  ⟨[11268,18703,17868,21863,49546,505075,244229,232588,174755,
   596270,535861,22196334,8922538,13076818,14859283,19414661,10799744,1715605,
   273830,4241072,20318353,11651631,21502289,20586022,20454485,14818347,113714,
   1120712,6998164,7687305,444494,6555937,8552739,21071306,5555309,2109489,
   4693269,10065103,9013425,16885901,20286093,6866351659,425515900919198803677202876937296],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case110:Realizes 22 (shape 22 4 6 31 7) :=
  verify_sound 22 ⟨4,6,31,7⟩ words110.val words110.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words111:{ ws:List ℕ // verify 22 ⟨4,6,30,12⟩ ws=true } :=
  ⟨[4496,4554,10787,9359,284193,346664,183681,250448,697775,
   181620,8519750,16856675,6402637,10567237,2729508,12060326,2337893,4869653,
   5690729,18456999,644683,598516,12598598,8637899,5260779,15375650,21433612,
   16361861,13996238,1720777,22200812,7474858,21282819,12944962,19086563,2149588,
   4791745,10912992,264749,14850336,39886237491208710,741713063872739780545992584240526],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case111:Realizes 22 (shape 22 4 6 30 12) :=
  verify_sound 22 ⟨4,6,30,12⟩ words111.val words111.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys13:List Key:=[⟨4,4,34,0⟩,⟨4,4,32,10⟩,⟨4,4,31,15⟩,⟨4,5,32,6⟩,⟨4,5,31,11⟩,⟨4,5,30,16⟩,⟨4,6,31,7⟩,⟨4,6,30,12⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group13:∀ v∈keys13,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case104,(List.forall_mem_cons.mpr ⟨case105,(List.forall_mem_cons.mpr ⟨case106,(List.forall_mem_cons.mpr ⟨case107,(List.forall_mem_cons.mpr ⟨case108,(List.forall_mem_cons.mpr ⟨case109,(List.forall_mem_cons.mpr ⟨case110,(List.forall_mem_cons.mpr ⟨case111,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words112:{ ws:List ℕ // verify 22 ⟨4,6,29,17⟩ ws=true } :=
  ⟨[12809,18724,9571,19556,275829,430288,51588,366068,394598,
   623022,12145832,20463178,16418211,4901922,7899600,8399506,21415246,13717607,
   12702949,20977768,4660880,15073797,6966441,9773521,12823695,14239114,2798803,
   165135,5320977,6768741,4524295,8586483,10093909,1550545,22022630,247881,
   2471984,17482755,18458091,14030893918279736088789584,709385795802192398270128785148084],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case112:Realizes 22 (shape 22 4 6 29 17) :=
  verify_sound 22 ⟨4,6,29,17⟩ words112.val words112.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words113:{ ws:List ℕ // verify 22 ⟨4,7,30,8⟩ ws=true } :=
  ⟨[9900,20911,6304,8801,510630,184329,561739,69973,597456,
   596074,205870,18488501,4694604,22118672,7978049,381380,9515374,20229314,
   21111250,12916326,18124842,3817644,15966860,11585090,20493356,17225322,20358640,
   3582256,2269396,4308336,18038799,2338061,3622280,3525767,15111658,1714194,
   2663086,9536690,5702059,17178273,20038880,2490800277,788954706152391334471394847628596],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case113:Realizes 22 (shape 22 4 7 30 8) :=
  verify_sound 22 ⟨4,7,30,8⟩ words113.val words113.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words114:{ ws:List ℕ // verify 22 ⟨4,7,29,13⟩ ws=true } :=
  ⟨[18897,21875,14442,2603,593973,35436,511217,15626,82261,
   629189,231722,8496587,19539562,17014926,11043460,11769332,21301523,18043315,
   15933483,16921899,19055744,15079789,1282435,22302823,3318927,12602836,16330922,
   5786720,6723232,21020034,7781888,8573452,17480786,364653,14201136,17053766,
   1615086,1219241,19154605,6401601,8514104642595083378,869618730527552659189079866414444],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case114:Realizes 22 (shape 22 4 7 29 13) :=
  verify_sound 22 ⟨4,7,29,13⟩ words114.val words114.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words115:{ ws:List ℕ // verify 22 ⟨4,8,29,9⟩ ws=true } :=
  ⟨[6796,4711,592,16553,465418,164499,40405,431179,42383,
   637964,599266,336324,5486187,8004751,3739915,7618059,21499373,4305410,
   1228460,1594738,17957542,18100814,5443985,10668595,19215567,12912654,573064,
   22266323,11739552,5902702,18157001,248010,19540648,8428131,18266155,13703265,
   1201265,12816002,9930794,9549474,639401,21212459341058,654645799200089865293264065267304],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case115:Realizes 22 (shape 22 4 8 29 9) :=
  verify_sound 22 ⟨4,8,29,9⟩ words115.val words115.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words116:{ ws:List ℕ // verify 22 ⟨4,8,28,14⟩ ws=true } :=
  ⟨[16526,9858,4395,3400,173639,332910,381477,305671,172620,
   65909,229860,268674,13927626,1507914,11648078,5249493,10136204,2526224,
   6954660,19574788,3294260,18909422,19412134,18136107,2309745,17452463,17039910,
   8520884,696365,15114860,18259052,22556819,8887340,18158222,16058955,8751719,
   3361840,20102819,18990765,6606189,451422410014986685963,270053273454856139424188922734827],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case116:Realizes 22 (shape 22 4 8 28 14) :=
  verify_sound 22 ⟨4,8,28,14⟩ words116.val words116.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys14:List Key:=[⟨4,6,29,17⟩,⟨4,7,30,8⟩,⟨4,7,29,13⟩,⟨4,8,29,9⟩,⟨4,8,28,14⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group14:∀ v∈keys14,Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case112,(List.forall_mem_cons.mpr ⟨case113,(List.forall_mem_cons.mpr ⟨case114,(List.forall_mem_cons.mpr ⟨case115,(List.forall_mem_cons.mpr ⟨case116,(by simp)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue:List Key:=keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4 ++ (keys5 ++ (keys6 ++ (keys7 ++ (keys8 ++ (keys9 ++ (keys10 ++ (keys11 ++ (keys12 ++ (keys13 ++ (keys14))))))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive:keys 22=catalogue:=by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v:Key} (h:v∈keys 22):Realizes 22 (shape 22 v.t v.f v.p v.k):=by
  rw [exhaustive] at h
  simp only [catalogue,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact group0 _ h
  · exact group1 _ h
  · exact group2 _ h
  · exact group3 _ h
  · exact group4 _ h
  · exact group5 _ h
  · exact group6 _ h
  · exact group7 _ h
  · exact group8 _ h
  · exact group9 _ h
  · exact group10 _ h
  · exact group11 _ h
  · exact group12 _ h
  · exact group13 _ h
  · exact group14 _ h
end BHP.SmallishVerifier.Order22
end
open BHP SimpleGraph AlspachConjecture
open scoped Classical
theorem solution:OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H1:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H1]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ cut rfl
  have ha:IsAncestorList 22 a:=⟨hb,ht,u,v,w,x,y,z⟩
  obtain ⟨v,hv,e⟩:=SmallishVerifier.smallish_key (by decide:17 ≤ 22) ha hh hs
  rw [e]
  exact SmallishVerifier.Order22.realize hv
end ChildH1
namespace ChildH2
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
def liftCycle (f:G →g H) (hf:Function.Injective f) (c:Cycle G):Cycle H where
  base:=f c.base
  walk:=c.walk.map f
  isCycle:=(Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle
theorem lengths_lift (f:G →g H) (hf:Function.Injective f) (C:Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf))=lengths C:=by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _=>Walk.length_map f c.walk
open Classical in
noncomputable def coverage (C:Multiset (Cycle G)) (e:Sym2 V):ℕ :=
  (C.filter fun c=>e∈c.edges).card
theorem change_decomposition_instances {f₁ f₂:Fintype V} {d₁ d₂:DecidableEq V}
    {r₁ r₂:DecidableRel G.Adj} {C:Multiset (Cycle G)}
    (h:@IsCycleDecomposition V f₁ d₁ G r₁ C):@IsCycleDecomposition V f₂ d₂ G r₂ C:=by
  have hf:f₂=f₁:=Subsingleton.elim _ _
  have hd:d₂=d₁:=Subsingleton.elim _ _
  have hr:r₂=r₁:=Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h
theorem decomposition_iff_coverage [Fintype V] [dv:DecidableEq V] [DecidableRel G.Adj]
    (C:Multiset (Cycle G)):IsCycleDecomposition G C ↔
      ∀ e∈G.edgeFinset,coverage C e=1:=by
  have h:dv=(fun x y=>Classical.propDecidable (x=y)):=Subsingleton.elim _ _
  subst dv
  rfl
open Classical in
theorem coverage_cons (c:Cycle G) (C:Multiset (Cycle G)) (e:Sym2 V) :
    coverage (c ::ₘ C) e=(if e∈c.edges then 1 else 0)+coverage C e:=by
  classical
  by_cases h:e∈c.edges <;> simp [coverage,h,Nat.add_comm]
theorem coverage_add (C D:Multiset (Cycle G)) (e:Sym2 V) :
    coverage (C+D) e=coverage C e+coverage D e:=by
  classical simp [coverage]
theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f:G →g H) (hf:Function.Injective f) {C:Multiset (Cycle G)}
    (hC:IsCycleDecomposition G C) (e:Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d∈G.edgeSet,d.map f=e then 1 else 0):=by
  classical
  rw [coverage,Multiset.filter_map,Multiset.card_map]
  split_ifs with he
  · obtain ⟨d,hd,rfl⟩:=he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges,liftCycle,Walk.edges_map,Sym2.map.injective hf]
  · suffices h:(C.filter ((fun c=>e∈c.edges) ∘ liftCycle f hf))=0 by rw [h];rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e∈(c.walk.map f).edges at hc
    rw [Walk.edges_map,List.mem_map] at hc
    obtain ⟨d,hd,rfl⟩:=hc
    exact he ⟨d,c.walk.edges_subset_edgeSet hd,rfl⟩
open Classical in
noncomputable def indexedFamily {ι:Type*} [Fintype ι] (f:ι → Cycle G) :
    Multiset (Cycle G):=Finset.univ.val.map f
open Classical in
theorem coverage_indexed {ι:Type*} [Fintype ι] (f:ι → Cycle G) (e:Sym2 V) :
    coverage (indexedFamily f) e=(Finset.univ.filter (fun i=>e∈(f i).edges)).card:=by
  simp [coverage,indexedFamily,Multiset.filter_map,Finset.card]
theorem lengths_indexed {ι:Type*} [Fintype ι] (f:ι → Cycle G) {k:ℕ}
    (h:∀ i,(f i).length=k) :
    lengths (indexedFamily f)=Multiset.replicate (Fintype.card ι) k:=by
  classical
  simp [lengths,indexedFamily,Multiset.map_map,h]
open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r:V ≃ W)
    (hr:∀ x y,G.Adj x y↔H.Adj (r x) (r y))
    {a:Multiset ℕ} {C:Multiset (Cycle G)} (hc:IsCycleDecomposition G C)
    (hl:lengths C=a) :
    ∃ D:Multiset (Cycle H),IsCycleDecomposition H D∧lengths D=a:=by
  classical
  let f:G →g H:=⟨r,fun {x y} h=>(hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective),?_,(lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc,if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y),(hr _ _).mpr ?_,?_⟩
    · simpa using (mem_edgeFinset.mp he:H.Adj x y)
    · change s(r (r.symm x),r (r.symm y))=_
      simp
end BHP
end
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
def walkTo (base:V):(u:V) → List V → Option (G.Walk u base)
  | u,[]=>if h:G.Adj u base then some (.cons h .nil) else none
  | u,v :: vs=>if h:G.Adj u v then (walkTo base v vs).map (.cons h) else none
def readCycle:List V → Option (Cycle G)
  | []=>none
  | u :: vs=>do
    let w ← walkTo G u u vs
    if h:w.edges.Nodup∧0 < w.length∧w.support.tail.Nodup then
      return ⟨u,w,(Walk.isCycle_def w).mpr ⟨⟨h.1⟩,fun eq=>by simp [eq] at h,h.2.2⟩⟩
    else none
def family (rows:List (List V)):Multiset (Cycle G):=↑(rows.filterMap (readCycle G))
def Covers (C:Multiset (Cycle G)):Prop :=
  ∀ x y:V,G.Adj x y → (C.filter fun c=>s(x,y)∈c.edges).card=1
instance [Fintype V] (C:Multiset (Cycle G)):Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y:V,G.Adj x y → (C.filter fun c=>s(x,y)∈c.edges).card=1))
theorem decompose [Fintype V] {C:Multiset (Cycle G)} (hc:Covers G C) :
    IsCycleDecomposition G C:=by
  intro e
  induction e using Sym2.ind with
  | h x y=>exact fun he=>hc x y (mem_edgeFinset.mp he)
end BHP.Certificate
end
section
namespace BHP
open SimpleGraph AlspachConjecture
def edgeBudget (n:ℕ):=if Odd n then n.choose 2 else n.choose 2 - n / 2
open Classical in
def Realizes (n:ℕ) (a:Multiset ℕ):Prop :=
  (Odd n → ∃ C:Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C∧lengths C=a) ∧
  (Even n → ∀ I:(completeGraph (Fin n)).Subgraph,I.IsPerfectMatching →
    ∃ C:Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C∧lengths C=a)
def AlspachHolds (n:ℕ):Prop :=
  ∀ a:Multiset ℕ,(∀ x∈a,3 ≤ x∧x ≤ n) → a.sum=edgeBudget n → Realizes n a
structure IsAncestorList (n:ℕ) (a:Multiset ℕ):Prop where
  bounds:∀ x∈a,3 ≤ x∧x ≤ n
  total:a.sum=edgeBudget n
  middle:(a.filter (fun x=>6 ≤ x∧x < n)).card ≤ 1
  fives_fours:3 ≤ a.count 5 → 2 * a.count 4+6 ≤ n
  fives_threes:2 ≤ a.count 5 → 3 * a.count 3+10 ≤ n
  mixed:1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3+9 ≤ n
  four_gap:1 ≤ a.count 4 → ∀ x,n ≤ x+2 → x < n → a.count x=0
  five_gap:1 ≤ a.count 5 → ∀ x,n ≤ x+4 → x < n → a.count x=0
def middleSum (n:ℕ) (a:Multiset ℕ) :=
  (a.filter (fun x=>6 ≤ x∧x < n)).sum
theorem sum_by_length {n:ℕ} (hn:6 ≤ n) (a:Multiset ℕ)
    (hb:∀ x∈a,3 ≤ x∧x ≤ n) :
    a.sum=3*a.count 3+4*a.count 4+5*a.count 5+middleSum n a+n*a.count n:=by
  induction a using Multiset.induction_on with
  | empty=>simp [middleSum]
  | cons x a ih =>
    have h:=hb x (by simp)
    have hsum:=ih (fun y hy=>hb y (by simp [hy]))
    simp only [Multiset.sum_cons,middleSum,Multiset.filter_cons,
      Multiset.count_cons] at *
    split_ifs <;> simp_all only [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one,
      Nat.add_zero] <;> omega
theorem middleSum_le {n:ℕ} {a:Multiset ℕ} (ha:IsAncestorList n a)
    {d:ℕ} (hd:∀ x∈a,6 ≤ x → x < n → x ≤ d):middleSum n a ≤ d:=by
  let s:=a.filter (fun x=>6 ≤ x∧x < n)
  have hs:s.card ≤ 1:=ha.middle
  change s.sum ≤ d
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Multiset.card_eq_zero.mp h]
  · obtain ⟨x,hx⟩:=Multiset.card_eq_one.mp (show s.card=1 by omega)
    have hm:x∈s:=by simp [hx]
    obtain ⟨hm,hl,hu⟩:=Multiset.mem_filter.mp hm
    simpa [hx] using hd x hm hl hu
end BHP
end
section
namespace BHP
def shape (n t f p k:ℕ):Multiset ℕ :=
  Multiset.replicate t 3+Multiset.replicate f 4+Multiset.replicate p 5 +
    (if k=0 then 0 else {k})+{n}
theorem one_ham_shape {n:ℕ} (hn:15 ≤ n) {a:Multiset ℕ}
    (ha:IsAncestorList n a) (hh:a.count n=1) :
    ∃ k,(k=0∨6 ≤ k∧k < n∧k∈a) ∧
      a=shape n (a.count 3) (a.count 4) (a.count 5) k:=by
  let s:=a.filter (fun x=>6 ≤ x∧x < n)
  have hs:s.card ≤ 1:=ha.middle
  have hshape:a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5+s+{n}:=by
    ext x
    simp only [s,Multiset.count_add,Multiset.count_replicate,Multiset.count_filter,
      Multiset.count_singleton]
    have hb:=ha.bounds x
    by_cases hm:x∈a
    · have h:=hb hm
      split_ifs <;> simp_all <;> omega
    · have hz:=Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩:=Multiset.card_eq_one.mp (show s.card=1 by omega)
    have hmem:k∈s:=by simp [hk]
    obtain ⟨hm,hl,hu⟩:=Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k≠0 by omega] using hshape⟩
theorem triangles_and_one_length {n:ℕ} (hn:15 ≤ n) {a:Multiset ℕ}
    (ha:IsAncestorList n a) (hh:a.count n=1) (ht:2 ≤ a.count 3)
    (hf:a.count 4=0) (hp:a.count 5=0) :
    ∃ t k,0 < t∧3 ≤ k∧k < n∧a=Multiset.replicate t 3+{k}+{n}:=by
  obtain ⟨k,hk,he⟩:=one_ham_shape hn ha hh
  rcases hk with rfl|⟨hl,hu,_⟩
  · refine ⟨a.count 3 - 1,3,by omega,by decide,by omega,?_⟩
    have hc:Multiset.replicate (a.count 3) 3=Multiset.replicate (a.count 3-1) 3+{3}:=by
      rw [← Multiset.replicate_one (a:=3),← Multiset.replicate_add]
      congr 1
      omega
    simpa [shape,hf,hp,hc] using he
  · exact ⟨a.count 3,k,by omega,by omega,hu,by simpa [shape,hf,hp,show k≠0 by omega] using he⟩
end BHP
end
section
namespace BHP
open SimpleGraph
def pairMatching {m k:ℕ} (q:Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts:=Set.univ
  Adj x y:=(q x).1=(q y).1∧(q x).2≠(q y).2
  adj_sub:=by intro x y h he;subst y;exact h.2 rfl
  edge_vert:=by simp
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
theorem pairMatching_perfect {m k:ℕ} (q:Fin m ≃ Fin k × Bool) :
    (pairMatching q).IsPerfectMatching:=by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1,!(q x).2),?_,?_⟩
  · change (q x).1=_∧(q x).2≠_
    simp
  · intro y hy
    change (q x).1=(q y).1∧(q x).2≠(q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h:(q x).2 <;> cases h':(q y).2 <;> simp_all)
theorem matching_coordinates {n:ℕ} (I:(completeGraph (Fin n)).Subgraph)
    (hI:I.IsPerfectMatching) :
    ∃ e:Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q,I.Adj (e p) (e q)↔p.1=q.1∧p.2≠q.2:=by
  classical
  let mate (u:Fin n):=(Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u):I.Adj u (mate u):=(Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u):mate (mate u)=u:=hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u):u≠mate u:=I.adj_sub (hm u)
  let R:={u:Fin n // u < mate u}
  let label:R × Bool → Fin n:=fun (u,b)=>if b then mate u else u
  have inject:Function.Injective label:=by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    have hu:=u.property
    have hv:=v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h,hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h,hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject:Function.Surjective label:=by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩,false),rfl⟩
    · exact ⟨(⟨mate u,by rwa [hi]⟩,true),hi u⟩
  let e:=Equiv.ofBijective label ⟨inject,surject⟩
  have hcard:=Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  let r:Fin (n/2) ≃ R:=Fintype.equivOfCardEq (by simp only [Fintype.card_fin];omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e,?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c))↔i=j∧b≠c
  have other:mate (label (r i,b))=label (r i,!b):=by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h':=hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha:=@inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha),by
      have:=congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl,h⟩
    have hb:c=!b:=by cases b <;> cases c <;> simp_all
    rw [hb,← other]
    exact hm _
end BHP
end
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture
def graph (n:ℕ):SimpleGraph (Fin n) where
  Adj x y:=x≠y∧(n % 2=1∨x.val / 2≠y.val / 2)
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.imp id Ne.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
instance (n:ℕ):DecidableRel (graph n).Adj :=
  fun x y=>inferInstanceAs (Decidable (x≠y∧(n % 2=1∨x.val/2≠y.val/2)))
def code {n:ℕ}:Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b=>Nat.pair (min a.val b.val) (max a.val b.val),
    fun a b=>by dsimp;rw [min_comm a.val,max_comm a.val]⟩
private theorem code_inj {n:ℕ}:Function.Injective (@code n):=by
  intro e d h
  induction e using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h c d =>
      change Nat.pair (min a.val b.val) (max a.val b.val) =
        Nat.pair (min c.val d.val) (max c.val d.val) at h
      rw [Nat.pair_eq_pair] at h
      rw [Sym2.eq_iff]
      simp only [Fin.ext_iff]
      omega
private def pathOK {n} (b:Fin n):Fin n → List (Fin n) → Prop
  | u,[]=>(graph n).Adj u b
  | u,v :: vs=>(graph n).Adj u v∧pathOK b v vs
private instance {n} (b u:Fin n) (vs:List (Fin n)):Decidable (pathOK b u vs):=by
  induction vs generalizing u with
  | nil=>exact inferInstanceAs (Decidable ((graph n).Adj u b))
  | cons v vs ih =>
    letI:=ih v
    exact inferInstanceAs (Decidable ((graph n).Adj u v∧pathOK b v vs))
private def path {n} (b:Fin n):(u:Fin n) → (vs:List (Fin n)) →
    pathOK b u vs → (graph n).Walk u b
  | _,[],h=>.cons h .nil
  | _,v::vs,h=>.cons h.1 (path b v vs h.2)
private def edgeList {n} (b:Fin n):Fin n → List (Fin n) → List (Sym2 (Fin n))
  | u,[]=>[s(u,b)]
  | u,v::vs=>s(u,v) :: edgeList b v vs
private theorem path_edges {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).edges=edgeList b u vs:=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
private theorem path_support {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).support=u :: (vs ++ [b]):=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
def codes {n}:List (Fin n) → List ℕ
  | []=>[]
  | u :: vs=>(edgeList u u vs).map code
def valid {n} (row:List (Fin n)):Bool :=
  match row with
  | []=>false
  | u :: vs=>decide (pathOK u u vs∧(vs ++ [u]).Nodup∧(codes (u::vs)).Nodup)
private theorem row_cycle {n} (row:List (Fin n)) (h:valid row=true) :
    ∃ c:Cycle (graph n),c.length=row.length∧c.edges.map code=codes row:=by
  cases row with
  | nil=>contradiction
  | cons u vs =>
    obtain ⟨ha,hv,he⟩:=of_decide_eq_true h
    let w:=path u u vs ha
    have hs:w.support=u :: (vs ++ [u]):=path_support ..
    have hw:w.edges=edgeList u u vs:=path_edges ..
    have hl:=w.length_support
    simp only [hs,List.length_cons,List.length_append,List.length_nil] at hl
    refine ⟨⟨u,w,Walk.isCycle_def w |>.mpr ⟨⟨?_⟩,?_,?_⟩⟩,?_,?_⟩
    · rw [hw]
      exact List.Nodup.of_map _ he
    · intro hn
      simp [hn] at hl
    · simpa only [hs,List.tail_cons] using hv
    · change w.length=vs.length+1
      omega
    · exact congrArg _ hw
def expected (n:ℕ):List ℕ :=
  (List.range n).flatMap fun j =>
    ((List.range j).filter fun i=>n % 2 == 1 || i/2 != j/2).map fun i=>Nat.pair i j
private theorem expected_count {n} {u v:Fin n} (h:(graph n).Adj u v) :
    (expected n).count (code s(u,v))=1:=by
  have aux (x y:ℕ) (hy:y < n) (hxy:x < y) (ha:n%2=1∨x/2≠y/2) :
      (expected n).count (Nat.pair x y)=1:=by
    rw [expected,List.count_flatMap]
    have step (j:ℕ):List.count (Nat.pair x y)
        (((List.range j).filter fun i=>n%2 == 1 || i/2 != j/2).map fun i=>Nat.pair i j) =
          if j=y then 1 else 0:=by
      split_ifs with hj
      · subst j
        apply List.count_eq_one_of_mem
        · exact (List.nodup_range.filter _).map (fun _ _ eq=>(Nat.pair_eq_pair.mp eq).1)
        · simp [List.mem_map,Nat.pair_eq_pair,hxy,ha]
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map,Nat.pair_eq_pair,hj]
    simp only [Function.comp_def,step]
    have flags (xs:List ℕ) :
        (xs.map (fun j=>(if j=y then 1 else 0:ℕ))).sum=xs.count y:=by
      induction xs with
      | nil=>rfl
      | cons u us ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq]
        omega
    rw [flags]
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hy)
  change (expected n).count (Nat.pair (min u.val v.val) (max u.val v.val))=1
  rcases lt_trichotomy u.val v.val with hu|hu|hu
  · simpa [min_eq_left hu.le,max_eq_right hu.le] using aux _ _ v.isLt hu h.2
  · exact (h.1 (Fin.ext hu)).elim
  · simpa [min_eq_right hu.le,max_eq_left hu.le] using aux _ _ u.isLt hu (h.2.imp id Ne.symm)
private theorem family_of_rows {n} (rows:List (List (Fin n)))
    (h:∀ r∈rows,valid r=true) :
    ∃ C:Multiset (Cycle (graph n)),lengths C=↑(rows.map List.length) ∧
      ∀ e,coverage C e=(rows.flatMap codes).count (code e):=by
  classical
  induction rows with
  | nil=>exact ⟨0,rfl,by simp [coverage]⟩
  | cons r rs ih =>
    obtain ⟨c,hl,he⟩:=row_cycle r (h _ (by simp))
    obtain ⟨D,hD,hc⟩:=ih (fun s hs=>h s (by simp [hs]))
    refine ⟨c ::ₘ D,?_,fun e=>?_⟩
    · simp only [lengths,Multiset.map_cons,List.map_cons,hl]
      exact congrArg (Multiset.cons r.length) hD
    · rw [coverage_cons,hc,List.flatMap_cons,List.count_append,← he,
        List.count_map_of_injective _ _ code_inj]
      split_ifs with hm
      · rw [List.count_eq_one_of_mem (l:=c.edges) c.isCycle.edges_nodup hm]
      · rw [List.count_eq_zero_of_not_mem hm]
private def mask:List ℕ → ℕ
  | []=>0
  | x :: xs=>(1 <<< x) ||| mask xs
private theorem mem_mask (xs:List ℕ) (e:ℕ) :
    (mask xs).testBit e=true↔e∈xs:=by
  induction xs with
  | nil=>simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl
private def consume:ℕ → List ℕ → Bool
  | m,[]=>m == 0
  | m,x :: xs=>m.testBit x && consume (m ^^^ (1 <<< x)) xs
private theorem count_consume {xs:List ℕ} {m:ℕ} (h:consume m xs=true) (e:ℕ) :
    xs.count e=if m.testBit e then 1 else 0:=by
  induction xs generalizing m with
  | nil =>
    have hm:m=0:=by simpa [consume] using h
    simp [hm]
  | cons x xs ih =>
    simp only [consume,Bool.and_eq_true] at h
    obtain ⟨hx,rest⟩:=h
    have hc:=ih rest
    by_cases he:x=e
    · subst x
      simp [Nat.testBit_xor,Nat.one_shiftLeft,hx] at hc ⊢
      exact hc
    · simp [Nat.testBit_xor,Nat.one_shiftLeft,he] at hc ⊢
      exact hc
theorem certified {n} (rows:List (List (Fin n)))
    (hv:rows.all valid=true)
    (hc:consume (mask (expected n)) (rows.flatMap codes)=true) :
    ∃ C:Multiset (Cycle (graph n)),IsCycleDecomposition _ C∧lengths C=↑(rows.map List.length):=by
  obtain ⟨C,hL,hE⟩:=family_of_rows rows (List.all_eq_true.mp hv)
  refine ⟨C,(decomposition_iff_coverage _).mpr ?_,hL⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hm:(mask (expected n)).testBit (code s(u,v))=true :=
      (mem_mask _ _).2 (List.count_pos_iff.mp (by rw [expected_count (mem_edgeFinset.mp he)];decide))
    rw [hE,count_consume hc,hm]
    rfl
end BHP.SmallishVerifier
end
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture
private def pairCoordinates {n:ℕ} (h:Even n):Fin n ≃ Fin (n/2) × Bool where
  toFun x:=(⟨x.val / 2,by obtain ⟨k,hk⟩:=h;omega⟩,decide (x.val % 2=1))
  invFun:=fun (i,b)=>⟨2*i.val+b.toNat,by cases b <;> simp <;> omega⟩
  left_inv:=by
    intro x
    apply Fin.ext
    by_cases hx:x.val % 2=1 <;> simp [hx] <;> omega
  right_inv:=by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]
    omega
private theorem transfer {n:ℕ} {a:Multiset ℕ} {C:Multiset (Cycle (graph n))}
    (hC:IsCycleDecomposition _ C) (hL:lengths C=a):Realizes n a:=by
  classical
  constructor
  · intro ho
    refine transport_decomposition (Equiv.refl _) ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨_))↔u≠v
    simp [Nat.odd_iff.mp ho]
  · intro he I hI
    obtain ⟨r,hr⟩:=matching_coordinates I hI
    let q:=pairCoordinates he
    let g:=q.trans r
    refine transport_decomposition g ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨u.val/2≠v.val/2)) ↔
      g u≠g v∧¬ I.Adj (r (q u)) (r (q v))
    rw [hr,g.injective.ne_iff]
    have hp:(q u).1=(q v).1↔u.val/2=v.val/2:=Fin.ext_iff
    have hn:n%2≠1:=by obtain ⟨k,hk⟩:=he;omega
    simp only [hn,false_or]
    constructor
    · exact fun h=>⟨h.1,fun hh=>h.2 (hp.mp hh.1)⟩
    · rintro ⟨hne,hm⟩
      exact ⟨hne,fun h=>hm ⟨hp.mpr h,fun hs=>hne (q.injective (Prod.ext (hp.mpr h) hs))⟩⟩
structure Key where
  t:ℕ
  f:ℕ
  p:ℕ
  k:ℕ
  deriving DecidableEq,BEq,Repr
def Key.lengths (v:Key) (n:ℕ):List ℕ :=
  List.replicate v.t 3 ++ List.replicate v.f 4 ++ List.replicate v.p 5 ++
    (if v.k=0 then [] else [v.k]) ++ [n]
private theorem shape_eq (v:Key) (n:ℕ) :
    (v.lengths n:Multiset ℕ)=shape n v.t v.f v.p v.k:=by
  by_cases h:v.k=0 <;> simp only [Key.lengths,shape,h,if_true,if_false,← Multiset.coe_add,
    Multiset.coe_replicate,Multiset.coe_singleton]
  rfl
private def unpack (n:ℕ) [NeZero n]:ℕ → ℕ → List (Fin n)
  | 0,_=>[]
  | l+1,w=>Fin.ofNat n (w%32) :: unpack n l (w/32)
def verify (n:ℕ) [NeZero n] (v:Key) (words:List ℕ):Bool :=
  let rows:=(v.lengths n).zipWith (unpack n) words
  rows.all valid && consume (mask (expected n)) (rows.flatMap codes) &&
    rows.map List.length == v.lengths n
theorem verify_sound (n:ℕ) [NeZero n] (v:Key) (words:List ℕ)
    (h:verify n v words=true):Realizes n (shape n v.t v.f v.p v.k):=by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨C,hC,hL⟩:=certified _ h.1.1 h.1.2
  exact transfer hC (hL.trans ((congrArg (fun l:List ℕ=>(l:Multiset ℕ)) h.2).trans (shape_eq v n)))
end BHP.SmallishVerifier
end
section
namespace BHP
private theorem tangent (n t:ℕ):2*t*n ≤ n*n+t*t:=by
  have h:2*(t:ℤ)*n ≤ (n:ℤ)*n+(t:ℤ)*t:=by nlinarith [sq_nonneg ((n:ℤ)-t)]
  exact_mod_cast h
private theorem odd_budget {n:ℕ} (h:Odd n) :
    2 * edgeBudget n+n=n*n:=by
  obtain ⟨k,rfl⟩:=h
  rw [edgeBudget,if_pos (show Odd (2*k+1) from ⟨k,rfl⟩),Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  rw [show (2*k+1)*(2*k)=((2*k+1)*k)*2 by ring,Nat.mul_div_cancel _ (by decide)]
  ring
private theorem even_budget {n:ℕ} (hn:1 ≤ n) (h:Even n) :
    2 * edgeBudget n+2*n=n*n:=by
  obtain ⟨k,rfl⟩:=h
  rw [edgeBudget,if_neg (show ¬ Odd (k+k) by grind),Nat.choose_two_right]
  rw [show (k+k)*(k+k-1)=(k*(k+k-1))*2 by ring,Nat.mul_div_cancel _ (by decide)]
  have h1:1 ≤ k+k-1:=by omega
  have h2:k ≤ k*(k+k-1):=by simpa using Nat.mul_le_mul_left k h1
  have h3:k*(k+k-1)+k=k*(k+k):=by
    rw [← Nat.mul_succ];congr 1;omega
  have h4:(k+k)*(k+k)=2*(k*(k+k)):=by ring
  omega
private theorem middle_bounds {n:ℕ} {a:Multiset ℕ} (ha:IsAncestorList n a) :
    middleSum n a ≤ n-1 ∧
    (1 ≤ a.count 4 → middleSum n a ≤ n-3) ∧
    (1 ≤ a.count 5 → middleSum n a ≤ n-5):=by
  refine ⟨middleSum_le ha (by intros;omega),?_,?_⟩
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp:=Multiset.count_pos.mpr hx
    have:=ha.four_gap h x
    omega
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp:=Multiset.count_pos.mpr hx
    have:=ha.five_gap h x
    omega
theorem zero_odd_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (ho:Odd n) (ha:IsAncestorList n a) (hh:a.count n=0) :
    (n-1)/2 ≤ a.count 3∨(n+1)/2 ≤ a.count 4∨(n-1)/2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_zero,Nat.add_zero,ha.total] at hs
  have he:=odd_budget ho
  have hk:=(middle_bounds ha).1
  have ht:=tangent n 15
  obtain ⟨k,hk'⟩:=ho
  omega
theorem zero_even_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (he:Even n) (ha:IsAncestorList n a) (hh:a.count n=0) :
    (n-2)/2 ≤ a.count 3∨(n-2)/2 ≤ a.count 4∨n-2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_zero,Nat.add_zero,ha.total] at hs
  have hb:=even_budget (by omega) he
  obtain ⟨hk,_,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 16
  obtain ⟨k,hk'⟩:=he
  omega
def Smallish (n fours fives:ℕ):Prop :=
  (n∈([15,16,17,18,19,20,22,24,26]:List ℕ)) ∧
    3 ≤ fives∧(n=24 → 2 ≤ fours)
theorem one_odd_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (ho:Odd n) (ha:IsAncestorList n a) (hh:a.count n=1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (n-5)/2 ≤ a.count 3∨(n-3)/2 ≤ a.count 4∨(3*n-11)/2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_one,ha.total] at hs
  have hb:=odd_budget ho
  obtain ⟨hk,hk4,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 15
  have ht':=tangent n 21
  obtain ⟨k,hk'⟩:=ho
  by_cases hsml:3 ≤ a.count 5∧n ≤ 19
  · left
    simp only [Smallish,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · right
    omega
theorem one_even_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (he:Even n) (ha:IsAncestorList n a) (hh:a.count n=1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (3*n-14)/2 ≤ a.count 3∨(n-2)/2 ≤ a.count 4∨2*n-9 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_one,ha.total] at hs
  have hb:=even_budget (by omega) he
  obtain ⟨hk,hk4,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 16
  have ht':=tangent n 24
  have ht'':=tangent n 28
  obtain ⟨k,hk'⟩:=he
  by_cases hsml:3 ≤ a.count 5∧n ≤ 26∧(n=24 → 2 ≤ a.count 4)
  · left
    simp only [Smallish,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · right
    omega
end BHP
end
section
namespace BHP.SmallishVerifier
def keys (n:ℕ):List Key :=
  (List.range ((n-10)/3+1)).flatMap fun t =>
  (List.range ((n-6)/2+1)).flatMap fun f =>
  (List.range (n-4)).flatMap fun k =>
  let p:=(edgeBudget n - (n+3*t+4*f+k))/5
  if (k=0∨6 ≤ k)∧(n=24 → 2 ≤ f)∧3 ≤ p ∧
      3*t+4*f+5*p+k+n=edgeBudget n then
    [⟨t,f,p,k⟩]
  else []
theorem smallish_key {n:ℕ} {a:Multiset ℕ} (hn:17 ≤ n)
    (ha:IsAncestorList n a) (hh:a.count n=1) (hs:Smallish n (a.count 4) (a.count 5)) :
    ∃ v∈keys n,a=shape n v.t v.f v.p v.k:=by
  obtain ⟨k,hk,he⟩:=one_ham_shape (by omega) ha hh
  obtain ⟨_,hp,h24⟩:=hs
  have ht:=ha.fives_threes (by omega:2 ≤ a.count 5)
  have hf:=ha.fives_fours hp
  have hkm:k ≤ n-5:=by
    rcases hk with rfl | ⟨_,hku,hkm⟩
    · omega
    · have:=ha.five_gap (by omega) k
      have:=Multiset.count_pos.mpr hkm
      omega
  have hsum:=(congrArg Multiset.sum he).symm.trans ha.total
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at hsum
  have ht':3*a.count 3+4*a.count 4+5*a.count 5+k+n=edgeBudget n:=by
    split_ifs at hsum <;> simp only [Multiset.sum_zero,Multiset.sum_singleton] at hsum <;> omega
  have heq:(edgeBudget n - (n+3*a.count 3+4*a.count 4+k))/5=a.count 5:=by omega
  refine ⟨⟨_,_,_,k⟩,?_,he⟩
  simp only [keys,List.mem_flatMap,List.mem_range]
  refine ⟨a.count 3,by omega,a.count 4,by omega,k,by omega,?_⟩
  rw [heq,if_pos ⟨hk.imp id (fun h=>h.1),h24,hp,ht'⟩]
  exact List.mem_singleton_self _
end BHP.SmallishVerifier
end
section
namespace BHP.SmallishVerifier.Order24
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0:{ ws:List ℕ // verify 24 ⟨0,2,45,7⟩ ws=true } :=
  ⟨[317872,262859,4698726,17942606,22160459,1147565,16791114,11056215,21277837,
   1199822,22499536,5261813,15011020,3621527,3460780,1445999,10690784,11787470,
   17280610,11150020,8969230,22092342,9487751,8793507,12066214,19935530,5684417,
   4201159,24263277,5473650,18437236,17193601,2433169,5820043,7970979,11181708,
   24609333,24756331,8454445,17368677,2514373,1810934,19114484,15902247,9914581,
   15798857,24292050,9150058561,69145751442606348233668930801220010],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0:Realizes 24 (shape 24 0 2 45 7) :=
  verify_sound 24 ⟨0,2,45,7⟩ words0.val words0.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1:{ ws:List ℕ // verify 24 ⟨0,2,44,12⟩ ws=true } :=
  ⟨[272470,701575,15225574,19015918,11650519,23537322,87079,12766569,12924180,
   23714863,1629763,21142634,20260481,24545892,5965091,6588912,6006282,23315748,
   7034604,7423561,23167153,3775876,12698351,5843981,11601038,9457871,2294482,
   12045584,15316482,17844911,10958071,9145831,14690860,12849794,11803062,22168136,
   1314476,1263275,5734658,21076139,5789121,14133825,21568113,16332324,23744012,
   142576,240001901068386699,417359111580103596550523219432147078],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1:Realizes 24 (shape 24 0 2 44 12) :=
  verify_sound 24 ⟨0,2,44,12⟩ words1.val words1.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2:{ ws:List ℕ // verify 24 ⟨0,2,43,17⟩ ws=true } :=
  ⟨[347152,8747,15904836,4620620,16994927,11716040,1807618,8018002,4434470,
   22024647,7714511,12782088,9110068,13182369,22453522,19236032,23692868,22549804,
   11951733,21351602,14396099,18461956,10127827,672204,1381029,24774148,13974832,
   5349430,24820745,108238,3387927,19602598,24717992,17504551,6667694,18418741,
   21304397,2723956,24677742,22128942,2857231,20135463,1608036,3688940,1364142,
   267159242050198456339959,585702367411429816952111472085833138],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2:Realizes 24 (shape 24 0 2 43 17) :=
  verify_sound 24 ⟨0,2,43,17⟩ words2.val words2.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3:{ ws:List ℕ // verify 24 ⟨0,3,44,8⟩ ws=true } :=
  ⟨[447627,232791,107179,22518066,24576706,11056850,10687220,12894918,10673455,
   433420,13981838,9550976,9688261,6411828,19084385,20384791,13052419,22756738,
   2699817,604883,24315912,12092656,7356804,16095681,15049873,18598248,15997477,
   5327920,9059859,21569863,2654864,3786226,6348464,4268464,1366116,20231348,
   15378503,14259607,21435981,16361506,8540534,7512118,361866,21026198,22195443,
   5365216,12161442,565111561778,310768573564879161888997481584568466],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3:Realizes 24 (shape 24 0 3 44 8) :=
  verify_sound 24 ⟨0,3,44,8⟩ words3.val words3.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4:{ ws:List ℕ // verify 24 ⟨0,3,43,13⟩ ws=true } :=
  ⟨[459461,732329,54478,24694032,17971525,4278935,22514030,12823823,3818699,
   3169703,13111539,22365452,15258871,10998061,24511699,14161579,9055776,21171937,
   671820,3191976,16024759,1791274,23300787,3464524,16332913,12160431,5751028,
   6738256,2304599,11836420,15355047,19159177,23184045,625350,20418666,11942322,
   2363825,19271728,13899938,17401312,19605568,13242950,11544833,6444041,19051047,
   9517777,26821866553368168565,527832024207733036707178979140157897],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4:Realizes 24 (shape 24 0 3 43 13) :=
  verify_sound 24 ⟨0,3,43,13⟩ words4.val words4.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5:{ ws:List ℕ // verify 24 ⟨0,3,42,18⟩ ws=true } :=
  ⟨[70373,362963,144107,12950096,8639947,15106113,12898737,19252500,1652933,
   10574208,24203889,2721522,8893742,11132431,16898606,7659141,21212262,23336039,
   3824209,22774411,15732004,10059910,6825014,13782539,13680010,6333165,15807659,
   14156499,4316658,6984239,12855810,23382285,5985390,11245959,17512853,21125473,
   22103209,11064805,10780850,14929578,15974435,13878325,22286560,19287232,21302544,
   546813719504861068827633140,879450406280716348415620849665150386],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5:Realizes 24 (shape 24 0 3 42 18) :=
  verify_sound 24 ⟨0,3,42,18⟩ words5.val words5.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6:{ ws:List ℕ // verify 24 ⟨0,4,43,9⟩ ws=true } :=
  ⟨[318593,559594,679377,533874,16095308,13255369,19541505,8608303,18981952,
   1126099,9653895,16865955,14164146,240011,16258601,11083470,19443319,16331493,
   9157860,4303021,20324777,7429547,21442273,3805719,4659382,313484,22068354,
   22517803,2761390,11222452,24446208,166509,3317293,7751344,5720339,19084533,
   21181093,14785075,2545768,23115080,105742,22036804,10706611,511121,11183744,
   9912709,20038695,13950259661870,379062398116039327142470155475044426],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6:Realizes 24 (shape 24 0 4 43 9) :=
  verify_sound 24 ⟨0,4,43,9⟩ words6.val words6.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7:{ ws:List ℕ // verify 24 ⟨0,4,42,14⟩ ws=true } :=
  ⟨[40041,9803,706691,264387,18324916,1231556,1616085,10914179,9002133,
   19967248,21604535,8444275,3886272,2148791,4200148,5946886,21473004,22362326,
   15377975,11934178,17442213,626958,19109514,7997738,6733431,2109680,4751696,
   5813967,14813425,15316236,23629230,15871720,23309474,1162598,1491054,706127,
   4523401,21349064,8622481,10063214,16499082,22250050,11242664,23483808,17485202,
   6591956,671625515140881898516,983105039140865618005465014319827399],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7:Realizes 24 (shape 24 0 4 42 14) :=
  verify_sound 24 ⟨0,4,42,14⟩ words7.val words7.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0:List Key:=[⟨0,2,45,7⟩,⟨0,2,44,12⟩,⟨0,2,43,17⟩,⟨0,3,44,8⟩,⟨0,3,43,13⟩,⟨0,3,42,18⟩,⟨0,4,43,9⟩,⟨0,4,42,14⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0:∀ v∈keys0,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0,(List.forall_mem_cons.mpr ⟨case1,(List.forall_mem_cons.mpr ⟨case2,(List.forall_mem_cons.mpr ⟨case3,(List.forall_mem_cons.mpr ⟨case4,(List.forall_mem_cons.mpr ⟨case5,(List.forall_mem_cons.mpr ⟨case6,(List.forall_mem_cons.mpr ⟨case7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8:{ ws:List ℕ // verify 24 ⟨0,4,41,19⟩ ws=true } :=
  ⟨[98837,413747,722501,432706,15270281,11848166,3779724,16360785,22364353,
   14306023,16496297,17906797,14259528,3920395,4243624,23564819,22418891,23672332,
   13044427,22168791,21177416,317866,20629634,16386442,21077541,12131601,18979084,
   14898195,7816841,13348001,22599695,20995524,7700950,23419984,16159984,9969699,
   24283185,4424243,8036354,3870917,19160682,9484401,13636321,11152871,8857814,
   8172911904961850776001925356,545600951904652177775973305601907374],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8:Realizes 24 (shape 24 0 4 41 19) :=
  verify_sound 24 ⟨0,4,41,19⟩ words8.val words8.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9:{ ws:List ℕ // verify 24 ⟨0,5,44,0⟩ ws=true } :=
  ⟨[530923,230871,239924,13768,137682,19552812,23613644,2477101,6622368,
   764404,14756416,5885999,11190454,21084877,24689761,19925303,4905577,1662091,
   24225483,9901414,13770224,20625640,4737281,18956021,3710636,8729314,4470351,
   22035729,14013489,5553770,1446992,6725189,16887027,24335661,17996870,6557270,
   8801844,23072354,5911048,21434378,20352708,13088418,17967625,7351881,2668932,
   8069484,5934273,10527761,17551726,606467552279407754421509527073166762],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9:Realizes 24 (shape 24 0 5 44 0) :=
  verify_sound 24 ⟨0,5,44,0⟩ words9.val words9.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10:{ ws:List ℕ // verify 24 ⟨0,5,42,10⟩ ws=true } :=
  ⟨[444965,44307,462481,472074,637684,23496360,240271,10694386,3850662,
   4859393,15292744,11636750,18154690,24349325,17968621,4501071,5877972,2364534,
   20001327,17026420,8030724,18193833,15373380,1819922,8412368,12860599,5636790,
   16484358,6445673,1704487,309654,7520660,17151587,10164394,165584,20463268,
   22578438,4786602,3549809,11554476,19544137,12231926,16129603,8621367,13786216,
   1359171,5845038,517288361711174,797735860379566612025406920452396375],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10:Realizes 24 (shape 24 0 5 42 10) :=
  verify_sound 24 ⟨0,5,42,10⟩ words10.val words10.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11:{ ws:List ℕ // verify 24 ⟨0,5,41,15⟩ ws=true } :=
  ⟨[81632,497232,501485,350225,664930,21417283,3316097,6897205,7414368,
   22447562,13273719,15271524,5872913,23756900,4554922,4438721,3351063,20426470,
   9487012,19306626,13084931,17086579,6836943,10169546,19021495,11946261,3874389,
   16395779,24290990,17206560,9129428,4605229,1427141,14688642,8822081,21119686,
   15106380,20590763,7733833,18586798,12009549,19218659,18025204,22070341,17965415,
   21144289,12305802271747833705154,44515459022817461465718762806393103],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11:Realizes 24 (shape 24 0 5 41 15) :=
  verify_sound 24 ⟨0,5,41,15⟩ words11.val words11.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12:{ ws:List ℕ // verify 24 ⟨0,6,42,6⟩ ws=true } :=
  ⟨[401934,11432,66982,87795,697988,623976,16986423,6017607,11152999,
   8828975,14880178,6441643,16896555,3396817,23565934,18089142,476503,5317970,
   22363382,14309701,13697239,17501549,250032,18338003,6577554,8634420,23150898,
   10506860,4663335,17410132,9945216,2339852,18896439,1742038,22490703,17109100,
   16127275,20624077,7807569,24217154,6589706,11666823,15808813,15449091,23365355,
   2663560,20066848,15848868,157912241,138144807106396360093968857097852434],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12:Realizes 24 (shape 24 0 6 42 6) :=
  verify_sound 24 ⟨0,6,42,6⟩ words12.val words12.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13:{ ws:List ℕ // verify 24 ⟨0,6,41,11⟩ ws=true } :=
  ⟨[47365,612785,695332,698479,109952,674865,14266656,16964052,24362642,
   16823018,21104931,7933128,17536482,16883404,10732687,1815874,17913451,20698120,
   22610635,12686065,19289258,6796517,9970349,11600110,17504676,17841541,16470088,
   23701763,18294838,21022797,5710987,17483251,15093779,8006185,22123814,16044400,
   24197254,9119476,374214,6376545,17211527,1558731,5872002,5253266,4937152,
   1334633,24594851,8277759408842060,916748608269025241108275806682140874],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13:Realizes 24 (shape 24 0 6 41 11) :=
  verify_sound 24 ⟨0,6,41,11⟩ words13.val words13.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14:{ ws:List ℕ // verify 24 ⟨0,6,40,16⟩ ws=true } :=
  ⟨[762475,563907,166932,170089,460258,664982,7625121,14942339,18427957,
   10625381,10136166,2107684,17150419,17979117,187697,2281196,4787635,10568358,
   2765289,7940512,21552164,2458322,7683757,14932146,2740593,1625195,10768419,
   20645461,17016431,4426448,16789748,23636489,1391330,18225736,11754998,19183072,
   15252653,11147799,23548021,6787437,6570158,12768483,1678824,22395020,24132114,
   8460429,618949378686746042419853,230057408554440577135024346127974504],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14:Realizes 24 (shape 24 0 6 40 16) :=
  verify_sound 24 ⟨0,6,40,16⟩ words14.val words14.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15:{ ws:List ℕ // verify 24 ⟨0,7,41,7⟩ ws=true } :=
  ⟨[435748,412359,16427,509590,201737,76292,513047,2367221,16097427,
   9517776,3159781,13128006,21053798,21367022,15444651,10989617,19147371,9678564,
   4896321,13211191,6566563,398916,16974371,3916051,19367185,15949396,8038090,
   20462881,4306630,22562897,13147242,2119853,9550219,9099319,9834830,20655662,
   2870501,3871176,10494113,5950543,21010856,8001037,15116885,20236736,23140977,
   21398756,16166528,10095973,7054265390,44586411891691938726713604739351765],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15:Realizes 24 (shape 24 0 7 41 7) :=
  verify_sound 24 ⟨0,7,41,7⟩ words15.val words15.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1:List Key:=[⟨0,4,41,19⟩,⟨0,5,44,0⟩,⟨0,5,42,10⟩,⟨0,5,41,15⟩,⟨0,6,42,6⟩,⟨0,6,41,11⟩,⟨0,6,40,16⟩,⟨0,7,41,7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1:∀ v∈keys1,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8,(List.forall_mem_cons.mpr ⟨case9,(List.forall_mem_cons.mpr ⟨case10,(List.forall_mem_cons.mpr ⟨case11,(List.forall_mem_cons.mpr ⟨case12,(List.forall_mem_cons.mpr ⟨case13,(List.forall_mem_cons.mpr ⟨case14,(List.forall_mem_cons.mpr ⟨case15,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16:{ ws:List ℕ // verify 24 ⟨0,7,40,12⟩ ws=true } :=
  ⟨[394871,469202,370384,282310,443779,212480,495108,15048757,11092593,
   10509967,23111843,6001229,4316693,18189655,373014,11981828,13979854,21089476,
   6361513,8081423,624914,19531203,11176391,9947380,10029230,17979762,99842,
   6988427,21606577,7785969,6326501,17193518,8948151,8108168,21135629,20253065,
   1411817,20066318,5545480,7353548,22260915,1281316,3704296,9777749,5834485,
   23574026,22395990,587215509819408102,650465155683454953024865363527279052],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16:Realizes 24 (shape 24 0 7 40 12) :=
  verify_sound 24 ⟨0,7,40,12⟩ words16.val words16.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17:{ ws:List ℕ // verify 24 ⟨0,7,39,17⟩ ws=true } :=
  ⟨[435317,213443,47823,580235,368292,496948,433457,17445974,6965783,
   1606103,11706477,23115015,8427662,24527136,10169875,19582378,11212876,5835505,
   11158611,2441444,22380976,4722152,21740782,1123530,282054,12865679,8752310,
   19271208,15293100,3784234,18055846,1301924,16173104,6661267,16064128,22581637,
   7504018,23071379,3759712,2458798,12962278,9849909,2271701,16790149,16440578,
   10804324,8941913113838922055759027,755711359187861328794006110834283840],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17:Realizes 24 (shape 24 0 7 39 17) :=
  verify_sound 24 ⟨0,7,39,17⟩ words17.val words17.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18:{ ws:List ℕ // verify 24 ⟨0,8,40,8⟩ ws=true } :=
  ⟨[143082,275939,741394,688749,557163,316130,544960,700499,12229319,
   19127782,17512619,13212018,24413682,5996962,19960041,1221104,23470210,18327652,
   13687111,24549523,2759850,19215089,1742306,1616306,14090724,14754342,23238699,
   4663606,5555651,8763431,8716594,14988400,18469037,15438482,18946389,24399349,
   9056416,8855152,9980021,9818147,20027909,12046882,8609301,2807911,18228373,
   11542028,20394006,12626436,608195162599,189743356856832497565465912741904448],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18:Realizes 24 (shape 24 0 8 40 8) :=
  verify_sound 24 ⟨0,8,40,8⟩ words18.val words18.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19:{ ws:List ℕ // verify 24 ⟨0,8,39,13⟩ ws=true } :=
  ⟨[14664,37442,377442,411274,697350,133520,471188,219785,12598514,
   22630755,9683436,14170324,9901655,16374155,10638512,5688546,9126992,23377248,
   19607214,24822931,7802519,1376491,15928490,23311397,16165570,21011778,3292214,
   14327878,16035025,8520367,8951174,10782310,20093067,20481774,2802240,24192544,
   7734851,3494960,24682120,17537609,5481035,23532271,14398048,4494605,3586088,
   20269603,16400387,6507339088027463799,50003913526169082175946273626279203],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19:Realizes 24 (shape 24 0 8 39 13) :=
  verify_sound 24 ⟨0,8,39,13⟩ words19.val words19.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20:{ ws:List ℕ // verify 24 ⟨0,8,38,18⟩ ws=true } :=
  ⟨[286098,466676,595188,315011,560274,760165,13766,437270,17126902,
   10986514,19115721,5949524,22286030,13966473,1641812,6556015,2429988,21191245,
   3163278,12304008,3194119,13271369,5323027,13672849,4704627,1388560,14730985,
   12761828,12071395,23728648,13881008,23780356,2797008,3693894,6927633,23125602,
   7636354,6591596,177831,10014091,2310321,6471265,11063702,18518350,20034624,
   23708135,787051205157931266101200112,807897878641632478731153538027296010],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20:Realizes 24 (shape 24 0 8 38 18) :=
  verify_sound 24 ⟨0,8,38,18⟩ words20.val words20.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21:{ ws:List ℕ // verify 24 ⟨0,9,39,9⟩ ws=true } :=
  ⟨[638212,149858,469232,501862,478215,18730,497105,630836,38988,
   5839400,9535567,9493956,24790085,9656843,16131719,24813155,23108716,14330373,
   19443157,4632048,3835311,5646419,13107403,1510127,23530930,22289996,23387336,
   17864013,8475853,9878082,7789092,443055,5254787,9461301,699638,1694859,
   21695760,6759973,21486245,7526540,17079361,3688484,19544471,13216020,12790504,
   14397139,20480134,11083796,3697432727889,926870088822896506987634883744190882],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21:Realizes 24 (shape 24 0 9 39 9) :=
  verify_sound 24 ⟨0,9,39,9⟩ words21.val words21.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22:{ ws:List ℕ // verify 24 ⟨0,9,38,14⟩ ws=true } :=
  ⟨[402851,767681,132406,415019,382029,122468,340131,376401,148564,
   19636576,351635,22746670,8884522,9059392,6984776,4737195,11044045,7483408,
   19540449,4460130,14262674,16890280,23281952,11119669,19616198,20122932,3757600,
   11029970,8965362,21177504,469188,16309603,15220132,7393833,7060866,7810711,
   23398923,1593571,19027561,22272471,11614375,15752278,7607338,16430246,1482284,
   6013364,17193237,559876371126851929161,220864405897686206479070038810085072],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22:Realizes 24 (shape 24 0 9 38 14) :=
  verify_sound 24 ⟨0,9,38,14⟩ words22.val words22.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23:{ ws:List ℕ // verify 24 ⟨0,9,37,19⟩ ws=true } :=
  ⟨[327970,437781,562647,398056,369110,317697,410979,491621,728644,
   11699712,22263425,21206451,21432944,4855371,10895463,8994410,20119724,2243104,
   24740999,8627843,18563209,19352817,23413875,18094453,767086,14245521,10128427,
   13195271,23147969,1126893,5556437,6767331,13651080,17387725,24620674,5970666,
   22654336,4695498,22756402,9650509,22354468,5526608,10524751,3879567,17041647,
   24424645,21791289595000768764323445423,357176443589325167207360245558317263],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23:Realizes 24 (shape 24 0 9 37 19) :=
  verify_sound 24 ⟨0,9,37,19⟩ words23.val words23.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2:List Key:=[⟨0,7,40,12⟩,⟨0,7,39,17⟩,⟨0,8,40,8⟩,⟨0,8,39,13⟩,⟨0,8,38,18⟩,⟨0,9,39,9⟩,⟨0,9,38,14⟩,⟨0,9,37,19⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2:∀ v∈keys2,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16,(List.forall_mem_cons.mpr ⟨case17,(List.forall_mem_cons.mpr ⟨case18,(List.forall_mem_cons.mpr ⟨case19,(List.forall_mem_cons.mpr ⟨case20,(List.forall_mem_cons.mpr ⟨case21,(List.forall_mem_cons.mpr ⟨case22,(List.forall_mem_cons.mpr ⟨case23,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24:{ ws:List ℕ // verify 24 ⟨1,2,44,9⟩ ws=true } :=
  ⟨[13003,736769,597411,4693713,9603267,22094199,11544037,8398999,5877174,
   10977345,7061125,22196525,15925356,20186790,6556910,11013842,22483168,14861601,
   4412096,3778821,1424934,10608081,18596552,14700040,8641868,1728113,13648993,
   4243028,21049803,4732553,19354000,10072082,23141427,11158949,7670501,8011980,
   4832525,24138349,20169013,24724841,16419970,19027461,15124560,8979861,10693782,
   6600781,22357067,23860803613223,273469099639855955646150519858502966],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24:Realizes 24 (shape 24 1 2 44 9) :=
  verify_sound 24 ⟨1,2,44,9⟩ words24.val words24.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25:{ ws:List ℕ // verify 24 ⟨1,2,43,14⟩ ws=true } :=
  ⟨[9332,711949,433643,314636,18057236,18191616,19637767,14231747,23206516,
   15207913,15304258,8107308,19422705,12705381,13844179,5946983,17504290,9048530,
   18530307,8047976,9111086,3877930,11244145,18143693,4208801,24129186,18992204,
   13650565,24680737,8926929,13063755,2238641,6362644,21468167,11773059,20320746,
   12790863,17117231,21336746,19013718,5355766,1154376,16988801,6313367,14726218,
   19045033,320152252453176742319,646694633893936043233574600495710816],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25:Realizes 24 (shape 24 1 2 43 14) :=
  verify_sound 24 ⟨1,2,43,14⟩ words25.val words25.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26:{ ws:List ℕ // verify 24 ⟨1,2,42,19⟩ ws=true } :=
  ⟨[226,644329,142903,21285037,15836597,15026379,15947891,17903267,24236392,
   23207649,6403345,9450134,5819530,4272328,13193252,10134220,6827498,3496519,
   13850187,13127690,14163502,201392,20157729,2865266,11845319,22418497,21533098,
   17517731,1313387,4658179,24525517,13653329,15208929,8740020,7849262,10783233,
   17384456,16502210,5512609,774230,20471373,16947855,19941868,22752657,3422401,
   22616135948334771999206612353,921216012086284144181480033677351985],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26:Realizes 24 (shape 24 1 2 42 19) :=
  verify_sound 24 ⟨1,2,42,19⟩ words26.val words26.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27:{ ws:List ℕ // verify 24 ⟨1,3,45,0⟩ ws=true } :=
  ⟨[5235,217709,595029,56646,11944550,12825670,8562034,24261682,6750870,
   3871177,16951435,20235915,23246510,16394758,5934836,23596041,15219717,11963431,
   2694625,2504928,11080303,16341397,5639425,2576822,20185841,7973544,19976332,
   3282955,18064786,17030354,21045714,10096162,14722481,16111333,15114634,5627281,
   22272545,8522358,4761711,18099904,449616,694386,16122189,15058611,8594967,
   10764009,22742160,1593578,7421220,297524555962157631784215721418546627],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27:Realizes 24 (shape 24 1 3 45 0) :=
  verify_sound 24 ⟨1,3,45,0⟩ words27.val words27.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words28:{ ws:List ℕ // verify 24 ⟨1,3,43,10⟩ ws=true } :=
  ⟨[12644,376117,302502,53585,6979952,2338070,7976433,1688590,16862709,
   12603023,9545905,24155402,3409195,8818708,3911109,8539607,15841938,18910214,
   14818826,16063526,21541996,6653605,7820360,24612948,21126727,23289359,22589032,
   8032803,24417760,1129014,22432963,23298372,20678661,15404620,6570146,10041869,
   23770187,18102476,6867460,9455690,11081461,3778996,14392801,11227660,11966162,
   5907532,1451728,678555722396688,633488884431336134255605932533112354],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case28:Realizes 24 (shape 24 1 3 43 10) :=
  verify_sound 24 ⟨1,3,43,10⟩ words28.val words28.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words29:{ ws:List ℕ // verify 24 ⟨1,3,42,15⟩ ws=true } :=
  ⟨[15894,674853,397792,284000,13796080,1649071,13308361,24383014,670218,
   10140224,9680971,15082071,7026850,3320311,5752406,1770103,17019558,14955622,
   21337314,9524324,3464628,22579347,22057511,24303010,1350257,21496257,19243529,
   20298280,9127298,20433296,6731873,13884971,10638932,2141290,2592374,21286216,
   10168869,4570375,13779616,8433830,11763830,14223377,21180791,21475943,7691410,
   16820434,3826161860369077161136,859854037096139537117627027859908913],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case29:Realizes 24 (shape 24 1 3 42 15) :=
  verify_sound 24 ⟨1,3,42,15⟩ words29.val words29.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words30:{ ws:List ℕ // verify 24 ⟨1,4,43,6⟩ ws=true } :=
  ⟨[7511,589924,307786,7652,410663,20338032,11013519,13314736,548486,
   1121706,16332968,21485257,6407425,3886501,18173202,2772108,3410507,9813037,
   13045803,9526383,17274158,20980086,6015027,11698594,6686003,3384909,14914952,
   21089292,16963156,24433933,6633586,2626293,4446370,16987858,6872693,2727566,
   7918731,15800790,1810757,21543947,10630690,14146926,23337329,22498848,17502409,
   3441345,8639920,15241857,174817620,973559075817594176605515577705532748],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case30:Realizes 24 (shape 24 1 4 43 6) :=
  verify_sound 24 ⟨1,4,43,6⟩ words30.val words30.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words31:{ ws:List ℕ // verify 24 ⟨1,4,42,11⟩ ws=true } :=
  ⟨[24042,459300,499849,416053,663968,7918611,1200335,11634388,22517010,
   3772631,8948291,9981322,20128215,16165108,17288868,3452996,12834926,7352036,
   3712080,6592113,16948481,23536689,7771339,5813356,23401936,13130991,22207873,
   3493589,11717128,14011426,20372041,19125687,2262602,17008845,21543122,16318678,
   493846,14757268,167568,10771502,23446852,22490154,20602536,12068873,14296302,
   400034,18429068,22613660559445185,441576048697547374431025919575840262],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31:Realizes 24 (shape 24 1 4 42 11) :=
  verify_sound 24 ⟨1,4,42,11⟩ words31.val words31.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3:List Key:=[⟨1,2,44,9⟩,⟨1,2,43,14⟩,⟨1,2,42,19⟩,⟨1,3,45,0⟩,⟨1,3,43,10⟩,⟨1,3,42,15⟩,⟨1,4,43,6⟩,⟨1,4,42,11⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3:∀ v∈keys3,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24,(List.forall_mem_cons.mpr ⟨case25,(List.forall_mem_cons.mpr ⟨case26,(List.forall_mem_cons.mpr ⟨case27,(List.forall_mem_cons.mpr ⟨case28,(List.forall_mem_cons.mpr ⟨case29,(List.forall_mem_cons.mpr ⟨case30,(List.forall_mem_cons.mpr ⟨case31,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words32:{ ws:List ℕ // verify 24 ⟨1,4,41,16⟩ ws=true } :=
  ⟨[7752,174338,668178,501993,603430,2592494,3736768,12755682,4232913,
   4807891,10166379,2393837,21452817,759401,18460166,4630935,8015235,18092142,
   14287247,6568620,7716112,2441940,5541390,6633517,6763094,23691403,22783377,
   14265003,23495020,12000648,11587234,24781967,1168625,12200517,19446837,9045525,
   17403092,17929901,16451600,7851469,9900369,16948292,23103684,11228640,24748039,
   17990210,443327260947378010138278,151192901564000497565424375849635062],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case32:Realizes 24 (shape 24 1 4 41 16) :=
  verify_sound 24 ⟨1,4,41,16⟩ words32.val words32.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words33:{ ws:List ℕ // verify 24 ⟨1,5,42,7⟩ ws=true } :=
  ⟨[13035,85716,442497,216172,212272,499276,15860261,11064492,23085676,
   19054671,18961550,24200768,12731816,7620301,20064942,14386442,10557799,19141033,
   12098656,8037730,8860832,514183,22648054,5910978,21305042,1680390,10112258,
   5463491,14985712,1655118,14261696,10488513,9687462,17928774,17471958,18594921,
   1581428,22385964,12633696,24268906,22532850,23387816,19221859,11671664,23286219,
   9061091,1740203,1557895,1265909154,889925566557353398156386115182347904],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case33:Realizes 24 (shape 24 1 5 42 7) :=
  verify_sound 24 ⟨1,5,42,7⟩ words33.val words33.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words34:{ ws:List ℕ // verify 24 ⟨1,5,41,12⟩ ws=true } :=
  ⟨[15477,85360,174610,663209,760532,400430,11589775,3713335,8784074,
   9867505,8964291,4741811,20253228,19243431,16953492,22162056,20448361,7653858,
   24360978,2862260,5456175,20187267,12957237,7459424,263782,15044642,16358561,
   5549079,13837458,13818228,23148202,24585616,14397558,9503041,18044481,10598988,
   7608726,15241973,24753610,22041072,1490487,5707829,2708011,21183500,5256707,
   23085512,8572623,108709200257170667,808215220375041587046015272906033329],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case34:Realizes 24 (shape 24 1 5 41 12) :=
  verify_sound 24 ⟨1,5,41,12⟩ words34.val words34.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words35:{ ws:List ℕ // verify 24 ⟨1,5,40,17⟩ ws=true } :=
  ⟨[12904,611828,120081,42534,87784,346478,3559432,13142038,10673199,
   24715470,4507763,5520589,504003,11589132,7755080,13910255,21092934,22196374,
   6997584,15097171,7908874,23146822,16853556,20448837,24266224,7659149,18472438,
   3277227,23453221,1322212,14746957,13708964,201840,14986888,6927479,1227859,
   21046983,21706035,3623329,17881536,7934478,20288519,10802628,17072758,16089481,
   5474452,4028516921689763961968783,924405293203914660945994616841264138],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case35:Realizes 24 (shape 24 1 5 40 17) :=
  verify_sound 24 ⟨1,5,40,17⟩ words35.val words35.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words36:{ ws:List ℕ // verify 24 ⟨1,6,41,8⟩ ws=true } :=
  ⟨[21039,213004,199300,43698,248212,577029,116022,9092710,10888397,
   4311115,21171595,17203657,298498,24519182,1547881,3789056,20187813,8527247,
   4950578,5724370,5494228,11705009,10738978,8755525,15113220,166517,24783378,
   24155560,494967,6751863,18583168,2600620,9683690,19151414,2540782,16832204,
   17151638,12626963,5355855,17468468,18223816,7448705,4261073,15316274,5977591,
   23415143,23564587,19375789,285639020961,708345695633887297315742740675767914],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case36:Realizes 24 (shape 24 1 6 41 8) :=
  verify_sound 24 ⟨1,6,41,8⟩ words36.val words36.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words37:{ ws:List ℕ // verify 24 ⟨1,6,40,13⟩ ws=true } :=
  ⟨[15946,315653,658668,572928,4852,380998,527700,20436721,8042127,
   20220396,4457839,12100182,9483460,4756853,6576142,9637005,12065955,2439424,
   2561512,633991,15767174,2797889,15738317,19549904,13637239,24187282,13716746,
   7659021,20070709,8629719,3463822,14927489,23218481,2630027,2499909,3164375,
   3544595,23485805,18044493,18910629,1594486,24366282,6477142,4671713,6304289,
   8082442,11057552,25455596725397456623,750596374391512973065298407816824497],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case37:Realizes 24 (shape 24 1 6 40 13) :=
  verify_sound 24 ⟨1,6,40,13⟩ words37.val words37.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words38:{ ws:List ℕ // verify 24 ⟨1,6,39,18⟩ ws=true } :=
  ⟨[19783,463490,396936,332183,153826,644417,721250,6465251,14867508,
   8566310,3721929,14716136,22204708,12621287,171312,1551782,17400366,20071790,
   23545962,1191184,14391630,15454790,14263504,12288500,3150568,3284011,22075906,
   14688693,18002242,18948715,11030921,595017,22551558,19018864,18921095,2608838,
   9803087,23772712,22137920,18069068,8903306,19574871,13223663,10143437,17273035,
   17184869,452592095528427307446589159,44681027000454721455701935149154641],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case38:Realizes 24 (shape 24 1 6 39 18) :=
  verify_sound 24 ⟨1,6,39,18⟩ words38.val words38.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words39:{ ws:List ℕ // verify 24 ⟨1,7,40,9⟩ ws=true } :=
  ⟨[20961,366704,334536,122149,295370,697582,37302,375318,23728876,
   17544233,1379057,5855850,18909579,22300812,13836325,5258581,3555668,20589711,
   16027090,17400181,11043527,3586355,24781153,22517472,10886756,21279985,20324770,
   7493922,14761233,6771204,24383563,14958807,341606,13080622,18341106,2828392,
   5324839,16779909,22250050,4308689,4658901,20489815,11835971,18520453,11780527,
   8007683,22457953,19285109,5722425917715,5572636235256862796535052264086157],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case39:Realizes 24 (shape 24 1 7 40 9) :=
  verify_sound 24 ⟨1,7,40,9⟩ words39.val words39.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys4:List Key:=[⟨1,4,41,16⟩,⟨1,5,42,7⟩,⟨1,5,41,12⟩,⟨1,5,40,17⟩,⟨1,6,41,8⟩,⟨1,6,40,13⟩,⟨1,6,39,18⟩,⟨1,7,40,9⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group4:∀ v∈keys4,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case32,(List.forall_mem_cons.mpr ⟨case33,(List.forall_mem_cons.mpr ⟨case34,(List.forall_mem_cons.mpr ⟨case35,(List.forall_mem_cons.mpr ⟨case36,(List.forall_mem_cons.mpr ⟨case37,(List.forall_mem_cons.mpr ⟨case38,(List.forall_mem_cons.mpr ⟨case39,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words40:{ ws:List ℕ // verify 24 ⟨1,7,39,14⟩ ws=true } :=
  ⟨[20588,605552,285354,590978,115925,428054,262385,774602,1326211,
   17832534,16029237,14139795,8796363,2622901,19150359,9451639,18317641,22186728,
   1714310,7783874,16984694,3868112,2141640,22780083,700915,20587905,15375863,
   21530919,13748398,2480339,16928936,7683734,7869452,1282767,5966156,7450007,
   4794060,11029605,4492563,21350125,11835826,4568401,19108906,20983472,3350656,
   24262899,19432757,687370987373877120302,552331306916565876234232580861036196],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case40:Realizes 24 (shape 24 1 7 39 14) :=
  verify_sound 24 ⟨1,7,39,14⟩ words40.val words40.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words41:{ ws:List ℕ // verify 24 ⟨1,7,38,19⟩ ws=true } :=
  ⟨[9239,298658,72974,247205,284259,702831,49423,39363,7835756,
   23371093,12846798,9784756,8979042,9482837,12933679,5260880,2495936,4644297,
   24657077,8609014,1677685,18595243,9801427,18172652,20107659,4726411,15281159,
   12737001,13960738,21028168,11616918,6361773,10589924,15795366,15122628,20697422,
   3679828,18025971,19006146,18012579,11029888,8815236,24485480,19071510,11574853,
   22592134,8803964803663122770069500437,872456808478909227165188827487967948],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case41:Realizes 24 (shape 24 1 7 38 19) :=
  verify_sound 24 ⟨1,7,38,19⟩ words41.val words41.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words42:{ ws:List ℕ // verify 24 ⟨1,8,41,0⟩ ws=true } :=
  ⟨[21545,656774,548522,755411,629475,297427,210574,614020,604453,
   5971379,22451440,18449643,11556972,17928802,12011173,12268082,10490248,6304233,
   11747733,8900961,3689166,7735799,4719241,4689064,9811527,18099309,18499786,
   20285488,16264330,20325952,18076367,22093839,758833,6871460,1187314,10926230,
   5748010,7618722,24581772,13041898,3185312,11078932,20421333,24203785,7972981,
   9112078,298181,24397898,24678477,22480296,718748264192610799197179543443655045],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case42:Realizes 24 (shape 24 1 8 41 0) :=
  verify_sound 24 ⟨1,8,41,0⟩ words42.val words42.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words43:{ ws:List ℕ // verify 24 ⟨1,8,39,10⟩ ws=true } :=
  ⟨[16629,186935,89316,689233,502515,79379,563523,262356,414416,
   11944975,5636715,18204708,9616770,14238351,3788946,20219148,11573783,23435690,
   14694001,5329640,22745362,17286314,18274753,2472170,2366575,8838282,24336501,
   16040407,18109511,1396165,7657523,5345778,15958113,4666677,11799748,6586956,
   3672084,19631498,7385810,10100067,9033206,5454215,6901939,529828,22042702,
   14013780,24520032,21440081,150991998202928,13682666077697409880184530945585829],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case43:Realizes 24 (shape 24 1 8 39 10) :=
  verify_sound 24 ⟨1,8,39,10⟩ words43.val words43.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words44:{ ws:List ℕ // verify 24 ⟨1,8,38,15⟩ ws=true } :=
  ⟨[420,399695,431696,217794,547883,109844,87794,153006,330197,
   17292898,21154858,24682572,20208081,3883328,1593423,3421257,15840885,18199862,
   10066484,18000487,17466958,5521414,6010977,9084486,10137280,23233074,12697769,
   13114710,4500194,7525399,12013957,16330793,14982291,18157167,2138119,11754759,
   12190927,3387940,18126977,8009423,17400169,24562308,15021544,23278817,19575232,
   3740023,8989060,16753739295880576085061,583384294895063130593795177937784519],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case44:Realizes 24 (shape 24 1 8 38 15) :=
  verify_sound 24 ⟨1,8,38,15⟩ words44.val words44.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words45:{ ws:List ℕ // verify 24 ⟨1,9,39,6⟩ ws=true } :=
  ⟨[21015,721122,153827,145933,121285,691405,498989,35559,633380,
   703566,8833075,3152362,22791436,10963063,20686412,4489826,2793706,75311,
   21042475,24563346,1156817,11192836,23713325,18230695,6925473,16482945,16994464,
   19600903,14965933,21081828,14985382,14698711,21534090,8899812,374892,2697425,
   21278760,15351297,4604614,8467498,12665454,11752484,8051179,17836747,8750374,
   8984240,13745556,18458115,13312167,716782720,317624728257901223186518009040751150],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case45:Realizes 24 (shape 24 1 9 39 6) :=
  verify_sound 24 ⟨1,9,39,6⟩ words45.val words45.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words46:{ ws:List ℕ // verify 24 ⟨1,9,38,11⟩ ws=true } :=
  ⟨[3429,273442,529107,656855,537190,229841,112114,208489,729513,
   235021,22109590,22624599,10129028,21412017,22186113,2476271,3409446,14404224,
   9845347,21181000,525508,12769354,269423,1287343,20191653,21510415,6628928,
   9093706,16062193,9964064,23436909,16109734,3560599,12002861,22352241,14829173,
   19944674,16460012,21692755,7997828,10584449,10912880,9814295,1651859,19021478,
   7060770,19612933,23535329,15833370653214100,319587516941975805869831263110286832],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case46:Realizes 24 (shape 24 1 9 38 11) :=
  verify_sound 24 ⟨1,9,38,11⟩ words46.val words46.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words47:{ ws:List ℕ // verify 24 ⟨1,9,37,16⟩ ws=true } :=
  ⟨[12648,48325,328177,601809,279858,701740,510405,329960,577739,
   264557,4706640,17831253,3513393,2823790,10588398,20647552,12225140,18078341,
   22544613,21443664,23123401,17404108,3842098,5347944,24360594,22617376,12763379,
   14133286,14834103,427531,6872425,19968333,11996687,17373257,4197762,407766,
   14234148,15840439,23616526,9128015,10193459,7749226,21250497,1134729,24256609,
   24761642,22780228,770581829998514139536503,682196657572009127104012874739255302],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case47:Realizes 24 (shape 24 1 9 37 16) :=
  verify_sound 24 ⟨1,9,37,16⟩ words47.val words47.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys5:List Key:=[⟨1,7,39,14⟩,⟨1,7,38,19⟩,⟨1,8,41,0⟩,⟨1,8,39,10⟩,⟨1,8,38,15⟩,⟨1,9,39,6⟩,⟨1,9,38,11⟩,⟨1,9,37,16⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group5:∀ v∈keys5,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case40,(List.forall_mem_cons.mpr ⟨case41,(List.forall_mem_cons.mpr ⟨case42,(List.forall_mem_cons.mpr ⟨case43,(List.forall_mem_cons.mpr ⟨case44,(List.forall_mem_cons.mpr ⟨case45,(List.forall_mem_cons.mpr ⟨case46,(List.forall_mem_cons.mpr ⟨case47,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words48:{ ws:List ℕ // verify 24 ⟨2,2,44,6⟩ ws=true } :=
  ⟨[1680,18667,21187,150918,15312616,8766960,5329173,16864614,21151971,
   19937514,22653991,17877703,20110407,5592785,13746890,315532,15433957,6567287,
   24549459,23443759,15028774,21177774,1820229,9783559,20493000,1692002,11930192,
   15383569,4260195,3347817,22217229,13713127,19640975,5652800,15915046,13772499,
   3318824,12828259,23142726,17958378,4740202,14210644,14131350,13182504,10566167,
   10126796,692813,4951616,472953316,605170703360770490584934415691063318],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case48:Realizes 24 (shape 24 2 2 44 6) :=
  verify_sound 24 ⟨2,2,44,6⟩ words48.val words48.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words49:{ ws:List ℕ // verify 24 ⟨2,2,43,11⟩ ws=true } :=
  ⟨[19719,9312,379368,572493,12622245,1497175,7053365,9519468,17177781,
   5708384,17273271,9054757,14982152,13313382,5347594,18423430,13284674,2146740,
   23256529,21288385,4439089,3758314,10040592,9475274,3376720,21530981,4675861,
   12682963,17433127,23728640,8031851,437738,6902249,7023266,708110,2240142,
   5878895,21728819,24258603,20231626,15292099,769220,513580,8792818,15043731,
   4458514,18947820,26506700082262515,678331347830921530577902326448303110],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case49:Realizes 24 (shape 24 2 2 43 11) :=
  verify_sound 24 ⟨2,2,43,11⟩ words49.val words49.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words50:{ ws:List ℕ // verify 24 ⟨2,2,42,16⟩ ws=true } :=
  ⟨[709,22850,427281,527015,18983414,23527907,12264006,18580724,13946995,
   525395,10497491,21506178,12817481,14746004,23380420,23268784,22547473,6574417,
   1751346,7703958,8571628,1530900,4798569,24327891,6958352,12766753,6983950,
   14342690,22136399,16047425,5580017,24387147,17142419,216452,8825056,11851027,
   12932114,4625443,13994484,22430181,5999188,18328612,16498854,3423479,6438505,
   15113292,512752673371674381790903,425857572383202683951326971292724782],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case50:Realizes 24 (shape 24 2 2 42 16) :=
  verify_sound 24 ⟨2,2,42,16⟩ words50.val words50.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words51:{ ws:List ℕ // verify 24 ⟨2,3,43,7⟩ ws=true } :=
  ⟨[20783,12545,636962,658163,498979,4479210,6829522,19219940,22284513,
   20234412,22217262,19410605,6701133,23649475,611052,7487508,7756448,9603530,
   5670419,22152298,11109922,5489931,16106807,23409798,5360849,18994732,383118,
   11685289,22192871,1661574,13064725,24825106,21087813,7623107,24229412,24461547,
   11618598,15060677,9902562,1412233,23577325,272869,15731378,8815215,12931119,
   24282816,13875732,21344324,6714434570,957092923653259455259237178555875598],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case51:Realizes 24 (shape 24 2 3 43 7) :=
  verify_sound 24 ⟨2,3,43,7⟩ words51.val words51.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words52:{ ws:List ℕ // verify 24 ⟨2,3,42,12⟩ ws=true } :=
  ⟨[1219,23696,477901,315954,729440,4924850,6431372,132429,8891447,
   22284721,19081858,3577288,3622026,24778446,8801345,8736397,20613126,15732370,
   1231534,5353962,2657967,11083984,14388452,9455201,14750740,21693926,6724949,
   15900329,19647619,7348841,15096307,539788,18568587,18124874,6003765,12071150,
   12162359,12272227,12889265,9982310,24135919,2623031,5638384,18045039,7976456,
   11209006,12141229,23796992199449806,256066994165367674141029638257497442],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case52:Realizes 24 (shape 24 2 3 42 12) :=
  verify_sound 24 ⟨2,3,42,12⟩ words52.val words52.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words53:{ ws:List ℕ // verify 24 ⟨2,3,41,17⟩ ws=true } :=
  ⟨[7639,2244,513104,538322,305842,1529383,19631822,19015744,24195429,
   16112914,15805652,24610100,22027536,10915301,12815041,3422580,12265717,9652403,
   13356490,9967717,16136211,5293159,345733,4964392,6554017,14233815,21249230,
   12142061,2658957,18002208,7870163,23593612,14275781,9127221,4302183,13905422,
   3152427,4628097,3491923,14827209,11129409,10767760,20503556,24414389,22747745,
   3189900,4236752819044671493283918,348740276252307622267892664635934149],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case53:Realizes 24 (shape 24 2 3 41 17) :=
  verify_sound 24 ⟨2,3,41,17⟩ words53.val words53.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words54:{ ws:List ℕ // verify 24 ⟨2,4,42,8⟩ ws=true } :=
  ⟨[15085,20808,764328,376932,219505,199218,24222379,16387778,183496,
   24131283,12715363,22076947,591267,10698146,17211030,16076321,16424995,24434191,
   4831921,22428970,23529482,1258791,6432407,4458798,3621170,12208366,14961729,
   16458759,3426801,3847785,1348684,10667716,3311251,502996,15026708,8761519,
   23086725,8069687,19649604,13114516,19045934,13810066,8629260,2855339,12785001,
   10734993,6821536,1671312,86248213159,528529805031270073172998891931478119],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case54:Realizes 24 (shape 24 2 4 42 8) :=
  verify_sound 24 ⟨2,4,42,8⟩ words54.val words54.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words55:{ ws:List ℕ // verify 24 ⟨2,4,41,13⟩ ws=true } :=
  ⟨[17907,6603,268707,448708,543110,142615,23482090,3199155,10914483,
   4592723,2840306,16893996,13897739,23568432,22200035,22331624,10656292,20591335,
   18189461,2505409,2575407,16931074,17153461,7819844,7635025,346387,19062422,
   16950664,1609095,5286289,178743,9649687,10076594,3461194,11851794,16143826,
   9899181,14295584,15125857,10796040,22027681,18175348,23174315,7412047,7724490,
   3342868,7046292,508987630233540084,318780442937993690346551556597825876],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case55:Realizes 24 (shape 24 2 4 41 13) :=
  verify_sound 24 ⟨2,4,41,13⟩ words55.val words55.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys6:List Key:=[⟨2,2,44,6⟩,⟨2,2,43,11⟩,⟨2,2,42,16⟩,⟨2,3,43,7⟩,⟨2,3,42,12⟩,⟨2,3,41,17⟩,⟨2,4,42,8⟩,⟨2,4,41,13⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group6:∀ v∈keys6,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case48,(List.forall_mem_cons.mpr ⟨case49,(List.forall_mem_cons.mpr ⟨case50,(List.forall_mem_cons.mpr ⟨case51,(List.forall_mem_cons.mpr ⟨case52,(List.forall_mem_cons.mpr ⟨case53,(List.forall_mem_cons.mpr ⟨case54,(List.forall_mem_cons.mpr ⟨case55,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words56:{ ws:List ℕ // verify 24 ⟨2,4,40,18⟩ ws=true } :=
  ⟨[14892,1480,299659,249960,23150,49740,24220007,22654702,3198602,
   21058573,23412336,11619590,17256495,4829549,23301297,22137072,13926534,16158069,
   14990413,4469239,21185551,5612118,15280519,14257168,2429381,7641602,12729520,
   18321101,22236904,24513217,10801424,23724204,19309090,21570673,759850,23430724,
   2861281,22361271,24417936,17138281,16013766,7473457,6886656,22587559,3560614,
   4770465,823738988351632286098599414,93875480246017862792546389429731438],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case56:Realizes 24 (shape 24 2 4 40 18) :=
  verify_sound 24 ⟨2,4,40,18⟩ words56.val words56.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words57:{ ws:List ℕ // verify 24 ⟨2,5,41,9⟩ ws=true } :=
  ⟨[17812,3276,655664,540327,115879,504517,108779,6435857,18909440,
   13676211,11537064,11710692,3820008,6012018,4463022,21420550,21702099,6600202,
   20260232,10125492,18598312,11932290,23647570,1815625,16942798,10914856,153007,
   16300775,14918155,4523663,1197363,23345487,12094071,19082673,10558508,10658548,
   20340228,14760998,3165397,19124684,4798582,24205632,2237810,16848545,9540823,
   6802656,20487883,22556686,24935624418483,277808920905526644531570847114679682],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case57:Realizes 24 (shape 24 2 5 41 9) :=
  verify_sound 24 ⟨2,5,41,9⟩ words57.val words57.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words58:{ ws:List ℕ // verify 24 ⟨2,5,40,14⟩ ws=true } :=
  ⟨[10851,3665,71275,692883,673975,144041,272908,15958765,11551433,
   11259175,4269451,4200947,18208487,18339916,13174410,9932993,8556162,1615022,
   9113099,3583628,11080224,15239219,22499504,23110117,1225421,3166443,16122530,
   14898279,21503665,8603363,4656176,7757174,5476768,16986578,4539671,2708749,
   19157293,23669813,20165954,9645536,9976562,17287373,14260549,20455574,18448854,
   21464806,23071178,370349519359173174383,523449148867686690187141075400068225],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case58:Realizes 24 (shape 24 2 5 40 14) :=
  verify_sound 24 ⟨2,5,40,14⟩ words58.val words58.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words59:{ ws:List ℕ // verify 24 ⟨2,5,39,19⟩ ws=true } :=
  ⟨[7339,2561,462405,40618,533870,762888,512324,1650980,6376560,
   3900036,22175049,12294420,17194420,12732837,21201079,15970913,17937089,22630801,
   16950831,17904311,19081931,13047978,3514529,23199847,17504267,6345165,17993124,
   21695219,20166929,14994692,22203840,20289839,22061451,23691598,2702663,22525486,
   15800003,22454594,18064064,16919978,16007782,9542326,21547266,9516050,7953933,
   24577423,24900975395010586555673424937,102008529745687930388028644075550308],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case59:Realizes 24 (shape 24 2 5 39 19) :=
  verify_sound 24 ⟨2,5,39,19⟩ words59.val words59.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words60:{ ws:List ℕ // verify 24 ⟨2,6,42,0⟩ ws=true } :=
  ⟨[16533,1508,426130,498345,704081,435203,312326,75155,7903306,
   12758723,16944435,22483595,8498791,11159665,24653045,12026094,6445377,13720875,
   6959659,17052105,13847050,394312,696784,5751208,7455369,19174478,21475459,
   15977171,1680103,23595144,14881811,24750755,24529222,21536813,16291415,4534989,
   21730734,14698577,20994227,24453476,11621953,16996641,10663971,2107894,8081484,
   6569075,17964467,23551025,5492789,24490669,356119480510897065804911733961852084],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case60:Realizes 24 (shape 24 2 6 42 0) :=
  verify_sound 24 ⟨2,6,42,0⟩ words60.val words60.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words61:{ ws:List ℕ // verify 24 ⟨2,6,40,10⟩ ws=true } :=
  ⟨[1603,7479,459122,166414,515219,561673,13416,217193,22095973,
   23319120,24292417,9576005,6883949,15026676,3148531,8916211,6445664,22520257,
   18323083,7620226,12032086,7910125,21610816,4708513,16122538,22166123,4531875,
   2534089,13262032,7013768,1629542,733511,22415506,21277814,11048147,13059267,
   22266294,16819671,18267442,21307533,19971081,20334609,5577392,13916619,12734731,
   14094066,1480071,775429,621713142678786,391596492335887266879769605124995276],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case61:Realizes 24 (shape 24 2 6 40 10) :=
  verify_sound 24 ⟨2,6,40,10⟩ words61.val words61.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words62:{ ws:List ℕ // verify 24 ⟨2,6,39,15⟩ ws=true } :=
  ⟨[15078,18497,467350,398371,560329,87078,278161,704100,13679857,
   1783402,21305601,3513604,3691943,19935543,12174502,13187361,7667990,13243460,
   11225093,18191969,21504678,2100684,17211979,6838417,2481257,19568132,23256755,
   375319,9608941,2441719,12816401,13654699,1298788,3654994,2379055,13280390,
   24696266,8765123,10603919,23727526,2641364,22268416,315822,14832353,10050698,
   19433893,20134919,16035132215573688334511,56333448267730163285045804084700400],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case62:Realizes 24 (shape 24 2 6 39 15) :=
  verify_sound 24 ⟨2,6,39,15⟩ words62.val words62.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words63:{ ws:List ℕ // verify 24 ⟨2,7,40,6⟩ ws=true } :=
  ⟨[15408,8682,313346,266640,217442,344227,760235,567682,576902,
   21117160,15044301,2606196,18004011,16419078,6422853,1162596,5839187,18920462,
   24597699,10076234,22389458,21594326,17833463,22775025,3681685,5688555,19440052,
   14320945,10633409,3540238,9817776,21530231,9449972,21322286,23219401,7887020,
   23154124,7410358,21496487,7775716,15894144,10915095,10204740,3747539,772488,
   5323061,10720530,17219278,4292791,253844873,722547258513270646999230521005869476],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case63:Realizes 24 (shape 24 2 7 40 6) :=
  verify_sound 24 ⟨2,7,40,6⟩ words63.val words63.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys7:List Key:=[⟨2,4,40,18⟩,⟨2,5,41,9⟩,⟨2,5,40,14⟩,⟨2,5,39,19⟩,⟨2,6,42,0⟩,⟨2,6,40,10⟩,⟨2,6,39,15⟩,⟨2,7,40,6⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group7:∀ v∈keys7,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case56,(List.forall_mem_cons.mpr ⟨case57,(List.forall_mem_cons.mpr ⟨case58,(List.forall_mem_cons.mpr ⟨case59,(List.forall_mem_cons.mpr ⟨case60,(List.forall_mem_cons.mpr ⟨case61,(List.forall_mem_cons.mpr ⟨case62,(List.forall_mem_cons.mpr ⟨case63,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words64:{ ws:List ℕ // verify 24 ⟨2,7,39,11⟩ ws=true } :=
  ⟨[12008,12930,166386,723499,285255,4354,231620,565450,537635,
   9088048,7349873,4920721,9514423,380246,5463433,2148644,19434644,13866485,
   14296738,6891574,17174163,11157956,23476559,14238414,2708599,22592806,22560135,
   11255040,6857835,624006,692592,21026120,17095303,20031734,6015123,18271988,
   13763823,5355600,12846549,5610952,11016229,14892683,13737574,15785427,9777739,
   431572,3884192,22654999,3673793213119506,605251280072242603358455267557934624],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case64:Realizes 24 (shape 24 2 7 39 11) :=
  verify_sound 24 ⟨2,7,39,11⟩ words64.val words64.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words65:{ ws:List ℕ // verify 24 ⟨2,7,38,16⟩ ws=true } :=
  ⟨[6282,19470,82601,580261,199856,467683,688456,17764,394480,
   8993484,6861875,15082855,9621005,11623566,4838633,6990959,3195187,19537283,
   23561421,2103697,3491284,12125350,12667588,665123,7527031,9449793,2141941,
   8749797,23417992,19184909,7064104,7605935,21235138,22627009,12073381,20583746,
   4248048,14265994,14403175,13288947,8916192,5843694,19283015,2543830,24613428,
   23374315,594351,386204961862522417653488,312906096024893439372064148391404662],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case65:Realizes 24 (shape 24 2 7 38 16) :=
  verify_sound 24 ⟨2,7,38,16⟩ words65.val words65.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words66:{ ws:List ℕ // verify 24 ⟨2,8,39,7⟩ ws=true } :=
  ⟨[1521,22703,363145,9732,566891,83268,416166,230505,360517,
   509992,2364719,15259010,8767699,22282989,14959859,22325879,7691344,11643600,
   20593910,6306199,20460996,9112778,6834436,12630120,22234852,2141897,17063028,
   10050182,5591415,15008279,13802953,410772,19217413,14207105,22549974,1268275,
   22656224,3164911,3544721,12951284,4916387,13900882,1356272,13737642,1711701,
   15927716,10897520,11999413,12045700,21911669422,379337488091986468007002669555198007],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case66:Realizes 24 (shape 24 2 8 39 7) :=
  verify_sound 24 ⟨2,8,39,7⟩ words66.val words66.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words67:{ ws:List ℕ // verify 24 ⟨2,8,38,12⟩ ws=true } :=
  ⟨[16819,6403,147759,286004,655526,772098,83561,564803,79336,
   729414,1558935,13095138,13940913,24358352,17022145,15292899,18556586,198699,
   154124,10566322,18420964,22384332,18034191,15011336,5755990,13875203,13684426,
   13064868,20160933,5283156,21349668,5538507,2473296,21575345,4281025,15745719,
   21421523,19931714,7055507,11679784,24490211,238645,10044035,12687016,24686644,
   9023813,19019206,22220915,15045413654800433,103331299664698228631398090935802373],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case67:Realizes 24 (shape 24 2 8 38 12) :=
  verify_sound 24 ⟨2,8,38,12⟩ words67.val words67.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words68:{ ws:List ℕ // verify 24 ⟨2,8,37,17⟩ ws=true } :=
  ⟨[7466,15507,134448,308726,215095,692300,416358,306897,478951,
   599126,7019524,3824978,19012881,24304082,2624518,20258933,467092,1498598,
   5279174,24808011,21214667,4770988,15837618,8562731,23337493,5251728,18522727,
   16276937,11613379,13151754,10949713,3396627,6990315,1540452,9491941,22463534,
   12158023,2606260,17019149,5849709,13173460,3871180,13083137,13648340,18490775,
   1313108,24418848,23746684001642869275635369,415754431477955519619136716602064518],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case68:Realizes 24 (shape 24 2 8 37 17) :=
  verify_sound 24 ⟨2,8,37,17⟩ words68.val words68.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words69:{ ws:List ℕ // verify 24 ⟨2,9,38,8⟩ ws=true } :=
  ⟨[1362,8194,274094,564301,504119,211268,75316,164429,238208,
   334336,308427,19123881,4562321,12695604,23238756,23274051,24297607,21104975,
   14165134,22414690,15909991,10100394,5901351,14373331,639214,20097539,17838158,
   24467724,13209861,19443406,24163339,14982583,17151093,9487846,22152273,2590386,
   5939691,3169546,19978767,7047796,18174472,19005750,18035287,6938130,3421847,
   4599375,16451797,23770451,10071493,551000965836,49354357415705736426444527052211816],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case69:Realizes 24 (shape 24 2 9 38 8) :=
  verify_sound 24 ⟨2,9,38,8⟩ words69.val words69.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words70:{ ws:List ℕ // verify 24 ⟨2,9,37,13⟩ ws=true } :=
  ⟨[3232,4495,133675,565934,364226,350370,594153,634894,276663,
   701778,499401,8408308,16781346,13674615,20238854,6799607,5915977,14897783,
   5612565,8924900,23725618,10988936,17476050,10685925,13828841,23283983,1528182,
   14201064,9114150,18076809,5291762,19300431,9524321,2306388,22754451,14978582,
   20094024,13879694,17223205,22222217,15041156,8437891,593551,11029543,17943925,
   20001514,1422423,16158101,20451491528866995222,818299407557535802916948454026838575],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case70:Realizes 24 (shape 24 2 9 37 13) :=
  verify_sound 24 ⟨2,9,37,13⟩ words70.val words70.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words71:{ ws:List ℕ // verify 24 ⟨2,9,36,18⟩ ws=true } :=
  ⟨[14645,10917,245250,575891,384435,528653,732371,172623,401527,
   315823,44499,13241038,24795685,17532457,18323466,563310,2231648,12208808,
   8884270,11248172,5622004,21530664,10804430,1561746,13650033,23398791,21317840,
   5678128,22036935,5557575,18959461,11944649,7868104,14110773,3479975,24621218,
   3853321,7363721,24760462,397526,22387857,11613508,8392070,494629,2807846,
   14866914,20067920,603568636715690021078050004,277004633094829256246296710034988645],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case71:Realizes 24 (shape 24 2 9 36 18) :=
  verify_sound 24 ⟨2,9,36,18⟩ words71.val words71.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys8:List Key:=[⟨2,7,39,11⟩,⟨2,7,38,16⟩,⟨2,8,39,7⟩,⟨2,8,38,12⟩,⟨2,8,37,17⟩,⟨2,9,38,8⟩,⟨2,9,37,13⟩,⟨2,9,36,18⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group8:∀ v∈keys8,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case64,(List.forall_mem_cons.mpr ⟨case65,(List.forall_mem_cons.mpr ⟨case66,(List.forall_mem_cons.mpr ⟨case67,(List.forall_mem_cons.mpr ⟨case68,(List.forall_mem_cons.mpr ⟨case69,(List.forall_mem_cons.mpr ⟨case70,(List.forall_mem_cons.mpr ⟨case71,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words72:{ ws:List ℕ // verify 24 ⟨3,2,43,8⟩ ws=true } :=
  ⟨[9396,2408,7444,500778,612810,20298026,2276064,19370029,17182447,
   12910710,22791283,2528801,16886318,8106037,9878134,19019797,21465219,20337192,
   5838919,10771975,22317612,21027954,13849751,10193479,24792581,18546823,660073,
   378477,175696,4524747,21354006,6914647,12784914,1159251,22194830,11018342,
   514257,3655341,23772580,12826816,8586412,16102643,4765190,3325163,3842185,
   1516231,9964166,23409921,517018536396,269026162540047327257600849033611307],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case72:Realizes 24 (shape 24 3 2 43 8) :=
  verify_sound 24 ⟨3,2,43,8⟩ words72.val words72.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words73:{ ws:List ℕ // verify 24 ⟨3,2,42,13⟩ ws=true } :=
  ⟨[18634,10633,22214,398994,52354,15742188,9899329,15028277,8925556,
   7883125,18548746,8740453,23114836,22548802,5332640,8996130,20359335,13731407,
   8632899,4963499,8019297,17944998,14757928,148979,15077867,4901097,17846465,
   24128813,6443531,5980661,18585043,11649485,9017815,16833843,19995798,15257984,
   23346825,2298927,14165590,3155431,3643797,3867205,18088453,14245064,13161811,
   23431719,4302509,12337761150319054183,380885084092128980287782635498609670],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case73:Realizes 24 (shape 24 3 2 42 13) :=
  verify_sound 24 ⟨3,2,42,13⟩ words73.val words73.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words74:{ ws:List ℕ // verify 24 ⟨3,2,41,18⟩ ws=true } :=
  ⟨[5776,21038,23911,597320,266286,3288630,21312659,3913793,19532170,
   1815814,3384499,20265168,16156204,3497551,13278827,2606341,16832654,22282353,
   148211,23254351,10507569,14223627,12598888,1644268,16884807,5291694,12242117,
   2119987,14212181,16392293,17470102,24824358,23514155,679058,9649682,19249254,
   14995702,16784524,1290442,6379844,442449,6727028,7768389,19353292,9157921,
   9448556,208706302993265303276233873,874419786401792078986732462278838630],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case74:Realizes 24 (shape 24 3 2 41 18) :=
  verify_sound 24 ⟨3,2,41,18⟩ words74.val words74.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words75:{ ws:List ℕ // verify 24 ⟨3,3,42,9⟩ ws=true } :=
  ⟨[2223,5588,4488,216577,503462,273071,9806060,5876135,11550966,
   4399842,1523860,9535958,13324879,13655438,17156357,20682326,7462574,20188813,
   2408141,20385809,6761553,22206788,3181010,20296244,1226327,24316583,22414691,
   24619659,24773104,11743332,1629327,9444678,2822568,8959086,20333248,7912865,
   16977608,78472,19273024,19204705,24555050,10522926,21181735,4443825,6455990,
   17108521,17466674,19436853,21221944658435,15994876762409062310886742920106566],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case75:Realizes 24 (shape 24 3 3 42 9) :=
  verify_sound 24 ⟨3,3,42,9⟩ words75.val words75.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words76:{ ws:List ℕ // verify 24 ⟨3,3,41,14⟩ ws=true } :=
  ⟨[1590,5345,20936,646740,47462,411842,14108945,10919470,14817591,
   6693896,3166422,16422635,21405764,19240374,689427,13222376,18143855,1190607,
   11656711,18949575,8096435,17140196,23307628,13279335,12910831,6806917,9591251,
   4772192,10149507,22154578,9488901,18453568,593349,8620586,22270256,17939878,
   24447396,7002624,15379088,11820469,4818440,5850486,13145729,1133770,3202060,
   13735248,16076192,593417352780834027715,227541030402204456580866093087130312],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case76:Realizes 24 (shape 24 3 3 41 14) :=
  verify_sound 24 ⟨3,3,41,14⟩ words76.val words76.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words77:{ ws:List ℕ // verify 24 ⟨3,3,40,19⟩ ws=true } :=
  ⟨[4812,14053,518,183623,674295,380967,4794635,19180997,19408259,
   6631798,22780480,8469716,11157942,21441014,23666293,24663185,1344141,12863558,
   6871083,24219660,9948679,22394444,21156967,13738212,3464806,8102094,9589294,
   3160495,12059778,5780099,2626157,20223688,17992417,1461698,22265102,2104876,
   16404011,24448704,20660481,1524053,4400202,2802803,18317581,1561861,10013142,
   13642922,6672240388172797399834790432,25139493480501209709880742089204266],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case77:Realizes 24 (shape 24 3 3 40 19) :=
  verify_sound 24 ⟨3,3,40,19⟩ words77.val words77.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words78:{ ws:List ℕ // verify 24 ⟨3,4,43,0⟩ ws=true } :=
  ⟨[2194,9708,9860,475201,198067,340334,134400,6735968,7352515,
   7973426,15293677,7512554,21420576,9461173,19367429,22128716,17274272,9047758,
   14914051,14855776,2367123,17128917,6013196,23431908,23286290,1815114,8594774,
   23572135,4630229,22201704,15814816,3910693,15872465,18515555,21466414,22228631,
   2785606,11781507,12145997,18140653,2658656,20383926,23736560,5456275,20203729,
   2399286,8431117,8736804,10208306,20692164,679264637521599645276099628675350195],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case78:Realizes 24 (shape 24 3 4 43 0) :=
  verify_sound 24 ⟨3,4,43,0⟩ words78.val words78.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words79:{ ws:List ℕ // verify 24 ⟨3,4,41,10⟩ ws=true } :=
  ⟨[23718,6625,15904,415060,441504,447684,241751,16363031,13731123,
   1587469,9769680,2415014,1187406,22252176,9584661,10570447,6572172,7966063,
   2279616,12685961,7706926,24490596,17377827,7869985,6934698,2721040,15083795,
   3911941,24787369,14832997,1390219,22206543,10509366,23447840,18194534,17957110,
   22482418,8531247,6761078,15250786,24548753,23338275,14221712,1659372,24576277,
   8966178,21206624,7899811,686464156981937,209866816929762148499286160776251945],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case79:Realizes 24 (shape 24 3 4 41 10) :=
  verify_sound 24 ⟨3,4,41,10⟩ words79.val words79.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys9:List Key:=[⟨3,2,43,8⟩,⟨3,2,42,13⟩,⟨3,2,41,18⟩,⟨3,3,42,9⟩,⟨3,3,41,14⟩,⟨3,3,40,19⟩,⟨3,4,43,0⟩,⟨3,4,41,10⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group9:∀ v∈keys9,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case72,(List.forall_mem_cons.mpr ⟨case73,(List.forall_mem_cons.mpr ⟨case74,(List.forall_mem_cons.mpr ⟨case75,(List.forall_mem_cons.mpr ⟨case76,(List.forall_mem_cons.mpr ⟨case77,(List.forall_mem_cons.mpr ⟨case78,(List.forall_mem_cons.mpr ⟨case79,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words80:{ ws:List ℕ // verify 24 ⟨3,4,40,15⟩ ws=true } :=
  ⟨[19830,9830,22017,118912,331854,702583,734732,23200960,16960552,
   13879631,12883016,11672201,13214054,14942801,15981857,16391848,20175394,2491026,
   18275776,3560176,7651787,19282061,24744325,11193847,335411,13831521,3757480,
   17966412,4800583,18581813,19085544,10009970,6367409,23740421,2135158,10585745,
   3582997,24127176,9897359,5906765,17150639,19632613,20404426,5953575,4725219,
   24483078,21607426,16099002377678469236302,767171238295865552361105454825328150],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case80:Realizes 24 (shape 24 3 4 40 15) :=
  verify_sound 24 ⟨3,4,40,15⟩ words80.val words80.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words81:{ ws:List ℕ // verify 24 ⟨3,5,41,6⟩ ws=true } :=
  ⟨[12597,3703,8651,233523,340146,728524,426211,145504,6997135,
   18337034,3420693,6897357,21182637,1222122,13219488,14389838,18190849,18109484,
   13772513,11700960,23248262,3331440,3455628,7673908,1638678,13872169,21303986,
   18074112,17443942,18260451,13176523,8619511,2730709,23202257,7874639,2112877,
   7737602,21122519,737738,22779918,21548342,5580134,18128613,18439522,23667347,
   24467056,9503860,183497,14139474,184817748,339108563409879822095343360986405313],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case81:Realizes 24 (shape 24 3 5 41 6) :=
  verify_sound 24 ⟨3,5,41,6⟩ words81.val words81.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words82:{ ws:List ℕ // verify 24 ⟨3,5,40,11⟩ ws=true } :=
  ⟨[20591,3108,17999,239665,180942,740788,429767,722410,2415718,
   16110192,23672297,8501668,11255861,3852551,6857097,11112451,14361190,5656662,
   2545188,22741067,22643936,19044609,5940820,7740107,24396096,1409332,4599302,
   9586917,4654283,24751393,7886210,13941376,18591141,13344224,10893922,10966244,
   5350643,20332623,15880520,13677047,22794756,6308439,11810339,6752842,24283406,
   5262890,22103688,13187638,4018136636474672,218099743037724466569026252797271105],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case82:Realizes 24 (shape 24 3 5 40 11) :=
  verify_sound 24 ⟨3,5,40,11⟩ words82.val words82.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words83:{ ws:List ℕ // verify 24 ⟨3,5,39,16⟩ ws=true } :=
  ⟨[16613,6251,22643,383520,525026,660740,578051,88288,10572050,
   15241920,117301,13704782,7979439,8009867,3293548,9588103,1638737,10014359,
   15867306,14897868,12128645,20628174,12900512,12781066,24727605,5557682,3919189,
   8721824,22185036,5362007,9633941,20006054,8628683,11575831,6883797,23775750,
   13765097,24577741,23333039,2800902,12107156,1818185,14954535,3451087,12045321,
   24687652,7451925,615608563956434021882412,683013990013000880366533953515212815],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case83:Realizes 24 (shape 24 3 5 39 16) :=
  verify_sound 24 ⟨3,5,39,16⟩ words83.val words83.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words84:{ ws:List ℕ // verify 24 ⟨3,6,40,7⟩ ws=true } :=
  ⟨[14453,1233,19084,80457,760112,212363,86258,605270,535272,
   13688042,531083,13929685,12893409,22559874,16460375,18505395,18064036,242888,
   12047748,9587893,17433700,11112165,18981201,12115378,15834419,15063434,23381379,
   19972550,4242445,20688110,398998,11817289,12672014,21610670,16171400,5355104,
   10495620,669382,2115283,15906257,5488715,4396302,3494955,23348295,22616455,
   8467827,2426149,24577284,19421221,19331077828,65245389240604674100846619573856450],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case84:Realizes 24 (shape 24 3 6 40 7) :=
  verify_sound 24 ⟨3,6,40,7⟩ words84.val words84.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words85:{ ws:List ℕ // verify 24 ⟨3,6,39,12⟩ ws=true } :=
  ⟨[14536,14036,8704,297136,209033,40270,410678,497745,248238,
   7479875,18042088,23530088,6669621,22104719,10060340,4795926,1135119,22198919,
   3432044,3614443,11553474,17943693,17022709,754826,16843459,10033573,1429517,
   10997384,20462154,19580055,11061740,14269154,10668439,22023364,23363979,1458388,
   1676649,7027873,22395446,12035463,2231463,22128941,10535661,23256615,15995908,
   13281352,5656902,3187119,778388825604594702,279219353287068775893081686909782496],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case85:Realizes 24 (shape 24 3 6 39 12) :=
  verify_sound 24 ⟨3,6,39,12⟩ words85.val words85.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words86:{ ws:List ℕ // verify 24 ⟨3,6,38,17⟩ ws=true } :=
  ⟨[23887,13897,8268,613798,741899,564643,180967,166926,565260,
   10650688,662023,15208788,22463810,22483151,9120269,22362532,5604019,9558021,
   15453622,17965222,5818644,12165575,205874,20480310,2557670,5942738,1591783,
   6631478,22614320,4563170,12113089,3810668,13085778,15905844,12721811,23200501,
   1629299,8588769,7940131,21355597,18131566,8078988,3423541,3292240,13126967,
   9853090,20428134,23071675440210089751433956,506828560866977335106247274142540517],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case86:Realizes 24 (shape 24 3 6 38 17) :=
  verify_sound 24 ⟨3,6,38,17⟩ words86.val words86.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words87:{ ws:List ℕ // verify 24 ⟨3,7,39,8⟩ ws=true } :=
  ⟨[21936,11938,1136,147946,7504,266674,605290,496247,362034,
   461027,16047565,15271953,15774067,21552649,9851460,10665203,18271427,21300471,
   2281837,24198709,16978277,17376886,8740000,15025447,15335926,6333608,24525067,
   14288616,20398338,23234217,11556561,16096428,23103882,24323090,7883821,9520259,
   5462435,11998806,18452038,6727694,23465987,16010645,8069676,22126982,2236074,
   3512404,24140420,21508102,20586069,323386344590,919906214638161597308165826556505602],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case87:Realizes 24 (shape 24 3 7 39 8) :=
  verify_sound 24 ⟨3,7,39,8⟩ words87.val words87.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys10:List Key:=[⟨3,4,40,15⟩,⟨3,5,41,6⟩,⟨3,5,40,11⟩,⟨3,5,39,16⟩,⟨3,6,40,7⟩,⟨3,6,39,12⟩,⟨3,6,38,17⟩,⟨3,7,39,8⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group10:∀ v∈keys10,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case80,(List.forall_mem_cons.mpr ⟨case81,(List.forall_mem_cons.mpr ⟨case82,(List.forall_mem_cons.mpr ⟨case83,(List.forall_mem_cons.mpr ⟨case84,(List.forall_mem_cons.mpr ⟨case85,(List.forall_mem_cons.mpr ⟨case86,(List.forall_mem_cons.mpr ⟨case87,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words88:{ ws:List ℕ // verify 24 ⟨3,7,38,13⟩ ws=true } :=
  ⟨[22031,14572,9223,112723,277943,37127,267670,180320,299030,
   280684,2241189,11638252,21585065,20485783,9478798,15436115,13655521,1223139,
   1715443,217234,20467812,18225857,10125837,15870697,23628133,21299759,4742389,
   22616237,15813067,4408429,17051346,6825354,6661237,13717907,12069105,14097137,
   72883,23712802,6397442,9998794,417448,10044691,21407862,23414407,6805960,
   11979251,10537333,12289472,9698555078428051842,724551459760808290717863772431787093],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case88:Realizes 24 (shape 24 3 7 38 13) :=
  verify_sound 24 ⟨3,7,38,13⟩ words88.val words88.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words89:{ ws:List ℕ // verify 24 ⟨3,7,37,18⟩ ws=true } :=
  ⟨[10978,12864,20805,464949,737869,297458,564642,85270,106506,
   699624,16391881,24695368,18165877,22234473,19114019,3359085,24773925,15291529,
   24162448,8803754,3159344,17043567,4818274,15418807,15970848,21172776,14752176,
   3332683,14799571,8848453,15997252,20328128,6886892,670032,22654442,19436996,
   24498476,18339347,773346,20029158,5462497,21599906,22249622,20241901,1585319,
   11666856,7641102,659707846561082178841692899,558873069618294271332360421465267732],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case89:Realizes 24 (shape 24 3 7 37 18) :=
  verify_sound 24 ⟨3,7,37,18⟩ words89.val words89.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words90:{ ws:List ℕ // verify 24 ⟨3,8,38,9⟩ ws=true } :=
  ⟨[6742,22090,19525,430738,405219,182804,296173,496840,167468,
   311750,118422,24616614,10209355,19385704,14768420,2136565,16910582,4762024,
   16384080,14736992,1450096,20634753,15382119,3807375,9546259,12735766,10733665,
   1491314,6926634,9033780,5675081,10572243,24525901,758833,5975232,21415655,
   11780480,4441547,22130161,8570209,15080727,24647114,9939348,11207333,607427,
   3287047,14942701,154281,11983412,13827967099413,753675656206350882614115571865064681],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case90:Realizes 24 (shape 24 3 8 38 9) :=
  verify_sound 24 ⟨3,8,38,9⟩ words90.val words90.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words91:{ ws:List ℕ // verify 24 ⟨3,8,37,14⟩ ws=true } :=
  ⟨[11814,14770,10902,183573,502454,152074,467140,384194,140448,
   115307,769610,20031500,9871604,1721506,22326848,18515431,24711219,7946733,
   1361997,12690452,19278129,9517574,15044691,16435913,7378579,23247185,6309494,
   3809793,14196838,19142068,7701829,22491347,23221472,16953429,4730573,3605221,
   10914824,2832424,22424742,13129777,23189223,14886999,12822248,13075044,21053451,
   24788333,18319598,15995619,131666796162441790599,227329725721312757320366102275561522],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case91:Realizes 24 (shape 24 3 8 37 14) :=
  verify_sound 24 ⟨3,8,37,14⟩ words91.val words91.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words92:{ ws:List ℕ // verify 24 ⟨3,8,36,19⟩ ws=true } :=
  ⟨[11945,22962,4115,414131,319028,70321,513549,568038,598022,
   272881,132468,9841764,23444673,5493077,11744819,12636256,23370895,22773838,
   1135221,23143620,9442672,13688334,16489939,604374,22131021,9014757,6565317,
   23551121,2708490,21499296,11965009,20654242,5844055,17177256,1608873,3492486,
   3614247,5976208,14388264,5651969,13714119,8469550,22432263,8789007,10067535,
   24787283,3451112,5493986051426736419464467144,603618625423326384345322241643913964],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case92:Realizes 24 (shape 24 3 8 36 19) :=
  verify_sound 24 ⟨3,8,36,19⟩ words92.val words92.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words93:{ ws:List ℕ // verify 24 ⟨3,9,39,0⟩ ws=true } :=
  ⟨[5783,10322,2416,426379,252426,300612,88111,44581,72232,
   527639,466327,570484,12934627,7840779,15318438,13215893,480756,13893806,
   3200709,9996942,22224938,13969025,19303011,1806801,14745928,5321287,18581654,
   21335244,7491240,6607876,11686406,8047056,8535762,5625388,7415219,18924128,
   23478859,3839601,9130195,3169641,21304840,24713539,17969632,17279689,1183180,
   6331830,20698548,6794501,15420705,8107520,16293170,8733330844293157790801550773984374],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case93:Realizes 24 (shape 24 3 9 39 0) :=
  verify_sound 24 ⟨3,9,39,0⟩ words93.val words93.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words94:{ ws:List ℕ // verify 24 ⟨3,9,37,10⟩ ws=true } :=
  ⟨[14643,14609,9408,758154,470570,36936,724290,75343,114280,
   285163,139754,110180,19322571,23679526,1261059,10175915,1610442,20125111,
   13273833,13116896,23119987,5788066,10497061,532002,602677,24368323,13914468,
   21484999,13081939,14146928,3850855,3442272,14274766,5867720,8627541,1706220,
   6718935,17381559,5625588,21372950,17505706,6438450,17063310,7513632,429605,
   11097236,10106884,1132725,3627180,394040168766503,314471412549558640580312334237796804],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case94:Realizes 24 (shape 24 3 9 37 10) :=
  verify_sound 24 ⟨3,9,37,10⟩ words94.val words94.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words95:{ ws:List ℕ // verify 24 ⟨3,9,36,15⟩ ws=true } :=
  ⟨[1459,18730,13315,563914,87794,569652,417299,283794,626180,
   755752,66128,362166,9635406,9448655,13179316,18275458,20976119,13932011,
   6431106,16156851,10558470,22030443,16830920,23337408,9818722,13285925,17119862,
   1220209,24581233,4773197,12691050,1183180,22615399,11802316,8006128,7461298,
   1548718,18144875,23146215,16129494,16433795,580175,5676180,4924942,16294215,
   9050624,22141957,3188902,13590793704586180037266,376061824305866197554756514847246887],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case95:Realizes 24 (shape 24 3 9 36 15) :=
  verify_sound 24 ⟨3,9,36,15⟩ words95.val words95.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys11:List Key:=[⟨3,7,38,13⟩,⟨3,7,37,18⟩,⟨3,8,38,9⟩,⟨3,8,37,14⟩,⟨3,8,36,19⟩,⟨3,9,39,0⟩,⟨3,9,37,10⟩,⟨3,9,36,15⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group11:∀ v∈keys11,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case88,(List.forall_mem_cons.mpr ⟨case89,(List.forall_mem_cons.mpr ⟨case90,(List.forall_mem_cons.mpr ⟨case91,(List.forall_mem_cons.mpr ⟨case92,(List.forall_mem_cons.mpr ⟨case93,(List.forall_mem_cons.mpr ⟨case94,(List.forall_mem_cons.mpr ⟨case95,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words96:{ ws:List ℕ // verify 24 ⟨4,2,44,0⟩ ws=true } :=
  ⟨[23682,18436,3829,6191,700685,296271,2148653,3807913,12065191,
   10603913,22108498,6701509,8898788,23315168,24772808,9636436,1431080,4305072,
   3705454,1286256,5348033,10913510,20187369,16261843,14685739,18272495,20589738,
   10002094,9622038,5839319,14962724,13184420,8992821,375989,23514799,5683591,
   13354452,3196043,3881287,17417557,23464235,5870210,21710223,3595488,9439607,
   16173600,15866487,12962826,16785730,11029188,178501698887154426953567793705129685],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case96:Realizes 24 (shape 24 4 2 44 0) :=
  verify_sound 24 ⟨4,2,44,0⟩ words96.val words96.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words97:{ ws:List ℕ // verify 24 ⟨4,2,42,10⟩ ws=true } :=
  ⟨[1718,20869,23818,20131,141899,530699,7835095,21602311,5720774,
   14689811,11226272,10521876,21547268,18008588,1181995,2501171,24645011,23381012,
   19315072,22151243,10956483,17060942,24675412,8821804,6340305,12815076,23219392,
   16358948,17476002,23345296,7484592,11708621,18324203,13634868,10997811,17218634,
   3390086,14196791,8075829,13673653,19082633,7934059,757392,6602133,5966401,
   18986293,7658981,24821324,12757602735375,643903955033223988155301758326524555],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case97:Realizes 24 (shape 24 4 2 42 10) :=
  verify_sound 24 ⟨4,2,42,10⟩ words97.val words97.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words98:{ ws:List ℕ // verify 24 ⟨4,2,41,15⟩ ws=true } :=
  ⟨[1303,170,14530,11266,696768,331271,564684,15219972,15904150,
   515272,148560,17478118,21366925,23405987,18591378,3817068,3510982,20676801,
   9550511,18963599,6981867,8032589,11055154,18195528,9484869,20093268,19404521,
   11817165,16927948,1127444,21441585,3739955,17095329,14100752,14270785,5283438,
   24795693,12081426,21288679,20011189,15784555,7652520,4595171,19305568,5644391,
   9460294,11191415,3103942180081055024746,690781448648645345818889176476556887],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case98:Realizes 24 (shape 24 4 2 41 15) :=
  verify_sound 24 ⟨4,2,41,15⟩ words98.val words98.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words99:{ ws:List ℕ // verify 24 ⟨4,3,42,6⟩ ws=true } :=
  ⟨[207,18580,24234,5826,233033,329864,643628,7481966,11618567,
   21224961,8071218,3490245,15849876,23268366,2404679,13837348,21087597,3560621,
   17828359,529909,11848980,14397107,3841193,4766988,11675343,14884913,15766724,
   2371183,741896,19345911,11719404,19946561,13916784,10132087,18885836,3191307,
   15376503,22583009,15345668,19382421,19073485,2546257,10095217,183532,7353647,
   10933769,14783169,19249477,9148753,756450512,190959612447509992410905322826897975],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case99:Realizes 24 (shape 24 4 3 42 6) :=
  verify_sound 24 ⟨4,3,42,6⟩ words99.val words99.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words100:{ ws:List ℕ // verify 24 ⟨4,3,41,11⟩ ws=true } :=
  ⟨[19810,1508,2217,144,155179,624199,628749,19282033,20596853,
   8038900,4850961,22587474,6603202,18142629,16175446,18563552,10629815,14850545,
   20974246,9128965,10880370,3299727,9586883,22520544,14730857,23138510,18071885,
   19309238,6565521,24743246,2498288,8503982,11116934,19640328,12748521,5964916,
   12959312,2326856,20456076,370094,9952449,13839873,10032224,4434101,5610928,
   23747939,2545889,9681270,8001304446196911,604930730609013225909654591877848324],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case100:Realizes 24 (shape 24 4 3 41 11) :=
  verify_sound 24 ⟨4,3,41,11⟩ words100.val words100.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words101:{ ws:List ℕ // verify 24 ⟨4,3,40,16⟩ ws=true } :=
  ⟨[9836,12771,23137,402,334290,381222,185650,16172640,3321348,
   5442577,18431191,20993412,5671223,8069312,16373096,9546193,15980241,21367406,
   13927776,10762369,17105031,2818795,17185524,2251278,1450101,20600999,10884369,
   6869153,11212884,6928112,9588455,18200610,10986658,6739698,2795762,19530859,
   16850949,14230151,8914517,20102832,18064108,23448909,24256931,11843687,21088783,
   11682861,16464548,528986957246085187639437,226164533317137756757098457389025418],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case101:Realizes 24 (shape 24 4 3 40 16) :=
  verify_sound 24 ⟨4,3,40,16⟩ words101.val words101.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words102:{ ws:List ℕ // verify 24 ⟨4,4,41,7⟩ ws=true } :=
  ⟨[14416,8530,16579,24201,379072,721476,597001,19525,12822638,
   23766058,1190356,21257643,10706548,14177543,5719383,16111794,22434339,3916980,
   16076137,8785488,12635407,572660,21585350,22623937,21102978,20037129,6656467,
   19439809,18556077,4762703,14690699,20097095,22028714,6858197,4497094,13220880,
   16470533,14113299,12758532,1152240,4838819,14931026,17874338,12226977,7375555,
   12301000,24810753,2851238,8522019,18513107244,851112802461941035826631545667987757],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case102:Realizes 24 (shape 24 4 4 41 7) :=
  verify_sound 24 ⟨4,4,41,7⟩ words102.val words102.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words103:{ ws:List ℕ // verify 24 ⟨4,4,40,12⟩ ws=true } :=
  ⟨[11457,11923,23973,1454,55567,704106,180230,379029,8914667,
   4762643,15259044,23247116,12682544,1753585,18415882,14201158,10095842,19635362,
   21740199,147822,12768873,1289509,7835049,15078099,24463568,3286738,11668005,
   18131379,23510371,12821057,7477632,8063341,5591240,17437709,15814807,1127700,
   9142997,10566294,19565063,13214263,23267345,15948896,3412457,20027847,19409396,
   2512627,10961505,19190885,720931673510461004,513652160098716101255279940795059375],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case103:Realizes 24 (shape 24 4 4 40 12) :=
  verify_sound 24 ⟨4,4,40,12⟩ words103.val words103.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys12:List Key:=[⟨4,2,44,0⟩,⟨4,2,42,10⟩,⟨4,2,41,15⟩,⟨4,3,42,6⟩,⟨4,3,41,11⟩,⟨4,3,40,16⟩,⟨4,4,41,7⟩,⟨4,4,40,12⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group12:∀ v∈keys12,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case96,(List.forall_mem_cons.mpr ⟨case97,(List.forall_mem_cons.mpr ⟨case98,(List.forall_mem_cons.mpr ⟨case99,(List.forall_mem_cons.mpr ⟨case100,(List.forall_mem_cons.mpr ⟨case101,(List.forall_mem_cons.mpr ⟨case102,(List.forall_mem_cons.mpr ⟨case103,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words104:{ ws:List ℕ // verify 24 ⟨4,4,39,17⟩ ws=true } :=
  ⟨[3084,21741,753,21015,210582,414053,468646,395783,4629218,
   2462337,23382707,23243503,315947,2305322,21321256,11209284,22027632,8731040,
   9081966,19044367,23662254,23212355,24296716,17075845,18009827,7474610,23593045,
   7684502,4825678,8559723,1255154,12624399,15447411,18254442,18056722,20235348,
   21446866,722258,1686677,12035310,11942049,14129889,2363685,17862675,18320588,
   15981941,16915053,9218445691124932427859144,188788883149299696733234377818452663],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case104:Realizes 24 (shape 24 4 4 39 17) :=
  verify_sound 24 ⟨4,4,39,17⟩ words104.val words104.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words105:{ ws:List ℕ // verify 24 ⟨4,5,40,8⟩ ws=true } :=
  ⟨[10785,3691,20150,14358,539168,376544,269809,347789,396974,
   14754435,701637,16422162,11198022,21538401,5747955,8817892,10574307,23251078,
   17518675,9473542,7059628,19404074,4278391,8040513,11731254,19113324,10772101,
   9930324,1814800,17550543,7505364,20491840,3459510,7414929,9846103,14953510,
   15801000,340680,20414564,8071627,13943428,7818679,4207242,2643301,24482481,
   4672054,22066722,428404,7868460,111888712101,290879128919641039882833747526462986],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case105:Realizes 24 (shape 24 4 5 40 8) :=
  verify_sound 24 ⟨4,5,40,8⟩ words105.val words105.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words106:{ ws:List ℕ // verify 24 ⟨4,5,39,13⟩ ws=true } :=
  ⟨[4329,9760,2423,11886,530580,141795,218533,514327,436227,
   14796424,10717683,11257868,13899154,11577617,4675696,20076560,5943663,23303526,
   4621810,13129250,12192464,4278732,3901068,7708721,13864288,19928180,5282130,
   7382464,18168012,22257742,5587234,24132753,14013591,7804562,6897847,14364980,
   23775593,20200973,7964879,1596723,20980119,3743945,2796225,24808659,2445773,
   1166894,20649269,16407121,4918190803346719393,232844054486255018887505332897197777],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case106:Realizes 24 (shape 24 4 5 39 13) :=
  verify_sound 24 ⟨4,5,39,13⟩ words106.val words106.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words107:{ ws:List ℕ // verify 24 ⟨4,5,38,18⟩ ws=true } :=
  ⟨[9730,7680,10819,4214,276525,672495,772168,493069,252170,
   9848971,18240708,14320806,5620430,17254611,24451187,2803115,8012978,7803187,
   24303084,5783245,5591148,4954836,15117001,15811627,11934771,22550823,10879281,
   4477671,3910677,3430129,8768204,20584128,13110722,18463360,22665582,2101684,
   1653922,15969832,9024583,9948481,5506784,19303732,12232707,6686417,15872646,
   199406,10633801,674976114978717725971883698,23710536320006677898915886725768941],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case107:Realizes 24 (shape 24 4 5 38 18) :=
  verify_sound 24 ⟨4,5,38,18⟩ words107.val words107.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words108:{ ws:List ℕ // verify 24 ⟨4,6,39,9⟩ ws=true } :=
  ⟨[19476,15701,17505,6263,571599,48496,417383,625804,375303,
   72305,18982498,9109940,6331732,15391329,756364,13965579,3682614,5457141,
   4710034,245045,7029493,22414641,8638833,5353811,23142545,14237203,20422827,
   6816108,4404691,12656069,1415476,9504330,9983351,15794499,11687331,11031077,
   7488086,2229669,8847948,12148182,10617334,5556480,22096131,5496240,24381124,
   16140005,8832597,19335591,9917133,118448377993,874550287489726127696745375764398355],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case108:Realizes 24 (shape 24 4 6 39 9) :=
  verify_sound 24 ⟨4,6,39,9⟩ words108.val words108.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words109:{ ws:List ℕ // verify 24 ⟨4,6,38,14⟩ ws=true } :=
  ⟨[23888,16032,15622,13846,114411,646280,153091,109101,502957,
   215797,10567381,7686284,21156919,14012736,17006689,6916654,2310294,20650277,
   24415872,15769138,12699893,18879888,3780040,5976135,3905573,9517746,1334836,
   24531202,24366414,378924,13968993,20328128,79504,14800161,23730193,14094899,
   13149902,2631076,8011304,5579110,9948843,7491209,10700129,1119716,13178383,
   21103058,8788402,14932240,794496129429339020642,689870770815430112380423019856763019],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case109:Realizes 24 (shape 24 4 6 38 14) :=
  verify_sound 24 ⟨4,6,38,14⟩ words109.val words109.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words110:{ ws:List ℕ // verify 24 ⟨4,6,37,19⟩ ws=true } :=
  ⟨[5792,23668,11985,4141,478242,470764,144083,466662,245349,
   268590,22627342,22317482,3485864,1286703,7014060,18536676,5963907,20372768,
   3587713,20006315,9686341,22466820,15279715,3643744,21204521,5785869,17006926,
   10527241,16466312,440486,24391169,10687170,23548274,10994292,9548420,17531362,
   18025044,9845921,24265346,18886893,2279029,9799958,17209923,19387626,4560623,
   1267052,24708650,5662684414844943687673552430,359716666942518193880925591098853514],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case110:Realizes 24 (shape 24 4 6 37 19) :=
  verify_sound 24 ⟨4,6,37,19⟩ words110.val words110.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words111:{ ws:List ℕ // verify 24 ⟨4,7,40,0⟩ ws=true } :=
  ⟨[2350,19151,14923,2452,244032,144885,98726,149510,340567,
   538153,298368,11156069,23698830,5282092,22589157,23215156,21211856,1409160,
   10040938,10129121,16886308,8945751,5677070,16824533,23437781,2728277,502291,
   6458859,15117955,2530404,18453143,6358417,11633892,5616239,5557460,9874004,
   5970320,2362806,8608790,18326757,7888278,7899720,23629409,9819172,6897935,
   21255407,14332055,12074739,21547680,8108546,5834050,918477948871837404446192487944017641],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case111:Realizes 24 (shape 24 4 7 40 0) :=
  verify_sound 24 ⟨4,7,40,0⟩ words111.val words111.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys13:List Key:=[⟨4,4,39,17⟩,⟨4,5,40,8⟩,⟨4,5,39,13⟩,⟨4,5,38,18⟩,⟨4,6,39,9⟩,⟨4,6,38,14⟩,⟨4,6,37,19⟩,⟨4,7,40,0⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group13:∀ v∈keys13,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case104,(List.forall_mem_cons.mpr ⟨case105,(List.forall_mem_cons.mpr ⟨case106,(List.forall_mem_cons.mpr ⟨case107,(List.forall_mem_cons.mpr ⟨case108,(List.forall_mem_cons.mpr ⟨case109,(List.forall_mem_cons.mpr ⟨case110,(List.forall_mem_cons.mpr ⟨case111,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words112:{ ws:List ℕ // verify 24 ⟨4,7,38,10⟩ ws=true } :=
  ⟨[16722,5481,10535,19560,36211,214263,208291,739333,662006,
   731529,525460,19009191,7486091,24398293,4554831,13635266,6422981,18514675,
   1813974,16433443,9459857,19633583,537204,4628688,5872689,22235179,19270385,
   7603589,21480551,19540425,20615914,15993413,19237421,16062931,21417249,24661076,
   24579721,17150691,10666421,8573483,10130500,6693313,12593582,7034112,10770819,
   8958448,2426345,2786727,23313425,77436754992654,551949024724087203401619495101083127],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case112:Realizes 24 (shape 24 4 7 38 10) :=
  verify_sound 24 ⟨4,7,38,10⟩ words112.val words112.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words113:{ ws:List ℕ // verify 24 ⟨4,7,37,15⟩ ws=true } :=
  ⟨[23714,19755,20751,21544,395779,80264,704070,201837,440449,
   65845,590065,19154030,2406675,24529229,12638884,4956399,8048020,6757750,
   5625409,19971242,23697961,17062337,14287364,268337,17489108,2669578,18514315,
   5491350,24369651,11547716,4545571,15210039,6628512,10724404,17270826,20366727,
   19312099,24237488,10888296,18563652,20105582,3351680,21611854,24622802,21081282,
   21110281,23083180,12195240,17949138349372589813481,860647937153843087630227065981294033],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case113:Realizes 24 (shape 24 4 7 37 15) :=
  verify_sound 24 ⟨4,7,37,15⟩ words113.val words113.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words114:{ ws:List ℕ // verify 24 ⟨4,8,38,6⟩ ws=true } :=
  ⟨[22737,10242,21814,15474,111955,313808,185744,544823,678934,
   340135,106913,502304,17111446,9050123,22588897,18122253,23333166,17157251,
   19248757,21338727,22371458,2819397,9831892,2464788,16440391,14790349,21612101,
   5341459,4438356,21368557,14852672,4922960,10196173,5627151,23245970,10062375,
   20683055,20340214,15929708,24588433,2509455,17468610,18331310,17989923,14959659,
   2562098,19300870,10591908,8634977,4234632,279220245,761568532541281424434998017143158007],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case114:Realizes 24 (shape 24 4 8 38 6) :=
  verify_sound 24 ⟨4,8,38,6⟩ words114.val words114.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words115:{ ws:List ℕ // verify 24 ⟨4,8,37,11⟩ ws=true } :=
  ⟨[24192,15637,19524,16392,599210,738894,495274,668267,106017,
   626080,242743,234700,3441802,22454593,6736129,21220041,16375106,14846529,
   4869589,6633572,16908969,23416367,20164069,6960311,20207757,18140363,13177963,
   7649634,2107949,14096502,15336983,23464199,19963568,17218572,14389482,369198,
   15767046,2633301,2404017,3715568,16322839,21506440,11679830,17966580,19092660,
   12638903,18597984,5645334,23265520,22637235198993602,310418064673706249499460085165869582],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case115:Realizes 24 (shape 24 4 8 37 11) :=
  verify_sound 24 ⟨4,8,37,11⟩ words115.val words115.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words116:{ ws:List ℕ // verify 24 ⟨4,8,36,16⟩ ws=true } :=
  ⟨[2573,5379,5198,5618,532967,83218,643216,572065,145423,
   282859,115734,757769,3152457,22304951,4936117,14996726,5899337,6652243,
   13770479,12724331,24654410,1645837,4822338,23614833,6379945,20152706,1789418,
   15290657,20349582,18037844,14953094,20297155,22632940,12764458,24752225,24383532,
   13158408,6636963,22753009,1287685,6736225,15219831,3834612,89296,6995236,
   5490155,13982087,9814067,154918372941085508315666,208484328143346488005372620746902253],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case116:Realizes 24 (shape 24 4 8 36 16) :=
  verify_sound 24 ⟨4,8,36,16⟩ words116.val words116.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words117:{ ws:List ℕ // verify 24 ⟨4,9,37,7⟩ ws=true } :=
  ⟨[22259,10254,8854,20625,660839,144876,628448,431592,313875,
   570007,493712,579954,756007,3758478,5319177,5657703,16393329,1297623,
   24464016,22252229,22382794,13226176,19027232,17153046,7480369,10913255,4537928,
   16355049,16788933,12204083,3888580,9777233,435396,13716803,3815073,12784897,
   23512385,18104398,8487562,6341078,3682571,4831542,3354149,23306447,14400651,
   14966349,14895511,18940065,13879974,22302240,7930415792,67591139233310433250272420749946596],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case117:Realizes 24 (shape 24 4 9 37 7) :=
  verify_sound 24 ⟨4,9,37,7⟩ words117.val words117.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words118:{ ws:List ℕ // verify 24 ⟨4,9,36,12⟩ ws=true } :=
  ⟨[23140,6321,5423,1202,512241,597623,449105,463372,272588,
   281894,366284,141397,315473,21341290,10521840,3295724,8503719,17972737,
   19239566,19193040,21743040,6997103,5775436,24190453,111670,15996322,14964801,
   10671373,22481248,18223307,12082606,23416259,19307107,22061699,7494816,11043209,
   20005588,11081847,22389302,20324075,768713,7656833,21142992,13764820,20089408,
   10502773,9863374,12926004,14142507,566372870845537654,376460976682232337507508957086332592],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case118:Realizes 24 (shape 24 4 9 36 12) :=
  verify_sound 24 ⟨4,9,36,12⟩ words118.val words118.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words119:{ ws:List ℕ // verify 24 ⟨4,9,35,17⟩ ws=true } :=
  ⟨[16705,11810,18740,8778,656872,247108,508291,533190,546135,
   183375,754830,140648,544116,4266548,20438691,14161122,1316547,5692978,
   513587,21437463,5616898,6406741,13666627,21711279,13862579,9933194,22030823,
   20255758,9033772,21087238,9853477,6339083,8070700,20075956,16294130,13644262,
   1680581,19635526,9669985,24204644,7056844,14881193,3162423,23545867,21060268,
   23217610,13175237,21138688,4312119375642532872126537,143121050186404753378001677815817220],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case119:Realizes 24 (shape 24 4 9 35 17) :=
  verify_sound 24 ⟨4,9,35,17⟩ words119.val words119.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys14:List Key:=[⟨4,7,38,10⟩,⟨4,7,37,15⟩,⟨4,8,38,6⟩,⟨4,8,37,11⟩,⟨4,8,36,16⟩,⟨4,9,37,7⟩,⟨4,9,36,12⟩,⟨4,9,35,17⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group14:∀ v∈keys14,Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case112,(List.forall_mem_cons.mpr ⟨case113,(List.forall_mem_cons.mpr ⟨case114,(List.forall_mem_cons.mpr ⟨case115,(List.forall_mem_cons.mpr ⟨case116,(List.forall_mem_cons.mpr ⟨case117,(List.forall_mem_cons.mpr ⟨case118,(List.forall_mem_cons.mpr ⟨case119,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue:List Key:=keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4 ++ (keys5 ++ (keys6 ++ (keys7 ++ (keys8 ++ (keys9 ++ (keys10 ++ (keys11 ++ (keys12 ++ (keys13 ++ (keys14))))))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive:keys 24=catalogue:=by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v:Key} (h:v∈keys 24):Realizes 24 (shape 24 v.t v.f v.p v.k):=by
  rw [exhaustive] at h
  simp only [catalogue,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact group0 _ h
  · exact group1 _ h
  · exact group2 _ h
  · exact group3 _ h
  · exact group4 _ h
  · exact group5 _ h
  · exact group6 _ h
  · exact group7 _ h
  · exact group8 _ h
  · exact group9 _ h
  · exact group10 _ h
  · exact group11 _ h
  · exact group12 _ h
  · exact group13 _ h
  · exact group14 _ h
end BHP.SmallishVerifier.Order24
end
open BHP SimpleGraph AlspachConjecture
open scoped Classical
theorem solution:OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H2:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H2]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ cut rfl
  have ha:IsAncestorList 24 a:=⟨hb,ht,u,v,w,x,y,z⟩
  obtain ⟨v,hv,e⟩:=SmallishVerifier.smallish_key (by decide:17 ≤ 24) ha hh hs
  rw [e]
  exact SmallishVerifier.Order24.realize hv
end ChildH2
namespace ChildH3
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
def liftCycle (f:G →g H) (hf:Function.Injective f) (c:Cycle G):Cycle H where
  base:=f c.base
  walk:=c.walk.map f
  isCycle:=(Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle
theorem lengths_lift (f:G →g H) (hf:Function.Injective f) (C:Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf))=lengths C:=by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _=>Walk.length_map f c.walk
open Classical in
noncomputable def coverage (C:Multiset (Cycle G)) (e:Sym2 V):ℕ :=
  (C.filter fun c=>e∈c.edges).card
theorem change_decomposition_instances {f₁ f₂:Fintype V} {d₁ d₂:DecidableEq V}
    {r₁ r₂:DecidableRel G.Adj} {C:Multiset (Cycle G)}
    (h:@IsCycleDecomposition V f₁ d₁ G r₁ C):@IsCycleDecomposition V f₂ d₂ G r₂ C:=by
  have hf:f₂=f₁:=Subsingleton.elim _ _
  have hd:d₂=d₁:=Subsingleton.elim _ _
  have hr:r₂=r₁:=Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h
theorem decomposition_iff_coverage [Fintype V] [dv:DecidableEq V] [DecidableRel G.Adj]
    (C:Multiset (Cycle G)):IsCycleDecomposition G C ↔
      ∀ e∈G.edgeFinset,coverage C e=1:=by
  have h:dv=(fun x y=>Classical.propDecidable (x=y)):=Subsingleton.elim _ _
  subst dv
  rfl
open Classical in
theorem coverage_cons (c:Cycle G) (C:Multiset (Cycle G)) (e:Sym2 V) :
    coverage (c ::ₘ C) e=(if e∈c.edges then 1 else 0)+coverage C e:=by
  classical
  by_cases h:e∈c.edges <;> simp [coverage,h,Nat.add_comm]
theorem coverage_add (C D:Multiset (Cycle G)) (e:Sym2 V) :
    coverage (C+D) e=coverage C e+coverage D e:=by
  classical simp [coverage]
theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f:G →g H) (hf:Function.Injective f) {C:Multiset (Cycle G)}
    (hC:IsCycleDecomposition G C) (e:Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d∈G.edgeSet,d.map f=e then 1 else 0):=by
  classical
  rw [coverage,Multiset.filter_map,Multiset.card_map]
  split_ifs with he
  · obtain ⟨d,hd,rfl⟩:=he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges,liftCycle,Walk.edges_map,Sym2.map.injective hf]
  · suffices h:(C.filter ((fun c=>e∈c.edges) ∘ liftCycle f hf))=0 by rw [h];rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e∈(c.walk.map f).edges at hc
    rw [Walk.edges_map,List.mem_map] at hc
    obtain ⟨d,hd,rfl⟩:=hc
    exact he ⟨d,c.walk.edges_subset_edgeSet hd,rfl⟩
open Classical in
noncomputable def indexedFamily {ι:Type*} [Fintype ι] (f:ι → Cycle G) :
    Multiset (Cycle G):=Finset.univ.val.map f
open Classical in
theorem coverage_indexed {ι:Type*} [Fintype ι] (f:ι → Cycle G) (e:Sym2 V) :
    coverage (indexedFamily f) e=(Finset.univ.filter (fun i=>e∈(f i).edges)).card:=by
  simp [coverage,indexedFamily,Multiset.filter_map,Finset.card]
theorem lengths_indexed {ι:Type*} [Fintype ι] (f:ι → Cycle G) {k:ℕ}
    (h:∀ i,(f i).length=k) :
    lengths (indexedFamily f)=Multiset.replicate (Fintype.card ι) k:=by
  classical
  simp [lengths,indexedFamily,Multiset.map_map,h]
open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r:V ≃ W)
    (hr:∀ x y,G.Adj x y↔H.Adj (r x) (r y))
    {a:Multiset ℕ} {C:Multiset (Cycle G)} (hc:IsCycleDecomposition G C)
    (hl:lengths C=a) :
    ∃ D:Multiset (Cycle H),IsCycleDecomposition H D∧lengths D=a:=by
  classical
  let f:G →g H:=⟨r,fun {x y} h=>(hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective),?_,(lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc,if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y),(hr _ _).mpr ?_,?_⟩
    · simpa using (mem_edgeFinset.mp he:H.Adj x y)
    · change s(r (r.symm x),r (r.symm y))=_
      simp
end BHP
end
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V:Type*} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
def walkTo (base:V):(u:V) → List V → Option (G.Walk u base)
  | u,[]=>if h:G.Adj u base then some (.cons h .nil) else none
  | u,v :: vs=>if h:G.Adj u v then (walkTo base v vs).map (.cons h) else none
def readCycle:List V → Option (Cycle G)
  | []=>none
  | u :: vs=>do
    let w ← walkTo G u u vs
    if h:w.edges.Nodup∧0 < w.length∧w.support.tail.Nodup then
      return ⟨u,w,(Walk.isCycle_def w).mpr ⟨⟨h.1⟩,fun eq=>by simp [eq] at h,h.2.2⟩⟩
    else none
def family (rows:List (List V)):Multiset (Cycle G):=↑(rows.filterMap (readCycle G))
def Covers (C:Multiset (Cycle G)):Prop :=
  ∀ x y:V,G.Adj x y → (C.filter fun c=>s(x,y)∈c.edges).card=1
instance [Fintype V] (C:Multiset (Cycle G)):Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y:V,G.Adj x y → (C.filter fun c=>s(x,y)∈c.edges).card=1))
theorem decompose [Fintype V] {C:Multiset (Cycle G)} (hc:Covers G C) :
    IsCycleDecomposition G C:=by
  intro e
  induction e using Sym2.ind with
  | h x y=>exact fun he=>hc x y (mem_edgeFinset.mp he)
end BHP.Certificate
end
section
namespace BHP
open SimpleGraph AlspachConjecture
def edgeBudget (n:ℕ):=if Odd n then n.choose 2 else n.choose 2 - n / 2
open Classical in
def Realizes (n:ℕ) (a:Multiset ℕ):Prop :=
  (Odd n → ∃ C:Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C∧lengths C=a) ∧
  (Even n → ∀ I:(completeGraph (Fin n)).Subgraph,I.IsPerfectMatching →
    ∃ C:Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C∧lengths C=a)
def AlspachHolds (n:ℕ):Prop :=
  ∀ a:Multiset ℕ,(∀ x∈a,3 ≤ x∧x ≤ n) → a.sum=edgeBudget n → Realizes n a
structure IsAncestorList (n:ℕ) (a:Multiset ℕ):Prop where
  bounds:∀ x∈a,3 ≤ x∧x ≤ n
  total:a.sum=edgeBudget n
  middle:(a.filter (fun x=>6 ≤ x∧x < n)).card ≤ 1
  fives_fours:3 ≤ a.count 5 → 2 * a.count 4+6 ≤ n
  fives_threes:2 ≤ a.count 5 → 3 * a.count 3+10 ≤ n
  mixed:1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3+9 ≤ n
  four_gap:1 ≤ a.count 4 → ∀ x,n ≤ x+2 → x < n → a.count x=0
  five_gap:1 ≤ a.count 5 → ∀ x,n ≤ x+4 → x < n → a.count x=0
def middleSum (n:ℕ) (a:Multiset ℕ) :=
  (a.filter (fun x=>6 ≤ x∧x < n)).sum
theorem sum_by_length {n:ℕ} (hn:6 ≤ n) (a:Multiset ℕ)
    (hb:∀ x∈a,3 ≤ x∧x ≤ n) :
    a.sum=3*a.count 3+4*a.count 4+5*a.count 5+middleSum n a+n*a.count n:=by
  induction a using Multiset.induction_on with
  | empty=>simp [middleSum]
  | cons x a ih =>
    have h:=hb x (by simp)
    have hsum:=ih (fun y hy=>hb y (by simp [hy]))
    simp only [Multiset.sum_cons,middleSum,Multiset.filter_cons,
      Multiset.count_cons] at *
    split_ifs <;> simp_all only [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one,
      Nat.add_zero] <;> omega
theorem middleSum_le {n:ℕ} {a:Multiset ℕ} (ha:IsAncestorList n a)
    {d:ℕ} (hd:∀ x∈a,6 ≤ x → x < n → x ≤ d):middleSum n a ≤ d:=by
  let s:=a.filter (fun x=>6 ≤ x∧x < n)
  have hs:s.card ≤ 1:=ha.middle
  change s.sum ≤ d
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Multiset.card_eq_zero.mp h]
  · obtain ⟨x,hx⟩:=Multiset.card_eq_one.mp (show s.card=1 by omega)
    have hm:x∈s:=by simp [hx]
    obtain ⟨hm,hl,hu⟩:=Multiset.mem_filter.mp hm
    simpa [hx] using hd x hm hl hu
end BHP
end
section
namespace BHP
def shape (n t f p k:ℕ):Multiset ℕ :=
  Multiset.replicate t 3+Multiset.replicate f 4+Multiset.replicate p 5 +
    (if k=0 then 0 else {k})+{n}
theorem one_ham_shape {n:ℕ} (hn:15 ≤ n) {a:Multiset ℕ}
    (ha:IsAncestorList n a) (hh:a.count n=1) :
    ∃ k,(k=0∨6 ≤ k∧k < n∧k∈a) ∧
      a=shape n (a.count 3) (a.count 4) (a.count 5) k:=by
  let s:=a.filter (fun x=>6 ≤ x∧x < n)
  have hs:s.card ≤ 1:=ha.middle
  have hshape:a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5+s+{n}:=by
    ext x
    simp only [s,Multiset.count_add,Multiset.count_replicate,Multiset.count_filter,
      Multiset.count_singleton]
    have hb:=ha.bounds x
    by_cases hm:x∈a
    · have h:=hb hm
      split_ifs <;> simp_all <;> omega
    · have hz:=Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩:=Multiset.card_eq_one.mp (show s.card=1 by omega)
    have hmem:k∈s:=by simp [hk]
    obtain ⟨hm,hl,hu⟩:=Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k≠0 by omega] using hshape⟩
theorem triangles_and_one_length {n:ℕ} (hn:15 ≤ n) {a:Multiset ℕ}
    (ha:IsAncestorList n a) (hh:a.count n=1) (ht:2 ≤ a.count 3)
    (hf:a.count 4=0) (hp:a.count 5=0) :
    ∃ t k,0 < t∧3 ≤ k∧k < n∧a=Multiset.replicate t 3+{k}+{n}:=by
  obtain ⟨k,hk,he⟩:=one_ham_shape hn ha hh
  rcases hk with rfl|⟨hl,hu,_⟩
  · refine ⟨a.count 3 - 1,3,by omega,by decide,by omega,?_⟩
    have hc:Multiset.replicate (a.count 3) 3=Multiset.replicate (a.count 3-1) 3+{3}:=by
      rw [← Multiset.replicate_one (a:=3),← Multiset.replicate_add]
      congr 1
      omega
    simpa [shape,hf,hp,hc] using he
  · exact ⟨a.count 3,k,by omega,by omega,hu,by simpa [shape,hf,hp,show k≠0 by omega] using he⟩
end BHP
end
section
namespace BHP
open SimpleGraph
def pairMatching {m k:ℕ} (q:Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts:=Set.univ
  Adj x y:=(q x).1=(q y).1∧(q x).2≠(q y).2
  adj_sub:=by intro x y h he;subst y;exact h.2 rfl
  edge_vert:=by simp
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
theorem pairMatching_perfect {m k:ℕ} (q:Fin m ≃ Fin k × Bool) :
    (pairMatching q).IsPerfectMatching:=by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1,!(q x).2),?_,?_⟩
  · change (q x).1=_∧(q x).2≠_
    simp
  · intro y hy
    change (q x).1=(q y).1∧(q x).2≠(q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h:(q x).2 <;> cases h':(q y).2 <;> simp_all)
theorem matching_coordinates {n:ℕ} (I:(completeGraph (Fin n)).Subgraph)
    (hI:I.IsPerfectMatching) :
    ∃ e:Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q,I.Adj (e p) (e q)↔p.1=q.1∧p.2≠q.2:=by
  classical
  let mate (u:Fin n):=(Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u):I.Adj u (mate u):=(Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u):mate (mate u)=u:=hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u):u≠mate u:=I.adj_sub (hm u)
  let R:={u:Fin n // u < mate u}
  let label:R × Bool → Fin n:=fun (u,b)=>if b then mate u else u
  have inject:Function.Injective label:=by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    have hu:=u.property
    have hv:=v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h,hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h,hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject:Function.Surjective label:=by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩,false),rfl⟩
    · exact ⟨(⟨mate u,by rwa [hi]⟩,true),hi u⟩
  let e:=Equiv.ofBijective label ⟨inject,surject⟩
  have hcard:=Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  let r:Fin (n/2) ≃ R:=Fintype.equivOfCardEq (by simp only [Fintype.card_fin];omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e,?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c))↔i=j∧b≠c
  have other:mate (label (r i,b))=label (r i,!b):=by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h':=hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha:=@inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha),by
      have:=congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl,h⟩
    have hb:c=!b:=by cases b <;> cases c <;> simp_all
    rw [hb,← other]
    exact hm _
end BHP
end
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture
def graph (n:ℕ):SimpleGraph (Fin n) where
  Adj x y:=x≠y∧(n % 2=1∨x.val / 2≠y.val / 2)
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.imp id Ne.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
instance (n:ℕ):DecidableRel (graph n).Adj :=
  fun x y=>inferInstanceAs (Decidable (x≠y∧(n % 2=1∨x.val/2≠y.val/2)))
def code {n:ℕ}:Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b=>Nat.pair (min a.val b.val) (max a.val b.val),
    fun a b=>by dsimp;rw [min_comm a.val,max_comm a.val]⟩
private theorem code_inj {n:ℕ}:Function.Injective (@code n):=by
  intro e d h
  induction e using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h c d =>
      change Nat.pair (min a.val b.val) (max a.val b.val) =
        Nat.pair (min c.val d.val) (max c.val d.val) at h
      rw [Nat.pair_eq_pair] at h
      rw [Sym2.eq_iff]
      simp only [Fin.ext_iff]
      omega
private def pathOK {n} (b:Fin n):Fin n → List (Fin n) → Prop
  | u,[]=>(graph n).Adj u b
  | u,v :: vs=>(graph n).Adj u v∧pathOK b v vs
private instance {n} (b u:Fin n) (vs:List (Fin n)):Decidable (pathOK b u vs):=by
  induction vs generalizing u with
  | nil=>exact inferInstanceAs (Decidable ((graph n).Adj u b))
  | cons v vs ih =>
    letI:=ih v
    exact inferInstanceAs (Decidable ((graph n).Adj u v∧pathOK b v vs))
private def path {n} (b:Fin n):(u:Fin n) → (vs:List (Fin n)) →
    pathOK b u vs → (graph n).Walk u b
  | _,[],h=>.cons h .nil
  | _,v::vs,h=>.cons h.1 (path b v vs h.2)
private def edgeList {n} (b:Fin n):Fin n → List (Fin n) → List (Sym2 (Fin n))
  | u,[]=>[s(u,b)]
  | u,v::vs=>s(u,v) :: edgeList b v vs
private theorem path_edges {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).edges=edgeList b u vs:=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
private theorem path_support {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).support=u :: (vs ++ [b]):=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
def codes {n}:List (Fin n) → List ℕ
  | []=>[]
  | u :: vs=>(edgeList u u vs).map code
def valid {n} (row:List (Fin n)):Bool :=
  match row with
  | []=>false
  | u :: vs=>decide (pathOK u u vs∧(vs ++ [u]).Nodup∧(codes (u::vs)).Nodup)
private theorem row_cycle {n} (row:List (Fin n)) (h:valid row=true) :
    ∃ c:Cycle (graph n),c.length=row.length∧c.edges.map code=codes row:=by
  cases row with
  | nil=>contradiction
  | cons u vs =>
    obtain ⟨ha,hv,he⟩:=of_decide_eq_true h
    let w:=path u u vs ha
    have hs:w.support=u :: (vs ++ [u]):=path_support ..
    have hw:w.edges=edgeList u u vs:=path_edges ..
    have hl:=w.length_support
    simp only [hs,List.length_cons,List.length_append,List.length_nil] at hl
    refine ⟨⟨u,w,Walk.isCycle_def w |>.mpr ⟨⟨?_⟩,?_,?_⟩⟩,?_,?_⟩
    · rw [hw]
      exact List.Nodup.of_map _ he
    · intro hn
      simp [hn] at hl
    · simpa only [hs,List.tail_cons] using hv
    · change w.length=vs.length+1
      omega
    · exact congrArg _ hw
def expected (n:ℕ):List ℕ :=
  (List.range n).flatMap fun j =>
    ((List.range j).filter fun i=>n % 2 == 1 || i/2 != j/2).map fun i=>Nat.pair i j
private theorem expected_count {n} {u v:Fin n} (h:(graph n).Adj u v) :
    (expected n).count (code s(u,v))=1:=by
  have aux (x y:ℕ) (hy:y < n) (hxy:x < y) (ha:n%2=1∨x/2≠y/2) :
      (expected n).count (Nat.pair x y)=1:=by
    rw [expected,List.count_flatMap]
    have step (j:ℕ):List.count (Nat.pair x y)
        (((List.range j).filter fun i=>n%2 == 1 || i/2 != j/2).map fun i=>Nat.pair i j) =
          if j=y then 1 else 0:=by
      split_ifs with hj
      · subst j
        apply List.count_eq_one_of_mem
        · exact (List.nodup_range.filter _).map (fun _ _ eq=>(Nat.pair_eq_pair.mp eq).1)
        · simp [List.mem_map,Nat.pair_eq_pair,hxy,ha]
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map,Nat.pair_eq_pair,hj]
    simp only [Function.comp_def,step]
    have flags (xs:List ℕ) :
        (xs.map (fun j=>(if j=y then 1 else 0:ℕ))).sum=xs.count y:=by
      induction xs with
      | nil=>rfl
      | cons u us ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq]
        omega
    rw [flags]
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hy)
  change (expected n).count (Nat.pair (min u.val v.val) (max u.val v.val))=1
  rcases lt_trichotomy u.val v.val with hu|hu|hu
  · simpa [min_eq_left hu.le,max_eq_right hu.le] using aux _ _ v.isLt hu h.2
  · exact (h.1 (Fin.ext hu)).elim
  · simpa [min_eq_right hu.le,max_eq_left hu.le] using aux _ _ u.isLt hu (h.2.imp id Ne.symm)
private theorem family_of_rows {n} (rows:List (List (Fin n)))
    (h:∀ r∈rows,valid r=true) :
    ∃ C:Multiset (Cycle (graph n)),lengths C=↑(rows.map List.length) ∧
      ∀ e,coverage C e=(rows.flatMap codes).count (code e):=by
  classical
  induction rows with
  | nil=>exact ⟨0,rfl,by simp [coverage]⟩
  | cons r rs ih =>
    obtain ⟨c,hl,he⟩:=row_cycle r (h _ (by simp))
    obtain ⟨D,hD,hc⟩:=ih (fun s hs=>h s (by simp [hs]))
    refine ⟨c ::ₘ D,?_,fun e=>?_⟩
    · simp only [lengths,Multiset.map_cons,List.map_cons,hl]
      exact congrArg (Multiset.cons r.length) hD
    · rw [coverage_cons,hc,List.flatMap_cons,List.count_append,← he,
        List.count_map_of_injective _ _ code_inj]
      split_ifs with hm
      · rw [List.count_eq_one_of_mem (l:=c.edges) c.isCycle.edges_nodup hm]
      · rw [List.count_eq_zero_of_not_mem hm]
private def mask:List ℕ → ℕ
  | []=>0
  | x :: xs=>(1 <<< x) ||| mask xs
private theorem mem_mask (xs:List ℕ) (e:ℕ) :
    (mask xs).testBit e=true↔e∈xs:=by
  induction xs with
  | nil=>simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl
private def consume:ℕ → List ℕ → Bool
  | m,[]=>m == 0
  | m,x :: xs=>m.testBit x && consume (m ^^^ (1 <<< x)) xs
private theorem count_consume {xs:List ℕ} {m:ℕ} (h:consume m xs=true) (e:ℕ) :
    xs.count e=if m.testBit e then 1 else 0:=by
  induction xs generalizing m with
  | nil =>
    have hm:m=0:=by simpa [consume] using h
    simp [hm]
  | cons x xs ih =>
    simp only [consume,Bool.and_eq_true] at h
    obtain ⟨hx,rest⟩:=h
    have hc:=ih rest
    by_cases he:x=e
    · subst x
      simp [Nat.testBit_xor,Nat.one_shiftLeft,hx] at hc ⊢
      exact hc
    · simp [Nat.testBit_xor,Nat.one_shiftLeft,he] at hc ⊢
      exact hc
theorem certified {n} (rows:List (List (Fin n)))
    (hv:rows.all valid=true)
    (hc:consume (mask (expected n)) (rows.flatMap codes)=true) :
    ∃ C:Multiset (Cycle (graph n)),IsCycleDecomposition _ C∧lengths C=↑(rows.map List.length):=by
  obtain ⟨C,hL,hE⟩:=family_of_rows rows (List.all_eq_true.mp hv)
  refine ⟨C,(decomposition_iff_coverage _).mpr ?_,hL⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hm:(mask (expected n)).testBit (code s(u,v))=true :=
      (mem_mask _ _).2 (List.count_pos_iff.mp (by rw [expected_count (mem_edgeFinset.mp he)];decide))
    rw [hE,count_consume hc,hm]
    rfl
end BHP.SmallishVerifier
end
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture
private def pairCoordinates {n:ℕ} (h:Even n):Fin n ≃ Fin (n/2) × Bool where
  toFun x:=(⟨x.val / 2,by obtain ⟨k,hk⟩:=h;omega⟩,decide (x.val % 2=1))
  invFun:=fun (i,b)=>⟨2*i.val+b.toNat,by cases b <;> simp <;> omega⟩
  left_inv:=by
    intro x
    apply Fin.ext
    by_cases hx:x.val % 2=1 <;> simp [hx] <;> omega
  right_inv:=by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]
    omega
private theorem transfer {n:ℕ} {a:Multiset ℕ} {C:Multiset (Cycle (graph n))}
    (hC:IsCycleDecomposition _ C) (hL:lengths C=a):Realizes n a:=by
  classical
  constructor
  · intro ho
    refine transport_decomposition (Equiv.refl _) ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨_))↔u≠v
    simp [Nat.odd_iff.mp ho]
  · intro he I hI
    obtain ⟨r,hr⟩:=matching_coordinates I hI
    let q:=pairCoordinates he
    let g:=q.trans r
    refine transport_decomposition g ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨u.val/2≠v.val/2)) ↔
      g u≠g v∧¬ I.Adj (r (q u)) (r (q v))
    rw [hr,g.injective.ne_iff]
    have hp:(q u).1=(q v).1↔u.val/2=v.val/2:=Fin.ext_iff
    have hn:n%2≠1:=by obtain ⟨k,hk⟩:=he;omega
    simp only [hn,false_or]
    constructor
    · exact fun h=>⟨h.1,fun hh=>h.2 (hp.mp hh.1)⟩
    · rintro ⟨hne,hm⟩
      exact ⟨hne,fun h=>hm ⟨hp.mpr h,fun hs=>hne (q.injective (Prod.ext (hp.mpr h) hs))⟩⟩
structure Key where
  t:ℕ
  f:ℕ
  p:ℕ
  k:ℕ
  deriving DecidableEq,BEq,Repr
def Key.lengths (v:Key) (n:ℕ):List ℕ :=
  List.replicate v.t 3 ++ List.replicate v.f 4 ++ List.replicate v.p 5 ++
    (if v.k=0 then [] else [v.k]) ++ [n]
private theorem shape_eq (v:Key) (n:ℕ) :
    (v.lengths n:Multiset ℕ)=shape n v.t v.f v.p v.k:=by
  by_cases h:v.k=0 <;> simp only [Key.lengths,shape,h,if_true,if_false,← Multiset.coe_add,
    Multiset.coe_replicate,Multiset.coe_singleton]
  rfl
private def unpack (n:ℕ) [NeZero n]:ℕ → ℕ → List (Fin n)
  | 0,_=>[]
  | l+1,w=>Fin.ofNat n (w%32) :: unpack n l (w/32)
def verify (n:ℕ) [NeZero n] (v:Key) (words:List ℕ):Bool :=
  let rows:=(v.lengths n).zipWith (unpack n) words
  rows.all valid && consume (mask (expected n)) (rows.flatMap codes) &&
    rows.map List.length == v.lengths n
theorem verify_sound (n:ℕ) [NeZero n] (v:Key) (words:List ℕ)
    (h:verify n v words=true):Realizes n (shape n v.t v.f v.p v.k):=by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨C,hC,hL⟩:=certified _ h.1.1 h.1.2
  exact transfer hC (hL.trans ((congrArg (fun l:List ℕ=>(l:Multiset ℕ)) h.2).trans (shape_eq v n)))
end BHP.SmallishVerifier
end
section
namespace BHP
private theorem tangent (n t:ℕ):2*t*n ≤ n*n+t*t:=by
  have h:2*(t:ℤ)*n ≤ (n:ℤ)*n+(t:ℤ)*t:=by nlinarith [sq_nonneg ((n:ℤ)-t)]
  exact_mod_cast h
private theorem odd_budget {n:ℕ} (h:Odd n) :
    2 * edgeBudget n+n=n*n:=by
  obtain ⟨k,rfl⟩:=h
  rw [edgeBudget,if_pos (show Odd (2*k+1) from ⟨k,rfl⟩),Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  rw [show (2*k+1)*(2*k)=((2*k+1)*k)*2 by ring,Nat.mul_div_cancel _ (by decide)]
  ring
private theorem even_budget {n:ℕ} (hn:1 ≤ n) (h:Even n) :
    2 * edgeBudget n+2*n=n*n:=by
  obtain ⟨k,rfl⟩:=h
  rw [edgeBudget,if_neg (show ¬ Odd (k+k) by grind),Nat.choose_two_right]
  rw [show (k+k)*(k+k-1)=(k*(k+k-1))*2 by ring,Nat.mul_div_cancel _ (by decide)]
  have h1:1 ≤ k+k-1:=by omega
  have h2:k ≤ k*(k+k-1):=by simpa using Nat.mul_le_mul_left k h1
  have h3:k*(k+k-1)+k=k*(k+k):=by
    rw [← Nat.mul_succ];congr 1;omega
  have h4:(k+k)*(k+k)=2*(k*(k+k)):=by ring
  omega
private theorem middle_bounds {n:ℕ} {a:Multiset ℕ} (ha:IsAncestorList n a) :
    middleSum n a ≤ n-1 ∧
    (1 ≤ a.count 4 → middleSum n a ≤ n-3) ∧
    (1 ≤ a.count 5 → middleSum n a ≤ n-5):=by
  refine ⟨middleSum_le ha (by intros;omega),?_,?_⟩
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp:=Multiset.count_pos.mpr hx
    have:=ha.four_gap h x
    omega
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp:=Multiset.count_pos.mpr hx
    have:=ha.five_gap h x
    omega
theorem zero_odd_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (ho:Odd n) (ha:IsAncestorList n a) (hh:a.count n=0) :
    (n-1)/2 ≤ a.count 3∨(n+1)/2 ≤ a.count 4∨(n-1)/2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_zero,Nat.add_zero,ha.total] at hs
  have he:=odd_budget ho
  have hk:=(middle_bounds ha).1
  have ht:=tangent n 15
  obtain ⟨k,hk'⟩:=ho
  omega
theorem zero_even_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (he:Even n) (ha:IsAncestorList n a) (hh:a.count n=0) :
    (n-2)/2 ≤ a.count 3∨(n-2)/2 ≤ a.count 4∨n-2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_zero,Nat.add_zero,ha.total] at hs
  have hb:=even_budget (by omega) he
  obtain ⟨hk,_,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 16
  obtain ⟨k,hk'⟩:=he
  omega
def Smallish (n fours fives:ℕ):Prop :=
  (n∈([15,16,17,18,19,20,22,24,26]:List ℕ)) ∧
    3 ≤ fives∧(n=24 → 2 ≤ fours)
theorem one_odd_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (ho:Odd n) (ha:IsAncestorList n a) (hh:a.count n=1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (n-5)/2 ≤ a.count 3∨(n-3)/2 ≤ a.count 4∨(3*n-11)/2 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_one,ha.total] at hs
  have hb:=odd_budget ho
  obtain ⟨hk,hk4,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 15
  have ht':=tangent n 21
  obtain ⟨k,hk'⟩:=ho
  by_cases hsml:3 ≤ a.count 5∧n ≤ 19
  · left
    simp only [Smallish,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · right
    omega
theorem one_even_threshold {n:ℕ} {a:Multiset ℕ} (hn:15 ≤ n)
    (he:Even n) (ha:IsAncestorList n a) (hh:a.count n=1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (3*n-14)/2 ≤ a.count 3∨(n-2)/2 ≤ a.count 4∨2*n-9 ≤ a.count 5:=by
  have hs:=sum_by_length (by omega:6 ≤ n) a ha.bounds
  rw [hh,Nat.mul_one,ha.total] at hs
  have hb:=even_budget (by omega) he
  obtain ⟨hk,hk4,hk5⟩:=middle_bounds ha
  have h4:=ha.fives_fours
  have h3:=ha.fives_threes
  have ht:=tangent n 16
  have ht':=tangent n 24
  have ht'':=tangent n 28
  obtain ⟨k,hk'⟩:=he
  by_cases hsml:3 ≤ a.count 5∧n ≤ 26∧(n=24 → 2 ≤ a.count 4)
  · left
    simp only [Smallish,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · right
    omega
end BHP
end
section
namespace BHP.SmallishVerifier
def keys (n:ℕ):List Key :=
  (List.range ((n-10)/3+1)).flatMap fun t =>
  (List.range ((n-6)/2+1)).flatMap fun f =>
  (List.range (n-4)).flatMap fun k =>
  let p:=(edgeBudget n - (n+3*t+4*f+k))/5
  if (k=0∨6 ≤ k)∧(n=24 → 2 ≤ f)∧3 ≤ p ∧
      3*t+4*f+5*p+k+n=edgeBudget n then
    [⟨t,f,p,k⟩]
  else []
theorem smallish_key {n:ℕ} {a:Multiset ℕ} (hn:17 ≤ n)
    (ha:IsAncestorList n a) (hh:a.count n=1) (hs:Smallish n (a.count 4) (a.count 5)) :
    ∃ v∈keys n,a=shape n v.t v.f v.p v.k:=by
  obtain ⟨k,hk,he⟩:=one_ham_shape (by omega) ha hh
  obtain ⟨_,hp,h24⟩:=hs
  have ht:=ha.fives_threes (by omega:2 ≤ a.count 5)
  have hf:=ha.fives_fours hp
  have hkm:k ≤ n-5:=by
    rcases hk with rfl | ⟨_,hku,hkm⟩
    · omega
    · have:=ha.five_gap (by omega) k
      have:=Multiset.count_pos.mpr hkm
      omega
  have hsum:=(congrArg Multiset.sum he).symm.trans ha.total
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at hsum
  have ht':3*a.count 3+4*a.count 4+5*a.count 5+k+n=edgeBudget n:=by
    split_ifs at hsum <;> simp only [Multiset.sum_zero,Multiset.sum_singleton] at hsum <;> omega
  have heq:(edgeBudget n - (n+3*a.count 3+4*a.count 4+k))/5=a.count 5:=by omega
  refine ⟨⟨_,_,_,k⟩,?_,he⟩
  simp only [keys,List.mem_flatMap,List.mem_range]
  refine ⟨a.count 3,by omega,a.count 4,by omega,k,by omega,?_⟩
  rw [heq,if_pos ⟨hk.imp id (fun h=>h.1),h24,hp,ht'⟩]
  exact List.mem_singleton_self _
end BHP.SmallishVerifier
end
section
namespace BHP.SmallishVerifier.Order26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0:{ ws:List ℕ // verify 26 ⟨0,0,56,6⟩ ws=true } :=
  ⟨[5483539,6304464,13290950,24548675,22306201,21052658,10073131,26321073,24957131,
   117069,1317356,12821203,21780517,17982478,4481709,21247532,21284115,16554674,
   26390094,25939265,17470208,15768136,3816760,23276295,18515235,1870212,239345,
   25678850,3198180,10628537,21506509,6868077,8099920,19276144,3675916,9969750,
   24661364,24598688,15737651,6000649,3885365,21021174,18076834,12030147,11996409,
   2447378,11159127,18551082,14128344,7429806,1652238,4658576,14363721,11175975,
   20003460,15485737,521940362,713263604168568350887514905435381815001],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0:Realizes 26 (shape 26 0 0 56 6) :=
  verify_sound 26 ⟨0,0,56,6⟩ words0.val words0.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1:{ ws:List ℕ // verify 26 ⟨0,0,55,11⟩ ws=true } :=
  ⟨[15313680,4548258,24588517,8922894,9885285,8969880,9841139,14844490,9015306,
   26744084,14358664,3166288,6626615,13646424,13766224,16101922,1345911,23378604,
   19194983,18048245,14192354,20746708,1495217,16045841,577269,19087060,25182451,
   23212074,18076164,25362700,2267830,4500527,24446991,1662184,17290379,23106120,
   5283235,21169834,14715147,24554724,16016818,20651469,23870885,24959096,8587715,
   23081166,11713923,11543669,11061936,8132386,10605097,18657931,19948902,20321858,
   6391408,17788336687407156,317835239451126501714940994504130994912],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1:Realizes 26 (shape 26 0 0 55 11) :=
  verify_sound 26 ⟨0,0,55,11⟩ words1.val words1.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2:{ ws:List ℕ // verify 26 ⟨0,0,54,16⟩ ws=true } :=
  ⟨[21322095,11538487,5856568,1255213,8718787,25680044,13928042,25373872,6062403,
   20040232,16918732,18042903,2251435,10007234,17222454,13076661,10786549,20009238,
   20615590,2145863,22551608,3167693,17440200,7058446,4831755,13909016,11802642,
   16800535,3707119,18077748,8046917,8106456,10900206,23679142,21400313,7684717,
   26712744,14203179,23191025,11043119,10065348,9177472,19353720,12720235,2104953,
   22531617,19407969,11293025,12838019,16818319,26320241,5301937,13230457,8475954,
   555363743771125094629593,911150767645266059438517834034441446915],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2:Realizes 26 (shape 26 0 0 54 16) :=
  verify_sound 26 ⟨0,0,54,16⟩ words2.val words2.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3:{ ws:List ℕ // verify 26 ⟨0,0,53,21⟩ ws=true } :=
  ⟨[8428662,2463054,1684778,23378191,23399180,10754159,13799032,22446831,3556585,
   5723751,19383350,15126673,13919862,2379142,18983436,314822,18109145,21761038,
   1581794,13741066,176943,6964245,21046807,6793002,4807904,5781880,24602182,
   9621131,7428556,25431573,18554347,4893249,14242929,26646711,25481262,9841412,
   1821897,8786645,21518361,18521218,2539891,26399787,5751026,18592915,1870508,
   26464580,5818388,15871224,2608640,266456,19683536,12291117,13346379,30001729903931955728322010692664,
   101046426056608241042831316200457553680],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3:Realizes 26 (shape 26 0 0 53 21) :=
  verify_sound 26 ⟨0,0,53,21⟩ words3.val words3.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4:{ ws:List ℕ // verify 26 ⟨0,1,55,7⟩ ws=true } :=
  ⟨[693604,9883724,16132178,20200153,23210568,22807152,6957523,3583496,1197266,
   21792150,21750483,5299569,1673424,16285928,22262562,14238976,14757553,21283920,
   6609121,22024835,24946914,23177649,20087537,12324007,19612391,10227927,25735695,
   19049067,4437746,23089613,6771978,23234822,15077817,14423443,21531851,5711385,
   16115379,22461623,7464080,25628052,24390771,10984097,21238055,1507670,16950026,
   10264338,12785064,17392643,2109793,2251881,1162328,7815183,23772459,15290852,
   11254825,1631437,13710426709,956763839062646764926635534680224186786],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4:Realizes 26 (shape 26 0 1 55 7) :=
  verify_sound 26 ⟨0,1,55,7⟩ words4.val words4.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5:{ ws:List ℕ // verify 26 ⟨0,1,54,12⟩ ws=true } :=
  ⟨[563306,17378541,8407078,4955481,23085706,10887736,24578832,6018634,13064231,
   18588128,18438457,14289257,6619603,4478353,15238212,18450191,20983270,4243648,
   297175,20065321,19293432,22654158,12324436,5972078,16047682,26683653,16418437,
   11259113,13707872,4864364,13808273,26328727,17243727,4312242,19096845,12657414,
   20586543,25313367,12078809,2936950,9590578,25593235,3153461,1884430,9855153,
   7513876,14099575,14329347,2728293,13975275,4544199,5790080,25860534,18562274,
   3397132,161488594227205334,900034510437626689648480118153496977410],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5:Realizes 26 (shape 26 0 1 54 12) :=
  verify_sound 26 ⟨0,1,54,12⟩ words5.val words5.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6:{ ws:List ℕ // verify 26 ⟨0,1,53,17⟩ ws=true } :=
  ⟨[117253,8978821,13939503,9167097,21496370,14994986,17865140,23253283,24208404,
   11200136,24951306,13319351,1507766,22058419,18033080,15852865,10880755,15973105,
   10799523,18273861,18230567,23267929,20155045,25493766,16376994,3291553,20658240,
   5020391,8763125,9031760,9945465,4253225,4853472,15360488,5254858,24483602,
   3691992,17411564,3386449,3362190,4819279,23757112,12726024,10728100,21183495,
   24627344,14165671,8623300,4269112,13260824,19271339,6672432,18915414,6609454,
   26768336153753416160938768,142944834480322996567062654520115933376],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6:Realizes 26 (shape 26 0 1 53 17) :=
  verify_sound 26 ⟨0,1,53,17⟩ words6.val words6.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7:{ ws:List ℕ // verify 26 ⟨0,2,54,8⟩ ws=true } :=
  ⟨[49765,316208,11540911,17508007,4953428,18033945,9495218,12229329,11831897,
   24544947,26393827,23469707,20725897,239092,24663598,8133078,20078951,19947594,
   1772996,6960264,2799396,26937870,6335657,8882583,23512852,22839820,5922375,
   13910354,8628693,25484847,12618386,13640233,6039661,24330663,16374352,13207557,
   26709730,25283954,742546,11317382,24916609,8504652,9907338,2330731,15743201,
   6931599,5525616,18416960,20766061,26423745,12880945,24630368,2264648,21448881,
   14953176,16122538,495068567827,876014162651396094924221194923690537328],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7:Realizes 26 (shape 26 0 2 54 8) :=
  verify_sound 26 ⟨0,2,54,8⟩ words7.val words7.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0:List Key:=[⟨0,0,56,6⟩,⟨0,0,55,11⟩,⟨0,0,54,16⟩,⟨0,0,53,21⟩,⟨0,1,55,7⟩,⟨0,1,54,12⟩,⟨0,1,53,17⟩,⟨0,2,54,8⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0:∀ v∈keys0,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0,(List.forall_mem_cons.mpr ⟨case1,(List.forall_mem_cons.mpr ⟨case2,(List.forall_mem_cons.mpr ⟨case3,(List.forall_mem_cons.mpr ⟨case4,(List.forall_mem_cons.mpr ⟨case5,(List.forall_mem_cons.mpr ⟨case6,(List.forall_mem_cons.mpr ⟨case7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8:{ ws:List ℕ // verify 26 ⟨0,2,53,13⟩ ws=true } :=
  ⟨[819593,765074,10066027,23346823,8503589,15378449,17578791,25268659,9787438,
   10989074,7952803,711267,23891544,9510927,22647176,26984113,18546764,25339944,
   5314609,20385866,14703687,19249861,4514356,8102700,24654033,4969696,23482692,
   12760810,25298516,17053442,19932712,24756705,6608462,23187810,5353523,9691875,
   10730609,5484193,21510327,2727329,26915301,11735717,12172876,24324521,1579732,
   10947144,2932145,4718961,12342713,3490222,1874424,6947250,26878180,26744467,
   25573638,239902039457087026,346225780645759116737587973511085988267],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8:Realizes 26 (shape 26 0 2 53 13) :=
  verify_sound 26 ⟨0,2,53,13⟩ words8.val words8.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9:{ ws:List ℕ // verify 26 ⟨0,2,52,18⟩ ws=true } :=
  ⟨[105824,349487,26303725,26492501,7897426,625420,11607318,8948172,17214580,
   6573517,26853578,12110598,21180996,21152014,12060697,23694375,24942639,3604614,
   5974261,790256,17861190,23581225,14203459,11154441,5318033,15752601,7883411,
   8140960,5294346,4972975,9478516,5454953,4935728,12758163,22581504,1890988,
   10589604,22095908,19258841,18565427,25467567,3541640,25738613,1750648,12833546,
   15413383,24750497,5020974,2834532,17128873,18650391,16363269,22141143,26753385,
   255294365305150964283934400,603563847430085758078709148589029625386],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9:Realizes 26 (shape 26 0 2 52 18) :=
  verify_sound 26 ⟨0,2,52,18⟩ words9.val words9.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10:{ ws:List ℕ // verify 26 ⟨0,3,53,9⟩ ws=true } :=
  ⟨[122886,53712,533067,14466705,3489876,6706541,23364236,17949740,23256722,
   175854,15746220,9582101,17883879,5848789,4802146,2438240,14362868,10527270,
   17917559,21137064,25547055,8181968,22032498,4530982,3423287,21192214,14769481,
   7978670,7750241,13722208,23869568,9551074,22599811,5872298,24385997,16501510,
   2514063,9841458,25451125,6472258,26370388,15044662,20187181,7944459,17973258,
   591161,26577591,3685931,22451460,1409251,5714183,10970515,6611378,25339244,
   7651992,9870483,16894374922021,1091615598400327021545971827115113629456],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10:Realizes 26 (shape 26 0 3 53 9) :=
  verify_sound 26 ⟨0,3,53,9⟩ words10.val words10.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11:{ ws:List ℕ // verify 26 ⟨0,3,52,14⟩ ws=true } :=
  ⟨[133750,558898,5578,22470248,2635574,10244429,2605770,7525906,1429903,
   26218993,24592721,25725202,3579187,451063,21290353,26759212,12899906,4299120,
   22172266,22063310,20991751,14233611,11804100,533301,205289,13702353,3680052,
   25320630,20175212,3874986,1533124,6796564,18071182,14752179,21576118,19959157,
   26988715,12130978,19371556,12324583,25442693,7460234,16459123,3725006,2113207,
   6828598,1638679,26546469,7382560,9920550,4467468,25238935,20455204,8424227,
   3328716,128345366914917253888,271517688431918775104391411776107978424],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11:Realizes 26 (shape 26 0 3 52 14) :=
  verify_sound 26 ⟨0,3,52,14⟩ words11.val words11.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12:{ ws:List ℕ // verify 26 ⟨0,3,51,19⟩ ws=true } :=
  ⟨[819505,46660,40623,15518433,15736184,5871884,4479596,7820596,111852,
   5441076,15302936,10034924,24828352,9777967,3917029,9515045,809298,24251641,
   1360459,6984331,23890374,3526166,2529615,23518482,8850768,3454517,15094832,
   4205107,6293879,26745409,3737921,23158055,18191896,23726860,22287699,23574281,
   17447236,26478218,18008463,8455946,17138317,3971568,438053,21487208,11682920,
   15128361,18026258,22395064,8968335,25833587,2785799,20604034,4677254,20167853,
   7054445174008539389812159831,311918236354954720659586657126427780520],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12:Realizes 26 (shape 26 0 3 51 19) :=
  verify_sound 26 ⟨0,3,51,19⟩ words12.val words12.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13:{ ws:List ℕ // verify 26 ⟨0,4,54,0⟩ ws=true } :=
  ⟨[297228,173591,349325,12746,1297716,20288620,6702688,26643937,14753142,
   24756238,25643275,702777,15742740,19312132,26436172,5947727,24367512,19532501,
   4679174,26959923,9154181,9541956,4557288,25413957,4598528,22842732,11313159,
   18037908,20589102,14139860,16958753,23167149,1183349,19993135,13340327,24631545,
   14180627,1232642,10788354,3737800,7522349,5984526,4957688,1384689,772630,
   19095168,22103752,6669321,13911721,1154540,1789271,11999417,3729040,26368386,
   13850338,22390351,25278897,23669798,859476008447405606811609284817967176003],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13:Realizes 26 (shape 26 0 4 54 0) :=
  verify_sound 26 ⟨0,4,54,0⟩ words13.val words13.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14:{ ws:List ℕ // verify 26 ⟨0,4,52,10⟩ ws=true } :=
  ⟨[738738,115300,470279,344536,20370990,4448998,25800102,12591828,25183885,
   6467250,12257591,16866644,5309651,2902419,14804306,632141,5970281,17549321,
   2327846,25568840,24956236,1643626,16783033,22430135,5825032,14880185,21470596,
   26824964,24138867,24386212,10718850,9101603,1780195,23594649,5578809,19121775,
   23199820,11655636,9018542,13402598,2792740,3933548,11617561,18330937,13807652,
   10126774,13163567,3166417,10699121,16096901,1512017,20602358,8889794,17481477,
   14687957,385162,567890499023954,1071387321521777552045082606568612282850],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14:Realizes 26 (shape 26 0 4 52 10) :=
  verify_sound 26 ⟨0,4,52,10⟩ words14.val words14.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15:{ ws:List ℕ // verify 26 ⟨0,4,51,15⟩ ws=true } :=
  ⟨[601816,704805,627929,347671,14451320,7693669,17065711,4930904,18983641,
   13052463,15355120,1483225,4407697,706277,17830392,5646872,1423959,7617614,
   16569453,12802323,26381671,26359856,16329395,3688696,25175531,2365561,12953138,
   4819348,10572485,23692462,17991990,10492584,21772720,22517810,4509874,14223716,
   6903849,21540525,3908224,22741220,22341271,7446543,15238231,4721356,25208983,
   8433675,12701749,25364905,2667765,8001974,465271,20683081,2327652,3711369,
   14394835,6460523138072533385229,328850925287290192304545823720640414281],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15:Realizes 26 (shape 26 0 4 51 15) :=
  verify_sound 26 ⟨0,4,51,15⟩ words15.val words15.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1:List Key:=[⟨0,2,53,13⟩,⟨0,2,52,18⟩,⟨0,3,53,9⟩,⟨0,3,52,14⟩,⟨0,3,51,19⟩,⟨0,4,54,0⟩,⟨0,4,52,10⟩,⟨0,4,51,15⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1:∀ v∈keys1,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8,(List.forall_mem_cons.mpr ⟨case9,(List.forall_mem_cons.mpr ⟨case10,(List.forall_mem_cons.mpr ⟨case11,(List.forall_mem_cons.mpr ⟨case12,(List.forall_mem_cons.mpr ⟨case13,(List.forall_mem_cons.mpr ⟨case14,(List.forall_mem_cons.mpr ⟨case15,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16:{ ws:List ℕ // verify 26 ⟨0,4,50,20⟩ ws=true } :=
  ⟨[395801,639092,640750,375361,11557337,6825706,20027128,3613323,9119309,
   22544940,21368295,4967847,25396486,5709185,20011695,24707393,22174029,1611958,
   23581475,19611833,25271368,11091204,22841368,15480108,6338900,26425351,10567077,
   18627597,24529035,9020561,17372395,19926052,18567243,21291408,11130096,11983055,
   19576966,24327312,20089401,7605585,680665,21568817,19158104,10885496,12127781,
   9232037,409320,11174031,11320489,1877442,25703492,20129132,296581,3912757,
   644198004151693076645883400622,109721838439688031800302376690520856599],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16:Realizes 26 (shape 26 0 4 50 20) :=
  verify_sound 26 ⟨0,4,50,20⟩ words16.val words16.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17:{ ws:List ℕ // verify 26 ⟨0,5,52,6⟩ ws=true } :=
  ⟨[177263,515316,690200,461172,767781,26763905,20044237,1133797,6870194,
   3309929,15381593,23310965,13387350,534567,9906991,13421041,6673794,5902795,
   4249868,17010772,6925898,9684618,4761206,7132387,20716814,25264781,613651,
   11690705,15205495,723114,11777224,18998900,25678958,13248018,14179378,24744216,
   10588743,11274551,20109505,6303797,13641473,13779051,18465448,1421486,2594993,
   15278513,10279957,13982223,10169861,3713096,12038360,24190406,15754785,19174133,
   9070287,13357257,10748047,843395592,855210257302902727497211028122697246134],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17:Realizes 26 (shape 26 0 5 52 6) :=
  verify_sound 26 ⟨0,5,52,6⟩ words17.val words17.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18:{ ws:List ℕ // verify 26 ⟨0,5,51,11⟩ ws=true } :=
  ⟨[51300,838312,369303,731284,238615,1391720,16439417,12740208,2860462,
   3326232,10752073,11854261,23442675,26577957,6653677,10033966,12815970,10125776,
   19059064,17896680,17467188,538178,22091889,24582549,3487349,18878698,19440823,
   11548135,25564422,21598927,25661953,18229034,24923174,8008501,8800770,26750455,
   16275648,17006871,6624725,25254688,13718276,12600942,21084705,6854416,1778895,
   19543751,7800241,13340961,25645622,16125349,20432011,5889365,23662789,10070019,
   15010280,15409739,22539313582513930,158916295161594675087541943808153039184],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18:Realizes 26 (shape 26 0 5 51 11) :=
  verify_sound 26 ⟨0,5,51,11⟩ words18.val words18.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19:{ ws:List ℕ // verify 26 ⟨0,5,50,16⟩ ws=true } :=
  ⟨[182563,307274,230789,525419,500129,23342576,10936691,19966742,16333507,
   20349058,23731275,26794674,6751029,3966503,3473812,22288172,6739052,23481473,
   21346449,25270596,21176900,17620650,24912396,15090997,2153742,374328,4396391,
   16035416,20697263,1426616,17545509,7686680,2898262,18945485,10894341,2406095,
   18519778,18179136,22264450,14158084,20978157,764563,24546886,20384912,26846734,
   12866340,7969330,16486001,591056,21470953,9584312,9645878,26476781,21584033,
   20627688,952456402066443718467625,331614173940889680469895003163832355849],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19:Realizes 26 (shape 26 0 5 50 16) :=
  verify_sound 26 ⟨0,5,50,16⟩ words19.val words19.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20:{ ws:List ℕ // verify 26 ⟨0,5,49,21⟩ ws=true } :=
  ⟨[606916,471575,634659,374935,265588,2150584,314029,26738884,4557290,
   26828551,472578,17831221,23701258,26436008,9937282,4829488,9088787,19311656,
   19045793,26936622,3168658,3474070,18616707,4889057,16897423,23256877,15412482,
   17914059,7397859,4307138,12069317,10167015,708146,23631669,11255601,16421965,
   21169484,24429953,17050215,6465772,21056207,22565336,19996215,20403949,7344427,
   26223380,6888589,21272914,18285736,15741107,4464113,3825048,3592521,6939696,
   32113464978697449338017758252770,945956429539341510249330167878569441880],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20:Realizes 26 (shape 26 0 5 49 21) :=
  verify_sound 26 ⟨0,5,49,21⟩ words20.val words20.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21:{ ws:List ℕ // verify 26 ⟨0,6,51,7⟩ ws=true } :=
  ⟨[739404,549252,209187,217672,87444,89753,23448089,17544363,10258163,
   14927915,18888023,23563302,23225720,24816933,4673066,11551185,23079080,1467594,
   8013282,13885585,4481697,7452267,3868850,5362094,5739136,4885842,1484263,
   1552744,4838967,245860,301589,24923308,20755814,17178323,8792846,2236072,
   17996547,20163087,12585266,1709776,26561559,5946000,26321137,9574993,13052563,
   16548045,563688,16078132,24620680,10176257,8165129,7048206,24426603,14246389,
   25600514,19999425,14715318,15659213346,574613669033316151354779929199407991140],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21:Realizes 26 (shape 26 0 6 51 7) :=
  verify_sound 26 ⟨0,6,51,7⟩ words21.val words21.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22:{ ws:List ℕ // verify 26 ⟨0,6,50,12⟩ ws=true } :=
  ⟨[741647,71265,13009,402917,111412,832834,20292399,8981653,12265989,
   8107210,12670535,4773192,25600044,17155878,14306016,12944170,14830865,15205138,
   6761893,23504193,12860049,15379693,2835008,1890985,13775503,1222342,4726903,
   6445076,8041553,3352373,5837088,20587895,6069354,19217965,25533161,24830594,
   2458744,7390806,15489125,16115137,5492052,2741448,23256462,24955087,3691246,
   14924930,4214314,24385281,20234488,478627,25362928,7496233,16138851,25493736,
   1200498,22069327,328537808341342290,662462589782205133216312818239322663672],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22:Realizes 26 (shape 26 0 6 50 12) :=
  verify_sound 26 ⟨0,6,50,12⟩ words22.val words22.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23:{ ws:List ℕ // verify 26 ⟨0,6,49,17⟩ ws=true } :=
  ⟨[771074,801283,428720,732719,179889,386497,1664247,12660502,19418317,
   18553870,20195565,19554567,25516290,18665763,23724193,16342119,1289649,22295139,
   22166935,15423076,3614464,7132515,1155202,6987403,12704039,6883808,5968208,
   157392,14864946,21012911,26745322,3979023,2343273,1563952,11188485,3744500,
   25814512,22186592,1453241,19173944,404104,2666708,5645638,16921783,11545047,
   4784888,2824464,26629545,301817,14751884,14301815,1840371,18173416,19254565,
   4303265,23816604108305019071449492,201132431977012775463002373202235896340],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23:Realizes 26 (shape 26 0 6 49 17) :=
  verify_sound 26 ⟨0,6,49,17⟩ words23.val words23.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2:List Key:=[⟨0,4,50,20⟩,⟨0,5,52,6⟩,⟨0,5,51,11⟩,⟨0,5,50,16⟩,⟨0,5,49,21⟩,⟨0,6,51,7⟩,⟨0,6,50,12⟩,⟨0,6,49,17⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2:∀ v∈keys2,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16,(List.forall_mem_cons.mpr ⟨case17,(List.forall_mem_cons.mpr ⟨case18,(List.forall_mem_cons.mpr ⟨case19,(List.forall_mem_cons.mpr ⟨case20,(List.forall_mem_cons.mpr ⟨case21,(List.forall_mem_cons.mpr ⟨case22,(List.forall_mem_cons.mpr ⟨case23,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24:{ ws:List ℕ // verify 26 ⟨0,7,50,8⟩ ws=true } :=
  ⟨[67349,590102,746092,631111,115296,205616,702080,6952023,1347346,
   21768740,2772146,5812248,7941870,7660597,13939026,26642803,16918575,11964145,
   10970611,24271216,20241635,23899349,15950912,14198213,16451723,5943047,25933026,
   175153,16040344,23385843,24131988,23268692,23629610,8176907,1776774,1511911,
   1448119,19369657,5353601,13772560,15309379,19027569,199268,3194891,5026280,
   19355031,18341144,9055623,25593102,19180053,13896214,21468432,21573817,10991046,
   7899456,21446825,297430,225086559565,432917030032004006504705351343154823991],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24:Realizes 26 (shape 26 0 7 50 8) :=
  verify_sound 26 ⟨0,7,50,8⟩ words24.val words24.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25:{ ws:List ℕ // verify 26 ⟨0,7,49,13⟩ ws=true } :=
  ⟨[273807,201494,606567,265505,148175,141767,243233,20056326,9114700,
   9986323,19715397,15074932,3375639,7083241,6345122,1742200,13372585,18431508,
   19532387,3718830,25241063,24754532,11097369,15444516,15486496,26290894,5740974,
   4466723,1651214,217394,23773460,10159520,22109824,24386625,14462595,13995812,
   26238113,18210274,10740915,22431501,22396329,2710731,19351236,7866390,25169290,
   7979125,4515220,12736055,21489191,14394920,341615,172619,15777994,23499980,
   9902680,6412921,25781995350264665849,11218873142379485227423770444199930916],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25:Realizes 26 (shape 26 0 7 49 13) :=
  verify_sound 26 ⟨0,7,49,13⟩ words25.val words25.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26:{ ws:List ℕ // verify 26 ⟨0,7,48,18⟩ ws=true } :=
  ⟨[738785,264612,85015,665191,661170,638347,742197,13735179,3511530,
   20615717,18887277,3606732,1337048,6738295,1598071,14997836,19269871,13279553,
   13814517,25303406,17229398,10511600,2895520,8885261,1139858,26512577,11581156,
   5327065,24692852,12035857,7804192,727665,18301098,26975376,19234958,16989522,
   21486916,11767536,22057258,17441379,4270895,25412725,18224840,18262644,5296472,
   16852204,12894838,24576280,22321935,1151687,205268,25567328,23553135,15374881,
   9885771,98290627628267145025469973,21630021482445136306678063920807563343],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26:Realizes 26 (shape 26 0 7 48 18) :=
  verify_sound 26 ⟨0,7,48,18⟩ words26.val words26.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27:{ ws:List ℕ // verify 26 ⟨0,8,49,9⟩ ws=true } :=
  ⟨[724237,66273,185649,217130,773773,695044,395747,268417,21467214,
   17073578,8643250,16048519,2299632,19645673,21365942,2693174,7871178,20400901,
   2662741,12255824,12593617,26926435,21333540,13122223,12361346,17274116,7398531,
   444821,5342656,20041995,9784590,15786327,16098376,26738988,6753612,14133841,
   12965384,7419072,23902995,5561561,7963403,20989719,26303635,5792174,16557670,
   15442636,9094808,22450579,11676448,25286351,26643665,26808628,7506541,18191958,
   23377262,116964,1592818,3893577144567,684934521483824316212864618227648147629],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27:Realizes 26 (shape 26 0 8 49 9) :=
  verify_sound 26 ⟨0,8,49,9⟩ words27.val words27.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words28:{ ws:List ℕ // verify 26 ⟨0,8,48,14⟩ ws=true } :=
  ⟨[773537,728881,538351,627089,567959,254667,399075,380629,24183236,
   20201561,5825154,20129358,12296228,16417112,16926057,19446858,10704101,22307013,
   2905193,18296231,4706354,6443464,4489443,768708,8578563,14238153,5366795,
   1844881,4997474,26657894,5890448,13644586,21205676,13198378,8471855,16059968,
   5979512,6672493,6752864,8804772,24334505,16163399,1136359,21699058,8628022,
   25758103,10782151,9837109,1161391,23613056,1456469,800392,10774003,26576501,
   1788592,11010166,877892500957763438800,362885782132996754691680878104521325963],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case28:Realizes 26 (shape 26 0 8 48 14) :=
  verify_sound 26 ⟨0,8,48,14⟩ words28.val words28.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words29:{ ws:List ℕ // verify 26 ⟨0,8,47,19⟩ ws=true } :=
  ⟨[131499,416323,460585,727360,201455,540215,208620,91859,7522744,
   13110904,14261800,18275499,23149124,10967417,5461485,8564885,11641292,6593858,
   8094838,19711056,13788341,25726113,18240883,3981583,14696785,9800339,23630465,
   21213263,21284010,25534036,317932,26715187,18894159,12935444,8167566,22666350,
   22061776,13402386,8467927,19203209,12066209,87142,3956391,9545858,15205464,
   17564390,22822240,14176710,9789237,24790066,4986323,7411168,9884357,5872256,
   8603211,27647633274388781882755829869,586786180498229842094895238144888975626],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case29:Realizes 26 (shape 26 0 8 47 19) :=
  verify_sound 26 ⟨0,8,47,19⟩ words29.val words29.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words30:{ ws:List ℕ // verify 26 ⟨0,9,50,0⟩ ws=true } :=
  ⟨[134776,133359,302818,674359,210179,342645,565574,209647,645809,
   2577196,20076335,24304259,22068813,6907041,10007058,11657620,12354884,9450960,
   1449321,10785302,25756756,509267,1180430,6046792,3743177,25670242,7127542,
   4601863,23445731,15052913,5319886,5844647,19217826,375882,18645381,6373656,
   21151945,14295446,22340940,87830,9889014,14428403,16795796,1586355,8545750,
   24266457,25929897,11034669,20585515,8590034,5357184,9076846,14391953,24598035,
   22144271,5627477,10191059,18195169,13731079,937949628182104171347296453576112754466],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case30:Realizes 26 (shape 26 0 9 50 0) :=
  verify_sound 26 ⟨0,9,50,0⟩ words30.val words30.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words31:{ ws:List ℕ // verify 26 ⟨0,9,48,10⟩ ws=true } :=
  ⟨[18512,11876,201029,501537,427682,15784,799168,510594,255051,
   2864257,21128367,18917385,25598308,12649007,18145067,4678002,8491557,26772944,
   5719128,5265899,22487428,6313272,13882891,20229216,14358243,9037446,21548491,
   5839977,11820278,24466017,6347052,9682050,7808337,24797683,7517652,678279,
   16072867,17441827,26641134,4434742,24816204,10750166,20358346,22220584,23863522,
   1845648,24333552,5942676,21009795,22757585,18437932,8902066,17056883,24922927,
   14895811,4966160,20317462,129487977395730,345994510534360854947610472422969132468],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31:Realizes 26 (shape 26 0 9 48 10) :=
  verify_sound 26 ⟨0,9,48,10⟩ words31.val words31.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3:List Key:=[⟨0,7,50,8⟩,⟨0,7,49,13⟩,⟨0,7,48,18⟩,⟨0,8,49,9⟩,⟨0,8,48,14⟩,⟨0,8,47,19⟩,⟨0,9,50,0⟩,⟨0,9,48,10⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3:∀ v∈keys3,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24,(List.forall_mem_cons.mpr ⟨case25,(List.forall_mem_cons.mpr ⟨case26,(List.forall_mem_cons.mpr ⟨case27,(List.forall_mem_cons.mpr ⟨case28,(List.forall_mem_cons.mpr ⟨case29,(List.forall_mem_cons.mpr ⟨case30,(List.forall_mem_cons.mpr ⟨case31,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words32:{ ws:List ℕ // verify 26 ⟨0,9,47,15⟩ ws=true } :=
  ⟨[829547,427474,103751,246545,165472,819393,503076,396009,560537,
   9078804,23674644,13354304,15032369,20462764,7495117,9449104,20197977,16876932,
   23582086,21750457,8469191,5841225,1751216,4994612,6472707,24629867,11944657,
   5029427,17370374,19129762,2906729,3650318,21408142,443063,466229,16364897,
   12226631,22653635,22350386,5901927,8534821,23140993,9182960,13766440,16844000,
   5871970,9153038,7064655,19191992,9549529,9937272,23763524,18521737,18037092,
   7134250,14403599,4769290202700244622080,621751229428359341931497551753409873961],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case32:Realizes 26 (shape 26 0 9 47 15) :=
  verify_sound 26 ⟨0,9,47,15⟩ words32.val words32.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words33:{ ws:List ℕ // verify 26 ⟨0,9,46,20⟩ ws=true } :=
  ⟨[56435,535695,690564,578575,17737,648937,822762,459989,697061,
   18191654,12323053,17442247,3938484,13061873,20120280,25602112,26814158,15272131,
   5345838,6578839,9487065,22569260,20005604,21213361,8540512,8741421,10730531,
   4981993,6763638,2672781,23669357,22647833,7625111,9514229,10696172,18103955,
   12362115,614864,23119077,5778061,2864132,19092263,13943193,14692386,21697042,
   7360771,1329898,23401954,26758502,117139,25669303,19039917,14953508,16494293,
   26728676,375841142210866724498622735907,260945022108057801631252535774697084495],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case33:Realizes 26 (shape 26 0 9 46 20) :=
  verify_sound 26 ⟨0,9,46,20⟩ words33.val words33.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words34:{ ws:List ℕ // verify 26 ⟨0,10,48,6⟩ ws=true } :=
  ⟨[828627,41490,583343,741000,493061,262642,122540,530937,110212,
   133613,3183936,8947127,15046337,23896260,9189077,9999628,22037643,18305130,
   10563310,19339928,26330500,1804521,3443366,8633131,22065939,6006407,2155852,
   24314260,10752617,16114124,21149785,789093,14209605,16522761,9811621,24757465,
   25510257,3742067,2299286,25304752,25483829,24641828,3401134,24631520,8852034,
   8118994,26804844,19645676,17414164,16062503,17176995,14309890,1838579,14242960,
   5363714,9021583,1714763,13981129,436590919,578519741938206065110641286163948950632],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case34:Realizes 26 (shape 26 0 10 48 6) :=
  verify_sound 26 ⟨0,10,48,6⟩ words34.val words34.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words35:{ ws:List ℕ // verify 26 ⟨0,10,47,11⟩ ws=true } :=
  ⟨[401879,340344,283015,448006,791048,697899,152620,21970,433841,
   112720,1264938,2592329,17391722,15115622,13290638,2500082,3391665,7091849,
   3320364,23449685,2922241,450060,16074934,23144880,7362862,89355,5661293,
   7123572,680004,1790056,15929721,18436910,14461174,22522952,15968033,25645615,
   4775562,26496118,24936737,23665203,17139311,26763283,25891637,3520518,21007780,
   10967255,19154636,8816196,2727697,10202340,14243567,7387319,8737958,11699731,
   5913856,3918073,5734951,2449407074632006,978463938780755855248262345290909226296],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case35:Realizes 26 (shape 26 0 10 47 11) :=
  verify_sound 26 ⟨0,10,47,11⟩ words35.val words35.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words36:{ ws:List ℕ // verify 26 ⟨0,10,46,16⟩ ws=true } :=
  ⟨[646646,41142,312358,809268,733699,822027,578798,54547,264878,
   23335,23210002,16786759,8803819,2572425,21142009,16528936,22137111,25725996,
   12258023,16943497,25496882,14009987,14367476,4635019,572998,19326405,13714213,
   5282897,20579811,13916810,20391096,22330803,24261222,10552465,700002,3900838,
   17435123,4908226,19544385,24686597,15752780,4402936,3316864,26565939,25413205,
   11854275,16984789,13353332,17274209,16068711,6874168,10752592,8600153,21128582,
   20161952,20996359,142861410970705704070596,597230617470569510939395876188673608032],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case36:Realizes 26 (shape 26 0 10 46 16) :=
  verify_sound 26 ⟨0,10,46,16⟩ words36.val words36.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words37:{ ws:List ℕ // verify 26 ⟨0,10,45,21⟩ ws=true } :=
  ⟨[688519,51459,140633,314624,656178,558514,102609,528928,701062,
   699945,1333492,25862346,22632549,23617327,7344496,624138,25658547,2839281,
   7083467,22503536,11259108,1138441,17206290,5988921,9603536,15257113,4893300,
   21147694,20624654,2297453,2691480,15081540,3978965,4955606,19995908,504523,
   13939424,12691723,8179179,24419649,19672876,18158799,7457121,24323653,23890310,
   16077608,1262232,24498467,9182711,13828267,19342410,472630,21482221,17282200,
   5737137,9557531324530153068116792781221,1007276348458961286787770490367274232942],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case37:Realizes 26 (shape 26 0 10 45 21) :=
  verify_sound 26 ⟨0,10,45,21⟩ words37.val words37.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words38:{ ws:List ℕ // verify 26 ⟨1,0,55,8⟩ ws=true } :=
  ⟨[10679,26268269,20254934,19345453,5849386,15329000,5526089,8041041,17990441,
   1237604,8932833,12602437,14932267,11600325,6640171,24601680,3161299,23218528,
   7724801,18267457,24745458,26402191,4731189,23665451,1688599,9090339,18100866,
   6400024,26320278,3826037,25691848,25277607,10966512,9666978,19697952,26926568,
   21333303,22187728,18567402,7770370,7870105,6369393,7048776,15114256,2244151,
   23757912,23519790,16460354,12065171,13412619,22372646,7856818,25563246,2560565,
   15352230,21110377,4679894228,608106772607467146871585055698182103617],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case38:Realizes 26 (shape 26 1 0 55 8) :=
  verify_sound 26 ⟨1,0,55,8⟩ words38.val words38.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words39:{ ws:List ℕ // verify 26 ⟨1,0,54,13⟩ ws=true } :=
  ⟨[3570,13199091,11654852,5538606,6923018,1551075,11765784,3379853,17244397,
   15090247,8408548,24515248,7976108,21301302,613141,8896877,8988470,11592085,
   14784691,26580752,5971752,14986017,4837926,19006903,23701772,12637664,20754626,
   2631857,3712360,25417170,22109385,2818607,23449130,25831011,7396837,13844098,
   7856201,1578577,3550964,22460616,10593799,23637070,21434373,26886854,26659140,
   20981798,14362360,3294905,16108172,12654321,476432,24381063,14132996,15021067,
   22216805,18690564163793739443,157504635855704249531740441940112705680],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case39:Realizes 26 (shape 26 1 0 54 13) :=
  verify_sound 26 ⟨1,0,54,13⟩ words39.val words39.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys4:List Key:=[⟨0,9,47,15⟩,⟨0,9,46,20⟩,⟨0,10,48,6⟩,⟨0,10,47,11⟩,⟨0,10,46,16⟩,⟨0,10,45,21⟩,⟨1,0,55,8⟩,⟨1,0,54,13⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group4:∀ v∈keys4,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case32,(List.forall_mem_cons.mpr ⟨case33,(List.forall_mem_cons.mpr ⟨case34,(List.forall_mem_cons.mpr ⟨case35,(List.forall_mem_cons.mpr ⟨case36,(List.forall_mem_cons.mpr ⟨case37,(List.forall_mem_cons.mpr ⟨case38,(List.forall_mem_cons.mpr ⟨case39,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words40:{ ws:List ℕ // verify 26 ⟨1,0,53,18⟩ ws=true } :=
  ⟨[13958,4733042,102616,14459619,15861538,25220802,17209017,22791603,2676244,
   24907296,9020822,20714183,11746476,18220214,14428224,17976366,9095640,17417706,
   26951028,23676203,23389322,26411274,21266673,19271937,2410515,24942164,18663800,
   23547088,15515028,7687536,25330164,5589767,7447599,19632776,11649433,14391755,
   26464576,1822406,12097623,16027895,10535213,24284364,22138025,2375090,10597141,
   10957900,11570821,8852141,16864608,8627397,17272536,2137541,7733965,15374604,
   365175902230064571984430423,730441208117787621519830643670883361896],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case40:Realizes 26 (shape 26 1 0 53 18) :=
  verify_sound 26 ⟨1,0,53,18⟩ words40.val words40.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words41:{ ws:List ℕ // verify 26 ⟨1,1,54,9⟩ ws=true } :=
  ⟨[12459,117386,12046630,5954125,4562342,25445999,9822265,761001,6301880,
   21171510,19209880,11812244,13671818,14332024,14159008,607304,19937409,2346329,
   22855367,746083,6565935,21105913,13937207,4882511,12377429,24525589,6772819,
   23185162,10202229,6634929,1167442,17274073,23640432,11011758,20079784,13745172,
   23216869,21529776,3988087,20360773,22283714,26781056,20225497,17022258,24196564,
   5800290,21237825,26612136,11591123,9492752,14966258,23287404,796112,6840471,
   19108405,19284038,2547528222104,353624463373563279644872400310449608131],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case41:Realizes 26 (shape 26 1 1 54 9) :=
  verify_sound 26 ⟨1,1,54,9⟩ words41.val words41.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words42:{ ws:List ℕ // verify 26 ⟨1,1,53,14⟩ ws=true } :=
  ⟨[6443,598021,3562537,13081360,19610135,3792645,25799850,7713322,9124999,
   26391788,9686720,5509331,3674488,14162724,10142038,8174240,7423351,23911714,
   12734968,8933004,14850050,20400205,525386,14730656,19324376,22655321,16326093,
   21216889,4281929,23613478,23857637,18656744,6014540,22202116,3422548,12084320,
   21562609,20501864,25860424,14012486,2925911,16040163,8443636,509132,615927,
   3188881,13689140,9884782,8605858,20253824,20223012,23114407,12268882,6763203,
   2639979,66194721461011897007,523121497692232046004793292409287312994],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case42:Realizes 26 (shape 26 1 1 53 14) :=
  verify_sound 26 ⟨1,1,53,14⟩ words42.val words42.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words43:{ ws:List ℕ // verify 26 ⟨1,1,52,19⟩ ws=true } :=
  ⟨[25095,764309,10277475,8405028,20199430,24561896,2311923,21109772,18460462,
   25351692,25940206,22520523,3478183,4646162,15360675,24589350,13938819,19170986,
   15847856,18170661,16994347,5639529,14130789,663928,8741574,23579694,24634433,
   21582921,4572467,13842952,12958018,3169352,15904394,4655129,633065,10236932,
   15930068,5522474,23090977,17925602,12798134,7734434,9965318,583243,23662378,
   6667269,21550704,24266457,2702904,22465934,24427922,23299664,7778021,23715970,
   6333157152154713643291292752,53700820886775324694735892178775052792],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case43:Realizes 26 (shape 26 1 1 52 19) :=
  verify_sound 26 ⟨1,1,52,19⟩ words43.val words43.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words44:{ ws:List ℕ // verify 26 ⟨1,2,55,0⟩ ws=true } :=
  ⟨[13541,595288,281296,758489,24785225,11155185,12960481,19963918,26285679,
   24529103,3606288,16332944,6998369,2145586,11786039,3539668,24290920,6674873,
   14111759,18883658,3321473,10989345,9227364,18538787,4858529,363187,26401456,
   2857728,2772301,7985561,15078007,4708393,5440142,22462666,10261044,17371337,
   5507860,16966049,3591720,4629259,24724888,18995751,20716624,8858343,5811820,
   23403672,2663814,153061,10137878,12663343,14912857,18263161,12017781,13934080,
   18043104,15816899,21470258,17113294,90803039150624061399813528267257361619],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case44:Realizes 26 (shape 26 1 2 55 0) :=
  verify_sound 26 ⟨1,2,55,0⟩ words44.val words44.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words45:{ ws:List ℕ // verify 26 ⟨1,2,53,10⟩ ws=true } :=
  ⟨[2816,99112,576620,11683910,2270852,10136742,26379697,17176705,24789352,
   24330531,6936808,26327114,25933013,11256846,1828239,6297265,17546888,1854178,
   5496184,25364115,14106857,19203792,19158533,22353356,3190373,24584608,25824807,
   14335544,26464974,16339271,16888975,13818674,13962937,19342385,13865775,9516409,
   21056896,1464626,20449975,18492904,24257925,9953747,23088363,26739174,4919050,
   23279970,10231818,14360720,13253162,23867637,9800928,20186564,3758415,2345352,
   22168946,21179001,600749982666213,836675105471123899947221577739329083021],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case45:Realizes 26 (shape 26 1 2 53 10) :=
  verify_sound 26 ⟨1,2,53,10⟩ words45.val words45.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words46:{ ws:List ℕ // verify 26 ⟨1,2,52,15⟩ ws=true } :=
  ⟨[11913,538804,549331,5791153,1695021,15960441,3195571,21321495,20141080,
   8938822,9964935,15385609,5621865,1642603,22433047,3399224,7022731,12006481,
   23240844,1329327,16139861,18494180,6770929,10987214,13420833,10016856,5669506,
   3802797,18668563,8159374,19128752,74166,22389398,16501448,6831732,26529005,
   18890986,16173451,19533858,13962251,16928076,7119395,24588481,7093956,3643577,
   9185452,3605733,23704728,329477,485031,19368230,12280915,6367488,3838184,
   11241937,27587843394955416839845,607003042183099680870336234068412216082],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case46:Realizes 26 (shape 26 1 2 52 15) :=
  verify_sound 26 ⟨1,2,52,15⟩ words46.val words46.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words47:{ ws:List ℕ // verify 26 ⟨1,2,51,20⟩ ws=true } :=
  ⟨[18215,213805,647658,15130248,5458984,18212292,542895,596743,26972466,
   3419173,21062944,22414822,16876076,9208135,2426541,20166400,1880834,20483863,
   699912,1497424,4438735,23080529,10916212,12014277,12029558,12722789,18601069,
   1514130,18993685,12161059,9949990,6575351,16930279,6628416,4869816,3970060,
   14703721,18006638,18343617,24485580,3497031,8789175,3279062,19374414,16491952,
   17565321,11084484,2580821,25478226,12780851,13994388,24720558,22598405,13077193,
   211440418151302229237391833602,52677529692322321604628732571722275351],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case47:Realizes 26 (shape 26 1 2 51 20) :=
  verify_sound 26 ⟨1,2,51,20⟩ words47.val words47.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys5:List Key:=[⟨1,0,53,18⟩,⟨1,1,54,9⟩,⟨1,1,53,14⟩,⟨1,1,52,19⟩,⟨1,2,55,0⟩,⟨1,2,53,10⟩,⟨1,2,52,15⟩,⟨1,2,51,20⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group5:∀ v∈keys5,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case40,(List.forall_mem_cons.mpr ⟨case41,(List.forall_mem_cons.mpr ⟨case42,(List.forall_mem_cons.mpr ⟨case43,(List.forall_mem_cons.mpr ⟨case44,(List.forall_mem_cons.mpr ⟨case45,(List.forall_mem_cons.mpr ⟨case46,(List.forall_mem_cons.mpr ⟨case47,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words48:{ ws:List ℕ // verify 26 ⟨1,3,53,6⟩ ws=true } :=
  ⟨[21680,529064,361620,549523,13159621,10072256,19668584,26249453,4609113,
   22647544,5250638,10162405,3555567,24565447,23596491,5685554,25331168,5332630,
   6801549,6660857,22262089,19400995,25731882,6348466,759427,5760689,25218070,
   348206,25380072,3510584,13715139,11774421,10540036,13898290,13950419,14756428,
   1638838,15486294,24235826,9487372,7389987,6400278,11718338,6425858,2707896,
   7815369,10274260,16299351,8600364,11976017,20001135,11845120,5592552,1165036,
   842228,13255032,7057204,88357007,342170154264369471981456519245369970752],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case48:Realizes 26 (shape 26 1 3 53 6) :=
  verify_sound 26 ⟨1,3,53,6⟩ words48.val words48.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words49:{ ws:List ℕ // verify 26 ⟨1,3,52,11⟩ ws=true } :=
  ⟨[14404,211370,694632,308468,10211776,20000521,2872786,330928,16868929,
   18595250,22028397,18972742,1845397,12367108,6604023,17482964,20322432,17423698,
   7524042,10883621,1889572,10032912,2679495,3888503,21071048,5909942,1784087,
   24648485,15754568,25447079,8969008,23480559,24123832,4818294,21585316,23749778,
   9670255,13118757,15249657,3565173,446097,23609094,12958808,5669960,11116769,
   364018,11704817,25803043,16565348,5946690,666060,22415000,9111852,9484810,
   7715584,24940036,14231019204494754,113421882360418200185865386815077466548],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case49:Realizes 26 (shape 26 1 3 52 11) :=
  verify_sound 26 ⟨1,3,52,11⟩ words49.val words49.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words50:{ ws:List ℕ // verify 26 ⟨1,3,51,16⟩ ws=true } :=
  ⟨[20911,690508,34840,805367,20042276,22583571,17140196,26838569,10526894,
   2540716,11148872,24484946,2254167,15247456,3980501,17913881,637670,1659143,
   4789911,2384528,23877351,9553400,11275781,3184326,3329426,18441740,24761125,
   17245825,19086027,14330067,7819404,19614957,17229545,26454550,8042851,5679125,
   20980907,3609357,8541760,11820563,1874326,12098572,2759429,24536737,7482384,
   23503247,19175854,4937194,12362264,16353579,4209953,20721962,9574445,23371235,
   8850193,457752898673285241781294,330262621450245339070915494056271389157],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case50:Realizes 26 (shape 26 1 3 51 16) :=
  verify_sound 26 ⟨1,3,51,16⟩ words50.val words50.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words51:{ ws:List ℕ // verify 26 ⟨1,3,50,21⟩ ws=true } :=
  ⟨[19927,55531,349783,86318,10232002,19015210,21468855,5651981,24194592,
   13285976,23450409,12705300,25870407,26489967,14097995,1390769,16499990,7050027,
   19696109,11927637,7920033,26841194,15785129,26456270,23257536,6407562,20596950,
   18959600,19937001,12067507,16442577,9001635,4604360,9027884,3153238,11681344,
   3983115,24379544,13847668,16900292,15098932,25826511,14467778,11812165,10794548,
   10133126,25248918,14732708,1152072,20267064,15750567,10624288,12634291,6329856,
   11862624542108075492076855499890,899389935215422517797029089223327015430],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case51:Realizes 26 (shape 26 1 3 50 21) :=
  verify_sound 26 ⟨1,3,50,21⟩ words51.val words51.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words52:{ ws:List ℕ // verify 26 ⟨1,4,52,7⟩ ws=true } :=
  ⟨[24662,515080,361877,548109,579276,21438791,4317386,10804865,15850677,
   22328902,8454964,12102243,24597753,10032175,26730918,7619736,4502306,26354066,
   797348,24448557,16861241,15285387,3690917,11934354,3461612,8072385,15894838,
   17158917,21083377,20454521,14274734,15509267,19107880,6438931,14976675,11141497,
   23413416,24683699,20191687,17045185,447567,25728208,12836032,22654712,23726131,
   14007841,14763728,19019459,14737796,24717698,24525508,2429959,7710319,6867471,
   14472202,9193475,2463123,9888908736,135681829018126188783681090240064870113],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case52:Realizes 26 (shape 26 1 4 52 7) :=
  verify_sound 26 ⟨1,4,52,7⟩ words52.val words52.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words53:{ ws:List ℕ // verify 26 ⟨1,4,51,12⟩ ws=true } :=
  ⟨[3588,558297,538900,579687,468647,25219266,10964242,26386510,23355625,
   5262849,13326052,15407604,601208,15482531,15393857,15832644,26644039,6415403,
   12362070,2744672,23561817,19979857,6774417,4239701,18531053,3169449,2699285,
   24908879,21806635,20680228,7485125,16947883,562600,25770134,5877167,24947335,
   10565135,6565101,17112556,16800408,26529900,9837136,7972620,22056204,8431623,
   22465752,23145970,14230720,8969540,9588907,15248141,2860071,24521862,21046828,
   20619801,11123721,76577004863508176,400168027225197323460387240792950168847],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case53:Realizes 26 (shape 26 1 4 51 12) :=
  verify_sound 26 ⟨1,4,51,12⟩ words53.val words53.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words54:{ ws:List ℕ // verify 26 ⟨1,4,50,17⟩ ws=true } :=
  ⟨[9396,82218,45273,157059,269648,20589232,13715606,2117833,16519862,
   26842123,1152685,14792273,5848726,22069913,17582371,13380406,6785687,2799911,
   14683959,17367597,25535911,22338962,5295658,505109,12147462,8161551,22262232,
   24818232,24139818,23345521,1292482,3876404,1557751,22383302,637592,2240229,
   10683667,23448816,26751150,13252399,9841056,3772690,14757892,14437572,25465349,
   20244021,3706936,11099688,4429167,9051255,3489291,24755373,5440296,21345746,
   17870086,26979331670380304968178771,799095896477434769969233115371477028262],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case54:Realizes 26 (shape 26 1 4 50 17) :=
  verify_sound 26 ⟨1,4,50,17⟩ words54.val words54.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words55:{ ws:List ℕ // verify 26 ⟨1,5,51,8⟩ ws=true } :=
  ⟨[12427,639726,172493,737777,517579,771693,13995786,3707641,14190019,
   21599553,21778156,5934473,23289065,9771377,19309653,5644295,6899353,20437461,
   7622995,17614162,350475,8590935,4743206,14305734,10234927,8526893,10263989,
   16961610,20206819,4996105,14354575,13296782,6925952,20229814,3761568,16828903,
   13195315,3335876,3461584,2262327,15849477,8480067,18953728,10886519,16128789,
   23322636,6951253,15490538,2515982,23739672,22565600,7933986,25231916,20743844,
   5709368,18032130,8924337,210152737122,860437310558492514550927981660837785635],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case55:Realizes 26 (shape 26 1 5 51 8) :=
  verify_sound 26 ⟨1,5,51,8⟩ words55.val words55.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys6:List Key:=[⟨1,3,53,6⟩,⟨1,3,52,11⟩,⟨1,3,51,16⟩,⟨1,3,50,21⟩,⟨1,4,52,7⟩,⟨1,4,51,12⟩,⟨1,4,50,17⟩,⟨1,5,51,8⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group6:∀ v∈keys6,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case48,(List.forall_mem_cons.mpr ⟨case49,(List.forall_mem_cons.mpr ⟨case50,(List.forall_mem_cons.mpr ⟨case51,(List.forall_mem_cons.mpr ⟨case52,(List.forall_mem_cons.mpr ⟨case53,(List.forall_mem_cons.mpr ⟨case54,(List.forall_mem_cons.mpr ⟨case55,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words56:{ ws:List ℕ // verify 26 ⟨1,5,50,13⟩ ws=true } :=
  ⟨[7722,441669,45319,146029,18607,548281,3629420,22818951,22110753,
   22366606,2273998,24296242,10881305,7112847,6358769,796053,2767191,4491860,
   22652495,20683286,8590901,11031704,17079041,5497968,19139723,22204215,4473482,
   12100947,24248878,5545312,6423851,23346712,13097392,8752321,21407480,13634721,
   21247559,24479983,25442834,16548113,7461904,17402923,12046518,21266515,14099573,
   25409741,22748587,18557140,26387041,25677347,3582031,10279509,4769846,21803616,
   18225858,1376980,22172052318902925318,328664752657889743975316255354631082368],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case56:Realizes 26 (shape 26 1 5 50 13) :=
  verify_sound 26 ⟨1,5,50,13⟩ words56.val words56.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words57:{ ws:List ℕ // verify 26 ⟨1,5,49,18⟩ ws=true } :=
  ⟨[3478,201445,494002,644377,819883,760076,2264761,13240073,7414240,
   19616264,7461971,731628,10788384,12157233,9798866,13681223,1676302,10584148,
   19257610,4825515,24609874,5583305,4853173,26556973,363575,24780849,17158761,
   5850248,13817039,15115378,9950996,25792303,545880,15842100,13778168,9513110,
   22273313,13383833,20425966,20458038,6864386,11756780,24549496,25759976,16893113,
   18488661,23872590,12731077,15046406,12638640,19585228,11814711,15444752,1180293,
   13637971,158000353766892874651731753,533840168165285804715611642601508331874],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case57:Realizes 26 (shape 26 1 5 49 18) :=
  verify_sound 26 ⟨1,5,49,18⟩ words57.val words57.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words58:{ ws:List ℕ // verify 26 ⟨1,6,50,9⟩ ws=true } :=
  ⟨[6480,529125,494835,309029,740457,331116,674061,7857740,11178377,
   3917281,11537207,21551589,8553871,6469108,8764550,21355310,6801589,5595328,
   1411537,20976067,1855794,20604228,12100356,9474598,2645418,448850,8441047,
   16496693,22775304,25397419,6725250,7941738,8526858,12592741,9208526,14189067,
   3677938,9953301,9668240,23683623,14427282,15062726,756014,26358865,23481797,
   9028291,19565968,13408376,24795212,3153988,2702099,26249907,22430841,14915125,
   10994081,17587513,20363601,27153467124981,521381053144953958959668186198926874126],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case58:Realizes 26 (shape 26 1 6 50 9) :=
  verify_sound 26 ⟨1,6,50,9⟩ words58.val words58.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words59:{ ws:List ℕ // verify 26 ⟨1,6,49,14⟩ ws=true } :=
  ⟨[7628,207478,344502,53675,352450,254340,469537,2254003,14257289,
   25441732,24579417,3319111,15276052,15974873,24266317,11613241,12597795,301177,
   285144,25249815,22807794,1155145,2492148,6935617,13779061,1760051,20493545,
   20684592,24722952,18929800,2600613,22326276,7406283,18489976,21466553,12114406,
   7047733,18653367,6033136,12214979,20424203,19038892,16160072,16857716,19025302,
   21223954,24608873,18010511,566666,6696720,8854325,10038420,6462477,4541199,
   1397445,8798887,471885667825265713361,1038562801069202641986103260763629849289],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case59:Realizes 26 (shape 26 1 6 49 14) :=
  verify_sound 26 ⟨1,6,49,14⟩ words59.val words59.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words60:{ ws:List ℕ // verify 26 ⟨1,6,48,19⟩ ws=true } :=
  ⟨[22282,369742,43814,836037,142960,557176,419077,1859171,24598787,
   9547559,13862451,23888106,13947595,2831489,24518005,1461421,2925715,5943753,
   11555159,6915544,5027306,1716946,738963,22226500,12704258,18137774,23314436,
   9067827,12852335,8438114,16377505,16001412,16455952,19389611,15948945,24682061,
   469197,21565230,19665013,7411413,14893458,10604736,24196434,1794713,25695887,
   6041126,10802722,19053638,18415779,8540245,7987630,18106893,503064,399490,
   1810185,13022979013832399994864383667,383710476819124001185998397765523225206],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case60:Realizes 26 (shape 26 1 6 48 19) :=
  verify_sound 26 ⟨1,6,48,19⟩ words60.val words60.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words61:{ ws:List ℕ // verify 26 ⟨1,7,51,0⟩ ws=true } :=
  ⟨[9958,76068,306989,55438,479801,267686,545123,427362,24269056,
   19339041,10105368,9160022,16803425,8770730,16276642,16861736,11111181,7876023,
   26423556,24161076,20122165,17260150,24233162,11547333,7724835,8982273,2142695,
   14302485,442072,26501328,5539296,24919410,3663086,11091235,2827861,23890560,
   21603334,17074579,23679078,22529417,21160551,22748590,20289573,12765397,17978477,
   14234056,5454447,22268682,714116,18295446,25408245,18135819,10624544,11681100,
   3768552,5473424,4800947,18616417,3148246,558545395459334151873579160085708421494],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case61:Realizes 26 (shape 26 1 7 51 0) :=
  verify_sound 26 ⟨1,7,51,0⟩ words61.val words61.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words62:{ ws:List ℕ // verify 26 ⟨1,7,49,10⟩ ws=true } :=
  ⟨[16504,497964,181879,22260,239689,404723,721100,529515,21338860,
   2704439,5529812,12033778,25667266,25484613,2524846,9033042,21552914,5330221,
   8020368,17435841,8545719,7354945,8893817,15837974,16300192,7774754,12338568,
   1173227,19579597,14736019,20258827,1848788,3751094,564920,14820460,4930058,
   26564802,9053505,22154696,17290409,14211747,5638163,21299588,3728775,26804976,
   23662809,19089068,16915718,14881833,2641697,19118437,22855309,11667042,13657546,
   17982057,23323947,2608548,672918568418630,222997107989294810145783985045521042073],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case62:Realizes 26 (shape 26 1 7 49 10) :=
  verify_sound 26 ⟨1,7,49,10⟩ words62.val words62.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words63:{ ws:List ℕ // verify 26 ⟨1,7,48,15⟩ ws=true } :=
  ⟨[21721,376985,843186,667841,352457,533743,37223,444162,4404529,
   11579718,22648911,3300549,23115856,4512135,19534216,12335505,6760719,21168695,
   9493972,2831731,14705173,2690437,7521331,308016,3967245,23431718,20242489,
   22093546,15263043,9622562,3651184,15040580,20718307,15915796,828783,17441002,
   22462691,5624249,12605907,24627509,18169607,13965048,20582090,13356594,1322383,
   15295143,18562339,21711168,18879175,5524621,1643269,5924339,5839104,22430432,
   3422624,19585296,25092546987473312194193,26201974690984619098780948225419707815],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case63:Realizes 26 (shape 26 1 7 48 15) :=
  verify_sound 26 ⟨1,7,48,15⟩ words63.val words63.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys7:List Key:=[⟨1,5,50,13⟩,⟨1,5,49,18⟩,⟨1,6,50,9⟩,⟨1,6,49,14⟩,⟨1,6,48,19⟩,⟨1,7,51,0⟩,⟨1,7,49,10⟩,⟨1,7,48,15⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group7:∀ v∈keys7,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case56,(List.forall_mem_cons.mpr ⟨case57,(List.forall_mem_cons.mpr ⟨case58,(List.forall_mem_cons.mpr ⟨case59,(List.forall_mem_cons.mpr ⟨case60,(List.forall_mem_cons.mpr ⟨case61,(List.forall_mem_cons.mpr ⟨case62,(List.forall_mem_cons.mpr ⟨case63,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words64:{ ws:List ℕ // verify 26 ⟨1,7,47,20⟩ ws=true } :=
  ⟨[9581,115044,154060,614535,746953,655801,297571,398868,5515694,
   6752665,8412659,1586961,15774914,10260970,8966731,23781601,6015793,21226979,
   596249,8032694,20263493,23483890,23347942,9682959,1127538,24918357,13875759,
   4841780,16271911,7364983,25374826,21415265,20744566,9998544,23734341,18522231,
   2339350,14786145,13912373,3353173,23569155,179846,2228849,24526195,87084,
   5907193,9460485,6996435,15346869,14690539,8478017,10652708,16932147,6599425,
   11551865,181309408640794622884287270280,601187147729289627068345055543590851816],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case64:Realizes 26 (shape 26 1 7 47 20) :=
  verify_sound 26 ⟨1,7,47,20⟩ words64.val words64.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words65:{ ws:List ℕ // verify 26 ⟨1,8,49,6⟩ ws=true } :=
  ⟨[25321,148978,667343,800042,792150,309648,658898,647401,5543,
   2535174,26936744,21168761,12763183,13279572,9653045,21408228,20462370,6329133,
   17607830,16172619,18091051,442508,13175111,22479431,4966005,3441328,16277765,
   16484899,16792866,1512691,8851745,23757993,21028046,10946915,24773322,6560837,
   22395619,10488593,2790964,2140552,9162198,22373585,3950649,24530187,6015284,
   7457104,26783840,20436406,14230163,2839308,5002451,20256451,16977931,15237863,
   11842341,1850609,4473581,8174795,214637699,640867300172753954030095655212062040072],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case65:Realizes 26 (shape 26 1 8 49 6) :=
  verify_sound 26 ⟨1,8,49,6⟩ words65.val words65.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words66:{ ws:List ℕ // verify 26 ⟨1,8,48,11⟩ ws=true } :=
  ⟨[25770,427403,21198,308563,661965,120576,239736,244224,634070,
   25665646,16146694,1350195,10013413,22785092,12148776,16962999,416271,16364053,
   7082041,10982502,23774697,8036919,11199921,3292908,25691850,5914835,25727447,
   17989890,18887842,13709496,10244183,6720802,2121336,8162797,11836481,21081905,
   1739210,10144848,5713398,23088644,21731367,19026553,12069255,14985864,18912495,
   26513751,8837476,3772850,9018905,19350920,7625846,23629320,4442777,11097440,
   6295954,22499718,26231854,25662930137253346,671356526463599417966113167100202352948],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case66:Realizes 26 (shape 26 1 8 48 11) :=
  verify_sound 26 ⟨1,8,48,11⟩ words66.val words66.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words67:{ ws:List ℕ // verify 26 ⟨1,8,47,16⟩ ws=true } :=
  ⟨[26080,53035,688517,306900,103922,346777,220469,215051,571976,
   3358105,11050625,22554156,12324103,25666954,23354801,26649606,2306405,23283055,
   5771591,2789578,22368353,3401296,5878937,24531215,11656738,12665607,14768808,
   14245377,22596910,7430281,3885216,21356207,18667570,4753198,23322212,14697955,
   246419,23466090,13862661,8521738,19997040,19271271,25726258,11018863,14358254,
   15062803,21751296,14440742,25825326,2861492,15770701,26281128,11688973,21446853,
   8783064,20265205,26580770423544692020536,1037479474991924362459291853757324730423],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case67:Realizes 26 (shape 26 1 8 47 16) :=
  verify_sound 26 ⟨1,8,47,16⟩ words67.val words67.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words68:{ ws:List ℕ // verify 26 ⟨1,8,46,21⟩ ws=true } :=
  ⟨[6745,360772,348230,2308,822913,175411,267911,598415,725768,
   14763831,4660781,13320627,20646329,13852993,8590573,5320303,10235125,1311330,
   26520011,24715048,13116487,15406593,15371564,821999,18109446,8763107,17053703,
   6395457,22565266,614513,5822222,11747956,18419916,9677615,23777039,11111912,
   4718979,3756747,9922213,2697624,18485496,4969836,23288881,21433391,10183309,
   7844867,2448176,24757573,13797074,17280567,14106965,9570048,24779242,26631476,
   4818325,24392067120155088335345901062438,945135034852173557038155442143141573955],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case68:Realizes 26 (shape 26 1 8 46 21) :=
  verify_sound 26 ⟨1,8,46,21⟩ words68.val words68.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words69:{ ws:List ℕ // verify 26 ⟨1,9,48,7⟩ ws=true } :=
  ⟨[2833,510730,124368,9906,239011,200308,575853,725106,366000,
   178184,6632047,15279917,12880609,25173743,9657892,8508822,18531126,9048843,
   25364531,6897892,2733326,21739224,21450064,1744964,10628206,9815653,11778773,
   23258122,13669860,5452354,6664278,13961894,4462613,21152227,13141774,23707727,
   11325877,17929913,9897334,8881872,18308362,9197177,6848883,25277157,12310004,
   25690823,19644473,10236931,11997999,7963016,756788,19029290,9965967,18483429,
   10103539,499490,10732801,12826196,7556870322,543313306040115160151313877638965803216],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case69:Realizes 26 (shape 26 1 9 48 7) :=
  verify_sound 26 ⟨1,9,48,7⟩ words69.val words69.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words70:{ ws:List ℕ // verify 26 ⟨1,9,47,12⟩ ws=true } :=
  ⟨[19857,694769,317505,104203,410250,396705,220645,702605,840973,
   232981,21443657,24400356,17914996,12812843,7424325,20601646,19030733,14932226,
   9003660,5268193,4919091,12208846,6817369,11003401,2433520,26626242,14017843,
   17552683,23631596,7790388,7017997,14886672,22132738,25790854,10954161,774344,
   1885419,20615272,25414179,22756741,11248813,16791027,17866008,19341865,16529461,
   6938187,15261029,6644865,12044467,8749537,25221132,26460296,3646598,13295684,
   20991300,3490368,9459015,803897192553780299,112226711996745522217669974096318258415],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case70:Realizes 26 (shape 26 1 9 47 12) :=
  verify_sound 26 ⟨1,9,47,12⟩ words70.val words70.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words71:{ ws:List ℕ // verify 26 ⟨1,9,46,17⟩ ws=true } :=
  ⟨[13797,365332,308832,165015,82144,740081,596305,341448,429634,
   477433,17913903,14427765,836912,18112837,10205419,19176789,3696373,24325226,
   15342291,25683335,17155684,10880818,699880,13339670,26382082,26925476,12724239,
   9044134,26530966,5604816,6305961,16272502,11967991,17938836,26658867,12132531,
   11620536,23343470,12888112,21301558,19045519,9939476,5639381,14288081,20602376,
   1322695,13389282,6726320,1121911,13154387,22056078,25364625,3826951,22432280,
   25630848,578807,2725564097647714772540183,989103142540503639490328606335532456461],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case71:Realizes 26 (shape 26 1 9 46 17) :=
  verify_sound 26 ⟨1,9,46,17⟩ words71.val words71.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys8:List Key:=[⟨1,7,47,20⟩,⟨1,8,49,6⟩,⟨1,8,48,11⟩,⟨1,8,47,16⟩,⟨1,8,46,21⟩,⟨1,9,48,7⟩,⟨1,9,47,12⟩,⟨1,9,46,17⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group8:∀ v∈keys8,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case64,(List.forall_mem_cons.mpr ⟨case65,(List.forall_mem_cons.mpr ⟨case66,(List.forall_mem_cons.mpr ⟨case67,(List.forall_mem_cons.mpr ⟨case68,(List.forall_mem_cons.mpr ⟨case69,(List.forall_mem_cons.mpr ⟨case70,(List.forall_mem_cons.mpr ⟨case71,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words72:{ ws:List ℕ // verify 26 ⟨1,10,47,8⟩ ws=true } :=
  ⟨[8208,287078,365241,215556,800833,218743,376084,630048,563204,
   105164,565029,6372398,19611723,26424500,1182993,25732739,6622959,572579,
   16464112,23302445,3965393,14157459,25473674,8459602,672054,173514,11968965,
   25396599,4786956,6926512,15503639,11816745,22516417,9552266,12626062,23182737,
   1166679,20078242,11553187,15295152,11215253,21483286,9954355,19577196,2864950,
   1362086,2350649,7791114,2523380,21180440,2249130,10143319,5515768,24288665,
   22289782,13669998,14141685,774690,645876199075,576003884303479231649812536673823922948],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case72:Realizes 26 (shape 26 1 10 47 8) :=
  verify_sound 26 ⟨1,10,47,8⟩ words72.val words72.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words73:{ ws:List ℕ // verify 26 ⟨1,10,46,13⟩ ws=true } :=
  ⟨[24782,668164,670406,673483,361877,724005,514373,363026,106976,
   249216,6661,20290841,3586417,8729366,3321994,7902851,15275360,26514517,
   13051494,14814690,18092472,20076557,9853351,8464887,20988248,9548341,21615799,
   21218063,5686003,19186019,7938058,23138791,1249026,20660872,1531316,26413367,
   23905621,19282993,21809865,12045865,19317889,21561962,831716,4898217,20385456,
   26387204,25344245,24820050,12368141,25461426,1317353,6728420,24232203,7047978,
   1819861,1476857,19989249,17909204225645315609,396180853069282055152019813028946746534],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case73:Realizes 26 (shape 26 1 10 46 13) :=
  verify_sound 26 ⟨1,10,46,13⟩ words73.val words73.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words74:{ ws:List ℕ // verify 26 ⟨1,10,45,18⟩ ws=true } :=
  ⟨[14552,591234,665784,286837,828814,90118,98745,300240,637977,
   746868,296259,4462264,4622598,14410037,23569735,1233155,6966698,21390471,
   11022098,16482900,20129356,24713772,8829649,15327952,18080975,16442436,13099446,
   26493706,3677235,1267096,18586017,5324593,1202551,9870454,3904902,2560016,
   14919016,3825326,21809296,3527820,5611257,18533741,14847121,23663618,10096983,
   14126672,10575296,5492464,2469895,20644393,1558894,8410195,19442376,15015988,
   16821811,7848626,876863443669300308889715777,984094326821278579273044469522410291592],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case74:Realizes 26 (shape 26 1 10 45 18) :=
  verify_sound 26 ⟨1,10,45,18⟩ words74.val words74.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words75:{ ws:List ℕ // verify 26 ⟨2,0,56,0⟩ ws=true } :=
  ⟨[4567,2809,20134936,16788257,23763219,5282827,21577415,2396353,17072770,
   469649,5811445,26501458,1795466,4456657,4442635,10931505,17174250,13051567,
   3390612,5685452,20482820,14190023,11740601,7095749,3366255,3771089,5574050,
   10048783,13281521,5855639,3335701,397430,16883894,17239045,23869510,24371681,
   21808613,6892618,19019025,13262323,17062223,21354287,4929802,12640683,25854583,
   24722061,21292152,1638549,6739577,21503265,8789620,1424164,7626402,8454578,
   24666473,14364270,3446369,25758089,396920106458767609094498310476086581910],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case75:Realizes 26 (shape 26 2 0 56 0) :=
  verify_sound 26 ⟨2,0,56,0⟩ words75.val words75.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words76:{ ws:List ℕ // verify 26 ⟨2,0,54,10⟩ ws=true } :=
  ⟨[9263,15536,23398025,4529840,8534402,14985238,3727152,10032593,5019266,
   2923808,3638003,24479973,12891856,18211878,19408559,9157194,4787654,23465231,
   25830091,17422433,11586355,19107947,25308179,18417703,7888079,25637969,21398983,
   21364918,9634040,10080825,22387297,13098040,12832017,24269161,17255924,22201783,
   5317761,11801935,25186773,6733622,25278022,2302378,841316,17130598,18551200,
   9229042,25332752,8096525,17214920,3846407,11110897,15033026,5450123,23114325,
   5690508,18896152,711157045963491,1082002035455500148531711523053934777965],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case76:Realizes 26 (shape 26 2 0 54 10) :=
  verify_sound 26 ⟨2,0,54,10⟩ words76.val words76.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words77:{ ws:List ℕ // verify 26 ⟨2,0,53,15⟩ ws=true } :=
  ⟨[15127,1197,20360921,17383189,21571808,5490150,21384241,11593048,6685112,
   7442774,18567277,12001417,11702065,2120760,2742417,10209747,4605202,2788665,
   24629666,26984751,14976205,23342767,4561485,10667622,2441925,10095085,15511111,
   24231180,14818742,8442210,10781141,3497222,22270406,15260880,10159180,12161804,
   563928,14779781,22845060,20096565,16375143,3555603,8147161,16923832,16829187,
   8571274,10139367,13272217,8487449,10946688,2708502,13960688,11115919,287282,
   12079904,24313027450309105074408,983890628075575233061259130512520365396],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case77:Realizes 26 (shape 26 2 0 53 15) :=
  verify_sound 26 ⟨2,0,53,15⟩ words77.val words77.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words78:{ ws:List ℕ // verify 26 ⟨2,0,52,20⟩ ws=true } :=
  ⟨[12353,15799,1828373,10137828,21743181,7345891,16425609,17838201,5573428,
   26267172,23700589,6958893,10585586,25894964,22143558,23547974,13208235,4613749,
   591309,5880363,13701329,17400174,509028,16065718,5298873,1203792,11291886,
   10176919,4849864,21530026,11789587,2399410,13373972,6788569,24823182,22811762,
   19186152,23313483,800880,15882355,11032663,16403660,7422322,15375906,11577353,
   12918806,26228938,5333517,8619799,9182635,9867640,12884136,6398487,5810416,
   119670681094737150608995097359,949948092533269116826576786940592500217],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case78:Realizes 26 (shape 26 2 0 52 20) :=
  verify_sound 26 ⟨2,0,52,20⟩ words78.val words78.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words79:{ ws:List ℕ // verify 26 ⟨2,1,54,6⟩ ws=true } :=
  ⟨[15399,113,802326,11744041,14207192,18188964,4438402,14685443,6031863,
   22622215,21024428,24695590,14992427,3805456,19535233,16781890,9022645,26642705,
   1195557,11560438,5484914,6862998,9198932,15341879,9458195,21218643,25771409,
   24945008,16013765,15118067,1577593,25213130,26596818,3283469,26903638,2775159,
   2309728,4949337,9163890,21279979,10978029,600312,6997715,12893604,2352229,
   209974,22465642,22318480,23486029,14755152,3393825,12341731,268458,20160933,
   10626230,8872330,23315221,319588984,608892352342636184023428358408017363129],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case79:Realizes 26 (shape 26 2 1 54 6) :=
  verify_sound 26 ⟨2,1,54,6⟩ words79.val words79.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys9:List Key:=[⟨1,10,47,8⟩,⟨1,10,46,13⟩,⟨1,10,45,18⟩,⟨2,0,56,0⟩,⟨2,0,54,10⟩,⟨2,0,53,15⟩,⟨2,0,52,20⟩,⟨2,1,54,6⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group9:∀ v∈keys9,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case72,(List.forall_mem_cons.mpr ⟨case73,(List.forall_mem_cons.mpr ⟨case74,(List.forall_mem_cons.mpr ⟨case75,(List.forall_mem_cons.mpr ⟨case76,(List.forall_mem_cons.mpr ⟨case77,(List.forall_mem_cons.mpr ⟨case78,(List.forall_mem_cons.mpr ⟨case79,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words80:{ ws:List ℕ // verify 26 ⟨2,1,53,11⟩ ws=true } :=
  ⟨[774,25067,108083,20353272,12016817,12624452,22666248,21222547,19044641,
   6568739,5591392,2862356,21023762,1384152,4991188,11020068,9935246,23430319,
   10597737,8949271,24330265,4773903,21760598,6768747,14095457,2350415,23504492,
   17436366,5623017,7848075,26593702,24228425,248489,26628595,8491084,22219275,
   11044054,1873333,462609,673450,403725,21431369,8178222,22186608,18241261,
   16157241,11131577,22814784,16419528,18604423,4410126,8560153,8937651,12882629,
   24249842,14310448,28233617372590614,1090196160541996404692023169809139836685],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case80:Realizes 26 (shape 26 2 1 53 11) :=
  verify_sound 26 ⟨2,1,53,11⟩ words80.val words80.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words81:{ ws:List ℕ // verify 26 ⟨2,1,52,16⟩ ws=true } :=
  ⟨[21208,17454,20658,20764071,707097,16064684,10720866,2926353,12063145,
   24568306,17576515,20685451,13852680,23134713,11641071,18492013,10882214,15021587,
   1646663,2581784,24303630,547140,26575041,2701584,19455078,10137844,23167592,
   22513956,4232748,3279213,17477061,12325905,5538933,20075020,11752524,14990884,
   13639425,15902775,21379795,21796274,20502223,4563334,26337894,21186241,18139459,
   25517742,19013675,8183573,22652426,15359270,4922895,24361378,24336768,15764099,
   19704103,847044820160548802970347,412839715144189923837487417814473229632],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case81:Realizes 26 (shape 26 2 1 52 16) :=
  verify_sound 26 ⟨2,1,52,16⟩ words81.val words81.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words82:{ ws:List ℕ // verify 26 ⟨2,1,51,21⟩ ws=true } :=
  ⟨[6208,7316,691498,18155767,592529,5689110,1715338,14880791,10041088,
   21087950,14803025,10739912,16524985,25211621,2461153,20224663,1194760,21153368,
   6328045,10006887,9493762,19334858,22578542,15131751,3424339,8822257,17969931,
   8074325,26885280,19054979,15930416,4695496,24622758,4511747,6923051,9135634,
   20152811,24949386,26265991,4901570,16069992,7130282,11712599,22289943,25736714,
   22745712,21705005,16469676,429579,1683477,26542596,5491189,26390738,17256073,
   17757805912863867016886298685529,496804684631093598857585020327384160790],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case82:Realizes 26 (shape 26 2 1 51 21) :=
  verify_sound 26 ⟨2,1,51,21⟩ words82.val words82.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words83:{ ws:List ℕ // verify 26 ⟨2,2,53,7⟩ ws=true } :=
  ⟨[1677,18145,385351,671440,20060673,10194530,10269220,3827055,18154069,
   20367924,18997316,11166197,2858708,2375858,6415787,8619317,22123245,8006670,
   11244621,26544534,10521288,18046601,2669145,3627149,3886378,16079543,174233,
   8839622,22033574,12772896,11571886,14853480,20190854,17605368,12302672,1260982,
   633935,6036039,19682384,155688,23252489,3447169,14163246,12104949,6312534,
   8989809,3325072,738919,5950859,24663859,26266007,1511823,4472615,12681992,
   9838127,21450508,8136271,13226803726,451252648826529187586269213391649538802],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case83:Realizes 26 (shape 26 2 2 53 7) :=
  verify_sound 26 ⟨2,2,53,7⟩ words83.val words83.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words84:{ ws:List ℕ // verify 26 ⟨2,2,52,12⟩ ws=true } :=
  ⟨[14009,4847,648246,413330,6674154,12109888,3884520,5257933,3466480,
   2399895,25445760,3590328,25727027,2588933,697033,8791641,16359465,26327382,
   13716998,12048140,8866507,12665607,22194210,19400234,7122664,11126575,25644258,
   1233719,23285104,14850605,14719284,16920905,17270158,4445908,21186826,4513155,
   3813911,5013746,14911241,6064400,12207845,772784,22221417,21018360,144916,
   19671267,15388390,5976753,23140839,5348111,4469782,19248448,1416739,14750041,
   9994347,5486060,363260074061576341,256007877049589277824769010581456110380],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case84:Realizes 26 (shape 26 2 2 52 12) :=
  verify_sound 26 ⟨2,2,52,12⟩ words84.val words84.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words85:{ ws:List ℕ // verify 26 ⟨2,2,51,17⟩ ws=true } :=
  ⟨[5772,1202,461974,514307,20623912,17474674,1512167,20068106,13976302,
   1671567,11048008,4564152,3593707,691945,22207694,6693529,13386451,11618873,
   24172330,6567953,25381361,13674889,21075313,14149061,4754184,9912810,24494129,
   5453063,278117,2349369,14287218,22301432,26612037,26989760,21744742,15076596,
   15292619,16983075,742957,333892,10027248,10117156,19545112,2737386,26448513,
   5965840,1128684,8130354,14265616,17409108,13345590,25539823,4721126,23418209,
   14470806,28382885784173042289290626,713981271362278932617545391519818667596],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case85:Realizes 26 (shape 26 2 2 51 17) :=
  verify_sound 26 ⟨2,2,51,17⟩ words85.val words85.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words86:{ ws:List ℕ // verify 26 ⟨2,3,52,8⟩ ws=true } :=
  ⟨[143,4394,24845,822903,704130,21533075,9909496,17942863,5785875,
   11108609,26596561,26880713,12288294,9682711,16358529,15063594,22268548,13318722,
   24689455,4807435,23708838,3901893,17863687,9149221,2629773,25585061,16470386,
   13243639,4674678,7692803,8463414,26488033,20448910,22554802,19096096,26816693,
   14246352,14959916,7755060,3545700,14263873,10880633,16933558,17075692,24161573,
   12848448,20993446,11981587,821430,24815812,16089288,8620597,10915170,16264749,
   25278498,1146950,14935575,812292475597,1038520598460444439252960884233422851745],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case86:Realizes 26 (shape 26 2 3 52 8) :=
  verify_sound 26 ⟨2,3,52,8⟩ words86.val words86.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words87:{ ws:List ℕ // verify 26 ⟨2,3,51,13⟩ ws=true } :=
  ⟨[21221,387,756999,316193,504581,19962513,16040205,2344374,20263104,
   1638914,9060806,11227224,14345346,25314471,25920755,11933137,4310311,10212626,
   23246185,12726025,19639349,15737654,12256774,11639225,728514,10705001,26810658,
   13251630,4703913,14943552,8000236,3812819,2694827,20417190,22195780,5263846,
   25665876,14786052,5332313,23538195,19359013,20054765,6435857,16433874,17572473,
   24392273,1722883,20693483,25214069,10651010,26627153,10625749,7776377,22431502,
   24338862,26716384,25986157207844458072,1011794662195345512083024182059431636207],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case87:Realizes 26 (shape 26 2 3 51 13) :=
  verify_sound 26 ⟨2,3,51,13⟩ words87.val words87.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys10:List Key:=[⟨2,1,53,11⟩,⟨2,1,52,16⟩,⟨2,1,51,21⟩,⟨2,2,53,7⟩,⟨2,2,52,12⟩,⟨2,2,51,17⟩,⟨2,3,52,8⟩,⟨2,3,51,13⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group10:∀ v∈keys10,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case80,(List.forall_mem_cons.mpr ⟨case81,(List.forall_mem_cons.mpr ⟨case82,(List.forall_mem_cons.mpr ⟨case83,(List.forall_mem_cons.mpr ⟨case84,(List.forall_mem_cons.mpr ⟨case85,(List.forall_mem_cons.mpr ⟨case86,(List.forall_mem_cons.mpr ⟨case87,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words88:{ ws:List ℕ // verify 26 ⟨2,3,50,18⟩ ws=true } :=
  ⟨[20832,25099,690417,117455,499792,6576515,25680960,20374928,12018279,
   1429038,13639120,26760823,23090306,19315735,4852267,13216392,23874185,26926516,
   26480645,18139540,3409482,15020278,8641835,18155119,3840329,1497228,18572872,
   3580438,8576469,7444244,7691472,24233547,2152649,9456740,12758818,15506473,
   7787557,20078344,16037081,11324872,13352966,1841305,1265295,13382798,17862295,
   22817255,14761542,6362836,16092676,18891950,11619501,12593877,2438712,4990130,
   9971893,213459378630372041090608815,872045284406053620290849112864872348869],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case88:Realizes 26 (shape 26 2 3 50 18) :=
  verify_sound 26 ⟨2,3,50,18⟩ words88.val words88.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words89:{ ws:List ℕ // verify 26 ⟨2,4,51,9⟩ ws=true } :=
  ⟨[24676,17783,312818,622726,696921,628417,21253678,3891598,6564873,
   18986475,13941843,19046020,13697473,1844874,9223280,8132345,14406981,26514833,
   20267822,13901382,2644409,6329871,26238740,19677473,4935754,12924370,18256167,
   12354830,24774313,2884230,10166818,2479670,14237941,4824136,22665573,12963945,
   17420772,12816432,4894999,7671040,8568152,3311769,23402514,513219,8096430,
   23775566,11680496,16791317,6665462,25664627,21502129,560876,6074446,20438060,
   14902601,19542225,1630563,11806162006720,1029801299383935735938439322544782325262],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case89:Realizes 26 (shape 26 2 4 51 9) :=
  verify_sound 26 ⟨2,4,51,9⟩ words89.val words89.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words90:{ ws:List ℕ // verify 26 ⟨2,4,50,14⟩ ws=true } :=
  ⟨[785,2265,302405,369113,581397,428744,2862668,21612338,16918944,
   2695649,2359748,24945703,22217989,22654344,5035309,16077876,19385552,17440897,
   17575943,23183137,16276073,12270836,24599341,1227992,11829397,16295256,2647055,
   3768984,9190064,16156245,6564402,15044141,6075085,11312486,20365484,7911766,
   12339649,21742028,14322951,25812071,7486869,16901395,3445093,11115905,19118263,
   6440581,211019,10596898,23235206,23071953,20077570,12901002,22095063,1151383,
   3805773,188722,839818261375536651602,426254014927129168419890999946668054928],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case90:Realizes 26 (shape 26 2 4 50 14) :=
  verify_sound 26 ⟨2,4,50,14⟩ words90.val words90.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words91:{ ws:List ℕ // verify 26 ⟨2,4,49,19⟩ ws=true } :=
  ⟨[23184,22695,85110,630233,41619,172184,6571448,4771168,16950831,
   25245810,25868823,23505209,10106478,26545634,18209253,14966086,24681601,3704993,
   16822278,7052982,17563987,24294020,450149,2343265,14732011,2502450,3820076,
   22204621,16061100,4601872,22092257,21765239,15475402,11667880,2119144,19242325,
   13358346,3955232,6897061,9477623,5706162,9463467,7939225,3426697,15402769,
   26318164,1719033,17367660,6930220,7996108,26496134,3679469,16025976,25510569,
   6874539,24383335167081090884977231413,795049249049594527062960766496793757102],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case91:Realizes 26 (shape 26 2 4 49 19) :=
  verify_sound 26 ⟨2,4,49,19⟩ words91.val words91.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words92:{ ws:List ℕ // verify 26 ⟨2,5,52,0⟩ ws=true } :=
  ⟨[568,24882,144654,113320,207280,613004,634030,13379875,20493804,
   13053512,10085952,15741222,21239992,25597495,17902863,14245538,14715626,5751594,
   23870177,6769152,9126183,7755255,18653796,14368558,1564788,18056611,13886071,
   662309,8966967,16372228,8532129,18550798,17575205,23308779,757269,20360195,
   21339634,22367300,6350513,832723,4302930,11639184,18192513,3190853,21201610,
   7888281,21419234,7963986,10006903,9912578,20105910,9177098,2821798,26369673,
   23379022,4576436,22071512,5989479,16819338,747171049195620049388993473342730361226],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case92:Realizes 26 (shape 26 2 5 52 0) :=
  verify_sound 26 ⟨2,5,52,0⟩ words92.val words92.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words93:{ ws:List ℕ // verify 26 ⟨2,5,50,10⟩ ws=true } :=
  ⟨[22828,3553,411353,72809,430375,565871,314513,82022,9229893,
   18951345,26237546,13389032,17482824,24587667,21206105,1823941,21701187,13908531,
   8442424,1500294,26335915,24329554,16178452,26459845,21177527,11750167,103864,
   11014793,504553,26673423,10235585,704071,5867658,24358457,17446464,8753606,
   23670794,12060052,25506247,6858872,4695510,21050834,7736469,18582880,6935298,
   16962675,23618599,17203375,11156245,5638830,150039,3716424,22064429,25309392,
   24446031,20296921,1523940,800498476759362,145807899430105147375201740320430775374],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case93:Realizes 26 (shape 26 2 5 50 10) :=
  verify_sound 26 ⟨2,5,50,10⟩ words93.val words93.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words94:{ ws:List ℕ // verify 26 ⟨2,5,49,15⟩ ws=true } :=
  ⟨[9554,12770,47889,449830,515723,102823,661762,12260817,770125,
   10657839,17902646,25337461,3510880,13690128,15117591,7691947,17405219,512536,
   25931271,17288842,8952530,6301807,396837,14323992,7128078,17502866,12790565,
   11849432,19290912,2247207,14770504,16564402,22504886,13799186,15408818,3818998,
   22360675,18242602,9444386,6883499,20255179,25314739,21810919,13247632,14922032,
   12714069,3183415,7093507,10920642,22550703,20994350,7660936,13928212,6343957,
   1453077,24715042,17864066235781676254889,50086662737888055106555159507959947280],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case94:Realizes 26 (shape 26 2 5 49 15) :=
  verify_sound 26 ⟨2,5,49,15⟩ words94.val words94.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words95:{ ws:List ℕ // verify 26 ⟨2,5,48,20⟩ ws=true } :=
  ⟨[611,13095,166956,87789,48304,393667,320849,19309002,25289875,
   4481383,4313457,25865382,2573714,12180963,22743250,8755737,16126392,10658279,
   24487344,22502506,4804792,4660641,4933986,16273830,10927782,10209556,681688,
   12781107,11539094,18882233,18488037,8509600,24381080,14194709,26842353,8717607,
   2380938,16862667,5841922,9854296,23413511,512087,12930478,2395695,12048825,
   26266927,23374478,23486918,24155609,17093671,9032816,565465,7978563,12650064,
   18563223,515835769580030469892978850085,651343057251350249143545226492613073188],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case95:Realizes 26 (shape 26 2 5 48 20) :=
  verify_sound 26 ⟨2,5,48,20⟩ words95.val words95.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys11:List Key:=[⟨2,3,50,18⟩,⟨2,4,51,9⟩,⟨2,4,50,14⟩,⟨2,4,49,19⟩,⟨2,5,52,0⟩,⟨2,5,50,10⟩,⟨2,5,49,15⟩,⟨2,5,48,20⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group11:∀ v∈keys11,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case88,(List.forall_mem_cons.mpr ⟨case89,(List.forall_mem_cons.mpr ⟨case90,(List.forall_mem_cons.mpr ⟨case91,(List.forall_mem_cons.mpr ⟨case92,(List.forall_mem_cons.mpr ⟨case93,(List.forall_mem_cons.mpr ⟨case94,(List.forall_mem_cons.mpr ⟨case95,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words96:{ ws:List ℕ // verify 26 ⟨2,6,50,6⟩ ws=true } :=
  ⟨[7180,14634,398767,180330,71221,804326,44057,706744,22132336,
   20178209,10935688,10071232,6702160,19335414,26500453,14209654,3610216,17384909,
   1849718,14232888,1528210,6022694,23483662,21569282,1196770,17075438,22219015,
   4653679,26858500,279799,3806706,13681766,25269540,12029681,7725380,10212519,
   14286923,13114809,23232937,724376,20252334,11947784,15782178,17279176,23286128,
   8020682,10051215,2724394,4629205,24318337,1158960,18962912,22860047,12653130,
   25935666,11244176,9994581,14896249,273376449,458684476227873140086678671870251353812],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case96:Realizes 26 (shape 26 2 6 50 6) :=
  verify_sound 26 ⟨2,6,50,6⟩ words96.val words96.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words97:{ ws:List ℕ // verify 26 ⟨2,6,49,11⟩ ws=true } :=
  ⟨[16435,1804,345845,445735,711186,825456,497325,351657,19075849,
   11820175,11673346,17287239,12674056,11319843,6773813,24525411,2625942,15814835,
   26256068,14471617,23301422,15059360,12681781,7740153,5613196,21584294,25756788,
   26335401,5464514,23282873,12080134,20064960,9635061,24611968,1220036,9036131,
   25898602,23703572,24642309,7726577,15270253,516517,17095144,21248683,1630730,
   21541345,3842629,5718218,7980335,24724760,21596495,21732362,13121081,22090009,
   17900587,3592338,13966594,13832599007076690,85474754649422037319765935358429251265],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case97:Realizes 26 (shape 26 2 6 49 11) :=
  verify_sound 26 ⟨2,6,49,11⟩ words97.val words97.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words98:{ ws:List ℕ // verify 26 ⟨2,6,48,16⟩ ws=true } :=
  ⟨[6852,17666,665644,550036,133327,810500,464486,22028,23324049,
   12224002,9180811,10117478,19209987,12173056,4817612,20334864,10619918,13949296,
   16115402,3859722,20001992,21484726,16333517,24749548,6086208,7113344,7785013,
   20756885,18276967,1480276,26813581,3677841,2334729,3883333,4785952,10804288,
   26319530,23857640,18156243,14092021,18320608,5815016,15959216,15323241,18033079,
   4238760,13386306,4442798,1617011,517773,25375029,3629096,17247974,7636471,
   19670187,6000007,798717911402412463265846,904380625085108638095882605518388628514],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case98:Realizes 26 (shape 26 2 6 48 16) :=
  verify_sound 26 ⟨2,6,48,16⟩ words98.val words98.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words99:{ ws:List ℕ // verify 26 ⟨2,6,47,21⟩ ws=true } :=
  ⟨[15010,9425,734738,613859,602407,273913,444041,277012,10663522,
   21587009,24220422,17980175,11190441,16443108,8432646,11746035,3583729,14934699,
   18649320,26432208,20482446,17993376,19358033,7867031,22056211,26319328,18310518,
   5890325,15769221,13369480,22588822,5623815,9581059,26527946,11080790,1856112,
   605719,24915017,3549652,19933228,4839470,13643937,17053272,11016877,15961110,
   13164631,20165761,535854,8575082,11776644,24395370,6069318,19159349,18953412,
   1881577,2706732519844017631817961102496,692538271347008093565868856181508202148],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case99:Realizes 26 (shape 26 2 6 47 21) :=
  verify_sound 26 ⟨2,6,47,21⟩ words99.val words99.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words100:{ ws:List ℕ // verify 26 ⟨2,7,49,7⟩ ws=true } :=
  ⟨[24821,15941,441041,315475,220270,504423,722120,269497,52366,
   20292643,11719474,4274741,24563336,174216,24502823,13934095,16915141,5657336,
   3969525,16290568,18212581,25181890,13864486,23319091,11305089,23415820,26780329,
   19648010,14987584,6673868,25563250,19616838,3684685,693319,24136324,22862349,
   18137152,14437544,25831683,12640727,16549399,9768440,13118905,12000406,2590380,
   6929699,19147815,10212674,14239458,19569281,3550230,11625679,10043398,13810326,
   6456874,9582208,15311385,8424012,3598017044,520792141545557274330670229432966783057],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case100:Realizes 26 (shape 26 2 7 49 7) :=
  verify_sound 26 ⟨2,7,49,7⟩ words100.val words100.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words101:{ ws:List ℕ // verify 26 ⟨2,7,48,12⟩ ws=true } :=
  ⟨[11318,25770,156294,515883,578144,176134,381090,365604,567937,
   74933,4791728,8595764,3609332,15477153,1460679,4622905,25737287,9221130,
   15458985,15024214,22665419,18110564,14394388,6871381,14110185,17583464,7620624,
   19084545,5723954,26758886,9999779,16339457,14016818,25680035,1157527,16289365,
   25209576,22745708,15996428,1697250,4285551,20222627,11099303,23365408,265432,
   17531250,179524,24812913,8096019,26459798,21442788,19674786,6688271,15215712,
   7646612,6776194,20493005,583887702346867081,428875006751007882325260741449640992947],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case101:Realizes 26 (shape 26 2 7 48 12) :=
  verify_sound 26 ⟨2,7,48,12⟩ words101.val words101.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words102:{ ws:List ℕ // verify 26 ⟨2,7,47,17⟩ ws=true } :=
  ⟨[15155,15606,732237,832993,375177,393490,793300,279696,659046,
   4677195,5509528,6759044,1850385,12080717,26582767,15894246,4702453,10695377,
   26394948,9778960,11244664,21417519,6577441,16323349,11183301,481315,9184673,
   12747092,26972169,2508536,18124354,15337048,7342401,26814087,2628004,18065859,
   804518,24517891,8892787,2569327,14729333,11810021,5821218,595669,21347936,
   3354284,5692500,448118,22856311,4926057,19399025,26778186,2745033,17523980,
   1121387,4822471,24884608479432317198449175,31060627155365746791839828569112185049],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case102:Realizes 26 (shape 26 2 7 47 17) :=
  verify_sound 26 ⟨2,7,47,17⟩ words102.val words102.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words103:{ ws:List ℕ // verify 26 ⟨2,8,48,8⟩ ws=true } :=
  ⟨[17419,21550,756160,560851,738745,382456,707350,822855,273546,
   498056,5889507,21772911,8858804,7864961,21602530,18159097,24257868,2633135,
   20143628,11637353,12261698,3192041,19941863,3364586,241976,23735906,9608914,
   8006446,18526296,12771122,20468993,11212551,4666712,21086542,5523494,1582149,
   24412481,16293217,15866636,4770000,21552237,13715814,15090742,4640545,13812361,
   17254838,23560616,21812562,8118389,8938500,15442726,2293937,5025172,4285621,
   22085747,25863664,10158465,18094382,417240375555,451606600939502701181515723385290251631],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case103:Realizes 26 (shape 26 2 8 48 8) :=
  verify_sound 26 ⟨2,8,48,8⟩ words103.val words103.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys12:List Key:=[⟨2,6,50,6⟩,⟨2,6,49,11⟩,⟨2,6,48,16⟩,⟨2,6,47,21⟩,⟨2,7,49,7⟩,⟨2,7,48,12⟩,⟨2,7,47,17⟩,⟨2,8,48,8⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group12:∀ v∈keys12,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case96,(List.forall_mem_cons.mpr ⟨case97,(List.forall_mem_cons.mpr ⟨case98,(List.forall_mem_cons.mpr ⟨case99,(List.forall_mem_cons.mpr ⟨case100,(List.forall_mem_cons.mpr ⟨case101,(List.forall_mem_cons.mpr ⟨case102,(List.forall_mem_cons.mpr ⟨case103,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words104:{ ws:List ℕ // verify 26 ⟨2,8,47,13⟩ ws=true } :=
  ⟨[20631,13398,502065,283408,754307,270065,382537,779829,36464,
   834625,5557996,6084743,21436434,1531917,19059768,8411685,5464321,23538181,
   14128503,24325167,22316174,17946315,1713971,3555975,18072366,2341286,6046803,
   3448398,545937,5255246,2378905,24452536,376423,21415123,2797705,15098976,
   21301989,19605217,26876205,11786508,11316293,25308822,15936068,10602696,3520015,
   12915222,3581956,9937696,22022922,19391085,15452240,6414581,19148401,12638708,
   17085195,20624654,16442572,12143090615806204627,51205485646307116872282549606396628682],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case104:Realizes 26 (shape 26 2 8 47 13) :=
  verify_sound 26 ⟨2,8,47,13⟩ words104.val words104.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words105:{ ws:List ℕ // verify 26 ⟨2,8,46,18⟩ ws=true } :=
  ⟨[17842,16057,837229,711425,796916,254500,44531,393497,795300,
   402949,17125792,26597955,20722167,17212999,13246546,25269904,3352976,6084811,
   24778914,23209332,7459918,1813896,9546228,17518369,22621421,10193962,24351794,
   800484,3646020,23089201,20193065,15929797,22395302,6570680,2590134,9452962,
   5020400,16864050,7653011,26684064,23181615,9484549,12099251,12812753,364963,
   6044266,6014294,1257543,19087828,11239597,19210383,22416997,2657547,2308856,
   18032328,19925132,920610901518551945833481932,625048071117025533935230968951533766700],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case105:Realizes 26 (shape 26 2 8 46 18) :=
  verify_sound 26 ⟨2,8,46,18⟩ words105.val words105.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words106:{ ws:List ℕ // verify 26 ⟨2,9,47,9⟩ ws=true } :=
  ⟨[8912,1543,648429,183782,626710,220740,835671,8600,156139,
   314478,232837,14960940,432724,5289774,23134949,6830705,21760200,16026775,
   18158002,17079884,15418498,23225557,822923,14696567,18112163,17162565,12728375,
   7834801,509226,16080226,10933251,21738593,18244919,15993270,6620851,23408646,
   17901325,8554731,15893072,9575814,19607626,2792723,24347248,7974452,21449065,
   3938358,16929261,1682089,21812716,17474346,16340097,18306817,13932203,8835704,
   25907378,8424074,11651894,25636645,26999284668871,344545923037652266494274683852166358500],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case106:Realizes 26 (shape 26 2 9 47 9) :=
  verify_sound 26 ⟨2,9,47,9⟩ words106.val words106.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words107:{ ws:List ℕ // verify 26 ⟨2,9,46,14⟩ ws=true } :=
  ⟨[3449,8375,221428,165016,208099,601729,298681,440391,645592,
   464119,595626,18172943,19300622,10204339,26493521,3168812,8892066,6708339,
   11978038,25220288,2304224,4766220,21695823,8949240,21390506,418449,22272588,
   23223821,5747040,11680354,17586570,21442051,26852770,1494376,2497591,22029815,
   5457940,25873197,7916591,20627524,18006498,532055,14918252,21497175,10226732,
   15519893,23334032,21280968,4474953,18210593,4433581,10785880,11589833,14784202,
   26424586,24760920,17611910,490030717791753102346,818542869837078467720012339904557205808],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case107:Realizes 26 (shape 26 2 9 46 14) :=
  verify_sound 26 ⟨2,9,46,14⟩ words107.val words107.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words108:{ ws:List ℕ // verify 26 ⟨2,9,45,19⟩ ws=true } :=
  ⟨[13953,646,180977,493721,790764,140867,56622,143085,704004,
   548917,478612,21325483,11193699,2569930,25511495,26656000,15027346,11245729,
   10068373,12078894,10766688,19585152,6397640,17382414,3647253,18070244,8444459,
   16375825,14222840,2707993,20595975,24301266,14787238,16827680,21469605,24741672,
   17899660,10890415,8171818,22086065,17012419,395475,3545897,1254827,20352162,
   11753986,14319842,17949870,8922356,6893752,7723511,25847523,1124044,25940054,
   18026968,9611412,8707899273698417245153879407,398439621772207855637919777430706732161],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case108:Realizes 26 (shape 26 2 9 45 19) :=
  verify_sound 26 ⟨2,9,45,19⟩ words108.val words108.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words109:{ ws:List ℕ // verify 26 ⟨2,10,48,0⟩ ws=true } :=
  ⟨[20200,17031,606695,20184,210393,170348,287030,39221,496049,
   121156,98553,470451,6884834,22024560,3770593,1813592,13648495,23281280,
   12230080,9951698,26745281,18623598,7097684,5558713,1708786,8953165,6300819,
   24785418,14967895,10527822,16565896,17515877,7606309,26561013,18137527,3379784,
   5580401,20176172,5267112,25407557,13402659,13677253,15081668,2804436,5347893,
   22668888,21447416,12362868,3473997,4753752,7788905,8917057,8729163,22503814,
   11001237,19556069,23760386,4604982,1428655,25657421,16588403226984059229443923337267431496],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case109:Realizes 26 (shape 26 2 10 48 0) :=
  verify_sound 26 ⟨2,10,48,0⟩ words109.val words109.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words110:{ ws:List ℕ // verify 26 ⟨2,10,46,10⟩ ws=true } :=
  ⟨[7353,22853,465223,700970,239024,610838,572035,530793,484853,
   601271,279686,283946,86264,9004139,5886306,14095123,4742194,26554388,
   24215787,14358546,2938994,7967089,23379361,22073785,5909261,10494093,20751488,
   16306483,2380519,13189401,13849056,16518423,3194446,14405131,23736622,3458726,
   3838698,17261093,5452259,25928709,3672467,1318378,22381656,7079154,9113836,
   2721175,15927083,469529,22788496,12756004,23085835,5293781,18259634,22649376,
   20199505,20656494,24316057,23562552,144485202534575,137827792638141353397176353214628516620],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case110:Realizes 26 (shape 26 2 10 46 10) :=
  verify_sound 26 ⟨2,10,46,10⟩ words110.val words110.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words111:{ ws:List ℕ // verify 26 ⟨2,10,45,15⟩ ws=true } :=
  ⟨[3702,14401,300377,583114,307888,366230,215544,706823,308275,
   401188,276692,209005,20341461,19194179,2632276,2856043,17228420,13163754,
   2310387,6081080,1255500,13239542,17253579,19682796,25691267,19629611,12861152,
   4481262,10641421,25630391,2118991,2396581,7456384,20686016,22461993,26917485,
   26622607,17424470,22089739,5821640,26854839,7066403,8739033,4959282,18897154,
   9159136,16026629,15866035,24237098,16467083,17182324,9818209,564654,7494091,
   1219894,26583478,15286531,940984817795132402313,626572252430495742617025449574964658505],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case111:Realizes 26 (shape 26 2 10 45 15) :=
  verify_sound 26 ⟨2,10,45,15⟩ words111.val words111.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys13:List Key:=[⟨2,8,47,13⟩,⟨2,8,46,18⟩,⟨2,9,47,9⟩,⟨2,9,46,14⟩,⟨2,9,45,19⟩,⟨2,10,48,0⟩,⟨2,10,46,10⟩,⟨2,10,45,15⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group13:∀ v∈keys13,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case104,(List.forall_mem_cons.mpr ⟨case105,(List.forall_mem_cons.mpr ⟨case106,(List.forall_mem_cons.mpr ⟨case107,(List.forall_mem_cons.mpr ⟨case108,(List.forall_mem_cons.mpr ⟨case109,(List.forall_mem_cons.mpr ⟨case110,(List.forall_mem_cons.mpr ⟨case111,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words112:{ ws:List ℕ // verify 26 ⟨2,10,44,20⟩ ws=true } :=
  ⟨[7181,21028,283254,543960,605809,91346,600448,483622,209067,
   100103,146786,799429,19338859,15817249,14212499,10540628,26611221,774566,
   19184740,24437912,2146903,1507821,16504144,2315813,12100044,8492464,20209988,
   22492965,8102380,6558442,21447008,12666676,15916408,15033395,23768711,3574547,
   14367979,11055687,25826326,17439433,18918870,1773797,8803833,2647145,8405162,
   19701432,1313385,6407620,18972813,2121844,24645670,12258761,18133031,24956237,
   2785578,8627349,641929108397975384165364915655,73905955277956124383381052730615437812],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case112:Realizes 26 (shape 26 2 10 44 20) :=
  verify_sound 26 ⟨2,10,44,20⟩ words112.val words112.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words113:{ ws:List ℕ // verify 26 ⟨3,0,54,7⟩ ws=true } :=
  ⟨[20162,7744,12052,8959510,25269841,3978377,806019,8112276,6312048,
   17473986,10575029,6403257,8176266,13849391,12817881,23909792,705840,4961894,
   6477934,25511974,7418315,13291306,11812364,16397641,8606850,15455472,1221389,
   12594391,25701671,18309859,12721638,20332256,11654722,5561986,9062602,23109775,
   23667303,19248217,20693134,11711247,1364144,18322436,15811986,1885908,22381656,
   1680399,13318825,12175097,16372170,9870617,22057302,25308705,11248003,19192238,
   17836071,6052049,20040202,3269756936,866728521624316507915099177596544980305],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case113:Realizes 26 (shape 26 3 0 54 7) :=
  verify_sound 26 ⟨3,0,54,7⟩ words113.val words113.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words114:{ ws:List ℕ // verify 26 ⟨3,0,53,12⟩ ws=true } :=
  ⟨[13575,20772,7553,6569665,23873987,1645331,1197524,13238825,15033638,
   2907233,20107479,11995381,11284168,26576407,14920853,20186927,13162648,3391245,
   16277553,19275938,11076369,17390868,9439502,20486466,26479981,472661,4207303,
   10802800,9519315,25644675,11801329,19016299,16406697,7870176,16503026,16928558,
   13077226,13775650,18011656,6474370,6065839,23767289,22856952,23155968,24352077,
   1480087,23596051,15766538,20319789,16164363,14371616,22067334,3465866,6393932,
   6786219,21341777,410344671207974400,232255436231991817616272900991260674328],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case114:Realizes 26 (shape 26 3 0 53 12) :=
  verify_sound 26 ⟨3,0,53,12⟩ words114.val words114.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words115:{ ws:List ℕ // verify 26 ⟨3,0,52,17⟩ ws=true } :=
  ⟨[7215,4743,9837,4992070,11755633,451702,19123575,13255022,13383769,
   12689461,8752376,9093169,7358793,2611973,23903342,22139313,5752556,22632516,
   7429301,14353720,16427558,19309033,11771980,24262893,15511185,768335,17617610,
   12780868,10886886,5523975,11289849,14014593,25767059,14864717,20026882,14139587,
   25845056,8607914,5848201,18961857,11846053,13098240,26990337,12228896,18458729,
   3678817,4471363,15217254,26925605,14320164,20748304,18436098,21487681,20588320,
   24762761,6778962608278738746520134,664169351951186941093434314508144219179],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case115:Realizes 26 (shape 26 3 0 52 17) :=
  verify_sound 26 ⟨3,0,52,17⟩ words115.val words115.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words116:{ ws:List ℕ // verify 26 ⟨3,1,53,8⟩ ws=true } :=
  ⟨[3456,6499,13574,739411,15483050,24526599,7871267,12672455,22059402,
   11126467,21468466,12042350,9638353,5714290,5934123,23602316,16501293,2382887,
   24282521,26487281,15861287,2241912,3656881,3408973,22511958,16782029,17832631,
   17447180,1393385,6062530,20026603,384773,656819,9055026,14729833,18196168,
   21355281,23308367,14115992,25759860,22336224,2626169,14452489,22384883,11280914,
   23903429,9937575,2392838,4875496,15216437,18239204,3909842,19565196,12888501,
   25795125,18897102,23737346,262169790029,1037023344964482118690372646334824473891],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case116:Realizes 26 (shape 26 3 1 53 8) :=
  verify_sound 26 ⟨3,1,53,8⟩ words116.val words116.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words117:{ ws:List ℕ // verify 26 ⟨3,1,52,13⟩ ws=true } :=
  ⟨[22242,3608,6149,381202,1190480,25397623,22587073,20135940,12356291,
   11193432,22860376,10991049,13883925,13937686,23544872,9214693,9194993,6669962,
   1696898,2541775,21116268,7650449,11787589,17412215,6081013,1364408,5481193,
   16108983,11320359,1877515,8803567,13816582,6447606,25531040,18220786,20109955,
   6554179,779789,7931539,15730900,9449926,1168750,26795143,15216802,20188586,
   637265,7742548,23468722,10903728,1483205,23396825,16261443,12717081,2701425,
   15454727,10077892,25031610474168393870,683640137141375727130323884101572466244],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case117:Realizes 26 (shape 26 3 1 52 13) :=
  verify_sound 26 ⟨3,1,52,13⟩ words117.val words117.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words118:{ ws:List ℕ // verify 26 ⟨3,1,51,18⟩ ws=true } :=
  ⟨[6435,25221,18857,120339,4511757,22367021,15787210,5525657,2477607,
   16483449,19277583,531914,15092747,16015372,22414711,3672754,8168170,25760103,
   6964594,13307545,21744682,2441356,17288907,14206979,22496011,8079016,5616169,
   18320744,14854248,17555660,8922771,11049656,20078986,18654821,24566105,18924322,
   13698772,15981867,6458134,4196655,25627885,5261057,2234740,4233717,10750445,
   15125737,23335385,768039,18586017,20993646,5353746,5938828,19405270,19994649,
   24303747,10182161508445208087512142,1046362115715616305620052135312477469219],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case118:Realizes 26 (shape 26 3 1 51 18) :=
  verify_sound 26 ⟨3,1,51,18⟩ words118.val words118.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words119:{ ws:List ℕ // verify 26 ⟨3,2,52,9⟩ ws=true } :=
  ⟨[342,24718,25013,723379,52888,23285835,12338501,19932401,1336052,
   25571042,6661777,16995424,23202051,10798547,21798344,6329455,10145554,24555182,
   172373,23106216,6472787,9542433,22555874,151025,6080716,10934868,16030444,
   10230041,510713,23892081,11656723,10970723,7874703,25907367,20100908,13278961,
   8006912,3393720,4555884,13189838,3672525,17447081,16943149,75188,10727735,
   12860490,3623481,8073736,22779382,11993839,16388833,2698252,14731270,19203620,
   14148934,17579681,4629097,20085072204013,242312182123408134334380859614885973589],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case119:Realizes 26 (shape 26 3 2 52 9) :=
  verify_sound 26 ⟨3,2,52,9⟩ words119.val words119.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys14:List Key:=[⟨2,10,44,20⟩,⟨3,0,54,7⟩,⟨3,0,53,12⟩,⟨3,0,52,17⟩,⟨3,1,53,8⟩,⟨3,1,52,13⟩,⟨3,1,51,18⟩,⟨3,2,52,9⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group14:∀ v∈keys14,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case112,(List.forall_mem_cons.mpr ⟨case113,(List.forall_mem_cons.mpr ⟨case114,(List.forall_mem_cons.mpr ⟨case115,(List.forall_mem_cons.mpr ⟨case116,(List.forall_mem_cons.mpr ⟨case117,(List.forall_mem_cons.mpr ⟨case118,(List.forall_mem_cons.mpr ⟨case119,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words120:{ ws:List ℕ // verify 26 ⟨3,2,51,14⟩ ws=true } :=
  ⟨[24041,3310,5830,458948,285936,26435189,6064397,11584130,22257711,
   8797622,12967606,12237398,10997763,13764370,11068677,2627986,9783950,9603681,
   13415760,18579982,19443142,26807937,411274,5849396,8742372,18014633,13221655,
   276514,23385300,19161751,6668785,1794342,7788298,7897679,7726185,15750531,
   2856625,5299660,11713216,11242914,18631875,1474723,2392846,8004197,17877352,
   23897226,20473060,6785418,16897175,26219155,20272653,21795595,10066988,19022535,
   11967235,20646019,286020533001072990348,808464239886520001053979090422109351057],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case120:Realizes 26 (shape 26 3 2 51 14) :=
  verify_sound 26 ⟨3,2,51,14⟩ words120.val words120.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words121:{ ws:List ℕ // verify 26 ⟨3,2,50,19⟩ ws=true } :=
  ⟨[21991,7429,16171,559636,427459,6565522,11945269,10969282,22577762,
   7967064,9880854,288210,15244294,2906361,1809740,18562243,25845333,5811349,
   7130518,19960401,3334625,15219831,8992496,25545188,9611289,17114898,2471382,
   9044641,7743085,3940500,4593457,26815169,3386998,6633264,7409857,13422674,
   9486511,24818180,16507508,15326272,20252207,22222478,19171783,13252120,8737059,
   3511308,301487,26918916,383779,9900144,12081175,12662039,11244981,5977857,
   20132296,5827276917008996114051935527,654340655943200543933838528638003433506],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case121:Realizes 26 (shape 26 3 2 50 19) :=
  verify_sound 26 ⟨3,2,50,19⟩ words121.val words121.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words122:{ ws:List ℕ // verify 26 ⟨3,3,53,0⟩ ws=true } :=
  ⟨[24738,21896,9838,16884,733363,770436,26685783,4882851,24777414,
   1327557,10788356,3454533,18997785,24228489,11054777,14766500,16458829,23354853,
   22250928,8596047,19238096,8529681,6293784,18342612,16953140,22490595,10150497,
   15884746,21182472,25582603,14097783,20251426,4393369,20593207,18276405,14262630,
   23086210,13897270,3892417,25169223,1711660,19355989,11295792,26251848,7407154,
   21158994,1648431,8173239,7471702,20132144,310515,20035627,15734579,16422438,
   19274918,14001322,23445589,10755188,20327505,901613512362179075276209838236080155795],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case122:Realizes 26 (shape 26 3 3 53 0) :=
  verify_sound 26 ⟨3,3,53,0⟩ words122.val words122.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words123:{ ws:List ℕ // verify 26 ⟨3,3,51,10⟩ ws=true } :=
  ⟨[12900,15636,15574,167641,72499,544178,23120622,16141111,11033964,
   11689601,26707559,26522658,19554414,200164,5554984,7422127,23715505,6661907,
   6051118,23349360,18470603,7657813,8428268,12237416,13279472,21173321,3445408,
   13645955,15485497,3728106,18963691,22450386,16998436,7930597,25603094,25315616,
   2602520,77290,22559769,18122254,8545688,1166833,2383286,15014312,3985964,
   7780724,14195754,9770575,12822676,11279810,26259627,14894241,8736099,23217228,
   279173,23743495,21058733,128859085875767,302584190301257854494043497457634817092],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case123:Realizes 26 (shape 26 3 3 51 10) :=
  verify_sound 26 ⟨3,3,51,10⟩ words123.val words123.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words124:{ ws:List ℕ // verify 26 ⟨3,3,50,15⟩ ws=true } :=
  ⟨[11367,10349,12654,517843,466005,631844,23577364,16962862,18325750,
   20405923,26424874,17969733,3807777,18056872,19676313,20368113,13896896,6422597,
   5899545,4907306,2672792,12606648,1511498,7513580,6937994,2769633,26796035,
   17833461,22367600,23335430,13245878,10990742,19182090,16107782,13947361,23367922,
   2875833,7886869,15016013,1846704,8766912,17373561,20095385,20589288,20988017,
   11713641,15521477,7086530,15489396,2481353,3735863,19961159,14889046,26984001,
   19928172,24565332,407437951850260828825,940369195761683687265423407832937911489],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case124:Realizes 26 (shape 26 3 3 50 15) :=
  verify_sound 26 ⟨3,3,50,15⟩ words124.val words124.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words125:{ ws:List ℕ // verify 26 ⟨3,3,49,20⟩ ws=true } :=
  ⟨[4872,707,6637,786519,87246,419088,22492197,22275091,5525035,
   8431214,12343559,25600005,5911641,25517289,15780520,18518616,16295648,19615848,
   26980628,14007594,148071,20578498,14192992,18004313,9638508,18223138,5319139,
   17245848,11650647,5027882,8735255,23477866,1778764,6871715,23445721,550249,
   10137232,5742003,13244586,12790318,14390564,24251087,21215332,21574314,11616012,
   15042103,17491047,23303750,24765475,16318932,25386037,8128002,10593712,19356259,
   19108557,480034281297482724203870978599,643959145324538013709402162645961331445],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case125:Realizes 26 (shape 26 3 3 49 20) :=
  verify_sound 26 ⟨3,3,49,20⟩ words125.val words125.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words126:{ ws:List ℕ // verify 26 ⟨3,4,51,6⟩ ws=true } :=
  ⟨[3872,9973,2341,431687,827574,77581,563503,24652857,25759191,
   6896131,7424719,22284417,26295893,5768505,8838350,26367431,7923272,10082318,
   2802167,10179596,5252513,15117697,17967752,8101939,16080504,20756608,15472179,
   21138471,6312077,11054579,11320974,23174314,24236113,11785827,7026250,10543760,
   3588872,17844597,9016516,19539084,17513001,24131122,4800760,10588652,26889296,
   6554380,20338827,21170635,5736171,18567916,22456632,11294754,6341752,23435752,
   7739050,3447823,13277704,26609675,651833860,243424859181497459654724279440072412558],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case126:Realizes 26 (shape 26 3 4 51 6) :=
  verify_sound 26 ⟨3,4,51,6⟩ words126.val words126.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words127:{ ws:List ℕ // verify 26 ⟨3,4,50,11⟩ ws=true } :=
  ⟨[22282,13458,9400,657462,482646,419247,745704,6984073,1445493,
   20499116,12862966,12083415,2609323,19665135,17225856,759285,1820793,5584230,
   21093929,8461729,1514291,9503531,23594530,3460165,10637676,7938580,18301541,
   24748240,25241711,15270277,21172594,4499471,22124872,14750456,23695881,10206247,
   23249401,8170080,6064658,25443520,368782,12255891,17938848,6335116,25795985,
   13061560,15361768,11585863,1369349,11646616,22398391,22092327,22505014,16880181,
   26751058,22452809,3399297,9013153667423939,1024847049887718830896304168436066083969],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case127:Realizes 26 (shape 26 3 4 50 11) :=
  verify_sound 26 ⟨3,4,50,11⟩ words127.val words127.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys15:List Key:=[⟨3,2,51,14⟩,⟨3,2,50,19⟩,⟨3,3,53,0⟩,⟨3,3,51,10⟩,⟨3,3,50,15⟩,⟨3,3,49,20⟩,⟨3,4,51,6⟩,⟨3,4,50,11⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group15:∀ v∈keys15,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case120,(List.forall_mem_cons.mpr ⟨case121,(List.forall_mem_cons.mpr ⟨case122,(List.forall_mem_cons.mpr ⟨case123,(List.forall_mem_cons.mpr ⟨case124,(List.forall_mem_cons.mpr ⟨case125,(List.forall_mem_cons.mpr ⟨case126,(List.forall_mem_cons.mpr ⟨case127,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words128:{ ws:List ℕ // verify 26 ⟨3,4,49,16⟩ ws=true } :=
  ⟨[8946,21203,7811,209034,366633,444631,824362,4274413,1681999,
   1464772,17499780,18428244,6956448,11687217,10764077,9981125,26287601,19404888,
   26971154,6755951,10241103,9838122,20622348,25175750,3490223,24909166,13059352,
   19127371,10556943,26913232,23572653,25891393,5735153,671495,12950577,8464172,
   22794819,20484203,15487058,17441216,14439811,690788,5366837,14292200,17042466,
   26938990,18554477,4965030,5527872,7115043,12276976,20688153,78888,16431147,
   19601129,13347600,445103412138725504454100,1090468906380868950430843129643117647175],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case128:Realizes 26 (shape 26 3 4 49 16) :=
  verify_sound 26 ⟨3,4,49,16⟩ words128.val words128.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words129:{ ws:List ℕ // verify 26 ⟨3,4,48,21⟩ ws=true } :=
  ⟨[1325,3335,1656,841446,767139,376480,367304,25657878,3363917,
   17028274,10017199,14234084,4794886,8159542,12214403,4755211,13426243,11291095,
   26254794,3794390,26716818,18950310,4447753,12236108,14291392,24631915,15118114,
   23119653,16354056,22743178,7512523,13879577,10784230,21236110,5707800,21530828,
   18101862,6017728,12062518,17407285,249891,12631127,9654770,25581719,20268809,
   8408620,7407288,20989289,18915648,18268647,22582892,15324289,24384001,9613838,
   17438050,23667065860974208411559209861873,57933467196306732090556529420273148326],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case129:Realizes 26 (shape 26 3 4 48 21) :=
  verify_sound 26 ⟨3,4,48,21⟩ words129.val words129.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words130:{ ws:List ℕ // verify 26 ⟨3,5,50,7⟩ ws=true } :=
  ⟨[18221,21830,12034,514252,663702,401139,483939,510187,11716867,
   1195336,22848719,19700363,17569929,1415734,25462568,4754478,9604519,12603641,
   4742733,205202,26301667,310533,1573207,4592962,21567945,2529012,24140296,
   12159479,9082471,20399477,4895097,11796941,26948816,2690760,138744,1675857,
   16885074,13155753,14423280,11129249,10204179,26392928,17827877,21810371,14758538,
   16255685,25770695,7825137,6366785,10717360,22760718,18514419,13387393,21453935,
   25300641,17457867,23486218,11052717,24840876565,362992425830794071475209598270418928237],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case130:Realizes 26 (shape 26 3 5 50 7) :=
  verify_sound 26 ⟨3,5,50,7⟩ words130.val words130.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words131:{ ws:List ℕ // verify 26 ⟨3,5,49,12⟩ ws=true } :=
  ⟨[12517,26349,19719,823765,648751,99824,625065,280804,4694178,
   16798898,21070001,4858051,13675248,15249012,6644279,12596911,19259394,8426818,
   13117990,8132067,7020994,15063335,23695937,24481097,18132641,287991,18891926,
   9166892,12669682,4522352,6807819,1435012,13061897,21760521,8045153,23191769,
   10267237,19565841,19694793,2793895,25866902,6759533,7690929,13319754,1521236,
   4491755,16553418,23645392,24167202,154790,4640422,24752238,250345,18998744,
   11945396,21149456,728590,382822931378638581,282835569688591496417959528658372843986],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case131:Realizes 26 (shape 26 3 5 49 12) :=
  verify_sound 26 ⟨3,5,49,12⟩ words131.val words131.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words132:{ ws:List ℕ // verify 26 ⟨3,5,48,17⟩ ws=true } :=
  ⟨[5810,17810,17642,233129,373430,37388,492834,533045,3554312,
   12084613,4564407,20461030,16536099,20340015,21276729,8815791,19597574,5347783,
   4706375,666702,23404781,3737328,2320096,8162956,18621089,16567307,1769606,
   4594100,7965848,22504007,15241635,23287564,14853729,13818635,21248304,16255605,
   25938410,3933718,22044834,14190741,25695878,301578,10636569,15279833,24208739,
   26913161,6062630,23584372,3488097,24580401,12659104,24464007,14468466,5880458,
   12179735,7709248,26862301572314595321448878,578637824130007361181194369438885875000],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case132:Realizes 26 (shape 26 3 5 48 17) :=
  verify_sound 26 ⟨3,5,48,17⟩ words132.val words132.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words133:{ ws:List ℕ // verify 26 ⟨3,6,49,8⟩ ws=true } :=
  ⟨[20113,20682,24037,268740,504266,361929,754915,510485,87745,
   14755155,24478393,4508071,20716707,6722129,23201327,7636310,8478233,5016341,
   7603630,3527462,20644247,240197,23516451,6809024,11714577,6344498,26785558,
   22268293,15831251,13312337,25694551,13120868,14403690,17903112,4204706,10270192,
   3166385,13370883,15879563,21019728,7424720,8093780,5452577,26234277,21740306,
   12824181,9047493,19152160,1168716,516200,24316521,21447000,25439433,15377137,
   19569358,23650452,10105932,8171185,830648788683,553964229107776421673890244121751268131],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case133:Realizes 26 (shape 26 3 6 49 8) :=
  verify_sound 26 ⟨3,6,49,8⟩ words133.val words133.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words134:{ ws:List ℕ // verify 26 ⟨3,6,48,13⟩ ws=true } :=
  ⟨[7885,1545,13870,657796,746700,679239,166439,22888,139757,
   5978913,12826792,10237105,7724457,18240744,22452374,16069218,10968274,2352402,
   20033990,24222732,12200368,22559360,17975978,19063919,23647433,15310564,26648681,
   16854713,25658786,11587107,3886436,16500485,10589560,17382072,23281288,1160790,
   16803415,2937352,22153961,15983328,66886,9785131,22297363,25365153,19549484,
   14721219,19183619,23569588,6971403,5879148,25897476,4697632,26628132,16991815,
   16367797,2392234,24163080,19016153806139344515,898249647554736899567269278090165000375],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case134:Realizes 26 (shape 26 3 6 48 13) :=
  verify_sound 26 ⟨3,6,48,13⟩ words134.val words134.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words135:{ ws:List ℕ // verify 26 ⟨3,6,47,18⟩ ws=true } :=
  ⟨[11469,1383,22985,48332,467052,630575,737573,643409,89774,
   26329363,8787681,14915127,25833122,11813944,7756104,10000449,1575251,1728259,
   3368467,9110861,4864512,6839401,26814176,17577508,9086368,19938724,4798903,
   16386632,7060821,1183289,17379124,3483445,5888096,4653612,6338260,22041142,
   13748711,20684491,351593,13219413,4707879,11307184,21376007,16453987,14731461,
   8529378,19456492,17904815,13392695,19128997,11096376,19665110,10970373,22251888,
   12668672,6035915,180864392471807256186732778,1032459700660403693423789258585802255918],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case135:Realizes 26 (shape 26 3 6 47 18) :=
  verify_sound 26 ⟨3,6,47,18⟩ words135.val words135.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys16:List Key:=[⟨3,4,49,16⟩,⟨3,4,48,21⟩,⟨3,5,50,7⟩,⟨3,5,49,12⟩,⟨3,5,48,17⟩,⟨3,6,49,8⟩,⟨3,6,48,13⟩,⟨3,6,47,18⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group16:∀ v∈keys16,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case128,(List.forall_mem_cons.mpr ⟨case129,(List.forall_mem_cons.mpr ⟨case130,(List.forall_mem_cons.mpr ⟨case131,(List.forall_mem_cons.mpr ⟨case132,(List.forall_mem_cons.mpr ⟨case133,(List.forall_mem_cons.mpr ⟨case134,(List.forall_mem_cons.mpr ⟨case135,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words136:{ ws:List ℕ // verify 26 ⟨3,7,48,9⟩ ws=true } :=
  ⟨[10257,19490,12889,726064,98768,106102,366055,535247,416811,
   311567,3328045,7930532,5998965,15418474,26920110,9880238,6808845,17542757,
   4268742,10620692,11305453,8170806,793107,19433899,2575768,19345699,25744173,
   17969273,7864709,7802069,9591814,14296886,7351959,24386993,25210953,16850324,
   4196520,14099205,11817592,1362457,16298199,5592564,11277107,15779010,10522281,
   8994421,13322325,20041969,18089419,5557465,25668727,745705,21186976,23211201,
   10768114,4872865,2448852,14407236,4924591258384,1049325731649550454863427343200328844946],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case136:Realizes 26 (shape 26 3 7 48 9) :=
  verify_sound 26 ⟨3,7,48,9⟩ words136.val words136.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words137:{ ws:List ℕ // verify 26 ⟨3,7,47,14⟩ ws=true } :=
  ⟨[22818,20855,4779,280933,763521,343702,335328,241845,310896,
   592297,20363781,4402953,17452077,3707513,21076241,6858882,8181771,14886977,
   644547,2674425,15863398,20255976,22798537,13050987,16091159,23597795,10530312,
   24696624,3660199,21191111,22814223,15468243,8806745,22132304,25179496,24723244,
   22471873,5998991,233748,7427457,25273014,17831512,19444918,10927184,18004118,
   10257959,15991320,15010978,19031508,25826611,22610314,1334469,21318020,26223985,
   13154675,1163657,6882445,16978106203729320326,818404361885634889387502272746933564034],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case137:Realizes 26 (shape 26 3 7 47 14) :=
  verify_sound 26 ⟨3,7,47,14⟩ words137.val words137.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words138:{ ws:List ℕ // verify 26 ⟨3,7,46,19⟩ ws=true } :=
  ⟨[24996,180,5642,706848,779856,482424,442867,737384,583304,
   308484,21169613,9518667,21711170,15294225,25582184,14987467,15837572,22274262,
   18990324,24349844,24752134,22499938,18207919,23380421,5802729,11932943,1202959,
   19973446,5686466,26686191,24396389,8802617,2641976,18522436,13406561,7638671,
   24167179,17478905,10930567,13708544,26912288,20224696,20283737,14914112,1399277,
   11177359,2928321,18221330,19049574,6555300,20044228,26385926,804899,3615469,
   4201840,630466,21848059945575707895612325559,403023820118863822999870678391677161249],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case138:Realizes 26 (shape 26 3 7 46 19) :=
  verify_sound 26 ⟨3,7,46,19⟩ words138.val words138.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words139:{ ws:List ℕ // verify 26 ⟨3,8,49,0⟩ ws=true } :=
  ⟨[22577,25893,11522,594456,336108,638991,787751,557461,471145,
   592649,315178,8442883,4838825,12139105,18307314,13697185,13121313,3510821,
   5487371,13329029,23335723,3691599,16384597,5883189,18329108,26824983,7082704,
   20274317,2328054,2857777,14812811,25445613,23760672,11225825,8398937,7032579,
   19306799,20045236,209267,17027202,25577655,22817323,14719248,1165648,4603648,
   17609015,13797578,8106067,7353621,15451245,21373559,3487828,5727718,5742390,
   23174505,22227982,11155717,22161911,14194831,9980116,659536637139185171366556680040603518536],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case139:Realizes 26 (shape 26 3 8 49 0) :=
  verify_sound 26 ⟨3,8,49,0⟩ words139.val words139.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words140:{ ws:List ℕ // verify 26 ⟨3,8,47,10⟩ ws=true } :=
  ⟨[4672,4537,1745,495923,76967,416883,334574,840009,561359,
   79218,42095,8470039,18995206,24126241,9053575,24787577,2835063,6366996,
   22286795,8572107,19045134,20295953,8814704,8900961,18037145,12706470,13100356,
   14962434,11658968,6572848,353003,23480843,5982991,19530999,11097260,3573351,
   12588568,17840565,7684152,23567914,2151537,712111,7118467,10567829,10018999,
   23712166,23334036,4285895,16319658,24458833,22496642,4581043,21145264,9950443,
   71220,14847297,20358368,17095079,26852539390409,202388717175242104113662408704044609015],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case140:Realizes 26 (shape 26 3 8 47 10) :=
  verify_sound 26 ⟨3,8,47,10⟩ words140.val words140.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words141:{ ws:List ℕ // verify 26 ⟨3,8,46,15⟩ ws=true } :=
  ⟨[9453,12334,18127,210176,483986,3621,106830,383148,827776,
   278102,727394,15374454,5706137,22623993,792205,17456277,23731309,7056527,
   15773354,24694242,9974946,16527149,9185456,23464400,12914249,4862562,20726496,
   9486703,2669172,3316531,26281641,1186307,24709550,23323795,11550516,18613484,
   76533,6899128,25239756,26791952,9460522,13080183,21023946,17123332,1380933,
   15049353,9623076,2350581,14264085,12696816,17836264,22130279,11231373,3464452,
   19242152,1646022,23119209,27293637929779130389761,450958779669110404118193960896704878897],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case141:Realizes 26 (shape 26 3 8 46 15) :=
  verify_sound 26 ⟨3,8,46,15⟩ words141.val words141.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words142:{ ws:List ℕ // verify 26 ⟨3,8,45,20⟩ ws=true } :=
  ⟨[11686,9263,1411,794997,840004,187872,810370,629144,538953,
   110329,524887,24823107,15933588,2395686,8459570,21281537,21566670,26845194,
   14959360,4607200,1578797,5940659,22022703,13067786,4962477,22428854,3288296,
   11613772,13247209,16013650,22552036,18599416,11124837,14139476,18993721,9087212,
   3596655,13309969,662038,17981633,14724679,23530221,5921580,105257,26728674,
   19957897,18273739,20648459,15320786,3891847,24323424,18128562,1643125,5473624,
   8160529,2720170,106894495585676434081126359861,696548393969886743632402349135910966541],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case142:Realizes 26 (shape 26 3 8 45 20) :=
  verify_sound 26 ⟨3,8,45,20⟩ words142.val words142.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words143:{ ws:List ℕ // verify 26 ⟨3,9,47,6⟩ ws=true } :=
  ⟨[12953,19076,8773,539175,502541,107920,215435,197816,433544,
   394499,725536,443147,10893687,23232723,15764023,17616427,17294405,22488431,
   14243033,8860842,15945746,3289877,16145543,23279765,8533200,20702896,25798695,
   23594450,9644837,2725224,4999904,2443017,8033664,1367811,21286294,14200919,
   23156015,15349049,23167448,26794034,14328051,7449291,21335784,5721103,3965010,
   3803345,24788533,10166282,20209675,1808657,1747083,19169802,22406291,25247329,
   5491252,4689062,9585383,3573998,14762634,679270817,17705345304502823585645131019372829077],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case143:Realizes 26 (shape 26 3 9 47 6) :=
  verify_sound 26 ⟨3,9,47,6⟩ words143.val words143.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys17:List Key:=[⟨3,7,48,9⟩,⟨3,7,47,14⟩,⟨3,7,46,19⟩,⟨3,8,49,0⟩,⟨3,8,47,10⟩,⟨3,8,46,15⟩,⟨3,8,45,20⟩,⟨3,9,47,6⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group17:∀ v∈keys17,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case136,(List.forall_mem_cons.mpr ⟨case137,(List.forall_mem_cons.mpr ⟨case138,(List.forall_mem_cons.mpr ⟨case139,(List.forall_mem_cons.mpr ⟨case140,(List.forall_mem_cons.mpr ⟨case141,(List.forall_mem_cons.mpr ⟨case142,(List.forall_mem_cons.mpr ⟨case143,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words144:{ ws:List ℕ // verify 26 ⟨3,9,46,11⟩ ws=true } :=
  ⟨[233,9977,23906,157174,153144,461975,565935,416344,273874,
   211281,178731,207234,24130674,20335108,3878583,10559977,10038485,2692303,
   15324212,2563505,25407796,24655473,25705153,21368480,20458880,13114053,3474224,
   10226275,5807232,6700259,7130152,13849079,5324842,6432448,14378168,7627892,
   1512066,20583671,16360824,23343850,19694703,20163685,532142,17086090,15900813,
   5680183,2241209,13897273,23324120,17844268,17280008,22631160,17862994,1361039,
   792866,22761989,9056042,15116904,22168613487564120,401958600819406286514289418683635014693],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case144:Realizes 26 (shape 26 3 9 46 11) :=
  verify_sound 26 ⟨3,9,46,11⟩ words144.val words144.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words145:{ ws:List ℕ // verify 26 ⟨3,9,45,16⟩ ws=true } :=
  ⟨[19875,12466,7447,113321,482678,375096,230916,842066,793711,
   69959,118976,213484,16077604,2767888,15090372,23707992,9193696,11245937,
   8852847,23732809,13702785,20677845,3514424,23628384,21537298,8463859,26981638,
   23284904,3430085,12691531,88458,1524740,3975606,18657975,7095970,3749680,
   15501894,11786016,18243058,14193024,25834672,5443889,13993368,806222,7770734,
   15795750,26857864,19645070,6033781,9617089,24208036,5266727,9983563,8005011,
   26265609,14124373,22136047,242556518583443460771114,565175089891602747053616546063731707248],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case145:Realizes 26 (shape 26 3 9 45 16) :=
  verify_sound 26 ⟨3,9,45,16⟩ words145.val words145.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words146:{ ws:List ℕ // verify 26 ⟨3,9,44,21⟩ ws=true } :=
  ⟨[15046,5808,24013,662201,431577,12333,577217,353810,702466,
   86342,580166,721058,9015895,22577769,13281794,7947696,8598053,13066546,
   7487093,21511884,19354085,17179767,14322922,843300,12002855,8100662,25339204,
   15941761,1817838,2596961,11817145,18190767,8140425,6610689,23252329,22172431,
   18947464,2253864,24498282,320744,26491491,23451364,8736401,10990338,20123170,
   23876877,10538518,5472769,12717066,12949527,12083405,19664043,15207778,376404,
   18899577,1641897,3074100158832517624742930753719,229447139626207994399387795817103472774],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case146:Realizes 26 (shape 26 3 9 44 21) :=
  verify_sound 26 ⟨3,9,44,21⟩ words146.val words146.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words147:{ ws:List ℕ // verify 26 ⟨3,10,46,7⟩ ws=true } :=
  ⟨[464,22921,18765,465188,663621,430727,791330,121401,499915,
   77939,83376,401555,643851,26237077,16420425,10497614,16335968,1267301,
   219917,9784517,12793102,23529255,23256577,20503830,10590690,1745932,26521011,
   16452184,20724023,5776999,26678671,7488096,22045224,18122383,658482,3678253,
   25710807,9181728,15871722,19631461,15786147,9224906,7419543,17866506,21801105,
   4274913,6425890,3616007,7874770,26812589,18209356,22591724,24947776,21714345,
   1686698,4612786,14387854,15968944,21388971,12068251024,113590909583628200150443454847575732577],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case147:Realizes 26 (shape 26 3 10 46 7) :=
  verify_sound 26 ⟨3,10,46,7⟩ words147.val words147.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words148:{ ws:List ℕ // verify 26 ⟨3,10,45,12⟩ ws=true } :=
  ⟨[24236,13515,25299,498827,362664,764014,437012,302790,309331,
   631566,698066,738094,657943,378629,19014017,5911331,7784725,7388480,
   25314359,20263015,25272641,20316949,26429540,14468322,1868470,4710832,26456138,
   20137399,4196854,20035056,24423943,24500783,24294434,25368044,10659602,14100627,
   20979954,2826677,10797511,26987042,18102627,7515956,22231691,12748438,10271840,
   5947410,12728363,5780014,9047255,16357170,24269137,22140942,25711211,8425762,
   4411893,9929329,6703393,17111122,585679665317192801,313134941796322039852874322110654615640],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case148:Realizes 26 (shape 26 3 10 45 12) :=
  verify_sound 26 ⟨3,10,45,12⟩ words148.val words148.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words149:{ ws:List ℕ // verify 26 ⟨3,10,44,17⟩ ws=true } :=
  ⟨[18501,24321,12488,299507,317650,526613,53605,410738,543849,
   794663,238980,504145,598481,26630473,23175793,612711,14453522,3520142,
   24237779,11744559,21384665,2441423,5947152,532275,12292297,150161,8887882,
   16261537,6858496,1390102,10951941,16076020,1518739,26416136,22818178,6022825,
   18633323,17901301,13731616,15913046,7047800,19582145,12357685,1358257,4300529,
   15731058,15378661,22272420,14832344,17138071,13873336,6395298,24588384,4479786,
   15843929,20993463,10500628,29140220883994874478725164,434216860139774572219449484706560628888],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case149:Realizes 26 (shape 26 3 10 44 17) :=
  verify_sound 26 ⟨3,10,44,17⟩ words149.val words149.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words150:{ ws:List ℕ // verify 26 ⟨4,0,53,9⟩ ws=true } :=
  ⟨[6425,15052,15417,13093,1791117,15521298,14112335,25907747,7785104,
   13802776,21316206,10215584,6362851,17607830,4214513,26348724,9558192,5527569,
   18198774,756397,19090818,24959597,10169525,7974473,10997005,5705321,19222151,
   497240,19609091,7406799,26773162,10879671,2600585,19976977,1596818,16049784,
   14957961,25692587,8425266,8172856,8507466,22579558,2562195,4850023,21744168,
   10591790,8454608,22131215,1195755,2237496,23279146,13374182,5290218,13295825,
   11997461,11796681,1809418,22508866840716,145724635233281455002033929765230547467],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case150:Realizes 26 (shape 26 4 0 53 9) :=
  verify_sound 26 ⟨4,0,53,9⟩ words150.val words150.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words151:{ ws:List ℕ // verify 26 ⟨4,0,52,14⟩ ws=true } :=
  ⟨[4917,307,8245,7574,6393901,773290,1693442,5652008,3841838,
   3956172,6327606,17442150,9019107,8392276,15735188,11185393,23669261,16089542,
   22022479,13637294,25677165,22758156,536945,15216360,6639737,10034669,5474450,
   17044003,4851488,24613158,22623415,26645270,5735990,9124088,5464387,18600745,
   26981483,20645250,19243823,2861678,11323592,22327842,26616226,4579982,1238551,
   5774993,18468934,18309138,12933235,18272469,17424546,1380882,7651816,19637304,
   4926503,5540430,814381430370202892591,396677852048890693203711759988149577272],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case151:Realizes 26 (shape 26 4 0 52 14) :=
  verify_sound 26 ⟨4,0,52,14⟩ words151.val words151.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys18:List Key:=[⟨3,9,46,11⟩,⟨3,9,45,16⟩,⟨3,9,44,21⟩,⟨3,10,46,7⟩,⟨3,10,45,12⟩,⟨3,10,44,17⟩,⟨4,0,53,9⟩,⟨4,0,52,14⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group18:∀ v∈keys18,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case144,(List.forall_mem_cons.mpr ⟨case145,(List.forall_mem_cons.mpr ⟨case146,(List.forall_mem_cons.mpr ⟨case147,(List.forall_mem_cons.mpr ⟨case148,(List.forall_mem_cons.mpr ⟨case149,(List.forall_mem_cons.mpr ⟨case150,(List.forall_mem_cons.mpr ⟨case151,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words152:{ ws:List ℕ // verify 26 ⟨4,0,51,19⟩ ws=true } :=
  ⟨[21863,1265,6163,9816,12631460,26295012,26395856,21584281,26731144,
   5771014,5286627,12083473,21106338,1114841,22749322,25804949,10800301,3737226,
   11808982,6969890,24905158,9440449,16040371,11552353,3771147,6892623,6441480,
   21519918,1751350,5555887,615972,11212236,10771897,12701938,22657161,5488722,
   17172750,7602659,26989993,11961454,24535474,7983468,7809792,26909091,5947712,
   8901165,24627457,11852868,5911146,26580711,20677142,18619727,23528077,9846118,
   23215330,11278468795829220800656847010,788757938128710198364457198266661213966],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case152:Realizes 26 (shape 26 4 0 51 19) :=
  verify_sound 26 ⟨4,0,51,19⟩ words152.val words152.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words153:{ ws:List ℕ // verify 26 ⟨4,1,54,0⟩ ws=true } :=
  ⟨[11474,14609,23787,23008,377903,8758773,9541414,5754966,4999500,
   22816146,26974474,12081197,20030033,21117505,20976328,12230446,1520743,1671845,
   2904359,22157369,2106694,17989954,21808429,15977796,2272011,3716302,2366985,
   13322542,17540262,24518801,6696643,16926803,18330229,8914067,25290035,26819917,
   17112608,4446859,14928310,24765824,24379973,15837239,23760618,17277365,20602638,
   1131139,21430629,24186994,2514969,14161519,13719268,15945144,18634964,5718824,
   7736333,11577049,6859221,13132020,13272837,671438839391684270793214781115952717250],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case153:Realizes 26 (shape 26 4 1 54 0) :=
  verify_sound 26 ⟨4,1,54,0⟩ words153.val words153.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words154:{ ws:List ℕ // verify 26 ⟨4,1,52,10⟩ ws=true } :=
  ⟨[5870,8742,20553,9998,746993,25928047,25766101,12238964,7900489,
   15969061,1278022,5296881,26452608,1544400,24360533,19015464,6306476,20289105,
   2440814,13311156,23692968,15063137,15228007,14778900,698408,25222571,12598931,
   8860451,6402102,12288610,10201644,8729107,3316152,1132292,14209794,15132262,
   9659947,17610888,5691477,16156240,25514567,14291488,7873715,3778123,22840679,
   8479885,2330735,4732243,5777432,3751221,19283705,24187602,367382,22586372,
   5980524,15421650,5575042,298713144221080,955994192144330638189455008834616608202],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case154:Realizes 26 (shape 26 4 1 52 10) :=
  verify_sound 26 ⟨4,1,52,10⟩ words154.val words154.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words155:{ ws:List ℕ // verify 26 ⟨4,1,51,15⟩ ws=true } :=
  ⟨[8737,9913,9297,25127,712115,14426454,12636875,1286553,5312752,
   5803597,5522039,20105890,5577131,3674473,20230388,7459616,3203533,3427563,
   18459061,4208172,2903855,23584112,18940683,3904047,9917592,23758316,5650648,
   24532297,14291280,18205846,16358104,23682702,18882702,8063253,1575365,6666809,
   19173863,17548498,22380931,26293746,1515242,19009290,13908295,21371368,6333666,
   3768810,10163856,24132120,8589099,12931426,16794969,6297399,21562502,16384677,
   22550831,9144025,30034948418452832520237,1037482370074899494586061739702078379221],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case155:Realizes 26 (shape 26 4 1 51 15) :=
  verify_sound 26 ⟨4,1,51,15⟩ words155.val words155.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words156:{ ws:List ℕ // verify 26 ⟨4,1,50,20⟩ ws=true } :=
  ⟨[17091,1259,6477,111,449319,24618370,7487544,19074731,20235384,
   21061810,16848262,8506597,21079488,24139176,25366834,23285128,14736967,12261004,
   14894117,612107,23577154,2254314,8413333,7358024,20460281,9493261,4968081,
   2460725,25516271,25703921,23739763,11308467,10211590,17054868,9803810,4661299,
   8533745,10749956,19710413,403625,2319405,17108139,24913413,22217521,26877483,
   17538389,13278518,11981143,18920206,5880512,15336579,5736913,9783705,22660430,
   26685941,859791179047558984300864347255,639774707742589425482926286951155392787],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case156:Realizes 26 (shape 26 4 1 50 20) :=
  verify_sound 26 ⟨4,1,50,20⟩ words156.val words156.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words157:{ ws:List ℕ // verify 26 ⟨4,2,52,6⟩ ws=true } :=
  ⟨[10350,23000,20888,19649,89328,332281,25242255,18206232,15049282,
   19402432,6686999,8162306,4639494,22186614,18003250,13285546,6952320,22143274,
   824952,15096295,5540035,15819978,1328334,19202663,22613747,24950936,14439694,
   24809998,11032808,16285862,1409772,19351190,20341796,1707446,18067020,8793753,
   22549862,21267524,25212104,7020722,15915826,21440055,2752651,3522225,11068929,
   20185773,17272107,17979469,5482209,14014777,16155148,20258185,13983988,4511095,
   8507024,7479777,9985504,1762929,628530276,663866617820363169124341605639597244617],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case157:Realizes 26 (shape 26 4 2 52 6) :=
  verify_sound 26 ⟨4,2,52,6⟩ words157.val words157.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words158:{ ws:List ℕ // verify 26 ⟨4,2,51,11⟩ ws=true } :=
  ⟨[18801,3472,21295,26221,561455,201956,21700136,4917497,23398403,
   14975585,8112916,25300206,10245207,10799205,5931410,1807913,23384524,11146596,
   7940577,24695919,4721292,13837923,16275062,1229561,14763814,9981058,6382967,
   15260240,25382253,6317738,12649809,9123296,17022310,9000375,24784324,8936108,
   1482064,18266291,18881926,19020993,13361163,434228,15295763,15502679,3195918,
   8606264,5541240,20419847,20582156,11842024,8533570,8039480,11605814,5679126,
   26531082,22065486,2744845,7556382006444771,400952371535958950723785075775217910119],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case158:Realizes 26 (shape 26 4 2 51 11) :=
  verify_sound 26 ⟨4,2,51,11⟩ words158.val words158.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words159:{ ws:List ℕ // verify 26 ⟨4,2,50,16⟩ ws=true } :=
  ⟨[26069,11040,12873,9304,768051,428662,23244524,10641774,13281492,
   3317184,2608677,4575415,14985748,20256519,16977394,4427212,8959443,318502,
   8399940,19008555,10103491,12026499,19710402,25940672,24949069,11804134,17581442,
   8427020,20471008,2155124,26424854,2440886,8865442,12059377,20123660,26400036,
   8717461,20087225,24729859,7880500,24384966,19047864,6874156,21250157,13391275,
   13785383,17899073,19357809,22275371,21468376,22137175,14140563,15997633,21583364,
   23634983,10071759,317640487254769832014328,189695788418492805172871369079439690479],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case159:Realizes 26 (shape 26 4 2 50 16) :=
  verify_sound 26 ⟨4,2,50,16⟩ words159.val words159.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys19:List Key:=[⟨4,0,51,19⟩,⟨4,1,54,0⟩,⟨4,1,52,10⟩,⟨4,1,51,15⟩,⟨4,1,50,20⟩,⟨4,2,52,6⟩,⟨4,2,51,11⟩,⟨4,2,50,16⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group19:∀ v∈keys19,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case152,(List.forall_mem_cons.mpr ⟨case153,(List.forall_mem_cons.mpr ⟨case154,(List.forall_mem_cons.mpr ⟨case155,(List.forall_mem_cons.mpr ⟨case156,(List.forall_mem_cons.mpr ⟨case157,(List.forall_mem_cons.mpr ⟨case158,(List.forall_mem_cons.mpr ⟨case159,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words160:{ ws:List ℕ // verify 26 ⟨4,2,49,21⟩ ws=true } :=
  ⟨[8746,20869,15699,26097,375225,209037,14159616,15917378,26921600,
   19097312,5933699,8075545,22270319,19016782,15240874,14001546,9656985,16780069,
   2712720,20481112,1334507,22059629,1199491,4542671,14291030,18536800,18589170,
   22820144,11321975,19596901,4499552,23247155,4448998,24774221,21267699,14136003,
   13044872,14688756,13355129,17542535,19119640,5812231,17978754,17144590,13680401,
   205590,2308791,17450216,10183717,3904585,7818499,3515059,10224967,9119749,
   5456459,19907662743212799867968061968855,697538679619880135461733479971874200726],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case160:Realizes 26 (shape 26 4 2 49 21) :=
  verify_sound 26 ⟨4,2,49,21⟩ words160.val words160.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words161:{ ws:List ℕ // verify 26 ⟨4,3,51,7⟩ ws=true } :=
  ⟨[552,313,22040,22884,483440,272565,234857,21285030,25431857,
   3332686,8784496,8839787,24947281,6444146,15350820,8080849,23409005,5871949,
   16430392,21519545,1791208,15750966,7364652,9909442,15905323,9555383,14204000,
   8139279,15056951,19966441,19529871,25347154,25365642,13050464,26719819,23070889,
   11019415,8478324,21318791,22067211,11622662,16494728,11774647,10492590,11065545,
   24729140,26610930,21423147,2756344,13730896,13670882,21708952,9853041,1294341,
   26854530,6757996,8100377,19142273,22631191116,979080486305615574347771743898300881704],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case161:Realizes 26 (shape 26 4 3 51 7) :=
  verify_sound 26 ⟨4,3,51,7⟩ words161.val words161.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words162:{ ws:List ℕ // verify 26 ⟨4,3,50,12⟩ ws=true } :=
  ⟨[7340,3604,20840,14065,186073,213003,104879,23409124,12011277,
   6570404,14945418,20026577,8038568,1495529,19608696,15765175,2385107,22549965,
   20684372,10536073,17078771,17129650,8882404,21119222,25679664,1739045,11656369,
   24482574,25827337,25577090,5029410,22643398,13230763,12367123,4964705,10488627,
   9548375,21137868,22322628,18931985,21455895,18555225,26454665,7706328,10169842,
   26806785,12635296,14797161,24316313,11083779,1704406,18169056,6896140,3389046,
   13285416,16452000,10683479,842334116001666072,73467836674896599146839609534730856071],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case162:Realizes 26 (shape 26 4 3 50 12) :=
  verify_sound 26 ⟨4,3,50,12⟩ words162.val words162.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words163:{ ws:List ℕ // verify 26 ⟨4,3,49,17⟩ ws=true } :=
  ⟨[8577,9889,3819,7244,535310,702163,778854,3768648,14977625,
   19142801,8773809,22481238,20468017,5759648,22552057,14794123,1288879,15991376,
   2254464,121240,23894571,4562227,826519,5879056,18592935,14100792,15076545,
   11260402,15949962,4208918,19123684,7012652,6602155,26381649,2740407,6905893,
   10258006,19267811,9553605,11540914,26975874,17608358,13351124,22423601,22308263,
   5856555,14295105,4506305,24754735,1718416,21351812,17914644,10652173,2809112,
   25736323,12062114,25027380653066691556708138,954603966465876251441152288645594202887],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case163:Realizes 26 (shape 26 4 3 49 17) :=
  verify_sound 26 ⟨4,3,49,17⟩ words163.val words163.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words164:{ ws:List ℕ // verify 26 ⟨4,4,50,8⟩ ws=true } :=
  ⟨[5362,18066,3245,25927,229506,462604,140953,839430,3475076,
   8539791,6838698,12944695,807379,22170137,1119605,4928077,11548343,13425728,
   4233521,4658799,3385009,26717793,8741587,18071840,15411874,13994575,15846087,
   11811601,12657317,14922379,16793122,25711853,6414088,21189637,12930785,16061996,
   15129766,9871763,21220546,23651621,6075937,2434550,7060525,5791368,12681412,
   15220498,15507573,11013422,18033896,23179017,24371890,21699136,13126729,25308737,
   26238230,3817729,20351477,10500849,554406031041,539251530247037046763114838510977947110],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case164:Realizes 26 (shape 26 4 4 50 8) :=
  verify_sound 26 ⟨4,4,50,8⟩ words164.val words164.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words165:{ ws:List ℕ // verify 26 ⟨4,4,49,13⟩ ws=true } :=
  ⟨[1227,14081,2772,20707,6549,80932,237942,16433,1728803,
   19151043,1232264,25411971,7394857,17292435,22751731,2279763,13703907,3319957,
   22451577,15850036,21185640,5019079,17083946,20223654,23545929,26415816,7917285,
   251332,7789363,13965817,26468110,22623586,12731969,10136335,15094509,16876021,
   19114736,330540,17606285,8602058,17514040,12648728,5982352,11145708,18111501,
   19095904,20996819,17908087,18665836,8887652,478265,22394967,9442711,13833491,
   24716737,12888118,25792306,10853772047279601764,786119937192855125347280025163203119340],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case165:Realizes 26 (shape 26 4 4 49 13) :=
  verify_sound 26 ⟨4,4,49,13⟩ words165.val words165.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words166:{ ws:List ℕ // verify 26 ⟨4,4,48,18⟩ ws=true } :=
  ⟨[16057,19500,10392,19767,444512,241965,429711,58950,5891214,
   5967337,3515976,13315238,26301763,2672880,21432901,671959,11741849,8753357,
   25411181,13093008,6608345,4267116,21224840,20668516,7375214,20461002,21291266,
   14378327,17958373,10890464,19636907,18063566,4474607,705864,8935119,7493381,
   6873152,20730225,15745784,11221776,19596076,17515557,24171909,591109,4950644,
   2297130,5686762,14458562,24235221,20630030,9473209,21538263,12594222,17072747,
   21407798,12028312,688207336714509974621521411,97228617893845523877811533321897184933],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case166:Realizes 26 (shape 26 4 4 48 18) :=
  verify_sound 26 ⟨4,4,48,18⟩ words166.val words166.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words167:{ ws:List ℕ // verify 26 ⟨4,5,49,9⟩ ws=true } :=
  ⟨[23718,3638,15445,12081,692459,113066,143897,570638,445475,
   5592171,15309217,10226869,25610804,26395040,12263168,10498416,21616942,7359809,
   13254709,2631237,3456754,13810389,15779225,24196804,4542498,21278297,12033325,
   15212696,15852773,12895238,25428460,7618103,17511012,7450674,12194081,6856312,
   16992663,19597519,18537816,12165156,165588,24437835,2382008,19210616,22630568,
   12913095,24139969,145134,9439878,4316422,22660422,6410030,7693588,594389,
   10065442,16180984,23909912,3689972,11527929799054,270438834894873394942977089760315236409],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case167:Realizes 26 (shape 26 4 5 49 9) :=
  verify_sound 26 ⟨4,5,49,9⟩ words167.val words167.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys20:List Key:=[⟨4,2,49,21⟩,⟨4,3,51,7⟩,⟨4,3,50,12⟩,⟨4,3,49,17⟩,⟨4,4,50,8⟩,⟨4,4,49,13⟩,⟨4,4,48,18⟩,⟨4,5,49,9⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group20:∀ v∈keys20,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case160,(List.forall_mem_cons.mpr ⟨case161,(List.forall_mem_cons.mpr ⟨case162,(List.forall_mem_cons.mpr ⟨case163,(List.forall_mem_cons.mpr ⟨case164,(List.forall_mem_cons.mpr ⟨case165,(List.forall_mem_cons.mpr ⟨case166,(List.forall_mem_cons.mpr ⟨case167,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words168:{ ws:List ℕ // verify 26 ⟨4,5,48,14⟩ ws=true } :=
  ⟨[20840,10643,2788,11716,232793,566794,477301,497298,504116,
   8468807,9804420,7903657,26686224,2470154,4996816,7934501,10980824,2338863,
   2285365,6758529,25791175,7381188,23417358,209474,9549061,5721366,19207575,
   23454836,4543843,7715854,6821653,23663629,24414592,26816239,22646541,3204812,
   15441521,6390067,8021264,22307023,18556121,25204402,17947969,18514583,4905581,
   9945497,1770007,341480,24904232,18881968,1489205,13288036,12322867,19444902,
   12106880,9490866,20744756,508640735543594958891,438335511559108484294036857306926060230],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case168:Realizes 26 (shape 26 4 5 48 14) :=
  verify_sound 26 ⟨4,5,48,14⟩ words168.val words168.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words169:{ ws:List ℕ // verify 26 ⟨4,5,47,19⟩ ws=true } :=
  ⟨[8999,5142,22766,24662,231856,80650,239733,565962,475883,
   3190807,16010922,8993408,11647791,713124,12371238,25430196,13325490,15017537,
   8918634,1745282,1561736,19963311,20138217,2656009,18030701,6770053,23742020,
   5519137,11616581,22106416,799363,16920184,24327858,10934644,15925617,26938592,
   13351590,346914,26402436,23661711,11842578,22787249,24946146,14821769,14699633,
   12081708,16272820,23367873,6035567,4758881,25746723,26612467,17383137,26759370,
   12686575,20177492,29406632048101019083823137159,1040808386838754661528425367839476631979],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case169:Realizes 26 (shape 26 4 5 47 19) :=
  verify_sound 26 ⟨4,5,47,19⟩ words169.val words169.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words170:{ ws:List ℕ // verify 26 ⟨4,6,50,0⟩ ws=true } :=
  ⟨[24755,24656,17202,10733,366913,333383,433605,733711,86806,
   84360,8559001,9526392,12307215,9849925,1781294,1261676,4949760,24699334,
   13897399,21089319,6445715,15411289,23342752,12968145,10107264,14209200,12820938,
   8964599,9932237,10180375,8603992,18472452,539367,23626915,26968643,17834489,
   20268109,19342443,16143968,5956913,26420839,12357904,12670228,8139876,23267385,
   10048996,4832461,108683,11142453,478562,21168313,9962599,19541430,14229557,
   11244784,14823595,14460948,8080917,4267489,18337941,542514598191552795739692967617028113047],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case170:Realizes 26 (shape 26 4 6 50 0) :=
  verify_sound 26 ⟨4,6,50,0⟩ words170.val words170.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words171:{ ws:List ℕ // verify 26 ⟨4,6,48,10⟩ ws=true } :=
  ⟨[17131,242,8856,12569,504579,664595,788150,459289,285175,
   306867,14828652,15490150,22593127,14439699,11707961,4561378,20025990,16866328,
   13271540,18924759,11803314,22775237,4990355,17127661,15962698,11934040,13803602,
   25364275,21152225,5977401,16889926,26809671,2800999,26715363,432419,14934568,
   8120017,11132569,201768,3189387,3876298,13976751,19374409,18497805,22553741,
   19356856,4592872,20090273,9513111,14395417,18451090,12632214,15223508,11617747,
   78068,22492249,4229824,13130080,163950059947718,1023713967875188645264824020748818670735],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case171:Realizes 26 (shape 26 4 6 48 10) :=
  verify_sound 26 ⟨4,6,48,10⟩ words171.val words171.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words172:{ ws:List ℕ // verify 26 ⟨4,6,47,15⟩ ws=true } :=
  ⟨[1221,24717,13910,23554,299127,419393,479762,841961,493769,
   200456,26495371,11807303,20748930,1616516,3429585,4706866,16110839,5705344,
   22361699,18599182,13261316,4426794,11691694,1334960,20455653,7355184,2634468,
   23865356,24651853,25806223,18090023,1482195,12073171,7690700,12916019,9871544,
   23628181,15485281,18277464,13755726,22529378,22830437,21743832,16568502,14014768,
   15839434,20075818,19373129,25696672,18121221,6672815,20586624,15896128,3167862,
   26982469,5645367,15783944,12994223119941670359331,149521583938343196088637001873899002602],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case172:Realizes 26 (shape 26 4 6 47 15) :=
  verify_sound 26 ⟨4,6,47,15⟩ words172.val words172.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words173:{ ws:List ℕ // verify 26 ⟨4,6,46,20⟩ ws=true } :=
  ⟨[24331,15398,17879,76,43096,179495,3495,37320,81239,
   646952,3184015,21226927,17055298,11752205,15743384,7857237,1597581,24317455,
   1446162,4737571,16979369,23899686,23712303,23616753,16797995,23662601,24787745,
   4900249,17839173,11025095,23135880,22792486,25478278,22826006,24520008,14234131,
   14912845,12233412,11698958,2758372,8970475,26818897,22621806,14182056,21403659,
   21111862,19977649,20061442,3813721,25277125,7975106,5833379,22531248,1516651,
   6557258,26514771,960852080525338556775300127754,774412464527382846687949101189568378584],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case173:Realizes 26 (shape 26 4 6 46 20) :=
  verify_sound 26 ⟨4,6,46,20⟩ words173.val words173.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words174:{ ws:List ℕ // verify 26 ⟨4,7,48,6⟩ ws=true } :=
  ⟨[12809,5452,20171,22636,409139,671758,318885,41737,309045,
   729569,613122,11042950,1282133,22534288,26598884,24720632,8067087,21764409,
   11809458,10996534,9818183,11646288,23149361,6656558,22446883,19268334,24535590,
   10007586,24198659,5263159,6696488,8494615,18424503,4790378,2426635,3662281,
   19216521,21215276,9786516,8532773,15229366,2538848,15903795,1214740,18997255,
   20136649,11144200,1259108,15080787,6375077,23087893,11772365,22041127,3324595,
   7127220,21488883,19553893,20450088,4294157,773363466,14332788186732470546657907596689316329],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case174:Realizes 26 (shape 26 4 7 48 6) :=
  verify_sound 26 ⟨4,7,48,6⟩ words174.val words174.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words175:{ ws:List ℕ // verify 26 ⟨4,7,47,11⟩ ws=true } :=
  ⟨[19633,22928,21539,18550,308430,368390,82027,734291,310442,
   206228,692997,3806599,14429440,24122801,18324812,23143439,11016311,2331861,
   17582464,4761857,2499246,6425234,5522672,19632397,679603,12038608,1794789,
   18141241,23397829,12362446,10628755,24372680,17446259,17488520,14111536,20192568,
   14454215,579146,5356626,18878873,16355082,11305205,1685506,16822884,21535335,
   12105878,25582784,8479206,18633027,23090982,9584146,4799533,20690601,25216584,
   16158007,9494326,10272427,24188971,8530357797630052,225334600170558827812140767642347887138],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case175:Realizes 26 (shape 26 4 7 47 11) :=
  verify_sound 26 ⟨4,7,47,11⟩ words175.val words175.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys21:List Key:=[⟨4,5,48,14⟩,⟨4,5,47,19⟩,⟨4,6,50,0⟩,⟨4,6,48,10⟩,⟨4,6,47,15⟩,⟨4,6,46,20⟩,⟨4,7,48,6⟩,⟨4,7,47,11⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group21:∀ v∈keys21,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case168,(List.forall_mem_cons.mpr ⟨case169,(List.forall_mem_cons.mpr ⟨case170,(List.forall_mem_cons.mpr ⟨case171,(List.forall_mem_cons.mpr ⟨case172,(List.forall_mem_cons.mpr ⟨case173,(List.forall_mem_cons.mpr ⟨case174,(List.forall_mem_cons.mpr ⟨case175,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words176:{ ws:List ℕ // verify 26 ⟨4,7,46,16⟩ ws=true } :=
  ⟨[2663,22017,1195,4719,254297,670467,760521,239713,238740,
   419242,613774,26888360,2299001,24908352,23697904,14870121,9779746,22371443,
   11061942,22129896,23856398,19210791,15370983,245846,26583462,2892363,2579492,
   21594797,25746933,13074627,17077731,23561556,19304824,10638565,18465142,17239584,
   13945646,17575988,12051494,5652696,18226885,5907669,14438945,7496717,5771667,
   11554892,4967744,306792,19085314,19596591,24381940,8788118,18124493,20351022,
   13250101,25665632,17209081,699212682678033471694124,1033712976103096609789117525561556715571],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case176:Realizes 26 (shape 26 4 7 46 16) :=
  verify_sound 26 ⟨4,7,46,16⟩ words176.val words176.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words177:{ ws:List ℕ // verify 26 ⟨4,7,45,21⟩ ws=true } :=
  ⟨[21609,1700,17449,4439,840706,458892,287330,451816,492659,
   763089,789674,9443980,11055343,823672,21605888,5737712,12129320,25410157,
   26719882,25865633,15515785,497943,24762414,11221069,4433624,9083702,15010961,
   9878168,8396394,2437495,13190768,3984064,4817474,24152722,21699627,6758947,
   16329398,25643447,22559885,13830499,16310786,21737668,5482508,5254701,1581548,
   23240816,22649415,11753881,22799906,2344585,10688240,18014294,21474597,19575044,
   19976997,17090670,14246849493686076367330812089518,670699614875274447417402870378311726327],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case177:Realizes 26 (shape 26 4 7 45 21) :=
  verify_sound 26 ⟨4,7,45,21⟩ words177.val words177.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words178:{ ws:List ℕ // verify 26 ⟨4,8,47,7⟩ ws=true } :=
  ⟨[20504,19136,1744,1491,297625,758989,564502,211265,99609,
   809420,662611,15461,12732070,12163778,8086544,5906797,22460524,12259392,
   9645792,6970991,18310516,1851719,13751744,18956004,10642604,8177856,3360361,
   4504902,5933576,3744212,4567757,2268941,11717134,21318785,19945037,9034212,
   23421539,151978,26718225,17488180,7752469,19118255,5301673,3718660,12047975,
   1426709,25255497,12674248,26971509,17552684,18416951,16886579,25634315,24462721,
   3937608,2655656,15982344,24531534,14147719,11057414338,480145980385782310282621699147115418962],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case178:Realizes 26 (shape 26 4 8 47 7) :=
  verify_sound 26 ⟨4,8,47,7⟩ words178.val words178.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words179:{ ws:List ℕ // verify 26 ⟨4,8,46,12⟩ ws=true } :=
  ⟨[10278,4136,16758,16652,779284,759556,768610,248111,320748,
   470134,344489,122375,7660086,13785173,156850,1125996,14111787,1363384,
   5983372,15339176,4564682,3354957,444528,8468166,16325387,10980145,24122919,
   26744846,578323,21566124,14208215,22650512,20457135,16410024,14291238,12692216,
   1520217,19147952,17882414,11293870,22851942,12590127,2122254,24513295,11542866,
   3955265,2281520,14793862,22782763,18343012,18430082,9440884,21718210,11113952,
   11149557,8952310,12094631,2397511,474306285183683335,192048829146811894845117385419370291655],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case179:Realizes 26 (shape 26 4 8 46 12) :=
  verify_sound 26 ⟨4,8,46,12⟩ words179.val words179.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words180:{ ws:List ℕ // verify 26 ⟨4,8,45,17⟩ ws=true } :=
  ⟨[1380,17480,5687,14739,15634,570069,213292,515754,450153,
   544567,832872,596111,20669578,15049778,22332645,15371917,25508487,25866382,
   7454130,7968847,5594708,10166743,17389763,7127480,23450848,1445578,25218224,
   22023513,3284306,6631796,15408418,21806242,25674085,7430713,26806309,19022213,
   3907013,13671958,6596621,19254773,10256910,2527020,208420,21258639,2793687,
   20483360,5001730,8832012,22232769,6849797,5266569,14729475,2458262,3194232,
   9163306,21313203,25891251,29885250980980827326203465,118890683611912715919433863027953391114],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case180:Realizes 26 (shape 26 4 8 45 17) :=
  verify_sound 26 ⟨4,8,45,17⟩ words180.val words180.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words181:{ ws:List ℕ // verify 26 ⟨4,9,46,8⟩ ws=true } :=
  ⟨[22223,16130,6925,18836,262883,404482,697966,503858,217333,
   481529,515408,22969,286476,4829522,13676325,2798705,17543864,18106539,
   441688,19256887,626484,19121474,13129024,9766343,20729905,19169432,10170478,
   26478244,13908103,9837940,5516426,6397710,10686547,1780531,6815855,14698178,
   5778892,11613718,1840617,24951829,24502535,2756921,17990860,22124275,18621540,
   23673491,7358570,14295241,14247620,9969253,2283617,16896569,4954913,6477075,
   18301071,13980139,2641384,7396997,19093776,495572067415,926975903613218078131296823549282199090],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case181:Realizes 26 (shape 26 4 9 46 8) :=
  verify_sound 26 ⟨4,9,46,8⟩ words181.val words181.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words182:{ ws:List ℕ // verify 26 ⟨4,9,45,13⟩ ws=true } :=
  ⟨[10390,17196,24896,1166,492101,151893,629157,426739,412689,
   495622,70852,638664,451921,9579737,13739090,15017187,15437410,7524817,
   9189770,18212514,3945995,12016385,26267090,25419248,103746,13722805,15380832,
   13883496,19595504,12256905,4588216,2476167,23616659,24788517,11002471,1336818,
   19125866,12895511,26331921,9637345,22131179,22328646,9950469,14917997,22619889,
   8788480,22070384,15996967,23268077,24727649,17965638,21781875,13669748,21182774,
   10226320,13374978,16934634,668377,9734180997370103408,964654455813509650801213376986756592209],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case182:Realizes 26 (shape 26 4 9 45 13) :=
  verify_sound 26 ⟨4,9,45,13⟩ words182.val words182.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words183:{ ws:List ℕ // verify 26 ⟨4,9,44,18⟩ ws=true } :=
  ⟨[2512,24129,7593,14436,330135,722169,188213,447808,557590,
   498314,377925,631353,774151,5781088,25399788,4934967,5643766,15131946,
   9856532,16976579,2755627,13971910,6931851,4989094,25802799,12703348,2138551,
   15484104,26396740,22761906,8641282,9210540,26216879,24324632,18432612,23548040,
   16041717,11780502,695471,6397548,26878531,22218244,1728689,24620035,23669293,
   15060025,13995621,8882410,22333800,3475213,1180236,798006,770342,19703982,
   18486574,6896760,1748105,763138617311993476033424911,450703178077341926012494792408748647638],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case183:Realizes 26 (shape 26 4 9 44 18) :=
  verify_sound 26 ⟨4,9,44,18⟩ words183.val words183.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys22:List Key:=[⟨4,7,46,16⟩,⟨4,7,45,21⟩,⟨4,8,47,7⟩,⟨4,8,46,12⟩,⟨4,8,45,17⟩,⟨4,9,46,8⟩,⟨4,9,45,13⟩,⟨4,9,44,18⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group22:∀ v∈keys22,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case176,(List.forall_mem_cons.mpr ⟨case177,(List.forall_mem_cons.mpr ⟨case178,(List.forall_mem_cons.mpr ⟨case179,(List.forall_mem_cons.mpr ⟨case180,(List.forall_mem_cons.mpr ⟨case181,(List.forall_mem_cons.mpr ⟨case182,(List.forall_mem_cons.mpr ⟨case183,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words184:{ ws:List ℕ // verify 26 ⟨4,10,45,9⟩ ws=true } :=
  ⟨[4110,22548,13924,21650,282730,200096,629121,229669,240073,
   572009,747043,510273,452081,549586,278645,13912066,19039916,24953187,
   4545894,8494712,17247850,3760809,23396869,21018054,11688373,11835826,18037896,
   23549203,25615852,18562739,1282859,26403058,15472972,8014934,18159047,3158721,
   17906263,22557314,4595220,23338054,24392499,4284720,25300768,25279201,11608544,
   3768492,1528616,11971237,16868663,21159697,21277176,6342329,2855461,15980276,
   16036453,1648048,1878089,2600492,11803220,8098713867479,724071466277577883721804925862637864018],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case184:Realizes 26 (shape 26 4 10 45 9) :=
  verify_sound 26 ⟨4,10,45,9⟩ words184.val words184.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words185:{ ws:List ℕ // verify 26 ⟨4,10,44,14⟩ ws=true } :=
  ⟨[7616,25143,11762,7913,840931,665304,6550,337670,624692,
   441907,367073,264913,377909,45133,21535143,14396501,15910288,13796964,
   9196672,15472215,8865071,19020803,16129363,24335635,16080983,4277678,3663301,
   4393768,8979591,16952119,12203715,5518707,7376144,11083533,24222501,1376870,
   11174275,25678034,17523938,5552660,13341209,22333456,11552072,14787658,13286088,
   16983858,4606521,3856724,803177,21437138,7715205,21726658,9591408,12374021,
   16834691,26228019,22784403,7901558,62822015855536910984,348494801186178878684497109505411614743],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case185:Realizes 26 (shape 26 4 10 44 14) :=
  verify_sound 26 ⟨4,10,44,14⟩ words185.val words185.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words186:{ ws:List ℕ // verify 26 ⟨4,10,43,19⟩ ws=true } :=
  ⟨[18856,17601,18488,16501,810195,569711,81081,680403,471149,
   774218,645322,201268,536852,85037,4299541,549286,8509845,10804632,
   1114601,1429017,22486272,5842168,2666052,13187365,138892,23369896,9156312,
   26521044,17222827,12632778,738935,2370981,4248143,7430251,332500,21135914,
   23911649,18055282,26483187,26918222,14210090,11316867,4962507,24164625,16955511,
   2578677,22776390,15766856,15963821,18142819,9451660,4513805,2510064,8539440,
   17375023,16468771,25748491,15463811195233030536505213145,1041628094167450773335204219696697292580],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case186:Realizes 26 (shape 26 4 10 43 19) :=
  verify_sound 26 ⟨4,10,43,19⟩ words186.val words186.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words187:{ ws:List ℕ // verify 26 ⟨5,0,53,6⟩ ws=true } :=
  ⟨[6435,18124,8566,21752,18029,22231426,14834789,22757873,6083137,
   16377142,13872513,5001553,25530671,1346055,8604163,22191848,12050093,25711634,
   19188963,15831378,20120037,19049549,5586967,10019092,12240980,3195155,578168,
   2437764,22513921,13118515,24711561,18438958,15476151,1262862,20456823,24909098,
   16154969,23861408,7071396,16922309,1718518,22130286,14746256,15029650,18186393,
   19995424,5326580,13371616,9677518,15984038,12361970,16076500,266947,24514081,
   3618058,7486732,6841386,5642893,59150114,486510005232065693148017803132509326022],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case187:Realizes 26 (shape 26 5 0 53 6) :=
  verify_sound 26 ⟨5,0,53,6⟩ words187.val words187.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words188:{ ws:List ℕ // verify 26 ⟨5,0,52,11⟩ ws=true } :=
  ⟨[5425,24033,1740,16652,24078,21155052,7624163,8897089,22187064,
   9477635,20032661,15040787,21735460,8952184,24711973,17468205,25338195,14424517,
   7489101,26826070,22457409,15013581,15983044,2769184,12965074,15748386,6295305,
   5755179,7350350,2633304,778745,17422404,10217106,26622659,26850801,23374240,
   20062630,6632047,9855534,14962706,7671829,8174263,25894432,12272424,6468322,
   17122341,479788,3802532,6958137,5848450,3743021,1694854,9580661,23268690,
   21611591,8510882,18591222,24254997424773398,962923274584208956836146557069762734852],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case188:Realizes 26 (shape 26 5 0 52 11) :=
  verify_sound 26 ⟨5,0,52,11⟩ words188.val words188.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words189:{ ws:List ℕ // verify 26 ⟨5,0,51,16⟩ ws=true } :=
  ⟨[6469,24352,23074,14080,26308,7683123,7421603,22457521,4772656,
   17517331,10623617,24467857,18171907,12763587,23387819,7717936,20620075,25577999,
   2567941,19579297,7349433,4864271,22823946,9181575,7016226,1880535,10038288,
   12029200,12846260,1529858,10233963,1465859,12192428,9014930,25297396,25220259,
   9878916,8953570,23733805,9522634,6346989,19006767,14229139,266981,7805604,
   3919241,11802214,3296589,24331730,7661167,26810677,10564116,25400898,25638166,
   15906822,24626989,820032307916198151203630,289094328447731250563339110254185662019],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case189:Realizes 26 (shape 26 5 0 51 16) :=
  verify_sound 26 ⟨5,0,51,16⟩ words189.val words189.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words190:{ ws:List ℕ // verify 26 ⟨5,0,50,21⟩ ws=true } :=
  ⟨[21538,18919,273,1430,11715,3482701,22596227,2557031,17948333,
   12333856,19694752,157044,17571137,13655284,7478029,26565187,17188083,5639944,
   2474708,9625240,11575916,26885511,6836490,11984402,15849561,23093316,12653781,
   11295827,9869319,1817204,9585137,17982017,5868852,72170,26738990,18956964,
   4535799,1856879,6344169,5694727,10949042,12597930,24461612,22863411,16422248,
   25633285,4562643,21373518,6939126,18298565,12277043,14900805,4309416,26428777,
   9127558,126756675074852977748826859251,993206275326927282436329372703380542568],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case190:Realizes 26 (shape 26 5 0 50 21) :=
  verify_sound 26 ⟨5,0,50,21⟩ words190.val words190.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words191:{ ws:List ℕ // verify 26 ⟨5,1,52,7⟩ ws=true } :=
  ⟨[2865,25618,4174,17613,18826,445156,25715991,14870134,12038850,
   8798801,10108467,20415786,19673654,10227342,17090807,17139022,26870372,11977047,
   7395597,7719023,12115756,4504904,19136994,22754946,12629495,24283337,5918464,
   17060167,9836886,5815009,2547847,3319952,22624365,4200908,13948275,7019924,
   5948054,22848753,11732056,13643045,5444275,746819,297230,11182296,26268867,
   16785157,14730261,3882561,15904024,16994018,775276,26684559,14109770,13212933,
   7117943,19028756,19976547,8053300,9110065699,605030058542844525562887170830136614968],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case191:Realizes 26 (shape 26 5 1 52 7) :=
  verify_sound 26 ⟨5,1,52,7⟩ words191.val words191.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys23:List Key:=[⟨4,10,45,9⟩,⟨4,10,44,14⟩,⟨4,10,43,19⟩,⟨5,0,53,6⟩,⟨5,0,52,11⟩,⟨5,0,51,16⟩,⟨5,0,50,21⟩,⟨5,1,52,7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group23:∀ v∈keys23,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case184,(List.forall_mem_cons.mpr ⟨case185,(List.forall_mem_cons.mpr ⟨case186,(List.forall_mem_cons.mpr ⟨case187,(List.forall_mem_cons.mpr ⟨case188,(List.forall_mem_cons.mpr ⟨case189,(List.forall_mem_cons.mpr ⟨case190,(List.forall_mem_cons.mpr ⟨case191,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words192:{ ws:List ℕ // verify 26 ⟨5,1,51,12⟩ ws=true } :=
  ⟨[7796,8610,12323,11795,8327,118504,23437090,664227,11815022,
   10204753,2658505,23308672,2101652,18463318,8735793,1192974,12031794,7095617,
   24787375,19016919,18596646,7357545,6957344,10502201,23502510,15096326,7880408,
   1433359,13841141,5300014,13735508,20335266,2903527,23692052,1708487,5450417,
   5654304,23239782,14014218,5621171,16950627,1484598,3944825,14995575,4536834,
   12898095,14429253,7754962,1323529,9951012,25217544,11216560,3300687,8588000,
   15253058,15884468,4924021,294599265398571673,873623633209196915278006766809911707659],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case192:Realizes 26 (shape 26 5 1 51 12) :=
  verify_sound 26 ⟨5,1,51,12⟩ words192.val words192.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words193:{ ws:List ℕ // verify 26 ⟨5,1,50,17⟩ ws=true } :=
  ⟨[6819,23564,16504,3085,24174,108328,21037560,9487751,18660995,
   14887337,25473383,24813185,6350167,9076944,2823562,17907028,16474852,18329645,
   13911716,24220113,15993443,22201710,19412642,7791752,8721458,6873228,7874564,
   10040021,18900206,19639513,8569654,15407192,12082479,20983560,11811350,3749221,
   5447714,24364037,2478510,22422136,15030560,26322987,20498917,21705815,9627315,
   793063,7453075,1561956,9786416,4918642,20133642,4869136,17426060,21568585,
   20661540,19045430,17884493806926201290995297,655536099269211958731444124023785727347],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case193:Realizes 26 (shape 26 5 1 50 17) :=
  verify_sound 26 ⟨5,1,50,17⟩ words193.val words193.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words194:{ ws:List ℕ // verify 26 ⟨5,2,51,8⟩ ws=true } :=
  ⟨[25611,16049,2273,8690,4313,463427,138892,14959991,13852839,
   20743431,2500043,1458181,13801764,1595473,3183095,17960160,23505586,14262921,
   21543590,12869721,352494,24757830,3839563,17162701,24450866,10949716,13294354,
   24423576,6398705,24159908,10557831,10165945,9777720,671159,17579029,9445458,
   16027238,9229045,10699513,23071237,19546599,15784325,21596630,19961880,3877940,
   18001401,25274988,17937127,23562673,2796804,17092298,11927699,21345381,7016968,
   13679256,5545491,26753613,22454593,668709439823,67130532256337217944089479717655170744],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case194:Realizes 26 (shape 26 5 2 51 8) :=
  verify_sound 26 ⟨5,2,51,8⟩ words194.val words194.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words195:{ ws:List ℕ // verify 26 ⟨5,2,50,13⟩ ws=true } :=
  ⟨[17711,19751,14132,3446,5736,795786,689480,7375637,13146784,
   167658,22742316,14260559,26397160,3546688,14385304,15426176,15060473,1608014,
   6772005,22158672,5669399,209703,13182027,23562980,13836310,8819308,6661236,
   12376135,21148362,7622957,24153863,21699746,5584245,18210180,26754154,10166624,
   14114450,15355218,16924403,1692772,16830951,17944370,17371512,13388148,9963654,
   24715729,1268235,20717678,22841361,25928198,25636911,7801265,13128234,23248562,
   24426649,26252803,2319923,3077197111794114610,530825971519855029300209815716565225730],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case195:Realizes 26 (shape 26 5 2 50 13) :=
  verify_sound 26 ⟨5,2,50,13⟩ words195.val words195.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words196:{ ws:List ℕ // verify 26 ⟨5,2,49,18⟩ ws=true } :=
  ⟨[12568,22827,20864,26324,24362,320002,727218,73348,12309252,
   11816608,5865814,24140240,1195330,25658581,2573431,2273397,17898061,6021473,
   22498449,18230457,14368151,21046064,25206163,10043621,18136647,20651782,13741706,
   24719809,302403,22846952,14420565,9146954,23160196,3409541,19700195,22360260,
   8566993,26692237,1364242,26266703,12660278,5670616,8851232,20686029,11029604,
   12238983,14819755,512568,13110581,15908917,26848777,6815914,25511662,17839631,
   7812403,24812646,171038895429732584518799817,155000090128807335272331887197727162968],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case196:Realizes 26 (shape 26 5 2 49 18) :=
  verify_sound 26 ⟨5,2,49,18⟩ words196.val words196.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words197:{ ws:List ℕ // verify 26 ⟨5,3,50,9⟩ ws=true } :=
  ⟨[24140,13105,3346,24589,6322,767280,472212,398984,25723137,
   22789639,24916692,18506414,12944495,23902579,24949863,4417159,17863906,25778439,
   6004811,5687445,1194259,7944982,1889769,22042828,10096388,8931370,6611565,
   2118223,20221461,12051587,21594849,10038710,10017868,20458274,6305880,18080883,
   6642113,5752185,11076108,4594978,20266028,6656532,9822734,20688111,21486122,
   10511653,2764458,7343789,18418088,6870050,6402519,15740164,9224399,11277422,
   20141764,3486774,5813782,2626837,25437193999369,656155752058562528804889588910563727640],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case197:Realizes 26 (shape 26 5 3 50 9) :=
  verify_sound 26 ⟨5,3,50,9⟩ words197.val words197.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words198:{ ws:List ℕ // verify 26 ⟨5,3,49,14⟩ ws=true } :=
  ⟨[1177,15372,8289,14592,13426,221739,567478,624136,8475414,
   2151658,11574703,15063245,26824937,14013154,5695086,6012593,19423274,13242026,
   9476724,16066311,18951470,18121063,6304820,2907344,16384705,626162,17437408,
   10198466,3167608,22482082,10965800,24486291,2668691,23670963,4764181,791780,
   17539631,14436916,16553622,5511504,13942384,12664088,11251862,4522541,3498679,
   23900469,5465152,6998243,17237753,6868324,15904324,26922410,25313523,9552933,
   8640818,13047894,12838243,788835572437518656648,267977858996195707549630514460347841295],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case198:Realizes 26 (shape 26 5 3 49 14) :=
  verify_sound 26 ⟨5,3,49,14⟩ words198.val words198.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words199:{ ws:List ℕ // verify 26 ⟨5,3,48,19⟩ ws=true } :=
  ⟨[20241,5400,14065,6259,6889,178978,238217,375472,8041770,
   15314698,23638538,2811192,11589763,23144498,7425153,1707351,3905193,18166805,
   15282358,23573955,15225240,23442041,4447252,5777005,6800398,10752812,26233249,
   1694480,3638476,20177652,26466566,5550307,22747282,25662701,19208633,16060775,
   26761866,13713187,4754444,18507110,2514528,16418249,8819445,4987407,2869425,
   4507918,218504,15745138,20622416,5460736,17385256,23381216,2698529,16359508,
   11981271,5284395,30526915851146764792839388545,47543512466097855153151225566508822993],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case199:Realizes 26 (shape 26 5 3 48 19) :=
  verify_sound 26 ⟨5,3,48,19⟩ words199.val words199.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys24:List Key:=[⟨5,1,51,12⟩,⟨5,1,50,17⟩,⟨5,2,51,8⟩,⟨5,2,50,13⟩,⟨5,2,49,18⟩,⟨5,3,50,9⟩,⟨5,3,49,14⟩,⟨5,3,48,19⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group24:∀ v∈keys24,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case192,(List.forall_mem_cons.mpr ⟨case193,(List.forall_mem_cons.mpr ⟨case194,(List.forall_mem_cons.mpr ⟨case195,(List.forall_mem_cons.mpr ⟨case196,(List.forall_mem_cons.mpr ⟨case197,(List.forall_mem_cons.mpr ⟨case198,(List.forall_mem_cons.mpr ⟨case199,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words200:{ ws:List ℕ // verify 26 ⟨5,4,51,0⟩ ws=true } :=
  ⟨[14472,24332,1195,4899,134,282328,460045,470262,708081,
   23365045,23500116,7492977,7015714,1463539,17847831,1722498,16107562,2121080,
   24554191,16049396,9463320,2936554,3334640,3848360,25741574,237646,5486374,
   16856545,19935952,3159334,19412521,17190981,3519274,13749636,24401065,2499735,
   8958528,26581655,494277,3376692,19709047,14926033,1885528,12259981,2810001,
   16125382,9969991,18973901,20070424,2474643,16003396,20141861,26696758,11545257,
   21147896,21281387,19675462,19056234,22781519,9058902,851641981468033887151059610759230270745],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case200:Realizes 26 (shape 26 5 4 51 0) :=
  verify_sound 26 ⟨5,4,51,0⟩ words200.val words200.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words201:{ ws:List ℕ // verify 26 ⟨5,4,49,10⟩ ws=true } :=
  ⟨[13992,13955,3374,22227,23956,761240,25108,76528,366733,
   2796145,2767429,10047731,2563245,15969593,17865206,4777571,18004295,15230056,
   12330152,1191525,26902868,3681322,7122474,2143831,6742496,3379701,22071529,
   16147888,12270132,6070520,11950159,6694616,26814903,12730565,17187858,23167370,
   18521608,16489125,2328011,153317,15438534,23503936,26557870,19258481,8403346,
   2249324,14270471,4539097,25502101,20063782,8900790,20711144,18319000,1313366,
   16944617,3198424,1367065,4790920,659796106874229,662095795612708289099322130658845181683],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case201:Realizes 26 (shape 26 5 4 49 10) :=
  verify_sound 26 ⟨5,4,49,10⟩ words201.val words201.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words202:{ ws:List ℕ // verify 26 ⟨5,4,48,15⟩ ws=true } :=
  ⟨[5408,6585,232,623,358,320161,267993,284888,16856,
   17873139,580981,16341634,9636300,5352848,16908870,14788104,1549732,6408965,
   25272913,23154048,12193325,3546848,24664521,22096950,13243858,24716536,16289881,
   1645677,4399447,13821047,12932674,18234510,22588687,10276266,5826007,20473576,
   2373271,1580403,21183825,22560467,3645226,4993202,5875055,20402762,8071202,
   7376394,22489101,1315142,19259917,26877109,13308281,10117538,20067046,21251364,
   13275937,22267587,1720408,23304234700870424966872,73762200930094915561802953030239470661],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case202:Realizes 26 (shape 26 5 4 48 15) :=
  verify_sound 26 ⟨5,4,48,15⟩ words202.val words202.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words203:{ ws:List ℕ // verify 26 ⟨5,4,47,20⟩ ws=true } :=
  ⟨[2318,11973,13441,22128,2183,598177,771085,495929,611652,
   11328643,14822932,23774639,12636519,658712,5463827,8436502,386325,16864045,
   18621541,2430773,23415437,15936277,6654545,13697746,22782181,11655470,21536266,
   16390659,18567407,17084896,13286105,2410863,22325515,2819411,25348897,24627406,
   9614432,4830545,602446,13155107,16364272,7110901,7456055,8545905,8161688,
   9487731,21273655,13853198,9930093,19928134,5996748,3347155,8786708,16813516,
   17059058,25668331,799095928832316662216973000716,605214310197842851197530332290945851877],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case203:Realizes 26 (shape 26 5 4 47 20) :=
  verify_sound 26 ⟨5,4,47,20⟩ words203.val words203.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words204:{ ws:List ℕ // verify 26 ⟨5,5,49,6⟩ ws=true } :=
  ⟨[13396,25207,16740,12554,25836,218272,361997,249366,565678,
   114935,3705451,16553187,19406897,6623348,16107809,4921505,17289685,25661859,
   16460818,3461525,13854031,11723417,7776302,20068693,20349590,25610694,13326135,
   4995241,9806570,22814353,10159842,16788069,24666415,13109920,26782273,12338470,
   9835309,9896217,3782930,4786551,640226,4891345,2136601,5692172,504281,
   6006383,11272901,7657184,8469236,22463890,21506116,23531314,25201842,21567873,
   8509510,12229972,7062531,20200673,6785427,387096711,1031796008225547535010102297947539099810],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case204:Realizes 26 (shape 26 5 5 49 6) :=
  verify_sound 26 ⟨5,5,49,6⟩ words204.val words204.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words205:{ ws:List ℕ // verify 26 ⟨5,5,48,11⟩ ws=true } :=
  ⟨[3300,5489,3269,24649,10452,702727,321194,208399,113460,
   36614,1773941,24923641,7842905,13777110,18657581,21416015,12755088,25743872,
   220426,19255481,11028706,26424691,2830065,12788192,2736404,3518504,5757037,
   20494740,1201641,22446226,19075712,13702465,9023641,17571182,15879905,15345174,
   25346285,10133509,2623052,833255,17828297,19149137,20666094,3976211,10990264,
   10926852,15837650,6358832,11243815,25897569,19192037,14704263,22207043,24415788,
   18110485,19673207,18042017,18567207,9864049173380834,283214541741673852963409203725996657673],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case205:Realizes 26 (shape 26 5 5 48 11) :=
  verify_sound 26 ⟨5,5,48,11⟩ words205.val words205.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words206:{ ws:List ℕ // verify 26 ⟨5,5,47,16⟩ ws=true } :=
  ⟨[10928,5386,13593,22215,12482,625716,157356,6691,155400,
   202320,23605285,16310930,3853551,10034347,22387784,17967321,5651795,6333684,
   24136357,23700212,10228081,26884864,6677805,17541927,15032998,23082168,15242531,
   21062157,13384723,4702259,26944055,4206868,7677614,5357839,18527570,704302,
   7617133,25547315,21486156,13065411,3749367,20123938,7397956,3475988,23138977,
   6606194,26380656,12306881,13338641,4229677,4315566,24545769,1477992,13403627,
   7348440,15410693,10495382,891953203560028455326017,66798591499413295002557507590398652753],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case206:Realizes 26 (shape 26 5 5 47 16) :=
  verify_sound 26 ⟨5,5,47,16⟩ words206.val words206.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words207:{ ws:List ℕ // verify 26 ⟨5,5,46,21⟩ ws=true } :=
  ⟨[9296,4710,6863,16722,17862,502176,688677,824066,296334,
   281344,5475022,400994,17980201,10652071,22525094,9210896,23317036,15316693,
   26754197,20743831,13845225,6327690,21193187,14389539,1292720,5553804,14831904,
   9180738,23707024,17933016,21615985,3393323,15207592,17011032,19176185,24204520,
   1427896,10948371,3496535,9078475,19291156,12017959,22438256,10158451,4646092,
   22779378,24446577,1326327,2766090,6657635,2245262,17903073,19014240,5290784,
   11953396,11149877,26744469660814479593599012112777,473249939228003008438728817777875273033],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case207:Realizes 26 (shape 26 5 5 46 21) :=
  verify_sound 26 ⟨5,5,46,21⟩ words207.val words207.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys25:List Key:=[⟨5,4,51,0⟩,⟨5,4,49,10⟩,⟨5,4,48,15⟩,⟨5,4,47,20⟩,⟨5,5,49,6⟩,⟨5,5,48,11⟩,⟨5,5,47,16⟩,⟨5,5,46,21⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group25:∀ v∈keys25,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case200,(List.forall_mem_cons.mpr ⟨case201,(List.forall_mem_cons.mpr ⟨case202,(List.forall_mem_cons.mpr ⟨case203,(List.forall_mem_cons.mpr ⟨case204,(List.forall_mem_cons.mpr ⟨case205,(List.forall_mem_cons.mpr ⟨case206,(List.forall_mem_cons.mpr ⟨case207,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words208:{ ws:List ℕ // verify 26 ⟨5,6,48,7⟩ ws=true } :=
  ⟨[4503,9709,20624,22086,1796,150833,396971,592585,242001,
   739449,269323,12654777,4477106,3464709,7667881,5522095,3357771,16397859,
   17610057,7870903,9191449,7525806,16899852,26780071,12869289,8986374,7854211,
   15304490,504467,1464436,1550928,22368548,12262039,20503875,1786354,20628939,
   6588599,15093064,9801945,22110855,3166680,11295169,8900022,25167915,6919882,
   26845198,24157554,13765240,20678902,26710039,296109,12589522,18240769,6045227,
   15393317,2429392,18891865,22761849,17143853,3693758029,517506623091769557504697639496385059366],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case208:Realizes 26 (shape 26 5 6 48 7) :=
  verify_sound 26 ⟨5,6,48,7⟩ words208.val words208.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words209:{ ws:List ℕ // verify 26 ⟨5,6,47,12⟩ ws=true } :=
  ⟨[2838,7715,1208,7769,22129,498306,110317,495891,74261,
   372788,66342,20300871,19281954,19176896,7396533,24258002,10986130,26887298,
   17030246,16254533,111127,2866411,15208198,13908713,25872873,26980435,21520645,
   21119416,10903917,6906401,4981237,5808537,5550798,20697325,19326443,18981572,
   4554922,1562741,3814542,8395929,14110016,26563950,8431303,1780909,22761484,
   6874227,11160611,26743881,13247494,24688294,9788693,6458667,8995526,10686480,
   13088467,10084817,11043502,23641866,925687088252588075,1010511044859889142126317004812976457525],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case209:Realizes 26 (shape 26 5 6 47 12) :=
  verify_sound 26 ⟨5,6,47,12⟩ words209.val words209.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words210:{ ws:List ℕ // verify 26 ⟨5,6,46,17⟩ ws=true } :=
  ⟨[650,12554,3725,12313,24727,137897,35059,727335,115125,
   11830,796050,25352288,11285508,11622440,4659313,21387399,4709746,16934112,
   22286992,571174,1752172,24221141,22750635,166387,22264098,3523064,26264744,
   9554405,25532049,15502674,13765006,6475124,26927625,2933448,8821943,11581711,
   8956212,1151608,1367440,10663417,20753617,15767350,21711362,12787827,7745240,
   20359920,1288663,1722790,14759648,6929039,16300551,2872070,18959701,10537702,
   17891911,24761745,8404274,10288509289478419441793383,554468872495161762711936318426018188758],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case210:Realizes 26 (shape 26 5 6 46 17) :=
  verify_sound 26 ⟨5,6,46,17⟩ words210.val words210.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words211:{ ws:List ℕ // verify 26 ⟨5,7,47,8⟩ ws=true } :=
  ⟨[16553,17735,12609,25195,6410,825472,599697,154988,706038,
   833739,530743,695432,8576556,7715353,10487982,23192714,21104198,3506353,
   24142546,21514252,18981615,1127220,8948231,674197,15407111,15347180,22100006,
   25270820,21738693,14246117,26390817,20218276,23248289,13980377,9190484,10994387,
   8403632,9217741,12106325,2345099,16442996,16368932,8851987,11590757,1576600,
   728355,1566439,16033864,11322787,13375571,13306647,2539863,12059245,22340045,
   9806402,15937639,11080757,22793251,25873645,118755182276,153140885327763673464232062798826357775],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case211:Realizes 26 (shape 26 5 7 47 8) :=
  verify_sound 26 ⟨5,7,47,8⟩ words211.val words211.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words212:{ ws:List ℕ // verify 26 ⟨5,7,46,13⟩ ws=true } :=
  ⟨[15541,22539,8550,10883,623,188867,173846,248019,669712,
   123383,572525,312907,14134438,15403225,8004751,2590384,1494088,24368418,
   2339370,6643060,13811850,6302185,10260929,91832,19210767,10525075,15378733,
   17990297,26499367,3397771,19611440,25210406,10732598,20047285,2241784,12968483,
   7059971,17531273,5473870,12859703,20669608,3748512,21240972,11995184,22619144,
   19532452,17960661,21705809,23599564,24382515,20503992,20461188,16147188,18106784,
   12766562,1878788,5900018,7877419,25046011344296091782,799826609835618616545468923332989944994],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case212:Realizes 26 (shape 26 5 7 46 13) :=
  verify_sound 26 ⟨5,7,46,13⟩ words212.val words212.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words213:{ ws:List ℕ // verify 26 ⟨5,7,45,18⟩ ws=true } :=
  ⟨[14645,22850,19189,19688,18473,55554,231785,576267,252362,
   832613,172694,284422,16529091,19247239,13187255,14123626,366257,16387818,
   12084723,17863412,5443234,1713913,7386412,8864513,22159884,3166536,21448390,
   12762150,9509381,26332843,21216536,4784857,21574658,23463529,19617574,16894125,
   21402131,14886401,18618009,10269444,10542104,6720021,482826,16096361,23863019,
   22463744,7879769,1429635,20364055,20659778,2568689,18179340,12920355,22354063,
   20386150,5472403,6297143,287394189067026425893636910,485524302848651421915142711893939249262],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case213:Realizes 26 (shape 26 5 7 45 18) :=
  verify_sound 26 ⟨5,7,45,18⟩ words213.val words213.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words214:{ ws:List ℕ // verify 26 ⟨5,8,46,9⟩ ws=true } :=
  ⟨[4391,8930,19685,10374,6945,266720,351028,577830,280363,
   593642,345760,24073,701699,16123467,22432266,21087456,9772623,5823861,
   11548457,9213138,20499242,1318564,16993763,23280152,18343657,11280771,26617600,
   3514086,4293174,10903653,13206702,17601133,12081741,2888211,9519277,2560662,
   1349109,8138380,5319160,3455225,5918070,14964771,15248535,18897582,13116055,
   14125105,10918542,21412472,6666296,3597043,16456752,23385363,14697144,2938610,
   8587653,7410260,13697430,14386663,644677,4984680365260,1045172746213939518594592491795828092305],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case214:Realizes 26 (shape 26 5 8 46 9) :=
  verify_sound 26 ⟨5,8,46,9⟩ words214.val words214.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words215:{ ws:List ℕ // verify 26 ⟨5,8,45,14⟩ ws=true } :=
  ⟨[6956,15602,14960,6185,7682,361016,116352,302230,625841,
   614701,787566,537932,170601,4822098,22651626,26452353,18658410,25899747,
   23584377,25189007,21151874,23176725,1816854,25443751,4460209,5483084,18565638,
   8957042,8398645,26403152,15501797,437548,8576788,18260332,18296969,10802305,
   13773858,2669870,12229078,26728171,17434167,14360211,19171543,19964246,10705423,
   10570990,20427424,1664653,21725260,2385048,1597647,19082421,5591232,25566957,
   6423331,20304010,7719360,15338741,594295646113339956299,536703172074219112597240296608622820483],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case215:Realizes 26 (shape 26 5 8 45 14) :=
  verify_sound 26 ⟨5,8,45,14⟩ words215.val words215.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys26:List Key:=[⟨5,6,48,7⟩,⟨5,6,47,12⟩,⟨5,6,46,17⟩,⟨5,7,47,8⟩,⟨5,7,46,13⟩,⟨5,7,45,18⟩,⟨5,8,46,9⟩,⟨5,8,45,14⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group26:∀ v∈keys26,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case208,(List.forall_mem_cons.mpr ⟨case209,(List.forall_mem_cons.mpr ⟨case210,(List.forall_mem_cons.mpr ⟨case211,(List.forall_mem_cons.mpr ⟨case212,(List.forall_mem_cons.mpr ⟨case213,(List.forall_mem_cons.mpr ⟨case214,(List.forall_mem_cons.mpr ⟨case215,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words216:{ ws:List ℕ // verify 26 ⟨5,8,44,19⟩ ws=true } :=
  ⟨[2791,171,9805,17807,25232,402997,240236,305177,602454,
   663225,2226,460025,344077,10062244,1233175,2594500,19119758,12846742,
   23084811,25904710,22492406,17147340,3354419,12627416,17405682,6469104,26613517,
   1619298,14934102,23118278,4727573,25795587,17947859,708070,16080919,1874258,
   26301047,18024896,4663947,3578546,5572995,8721030,22297712,11801329,9473397,
   20185476,12170935,16959127,9441848,4704519,3278262,26728721,10111798,15783017,
   5540359,15444019,5519481,9113817027206520925230290001,603032521428368408062300465377516741969],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case216:Realizes 26 (shape 26 5 8 44 19) :=
  verify_sound 26 ⟨5,8,44,19⟩ words216.val words216.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words217:{ ws:List ℕ // verify 26 ⟨5,9,47,0⟩ ws=true } :=
  ⟨[5235,24206,22958,13025,7253,164272,593103,665035,660275,
   50648,2250,492228,310656,313811,15076776,568919,9167274,23343877,
   22495592,4823401,20001141,9513200,2928356,25693508,3441806,25514530,18169880,
   15850794,21471013,6838861,17389295,12028352,26543624,14473857,1283635,15013273,
   21374370,16434451,13811409,12803690,152616,7922884,26334985,16165953,13181703,
   6883860,16304153,24565041,3285078,20163638,23266485,24360080,23478891,7658258,
   19052788,21095008,3375313,25531654,11180215,3429153,4810412,767554250791654088840278567123927965386],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case217:Realizes 26 (shape 26 5 9 47 0) :=
  verify_sound 26 ⟨5,9,47,0⟩ words217.val words217.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words218:{ ws:List ℕ // verify 26 ⟨5,9,45,10⟩ ws=true } :=
  ⟨[9537,15111,12623,24020,3377,459414,828023,107269,238315,
   766089,142055,229676,635973,415174,22846986,21177858,10725126,3859023,
   1268889,3376888,23513314,16485799,18993653,25617775,19446070,3364108,20000817,
   24143053,23178310,21302401,15893928,23081409,21554696,6437235,15737041,26294693,
   15803745,11944077,8995274,20661415,20628545,17288837,365200,23483183,4774984,
   8051025,6837298,18099928,5256843,4991407,18203392,16890038,2903044,19259781,
   2790738,3187417,22170925,347954,10269268,684525076289264,403020473524432863623366409395328825605],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case218:Realizes 26 (shape 26 5 9 45 10) :=
  verify_sound 26 ⟨5,9,45,10⟩ words218.val words218.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words219:{ ws:List ℕ // verify 26 ⟨5,9,44,15⟩ ws=true } :=
  ⟨[5368,3620,2830,8266,1805,393444,369101,8749,466516,
   302764,360591,469195,280601,177907,12258724,12695592,21692486,18470264,
   15244896,15214743,22127337,23249673,23701073,22554145,2625747,26713806,18177273,
   15765776,10783119,21533799,14159497,17500983,9554657,26253712,22160550,18947126,
   16502790,2477509,6597872,16471208,24216971,23274137,5000633,21416083,24282754,
   3944633,26618443,20207402,11220468,3507731,18206895,19285734,22515032,26509490,
   19572752,13263111,13361358,13712405,17305521514150734384626,536725252750554229626606898653910250774],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case219:Realizes 26 (shape 26 5 9 44 15) :=
  verify_sound 26 ⟨5,9,44,15⟩ words219.val words219.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words220:{ ws:List ℕ // verify 26 ⟨5,9,43,20⟩ ws=true } :=
  ⟨[13027,26026,14419,8848,3429,788707,15540,198675,564969,
   795182,787680,400870,733478,445719,22087302,16834221,2935501,23324004,
   4711465,5848631,18472309,3498337,25712198,8882571,15290983,12275474,15050517,
   4264973,10118407,10956821,26925376,23143897,16933418,5652601,6557792,12172806,
   19425002,2359664,8820003,13097141,15769784,14882304,24256142,8720402,21473891,
   21422314,14012545,4669747,730705,13419562,13227121,3344047,21369410,7782130,
   15402597,17515607,13952209,717287164910635503172803254540,236133990475005921724218690675432803847],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case220:Realizes 26 (shape 26 5 9 43 20) :=
  verify_sound 26 ⟨5,9,43,20⟩ words220.val words220.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words221:{ ws:List ℕ // verify 26 ⟨5,10,45,6⟩ ws=true } :=
  ⟨[4760,22210,20960,2276,5809,835729,413195,730504,311392,
   692690,218223,840236,370467,432721,713075,25906720,24170274,232624,
   14721666,24805753,21437475,7676503,10539749,24699310,8837294,4602383,5036392,
   2311288,20065711,24747499,12695329,19405985,12794671,9915397,23617871,16853544,
   1843408,4510066,5450488,10593876,10073135,6335673,6315540,9013733,23190932,
   19374829,14682506,22261295,8459911,8399459,2134761,18131617,23661696,7085481,
   4622694,11088569,17177909,23549354,25763532,26227890,488315512,431585409085536900369756120045082759600],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case221:Realizes 26 (shape 26 5 10 45 6) :=
  verify_sound 26 ⟨5,10,45,6⟩ words221.val words221.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words222:{ ws:List ℕ // verify 26 ⟨5,10,44,11⟩ ws=true } :=
  ⟨[12521,16664,5571,5488,1448,173703,320183,233848,393963,
   761347,810321,540074,789185,7981,602630,21339864,23567915,20235312,
   12159161,10684659,25310506,6001249,7081580,476265,6654404,1516631,9633910,
   15043634,2759116,9477397,597432,16788260,26775856,24795737,8406732,11001108,
   22086342,23551193,14010882,26683977,1424404,20665751,5459496,16530041,13161048,
   2919631,4932053,22451523,19014093,6569581,18529858,23400933,20195732,17437717,
   21415395,15773844,13738583,2385569,19582129,144287338993323,144191839078193311961875670617733849266],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case222:Realizes 26 (shape 26 5 10 44 11) :=
  verify_sound 26 ⟨5,10,44,11⟩ words222.val words222.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words223:{ ws:List ℕ // verify 26 ⟨5,10,43,16⟩ ws=true } :=
  ⟨[25618,5863,1262,24322,10297,432873,634990,313718,509264,
   809226,831556,564760,754957,266988,429326,20164228,14899220,15849874,
   25805941,9913131,14353721,11952356,21603442,23319349,6874288,4249046,16160328,
   23695122,25362948,1151408,6349155,11606824,2809398,19432821,2541769,17439062,
   21417327,5325205,21044904,12791207,24938752,18484548,24576227,639658,12621169,
   21160428,15514820,15753495,22023345,10784773,23579700,16041418,11257901,10569868,
   7834233,375561,12755465,6471347,892904580403396762221136,822220070066093080241297296324006363511],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case223:Realizes 26 (shape 26 5 10 43 16) :=
  verify_sound 26 ⟨5,10,43,16⟩ words223.val words223.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys27:List Key:=[⟨5,8,44,19⟩,⟨5,9,47,0⟩,⟨5,9,45,10⟩,⟨5,9,44,15⟩,⟨5,9,43,20⟩,⟨5,10,45,6⟩,⟨5,10,44,11⟩,⟨5,10,43,16⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group27:∀ v∈keys27,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case216,(List.forall_mem_cons.mpr ⟨case217,(List.forall_mem_cons.mpr ⟨case218,(List.forall_mem_cons.mpr ⟨case219,(List.forall_mem_cons.mpr ⟨case220,(List.forall_mem_cons.mpr ⟨case221,(List.forall_mem_cons.mpr ⟨case222,(List.forall_mem_cons.mpr ⟨case223,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words224:{ ws:List ℕ // verify 26 ⟨5,10,42,21⟩ ws=true } :=
  ⟨[22319,19735,2504,162,8778,288500,778508,109188,336921,
   441014,7782,466304,763046,306809,826934,22252306,5575214,23150689,
   19997824,7097729,3630663,7668233,10902293,25698415,13051301,18920790,4671673,
   22658216,4894167,16989548,7879301,19641696,9541164,23268005,25406724,3361421,
   16287536,1237412,15320266,26790381,4695702,6739460,1301680,22588617,3840256,
   25201460,23701991,12270849,3726360,3883378,10568993,11283575,19976205,20589636,
   12669496,14234256,12303748,27552301457753162331143952947649,303815204788549838035554501890707678324],by decide +kernel⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case224:Realizes 26 (shape 26 5 10 42 21) :=
  verify_sound 26 ⟨5,10,42,21⟩ words224.val words224.property
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys28:List Key:=[⟨5,10,42,21⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group28:∀ v∈keys28,Realizes 26 (shape 26 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case224,(by simp)⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue:List Key:=keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4 ++ (keys5 ++ (keys6 ++ (keys7 ++ (keys8 ++ (keys9 ++ (keys10 ++ (keys11 ++ (keys12 ++ (keys13 ++ (keys14 ++ (keys15 ++ (keys16 ++ (keys17 ++ (keys18 ++ (keys19 ++ (keys20 ++ (keys21 ++ (keys22 ++ (keys23 ++ (keys24 ++ (keys25 ++ (keys26 ++ (keys27 ++ (keys28))))))))))))))))))))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive:keys 26=catalogue:=by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v:Key} (h:v∈keys 26):Realizes 26 (shape 26 v.t v.f v.p v.k):=by
  rw [exhaustive] at h
  simp only [catalogue,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact group0 _ h
  · exact group1 _ h
  · exact group2 _ h
  · exact group3 _ h
  · exact group4 _ h
  · exact group5 _ h
  · exact group6 _ h
  · exact group7 _ h
  · exact group8 _ h
  · exact group9 _ h
  · exact group10 _ h
  · exact group11 _ h
  · exact group12 _ h
  · exact group13 _ h
  · exact group14 _ h
  · exact group15 _ h
  · exact group16 _ h
  · exact group17 _ h
  · exact group18 _ h
  · exact group19 _ h
  · exact group20 _ h
  · exact group21 _ h
  · exact group22 _ h
  · exact group23 _ h
  · exact group24 _ h
  · exact group25 _ h
  · exact group26 _ h
  · exact group27 _ h
  · exact group28 _ h
end BHP.SmallishVerifier.Order26
end
open BHP SimpleGraph AlspachConjecture
open scoped Classical
theorem solution:OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H3:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H3]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ cut rfl
  have ha:IsAncestorList 26 a:=⟨hb,ht,u,v,w,x,y,z⟩
  obtain ⟨v,hv,e⟩:=SmallishVerifier.smallish_key (by decide:17 ≤ 26) ha hh hs
  rw [e]
  exact SmallishVerifier.Order26.realize hv
end ChildH3
theorem OMA.solution:OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1.H2 :=
  OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.main ChildH1.solution ChildH2.solution ChildH3.solution

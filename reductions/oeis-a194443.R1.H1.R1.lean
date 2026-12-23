import OMAReductions.R_oeis_a194443_R1

-- Reduction oeis-a194443.R1.H1.R1 of step oeis-a194443.R1.H1
-- Credit: @NotAnonymous33

namespace OMA.R_oeis_a194443_R1_H1_R1

open OMA.S_oeis_a194443

/- Credits: @sturdy4days for the model, @survexman and @vadimloginov for
the dyadic copy formulation, @xor2k for the alternating span bound and
@galaxyloveVermei for the raw candidate characterization in A194433.

Both inputs are local restrictions on exposed tips of the large diagram.
Neither requires constructing the small diagram. In translated coordinates
D is its active wedge, excluding the origin. We watch all four corners
of a segment's bounding box, since opposite diagonals use the same box.
-/

/-- An axial proposal from outside can enter only on the last update, on
the far row or column where a parallel edge in the small diagram is impossible. -/
def H1 : Prop :=
  ∀ (k j : ℕ) (c p u d : Point), 1 ≤ k → 1 ≤ j → j < 2^k →
    let M : ℕ := 2^k
    let h : ℤ := 2^(k-1)
    let S := structureAt (M+j)
    let D := fun v : Point => v ≠ (0,0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1
    (c = (h,(M:ℤ)) ∨ c = ((M:ℤ),h)) →
    D (p+c) → neighbors S (p+c) = {u} → d ∈ branchDirs ((p+c)-u) →
    ¬D p → (d.1 = 0 ∨ d.2 = 0) → D (p+d) →
    j+1 = M ∧ ((p.1 = M ∧ d.1 = 0) ∨ (p.2 = M ∧ d.2 = 0))

/-- An incoming diagonal whose cell meets the active wedge has a matching
proposal from the inside endpoint. This permits the shared bridge. -/
def H2 : Prop :=
  ∀ (k j : ℕ) (c p u d : Point), 1 ≤ k → 1 ≤ j → j < 2^k →
    let M : ℕ := 2^k
    let h : ℤ := 2^(k-1)
    let S := structureAt (M+j)
    let D := fun v : Point => v ≠ (0,0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1
    (c = (h,(M:ℤ)) ∨ c = ((M:ℤ),h)) →
    D (p+c) → neighbors S (p+c) = {u} → d ∈ branchDirs ((p+c)-u) →
    ¬D p → d.1 ≠ 0 → d.2 ≠ 0 →
    (D (p+d) ∨ D (p.1,(p+d).2) ∨ D ((p+d).1,p.2)) →
    D (p+d) ∧ ∃ w : Point, neighbors S (p+d+c) = {w} ∧ -d ∈ branchDirs (p+d+c-w)



section
theorem step_eq {n : ℕ} (hn : 0 < n) :
    structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  cases n with
  | zero => omega
  | succ => rfl

theorem prior {m n : ℕ} (h : m ≤ n) : structureAt m ⊆ structureAt n := by
  induction n, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ n _ ih =>
    apply ih.trans
    cases n with
    | zero => exact Finset.empty_subset _
    | succ => exact Finset.subset_union_left

theorem incident (S : Finset Edge) (v u : Point) :
    u ∈ neighbors S v ↔ (v,u) ∈ S ∨ (u,v) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,h,e⟩ := Finset.mem_image.mp h
    obtain ⟨h,g⟩ := Finset.mem_filter.mp h
    change x=v ∨ y=v at g
    change (if x=v then y else x)=u at e
    split_ifs at e with hv
    · left; rwa [←hv,←e]
    · right; rwa [←g.resolve_left hv,←e]
  · rintro (h|h)
    · exact Finset.mem_image.mpr ⟨(v,u),Finset.mem_filter.mpr ⟨h,Or.inl rfl⟩,if_pos rfl⟩
    · refine Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨h,Or.inr rfl⟩,?_⟩
      change (if u=v then v else u)=u
      split_ifs with eq
      · exact eq.symm
      · rfl

theorem touch (S : Finset Edge) (v u : Point) (h : u ∈ neighbors S v) :
    v ∈ vertices S := by
  rcases (incident _ _ _).mp h with h|h
  · exact Finset.mem_biUnion.mpr ⟨(v,u),h,by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨(u,v),h,by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a194433.R2.lean#L25-L30 (via LTS Wiki)
theorem raw_view (S : Finset Edge) (e : Edge) :
    e ∈ rawCandidates S ↔ ∃ v u d : Point,
      (v ≠ (0,0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1) ∧ neighbors S v = {u} ∧
      d ∈ branchDirs (v-u) ∧ e = mkEdge v (v+d) := by
  constructor
  · intro h
    obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp h
    change e ∈ (if (neighbors S v).card = 1 ∧ v ≠ (0,0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1
      then _ else (∅ : Finset Edge)) at h
    split_ifs at h with cond
    · obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp h
      exact ⟨v,u,d,cond.2,Finset.card_eq_one.mp cond.1 |>.elim (fun w hw => by
        rw [hw] at hu ⊢
        rw [Finset.mem_singleton.mp hu]),List.mem_toFinset.mp hd,eq.symm⟩
    · exact False.elim (Finset.notMem_empty _ h)
  · rintro ⟨v,u,d,hv,one,hd,rfl⟩
    have hu : u ∈ neighbors S v := by simp [one]
    refine Finset.mem_biUnion.mpr ⟨v,touch _ _ _ hu,?_⟩
    dsimp only
    rw [if_pos (And.intro (by simp [one] : (neighbors S v).card=1) hv)]
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨d,List.mem_toFinset.mpr hd,rfl⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a194433.R2.H3.lean#L53-L67 (via LTS Wiki)
theorem branch_span {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hxy : 1 ≤ |x| + |y|) {d : Point} (hd : d ∈ (branchDirs (x, y)).toFinset) :
    |d.1| ≤ 1 ∧ |d.2| ≤ 1 ∧ 1 ≤ (|d.1| + |d.2|) ∧ (|d.1| + |d.2|) + (|x| + |y|) = 3 := by
  rw [List.mem_toFinset] at hd
  by_cases hx0 : x = 0
  · have hy' : |y| = 1 := by rw [hx0, abs_zero, zero_add] at hxy; omega
    simp [branchDirs, hx0] at hd
    rcases hd with rfl | rfl <;> norm_num [hx0, hy']
  · have hx' : |x| = 1 := le_antisymm hx (abs_pos.mpr hx0)
    by_cases hy0 : y = 0
    · simp [branchDirs, hx0, hy0] at hd
      rcases hd with rfl | rfl <;> norm_num [hy0, hx']
    · have hy' : |y| = 1 := le_antisymm hy (abs_pos.mpr hy0)
      simp [branchDirs, hx0, hy0] at hd
      rcases hd with rfl | rfl <;> norm_num [hx', hy']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a194433.R2.H3.lean#L70-L86 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a194433.R2.H3.lean#L88-L107 (via LTS Wiki)
theorem geometry (n : ℕ) :
    ∀ e ∈ structureAt n,
      |e.1.1-e.2.1| ≤ 1 ∧ |e.1.2-e.2.2| ≤ 1 ∧
      1 ≤ |e.1.1-e.2.1| + |e.1.2-e.2.2| ∧
      2*(e.1.1+e.1.2) ≤ 3*(n:ℤ) + (|e.1.1-e.2.1|+|e.1.2-e.2.2|) - 1 ∧
      2*(e.2.1+e.2.2) ≤ 3*(n:ℤ) + (|e.1.1-e.2.1|+|e.1.2-e.2.2|) - 1 ∧
      e.1.1 ≤ n ∧ e.1.2 ≤ n ∧ e.2.1 ≤ n ∧ e.2.2 ≤ n ∧
      ((e.1.1 < n ∧ e.1.2 < n) ∨ (e.2.1 < n ∧ e.2.2 < n)) := by
  induction n with
  | zero => simp [structureAt]
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      simp [structureAt,seed,mkEdge,ptLe]
    intro e he
    rw [step_eq (by omega),Finset.mem_union] at he
    rcases he with old|add
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩ := ih e old
      exact ⟨h₁,h₂,h₃,by omega,by omega,by omega,by omega,by omega,by omega,
        Or.inl ⟨by omega,by omega⟩⟩
    have raw : e ∈ rawCandidates (structureAt n) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
    obtain ⟨v,u,d,_,one,hd,rfl⟩ := (raw_view _ _).mp raw
    have prev : |v.1-u.1| ≤ 1 ∧ |v.2-u.2| ≤ 1 ∧ 1 ≤ |v.1-u.1|+|v.2-u.2| ∧
        2*(v.1+v.2) ≤ 3*(n:ℤ)+(|v.1-u.1|+|v.2-u.2|)-1 ∧ v.1 ≤ n ∧ v.2 ≤ n := by
      rcases (incident (structureAt n) v u).mp (by simp [one]) with vu|uv
      · have tips := ih _ vu
        exact ⟨tips.1,tips.2.1,tips.2.2.1,tips.2.2.2.1,tips.2.2.2.2.2.1,tips.2.2.2.2.2.2.1⟩
      · have tips := ih _ uv
        rw [abs_sub_comm,abs_sub_comm v.2]
        exact ⟨tips.1,tips.2.1,tips.2.2.1,tips.2.2.2.2.1,tips.2.2.2.2.2.2.2.1,tips.2.2.2.2.2.2.2.2.1⟩
    obtain ⟨hx,hy,ht,lim,vx,vy⟩ := prev
    obtain ⟨dx,dy,dp,ds⟩ := branch_span hx hy ht (List.mem_toFinset.mpr hd)
    have lx := le_abs_self d.1
    have ly := le_abs_self d.2
    have d₁ : |v.1-(v.1+d.1)| = |d.1| := by simp
    have d₂ : |v.2-(v.2+d.2)| = |d.2| := by simp
    have d₃ : |v.1+d.1-v.1| = |d.1| := by simp
    have d₄ : |v.2+d.2-v.2| = |d.2| := by simp
    unfold mkEdge
    split <;> simp only [Prod.fst_add,Prod.snd_add,d₁,d₂,d₃,d₄] <;>
      refine ⟨dx,dy,dp,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
end

section
theorem vertices_bound {n : ℕ} {v : Point} (hv : v ∈ vertices (structureAt n)) :
    v.1 ≤ n ∧ v.2 ≤ n ∧ 2*(v.1+v.2) ≤ 3*(n:ℤ)+1 := by
  obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨x,y,_,a,b,c,d,f,g,_⟩ := geometry _ _ he
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨c,d,by omega⟩
  · exact ⟨f,g,by omega⟩

theorem raw_end {S : Finset Edge} {e : Edge} (he : e ∈ rawCandidates S) :
    e.1 ∈ vertices S ∨ e.2 ∈ vertices S := by
  obtain ⟨v,u,d,_,one,_,rfl⟩ := (raw_view _ _).mp he
  have hv := touch S v u (by simp [one])
  unfold mkEdge
  split
  · exact Or.inl hv
  · exact Or.inr hv

theorem old_end {n : ℕ} {e : Edge} (hn : 0<n) (he : e ∈ structureAt (n+1)) :
    e.1 ∈ vertices (structureAt n) ∨ e.2 ∈ vertices (structureAt n) := by
  rw [step_eq hn,Finset.mem_union] at he
  rcases he with h|h
  · exact Or.inl (Finset.mem_biUnion.mpr ⟨e,h,by simp⟩)
  · exact raw_end (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

theorem add_tip {n : ℕ} (hn : 0<n) (v u w : Point)
    (live : v ≠ (0,0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1)
    (one : neighbors (structureAt n) v = {u}) (dir : w-v ∈ branchDirs (v-u))
    (new : w ∉ vertices (structureAt n))
    (noCross : v.1 ≠ w.1 → v.2 ≠ w.2 →
      (v.1,w.2) ∉ vertices (structureAt n) ∧ (w.1,v.2) ∉ vertices (structureAt n)) :
    mkEdge v w ∈ structureAt (n+1) := by
  let S := structureAt n
  have raw : mkEdge v w ∈ rawCandidates S :=
    (raw_view _ _).mpr ⟨v,u,w-v,live,one,dir,by rw [add_sub_cancel]⟩
  have absent : mkEdge v w ∉ S := by
    intro h
    apply new
    refine Finset.mem_biUnion.mpr ⟨_,h,?_⟩
    unfold mkEdge
    split <;> simp
  have avoid (hd : isDiag (mkEdge v w) = true) :
      (oppDiag (mkEdge v w)).1 ∉ vertices S ∧ (oppDiag (mkEdge v w)).2 ∉ vertices S := by
    have ne : v.1 ≠ w.1 ∧ v.2 ≠ w.2 := by
      unfold mkEdge at hd
      split at hd <;> simp [isDiag,ne_comm] at hd <;> aesop
    obtain ⟨a,b⟩ := noCross ne.1 ne.2
    unfold oppDiag mkEdge
    split_ifs <;> first | exact ⟨a,b⟩ | exact ⟨b,a⟩
  rw [step_eq hn]
  apply Finset.mem_union_right
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨raw,absent,?_⟩,?_⟩
  · rintro ⟨hd,h⟩
    exact (avoid hd).1 (Finset.mem_biUnion.mpr ⟨_,h,by simp⟩)
  · rintro ⟨hd,h⟩
    exact (raw_end (Finset.mem_filter.mp h).1).elim (avoid hd).1 (avoid hd).2

theorem unique_tip {n : ℕ} (hn : 0 < n) {v w : Point}
    (e : mkEdge v w ∈ structureAt (n+1)) (new : w ∉ vertices (structureAt n))
    (unique : ∀ x : Point, x.1 ≤ n → x.2 ≤ n → 2*(x.1+x.2) ≤ 3*(n:ℤ)+1 →
      x.1 ≤ 2*x.2 → x.2 ≤ 2*x.1 → |x.1-w.1| ≤ 1 → |x.2-w.2| ≤ 1 → x=v) :
    neighbors (structureAt (n+1)) w = {v} := by
  ext x
  rw [incident,Finset.mem_singleton]
  constructor
  · have get (f : Edge) (hf : f ∈ structureAt (n+1))
        (ends : f = (w,x) ∨ f = (x,w)) : x=v := by
      have dx : |x.1-w.1|≤1 ∧ |x.2-w.2|≤1 := by
        have z := geometry _ _ hf
        rcases ends with rfl|rfl
        · rw [abs_sub_comm,abs_sub_comm x.2]; exact ⟨z.1,z.2.1⟩
        · exact ⟨z.1,z.2.1⟩
      rw [step_eq hn,Finset.mem_union] at hf
      rcases hf with old|add
      · exfalso
        apply new
        exact Finset.mem_biUnion.mpr ⟨f,old,by rcases ends with rfl|rfl <;> simp⟩
      obtain ⟨a,b,d,live,one,_,eq⟩ := (raw_view _ _).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
      have av := touch (structureAt n) a b (by simp [one])
      have aw : a ≠ w := fun h => new (h ▸ av)
      have ax : a=x := by
        unfold mkEdge at eq
        rcases ends with rfl|rfl <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;> grind
      subst a
      obtain ⟨i,j,l⟩ := vertices_bound av
      exact unique _ i j l live.2.1 live.2.2 dx.1 dx.2
    exact fun h => h.elim (fun a => get _ a (Or.inl rfl)) (fun b => get _ b (Or.inr rfl))
  · rintro rfl
    unfold mkEdge at e
    split at e <;> tauto
end

section
/- The outer tip travels on a regular two-step path at every even scale. -/
set_option maxHeartbeats 1400000 in
theorem outer_path (h : ℕ) (side : Bool) :
    let f := fun i j : ℤ => if side then (i,j) else (j,i)
    mkEdge (f h (2*h)) (f (h+1) (2*h+1)) ∈ structureAt (2*h+1) ∧
    neighbors (structureAt (2*h+1)) (f (h+1) (2*h+1)) = {f h (2*h)} := by
  intro f
  induction h with
  | zero =>
    cases side <;> norm_num [f,structureAt,seed,neighbors,mkEdge,ptLe] <;> decide
  | succ h ih =>
    let u := f h (2*h)
    let v := f (h+1) (2*h+1)
    let w := f (h+1) (2*(h+1))
    let z := f (h+1+1) (2*(h+1)+1)
    have newW : w ∉ vertices (structureAt (2*h+1)) := by
      intro hw
      have a := vertices_bound hw
      cases side <;> simp [w,f] at a <;> omega
    have liveV : v ≠ (0,0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1 := by
      cases side <;> simp [v,f] <;> omega
    have turnV : w-v ∈ branchDirs (v-u) := by
      have vu : v-u = (1,1) := by cases side <;> ext <;> simp [v,u,f]
      rw [vu]
      cases side <;> simp [branchDirs,w,v,f,Prod.ext_iff] <;> omega
    have edgeW : mkEdge v w ∈ structureAt (2*h+1+1) := by
      apply add_tip (by omega) v u w liveV ih.2 turnV newW
      intro x y
      cases side <;> simp [v,w,f] at x y
    have oneW : neighbors (structureAt (2*h+1+1)) w = {v} := by
      apply unique_tip (by omega) edgeW newW
      intro x a b c d e m n
      rw [abs_le] at m n
      cases side <;> apply Prod.ext <;> simp [v,w,f] at m n ⊢ <;> omega
    have newZ : z ∉ vertices (structureAt (2*h+1+1)) := by
      intro hz
      have a := vertices_bound hz
      cases side <;> simp [z,f] at a <;> omega
    have liveW : w ≠ (0,0) ∧ w.1 ≤ 2*w.2 ∧ w.2 ≤ 2*w.1 := by
      cases side <;> simp [w,f] <;> omega
    have turnW : z-w ∈ branchDirs (w-v) := by
      have zw : z-w = (1,1) := by cases side <;> ext <;> simp [z,w,f]
      have vu : w-v = f 0 1 := by cases side <;> ext <;> simp [w,v,f] <;> omega
      rw [zw,vu]
      cases side <;> simp [branchDirs,f]
    have edgeZ : mkEdge w z ∈ structureAt (2*h+1+1+1) := by
      apply add_tip (by omega) w v z liveW oneW turnW newZ
      intro _ _
      constructor <;> intro e <;> have a := (vertices_bound e).2.2 <;>
        cases side <;> simp [z,w,f] at a <;> omega
    have oneZ : neighbors (structureAt (2*h+1+1+1)) z = {w} := by
      apply unique_tip (by omega) edgeZ newZ
      intro x a b c d e m n
      rw [abs_le] at m n
      cases side <;> apply Prod.ext <;> simp [z,w,f] at m n ⊢ <;> omega
    push_cast
    rw [show 2*(h+1)=2*h+1+1 by omega]
    exact ⟨edgeZ,oneZ⟩

theorem spine {h M : ℕ} (scale : M = 2*h) (c : Point)
    (offset : c = ((h:ℤ),(M:ℤ)) ∨ c = ((M:ℤ),(h:ℤ))) :
    mkEdge c (c+(1,1)) ∈ structureAt (M+1) := by
  subst M
  rcases offset with rfl|rfl
  · simpa [Prod.mk_add_mk] using (outer_path h true).1
  · simpa [Prod.mk_add_mk] using (outer_path h false).1
end

section
theorem shift_mk (v w c : Point) :
    mkEdge (v+c) (w+c) = mkEdge v w + (c,c) := by
  have h : ptLe (v+c) (w+c) = ptLe v w := by
    apply Bool.eq_iff_iff.mpr
    simp [ptLe]
  unfold mkEdge
  rw [h]
  split <;> rfl

theorem reverse_mk (v w : Point) : mkEdge v w = mkEdge w v := by
  unfold mkEdge
  split_ifs with h k i
  · simp [ptLe] at h k
    have : v = w := by ext <;> omega
    rw [this]
  · rfl
  · rfl
  · simp [ptLe] at h i
    exfalso; omega

theorem shift_opposite (e : Edge) (c : Point) :
    oppDiag (e+(c,c)) = oppDiag e + (c,c) :=
  shift_mk (e.1.1,e.2.2) (e.2.1,e.1.2) c

theorem shift_diag (e : Edge) (c : Point) :
    isDiag (e+(c,c)) = true ↔ isDiag e = true := by
  simp [isDiag]

theorem diag_opposite (e : Edge) (h : isDiag e = true) : isDiag (oppDiag e) = true := by
  unfold oppDiag mkEdge
  split <;> simp [isDiag,ne_comm] at h ⊢ <;> tauto

variable (D : Point → Prop) (R : Edge → Prop)
  (active : ∀ p, D p ↔ p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1)
  (zone : ∀ e, R e ↔ D e.1 ∨ D e.2 ∨ D (e.1.1,e.2.2) ∨ D (e.2.1,e.1.2))

include zone in
theorem zone_mk (v w : Point) :
    R (mkEdge v w) ↔ D v ∨ D w ∨ D (v.1,w.2) ∨ D (w.1,v.2) := by
  rw [zone]
  unfold mkEdge
  split <;> simp only
  tauto

include zone in
theorem zone_opposite {e : Edge} (he : R e) : R (oppDiag e) := by
  rw [zone] at he
  unfold oppDiag
  rw [zone_mk D R zone]
  exact he.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun u =>
    u.elim (fun h => Or.inr (Or.inr (Or.inr h))) (fun h =>
      h.elim Or.inl (fun b => Or.inr (Or.inl b))))

include zone active in
theorem covered {n : ℕ} {e : Edge} (he : e ∈ structureAt n) : R e := by
  induction n with
  | zero => simp [structureAt] at he
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      obtain rfl := Finset.mem_singleton.mp (show e ∈ seed from he)
      apply (zone_mk D R zone _ _).mpr
      exact Or.inr (Or.inl ((active _).mpr (by decide)))
    rw [step_eq (by omega),Finset.mem_union] at he
    rcases he with he|he
    · exact ih he
    obtain ⟨v,u,d,hd,_,_,rfl⟩ := (raw_view _ _).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    exact (zone_mk D R zone _ _).mpr (Or.inl ((active _).mpr hd))

include zone active in
theorem corner {e : Edge} (he : R e) :
    (1 ≤ e.1.1 ∨ 1 ≤ e.2.1) ∧ (1 ≤ e.1.2 ∨ 1 ≤ e.2.2) := by
  have pos (v : Point) (hv : D v) : 1 ≤ v.1 ∧ 1 ≤ v.2 := by
    obtain ⟨ne,a,b⟩ := (active _).mp hv
    have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by by_contra! h; exact ne (Prod.ext h.1 h.2)
    omega
  rw [zone] at he
  rcases he with h|h|h|h <;> have p := pos _ h <;> omega

theorem canon {n : ℕ} {e : Edge} (he : e ∈ structureAt n) : e = mkEdge e.1 e.2 := by
  have m (a b : Point) : mkEdge a b = mkEdge (mkEdge a b).1 (mkEdge a b).2 := by
    by_cases h : ptLe a b = true
    · simp [mkEdge,h]
    · conv_rhs => rw [show mkEdge a b = (b,a) by simp [mkEdge,h]]
      exact reverse_mk a b
  induction n with
  | zero => simp [structureAt] at he
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      obtain rfl := Finset.mem_singleton.mp (show e ∈ seed from he)
      exact m _ _
    rw [step_eq (by omega),Finset.mem_union] at he
    rcases he with he|he
    · exact ih he
    obtain ⟨v,u,d,_,_,_,rfl⟩ := (raw_view _ _).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    exact m _ _

include zone active in
theorem opening {M : ℕ} (m : 0<M) {c : Point} (sum : 2*(c.1+c.2) = 3*(M:ℤ))
    (entry : mkEdge c (c+(1,1)) ∈ structureAt (M+1)) {e : Edge} (re : R e) :
    e+(c,c) ∉ structureAt M ∧ (e+(c,c) ∈ structureAt (M+1) ↔ e ∈ seed) := by
  have box := corner D R active zone re
  have classify (h : e+(c,c) ∈ structureAt (M+1)) :
      (e.1=(0,0) ∧ e.2=(1,1)) ∨ (e.1=(1,1) ∧ e.2=(0,0)) := by
    obtain ⟨dx,dy,_⟩ := geometry _ _ h
    simp only [Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub,abs_le] at dx dy
    have old := old_end m h
    simp only [Prod.ext_iff]
    rcases old with old|old <;> have cap := (vertices_bound old).2.2 <;>
      simp only [Prod.fst_add,Prod.snd_add] at cap <;> omega
  constructor
  · intro h
    obtain ⟨dx,dy,_,u,v,_⟩ := geometry _ _ h
    simp only [Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] at dx dy u v
    rcases classify (prior (Nat.le_succ _) h) with ⟨i,j⟩|⟨i,j⟩ <;>
      simp only [i,j] at dx dy u v <;> omega
  · constructor
    · intro h
      have he : e = mkEdge e.1 e.2 := by
        have tmp := canon h
        change e+(c,c) = mkEdge (e.1+c) (e.2+c) at tmp
        rw [shift_mk] at tmp
        exact add_right_cancel tmp
      apply Finset.mem_singleton.mpr
      rcases classify h with ⟨i,j⟩|⟨i,j⟩
      · rwa [i,j] at he
      · rwa [i,j,reverse_mk] at he
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      rw [← shift_mk]
      simpa [show ((0,0):Point) = 0 from rfl,add_comm] using entry
end

section
theorem far_parallel {M : ℕ} {p d : Point} (far :
    (p.1 = M ∧ d.1 = 0) ∨ (p.2 = M ∧ d.2 = 0)) :
    mkEdge p (p+d) ∉ structureAt M ∧ isDiag (mkEdge p (p+d)) ≠ true := by
  constructor
  · intro h
    have old := (geometry _ _ h).2.2.2.2.2.2.2.2.2
    unfold mkEdge at old
    split at old <;> simp only [Prod.fst_add,Prod.snd_add] at old <;> omega
  · unfold mkEdge
    split <;> simp [isDiag] <;> omega

variable (D : Point → Prop) (R : Edge → Prop)
  (active : ∀ p, D p ↔ p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1)
  (zone : ∀ e, R e ↔ D e.1 ∨ D e.2 ∨ D (e.1.1,e.2.2) ∨ D (e.2.1,e.1.2))

include zone in
theorem translated_star (S T : Finset Edge) (c : Point)
    (matchE : ∀ e, R e → (e+(c,c) ∈ T ↔ e ∈ S)) {p : Point} (hp : D p) (u : Point) :
    neighbors T (p+c) = {u+c} ↔ neighbors S p = {u} := by
  have star (w : Point) : w+c ∈ neighbors T (p+c) ↔ w ∈ neighbors S p := by
    rw [incident,incident]
    exact or_congr (matchE (p,w) ((zone _).mpr (Or.inl hp)))
      (matchE (w,p) ((zone _).mpr (Or.inr (Or.inl hp))))
  constructor
  · intro h
    ext w
    rw [← star,h,Finset.mem_singleton,Finset.mem_singleton,add_left_inj]
  · intro h
    ext v
    obtain ⟨w,rfl⟩ : ∃ w, v = w+c := ⟨v-c,(sub_add_cancel _ _).symm⟩
    rw [star,h,Finset.mem_singleton,Finset.mem_singleton,add_left_inj]

include zone active in
theorem raw_sync (axes : H1) (diagonals : H2) (k j : ℕ) (c : Point)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (last : j < 2^k)
    (off : c = ((2:ℤ)^(k-1),((2^k:ℕ):ℤ)) ∨ c = (((2^k:ℕ):ℤ),(2:ℤ)^(k-1)))
    (matchE : ∀ e, R e → (e+(c,c) ∈ structureAt (2^k+j) ↔ e ∈ structureAt j))
    (e : Edge) (re : R e)
    (watch : j+1 < 2^k ∨ e ∈ structureAt (2^k) ∨ isDiag e = true) :
    e+(c,c) ∈ rawCandidates (structureAt (2^k+j)) ↔ e ∈ rawCandidates (structureAt j) := by
  let S := structureAt j
  let T := structureAt (2^k+j)
  have star {p : Point} (dp : D p) := translated_star D R zone S T c matchE dp
  have trans (p d : Point) : p+c+d = p+d+c := add_right_comm _ _ _
  have inside (p u d : Point) (dp : D p) (one : neighbors T (p+c) = {u})
      (dir : d ∈ branchDirs (p+c-u)) (edge : e = mkEdge p (p+d)) :
      e ∈ rawCandidates S := by
    refine (raw_view _ _).mpr ⟨p,u-c,d,(active p).mp dp,(star dp (u-c)).mp ?_,?_,edge⟩
    · rwa [sub_add_cancel]
    · rwa [show p-(u-c)=p+c-u by abel]
  rw [raw_view (structureAt (2^k+j))]
  constructor
  · rintro ⟨v,u,d,hv,one,dir,edge⟩
    obtain ⟨p,rfl⟩ : ∃ p, v = p+c := ⟨v-c,(sub_add_cancel _ _).symm⟩
    rw [trans,shift_mk] at edge
    have he : e = mkEdge p (p+d) := add_right_cancel edge
    by_cases dp : D p
    · exact inside p u d dp one dir he
    have others := ((zone_mk D R zone p (p+d)).mp (he ▸ re)).resolve_left dp
    have np := mt (active p).mpr dp
    by_cases axis : d.1=0 ∨ d.2=0
    · have dq : D (p+d) := by
        rcases others with h|h|h
        · exact h
        · rcases axis with x|y
          · rw [show p+d=(p.1,(p+d).2) by ext <;> simp [x]]; exact h
          · exact False.elim (dp (by simpa [y] using h))
        · rcases axis with x|y
          · exact False.elim (dp (by simpa [x] using h))
          · rw [show p+d=((p+d).1,p.2) by ext <;> simp [y]]; exact h
      obtain ⟨time,far⟩ := axes k j c p u d hk hj last off hv one dir np axis
        ((active _).mp dq)
      obtain ⟨absent,straight⟩ := far_parallel far
      rw [he] at watch
      exact False.elim (watch.elim (by omega) (fun h => h.elim absent straight))
    · push Not at axis
      have alt := diagonals k j c p u d hk hj last off hv one dir np axis.1 axis.2
      have h := alt (by simpa only [← active] using others)
      obtain ⟨dq,w,nw,back⟩ := h
      exact inside (p+d) w (-d) ((active _).mpr dq) nw back
        (by rw [add_neg_cancel_right,reverse_mk]; exact he)
  · intro localEdge
    obtain ⟨p,u,d,hp,one,dir,edge⟩ := (raw_view _ _).mp localEdge
    have dp := (active _).mpr hp
    have hc : c ≠ (0,0) → c.1 ≤ 2*c.2 ∧ c.2 ≤ 2*c.1 := by
      intro _
      have eq : ((2^k:ℕ):ℤ) = 2*(2:ℤ)^(k-1) := by
        push_cast
        conv_lhs => rw [show k = k-1+1 by omega,pow_succ,mul_comm]
      have pos : 0 ≤ (2:ℤ)^(k-1) := by positivity
      rcases off with rfl|rfl <;> simp only <;> omega
    have shifted : p+c ≠ (0,0) ∧ (p+c).1 ≤ 2*(p+c).2 ∧ (p+c).2 ≤ 2*(p+c).1 := by
      have le : c.1 ≤ 2*c.2 ∧ c.2 ≤ 2*c.1 := by
        by_cases z : c = (0,0)
        · simp [z]
        exact hc z
      simp only [ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at hp ⊢
      omega
    refine ⟨p+c,u+c,d,shifted,(star dp u).mpr one,?_,?_⟩
    · rwa [add_sub_add_right_eq_sub]
    · rw [trans,shift_mk,edge]
end

section
variable (D : Point → Prop) (R : Edge → Prop)
  (active : ∀ p, D p ↔ p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1)
  (zone : ∀ e, R e ↔ D e.1 ∨ D e.2 ∨ D (e.1.1,e.2.2) ∨ D (e.2.1,e.1.2))

include zone active in
theorem advance (axes : H1) (diagonals : H2) (k j : ℕ) (c : Point)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (last : j < 2^k)
    (off : c = ((2:ℤ)^(k-1),((2^k:ℕ):ℤ)) ∨ c = (((2^k:ℕ):ℤ),(2:ℤ)^(k-1)))
    (matchE : ∀ e, R e → (e+(c,c) ∈ structureAt (2^k+j) ↔ e ∈ structureAt j))
    (e : Edge) (re : R e) (watch : j+1 < 2^k ∨ e ∈ structureAt (2^k)) :
    e+(c,c) ∈ structureAt (2^k+(j+1)) ↔ e ∈ structureAt (j+1) := by
  have sync := raw_sync D R active zone axes diagonals k j c hk hj last off matchE
  have free (f : Edge) (rf : R f)
      (w : j+1 < 2^k ∨ f ∈ structureAt (2^k) ∨ isDiag f = true) :
      f+(c,c) ∈ freeCandidates (structureAt (2^k+j)) ↔ f ∈ freeCandidates (structureAt j) := by
    unfold freeCandidates
    rw [Finset.mem_filter,Finset.mem_filter,sync f rf w, matchE _ rf,
      shift_diag,shift_opposite,matchE _ (zone_opposite D R zone rf)]
  have add : e+(c,c) ∈ addedEdges (structureAt (2^k+j)) ↔ e ∈ addedEdges (structureAt j) := by
    simp only [addedEdges,Finset.mem_filter]
    rw [free e re (by tauto),shift_diag,shift_opposite]
    by_cases h : isDiag e = true
    · rw [free _ (zone_opposite D R zone re) (Or.inr (Or.inr (diag_opposite e h)))]
    · simp [h]
  rw [← Nat.add_assoc,step_eq (by omega : 0 < 2^k+j),step_eq hj,Finset.mem_union,
    Finset.mem_union,matchE _ re,add]

include zone active in
theorem region_sync (axes : H1) (diagonals : H2) (k j : ℕ) (c : Point)
    (hk : 1 ≤ k) (stop : j ≤ 2^k)
    (off : c = ((2:ℤ)^(k-1),((2^k:ℕ):ℤ)) ∨ c = (((2^k:ℕ):ℤ),(2:ℤ)^(k-1)))
    (e : Edge) (re : R e) (watch : j < 2^k ∨ e ∈ structureAt (2^k)) :
    e+(c,c) ∈ structureAt (2^k+j) ↔ e ∈ structureAt j := by
  have scale : (2:ℕ)^k = 2*2^(k-1) := by
    conv_lhs => rw [show k = k-1+1 by omega,pow_succ,mul_comm]
  have sum : 2*(c.1+c.2) = 3*(((2:ℕ)^k):ℤ) := by
    have eq : ((2:ℤ)^k) = 2*2^(k-1) := by exact_mod_cast scale
    rcases off with rfl|rfl <;> push_cast <;> omega
  have go := spine scale c (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using off)
  have start := opening D R active zone (by positivity : 0 < (2:ℕ)^k) sum go re
  induction j generalizing e with
  | zero => simpa [structureAt] using start.1
  | succ j ih =>
    by_cases z : j = 0
    · subst j
      exact start.2
    have prev : ∀ f, R f → (f+(c,c) ∈ structureAt (2^k+j) ↔ f ∈ structureAt j) := by
      intro f rf
      exact ih (by omega) f rf (Or.inl (by omega))
        (opening D R active zone (by positivity : 0 < (2:ℕ)^k) sum go rf)
    exact advance D R active zone axes diagonals k j c hk (by omega) (by omega)
      off prev e re watch

theorem copy_at (axes : H1) (diagonals : H2) (k j : ℕ) (hk : 1 ≤ k)
    (stop : j ≤ 2^k) (c : Point)
    (off : c = ((2:ℤ)^(k-1),((2^k:ℕ):ℤ)) ∨ c = (((2^k:ℕ):ℤ),(2:ℤ)^(k-1))) :
    (structureAt (2^k+j)).filter (fun e => e-(c,c) ∈ structureAt (2^k)) =
      (structureAt j).image (fun e => e+(c,c)) := by
  let live := fun v : Point => v ≠ (0,0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1
  let rect := fun e : Edge => live e.1 ∨ live e.2 ∨ live (e.1.1,e.2.2) ∨ live (e.2.1,e.1.2)
  have sync (e : Edge) (he : e ∈ structureAt (2^k)) :
      e+(c,c) ∈ structureAt (2^k+j) ↔ e ∈ structureAt j :=
    region_sync live rect (fun _ => Iff.rfl) (fun _ => Iff.rfl) axes diagonals k j c hk stop off e
      (covered live rect (fun _ => Iff.rfl) (fun _ => Iff.rfl) he) (Or.inr he)
  ext f
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨current,earlier⟩
    refine ⟨f-(c,c),(sync _ earlier).mp ?_,sub_add_cancel _ _⟩
    rwa [sub_add_cancel]
  · rintro ⟨e,h,rfl⟩
    have big := prior stop h
    exact ⟨(sync e big).mpr h,by simpa only [add_sub_cancel_right] using big⟩
end

theorem main : H1 → H2 → OMA.R_oeis_a194443_R1.H1 := by
  intro axes diagonals k j hk stop
  constructor
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using!
      (copy_at axes diagonals k j hk stop ((2:ℤ)^(k-1),((2^k:ℕ):ℤ)) (Or.inl rfl))
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using!
      (copy_at axes diagonals k j hk stop (((2^k:ℕ):ℤ),(2:ℤ)^(k-1)) (Or.inr rfl))

end OMA.R_oeis_a194443_R1_H1_R1

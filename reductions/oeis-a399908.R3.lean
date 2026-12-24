import OMAStatements.S_oeis_a399908

/-!
A399908. A single record test beyond the earlier triangular tails.
Credit: @HilbertsProgram42
Related: A399907 board note 767208 on permanent large holes.
H1 follows immediately from the existence and initial values of @rongou in PR 214797.
The tested row need not satisfy the packing rules of PRs 214797 and 273173.
We use T n = 0 + ... + (n-1). The record test starts after a bound
on the exceptional sums of preceding rows, not their exceptional indices.
-/

namespace OMA.R_oeis_a399908_R3
open OMA.S_oeis_a399908 Finset

def H1 : Prop := ∃ a : ℕ → ℕ → ℕ, greedy a ∧
  a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 2 1 = 3 ∧ a 2 2 = 1

/-- At the first sufficiently late record, test just the absence of h.
Allow any such record as witness. The test stops as soon as h is seen. -/
def H2 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a → ∀ r : ℕ, 3 ≤ r →
  ∀ h : ℕ, 0 < h → a r 0 = h+1 → ∀ A : ℕ,
  (∀ s < r, ∀ t : ℕ, A < partialSum a s t →
    ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i) →
  (∀ B < A, ¬ (∀ s < r, ∀ t : ℕ, B < partialSum a s t →
    ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i)) →
  ∃ k : ℕ, A < partialSum a r k ∧
    (∑ i ∈ range (2*h+2+(∑ x ∈ range (2*h), x)), i) ≤ partialSum a r k ∧
    h < a r k ∧ ∀ i < k, a r i < a r k ∧ a r i ≠ h

variable {a : ℕ → ℕ → ℕ} {r k h A : ℕ}

theorem tri_mono {i j : ℕ} (hij : i ≤ j) :
    (∑ x ∈ range i, x) ≤ ∑ x ∈ range j, x :=
  sum_le_sum_of_subset (range_mono hij)

theorem tri_gap {i j : ℕ} (hij : i < j) :
    (∑ x ∈ range i, x) + i ≤ ∑ x ∈ range j, x := by
  simpa only [sum_range_succ] using tri_mono (Nat.succ_le_of_lt hij)

theorem gap_free {i j y d : ℕ} (hd : d < h)
    (hy : y + d = ∑ x ∈ range j, x)
    (hl : (∑ x ∈ range i, x) < y)
    (hu : y + h ≤ (∑ x ∈ range i, x) + i) : False := by
  by_cases e : j ≤ i
  · have := tri_mono e
    omega
  · have := tri_gap (show i < j by omega)
    omega

theorem before_record (g : greedy a)
    (band : ∀ s < r, ∀ t : ℕ, A < partialSum a s t →
      ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i)
    (hA : A < partialSum a r k)
    (big : (∑ i ∈ range (2*h+2+(∑ x ∈ range (2*h), x)), i) ≤ partialSum a r k)
    (hp : 0 < h) (hl : h < a r k)
    (hr : ∀ i < k, a r i < a r k ∧ a r i ≠ h) :
    partialSum a r k + h = (∑ x ∈ range (a r k), x) ∧
    ∀ x : ℕ, 0 < x → x < a r k → x ≠ h → ∃ i < k, a r i = x := by
  let S := (range k).image (a r)
  have he : (∑ x ∈ S, x) = partialSum a r k := by
    unfold partialSum
    apply sum_image
    intro i _ j _ eq
    rcases lt_trichotomy i j with u|u|u
    · exact False.elim ((g r j).1.2.1 i u eq)
    · exact u
    · exact False.elim ((g r i).1.2.1 j u eq.symm)
  have mem (x : ℕ) : x ∈ S ↔ ∃ i < k, a r i = x := by simp [S]
  have no : h ∉ S := by
    intro e
    obtain ⟨i,hi,ei⟩ := (mem h).mp e
    exact (hr i hi).2 ei
  have sub : insert h S ⊆ range (a r k) := by
    intro x hx
    rcases mem_insert.mp hx with e|e
    · exact mem_range.mpr (e ▸ hl)
    obtain ⟨i,hi,rfl⟩ := (mem x).mp e
    exact mem_range.mpr (hr i hi).1
  have bound : h + partialSum a r k ≤ ∑ x ∈ range (a r k), x := by
    rw [← he, ← sum_insert no (f := fun x => x)]
    exact sum_le_sum_of_subset sub
  have blocked (x : ℕ) (xp : 0 < x) (xl : x < a r k) (xn : x ∉ S) :
      ∃ j d : ℕ, d < h ∧ partialSum a r k + x + d = ∑ i ∈ range j, i := by
    by_contra hn
    refine (not_le.mpr xl) ((g r k).2 ⟨xp,?_,?_⟩)
    · exact fun i hi e => xn ((mem x).mpr ⟨i,hi,e⟩)
    intro s hs t _ eq
    apply hn
    rw [eq]
    exact band s hs t (by omega)
  obtain ⟨j,m,hm,eq⟩ := blocked h hp hl no
  have hj : 2*h+2+(∑ x ∈ range (2*h), x) < j := by
    by_contra! hle
    have := tri_mono hle
    omega
  have jl : j = a r k := by
    rcases lt_trichotomy j (a r k) with e|e|e
    · have cover : range (j+1) ⊆ range (2*h) ∪ S := by
        intro x hx
        have hx := mem_range.mp hx
        apply mem_union.mpr
        by_cases small : x < 2*h
        · exact Or.inl (mem_range.mpr small)
        right
        by_contra hn
        obtain ⟨l,d,hd,ed⟩ := blocked x (by omega) (by omega) hn
        exact gap_free (i := j) hd ed (by omega) (by omega)
      have v := sum_le_sum_of_subset (f := fun x => x) cover
      have u := sum_union_inter (s₁ := range (2*h)) (s₂ := S) (f := fun x => x)
      rw [sum_range_succ] at v
      omega
    · exact e
    · have := tri_gap e
      omega
  subst j
  have full (x : ℕ) (xp : 0 < x) (xl : x < a r k) (xn : x ≠ h) : x ∈ S := by
    by_contra nx
    have sm : x ≤ m := by
      have sub' : insert x (insert h S) ⊆ range (a r k) :=
        insert_subset (mem_range.mpr xl) sub
      have hh := sum_le_sum_of_subset (f := fun x => x) sub'
      rw [sum_insert (by simp [xn,nx]), sum_insert no, he] at hh
      omega
    obtain ⟨l,d,hd,ed⟩ := blocked x xp xl nx
    by_cases v : a r k ≤ l
    · have := tri_mono v
      omega
    have := tri_mono (show l ≤ a r k - 1 by omega)
    have z := sum_range_succ (fun x : ℕ => x) (a r k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a r k)] at z
    omega
  refine ⟨?_,fun x xp xl xn => (mem x).mp (full x xp xl xn)⟩
  have eqs := sum_subset (f := fun x => x) sub (by
    intro x hx hn
    by_contra nx
    exact hn (mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
      full x (by omega) (mem_range.mp hx) ne)))
  rw [sum_insert no, he] at eqs
  omega

theorem lock (g : greedy a) (rp : 0 < r)
    (tri : ∀ j : ℕ, 2 ≤ j → ∃ t > 0, partialSum a 0 t = ∑ i ∈ range j, i)
    (band : ∀ s < r, ∀ t : ℕ, A < partialSum a s t →
      ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i)
    (hA : A < partialSum a r k)
    {u : ℕ} (hp : 0 < h) (hl : h < u)
    (hr : ∀ i < k, a r i < u ∧ a r i ≠ h)
    (eq : partialSum a r k + h = ∑ x ∈ range u, x)
    (full : ∀ x : ℕ, 0 < x → x < u → x ≠ h → ∃ i < k, a r i = x) :
    ∀ t ≥ k, ∃ l : ℕ, h < l ∧
      partialSum a r t + h = (∑ x ∈ range l, x) ∧
      (∀ i < t, a r i < l ∧ a r i ≠ h) ∧
      (∀ x : ℕ, 0 < x → x < l → x ≠ h → ∃ i < t, a r i = x) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨_,hl,eq,hr,full⟩
  | succ t ht ih =>
    obtain ⟨l,hlt,es,prev,all⟩ := ih
    have ub : a r t ≤ l := by
      refine (g r t).2 ⟨by omega,fun i hi => (prev i hi).1.ne,?_⟩
      intro s hs u _ e
      have m : partialSum a r k ≤ partialSum a r t :=
        sum_le_sum_of_subset (range_mono ht)
      obtain ⟨j,d,hd,ed⟩ := band s hs u (by omega)
      exact gap_free (i := l) hd ed (by omega) (by omega)
    have atL : a r t = l := by
      have hx := (g r t).1
      change allowed a r t (a r t) at hx
      have ne : a r t ≠ h := by
        intro e
        obtain ⟨u,hu,eu⟩ := tri l (by omega)
        exact hx.2.2 0 rp u hu (by omega)
      by_contra hn
      obtain ⟨i,hi,ei⟩ := all (a r t) hx.1 (by omega) ne
      exact hx.2.1 i hi ei
    refine ⟨l+1,by omega,?_,?_,?_⟩
    · unfold partialSum at es ⊢
      rw [sum_range_succ,sum_range_succ,atL]
      omega
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with v|v
      · have := prev i v
        omega
      · subst i; omega
    · intro x xp xl ne
      by_cases e : x = l
      · exact ⟨t,by omega,by omega⟩
      obtain ⟨i,hi,ei⟩ := all x xp (by omega) ne
      exact ⟨i,by omega,ei⟩

theorem tail (g : greedy a) (rp : 0 < r)
    (tri : ∀ j : ℕ, 2 ≤ j → ∃ t > 0, partialSum a 0 t = ∑ i ∈ range j, i)
    (band : ∀ s < r, ∀ t : ℕ, A < partialSum a s t →
      ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i)
    (hA : A < partialSum a r k)
    (big : (∑ i ∈ range (2*h+2+(∑ x ∈ range (2*h), x)), i) ≤ partialSum a r k)
    (hp : 0 < h) (hl : h < a r k)
    (hr : ∀ i < k, a r i < a r k ∧ a r i ≠ h) :
    ∀ t ≥ k, ∃ l : ℕ, h < l ∧
      partialSum a r t + h = (∑ x ∈ range l, x) ∧
      (∀ i < t, a r i < l ∧ a r i ≠ h) ∧
      (∀ x : ℕ, 0 < x → x < l → x ≠ h → ∃ i < t, a r i = x) := by
  obtain ⟨eq,full⟩ := before_record g band hA big hp hl hr
  exact lock g rp tri band hA hp hl hr eq full

theorem starts (g : greedy a) (r : ℕ) : a r 0 < a (r+1) 0 := by
  have hh := (g (r+1) 0).1
  have smaller : a r 0 ≤ a (r+1) 0 := by
    refine (g r 0).2 ⟨hh.1,by intro j hj;omega,?_⟩
    intro s hs t ht
    simpa [partialSum] using hh.2.2 s (by omega) t ht
  have ne := hh.2.2 r (by omega) 1 (by omega)
  simp [partialSum] at ne
  omega

theorem initial (g : greedy a) (u : a 1 0 = 2) (v : a 2 0 = 4)
    (w : a 2 1 = 3) (z : a 2 2 = 1) :
    (∀ j : ℕ, 2 ≤ j → ∃ t > 0, partialSum a 0 t = ∑ i ∈ range j, i) ∧
    4 ≤ a 3 0 ∧ ∃ A : ℕ, ∀ s < 3, ∀ t : ℕ, A < partialSum a s t →
      ∃ j d : ℕ, d ≤ 2 ∧ partialSum a s t + d = ∑ i ∈ range j, i := by
  have zero (i : ℕ) : a 0 i = i+1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have ub : a 0 i ≤ i+1 := by
        refine (g 0 i).2 ⟨by omega,?_,by intro s hs;omega⟩
        intro j hj
        rw [ih j hj]
        omega
      have hp := (g 0 i).1.1
      by_contra hn
      have lt : a 0 i - 1 < i := by omega
      exact (g 0 i).1.2.1 _ lt ((ih _ lt).trans (by omega))
  have sz (t : ℕ) : partialSum a 0 t = ∑ i ∈ range (t+1), i := by
    unfold partialSum
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ (a 0),ih,zero,sum_range_succ (fun i => i) (t+1)]
  have tri : ∀ j : ℕ, 2 ≤ j → ∃ t > 0, partialSum a 0 t = ∑ i ∈ range j, i := by
    intro j hj
    exact ⟨j-1,by omega,by rw [sz,Nat.sub_add_cancel (by omega)]⟩
  have b0 : ∀ s < 1, ∀ t : ℕ, 0 < partialSum a s t →
      ∃ j d : ℕ, d < 1 ∧ partialSum a s t + d = ∑ i ∈ range j, i := by
    intro s hs t _
    rw [show s=0 by omega]
    exact ⟨t+1,0,by decide,sz t⟩
  have one := lock (k:=1) (u:=3) g (by decide) tri b0
    (by simp [partialSum,u]) (by decide) (by decide)
    (by intro i hi;rw [show i=0 by omega,u];decide)
    (by simp [partialSum,sum_range_succ,u])
    (by intro x xp xl xn;exact ⟨0,by decide,by omega⟩)
  have b1 : ∀ s < 2, ∀ t : ℕ, 0 < partialSum a s t →
      ∃ j d : ℕ, d < 2 ∧ partialSum a s t + d = ∑ i ∈ range j, i := by
    intro s hs t ht
    by_cases h : s < 1
    · obtain ⟨j,d,hd,ed⟩ := b0 s h t ht
      exact ⟨j,d,by omega,ed⟩
    rw [show s=1 by omega]
    have tp : 1 ≤ t := by
      by_contra! h
      rw [show t=0 by omega] at ht
      simp [partialSum] at ht
    obtain ⟨l,_,el,_⟩ := one t tp
    exact ⟨l,1,by decide,el⟩
  have two := lock (k:=3) (u:=5) g (by decide) tri b1
    (by simp [partialSum,sum_range_succ,v,w,z]) (by decide) (by decide)
    (by
      intro i hi
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with e|e|e <;> rw [e] <;> omega)
    (by simp [partialSum,sum_range_succ,v,w,z])
    (by
      intro x xp xl xn
      rcases (show x=1 ∨ x=3 ∨ x=4 by omega) with e|e|e
      · exact ⟨2,by decide,by omega⟩
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨0,by decide,by omega⟩)
  refine ⟨tri,by have : a 2 0 < a 3 0 := starts g 2;omega,partialSum a 2 3,?_⟩
  intro s hs t ht
  by_cases h : s < 2
  · obtain ⟨j,d,hd,ed⟩ := b1 s h t (by omega)
    exact ⟨j,d,by omega,ed⟩
  rw [show s=2 by omega] at ht ⊢
  have tp : 3 ≤ t := by
    by_contra! ht'
    exact (not_le.mpr ht) (sum_le_sum_of_subset (range_mono ht'.le))
  obtain ⟨l,_,el,_⟩ := two t tp
  exact ⟨l,2,le_rfl,el⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399908.main := by
  classical
  rintro ⟨a,g,u,v,w,z⟩ test
  obtain ⟨tri,base,A,init⟩ := initial g u v w z
  have step (r : ℕ) (hr : 3 ≤ r) :
      4 ≤ a r 0 ∧ ∃ B : ℕ, ∀ s < r, ∀ t : ℕ, B < partialSum a s t →
        ∃ j d : ℕ, d+1 < a r 0 ∧ partialSum a s t + d = ∑ i ∈ range j, i := by
    induction r, hr using Nat.le_induction with
    | base =>
      refine ⟨base,A,?_⟩
      intro s hs t ht
      obtain ⟨j,d,hd,ed⟩ := init s hs t ht
      exact ⟨j,d,by omega,ed⟩
    | succ r hr ih =>
      obtain ⟨hf,B,b⟩ := ih
      have next := starts g r
      let h := a r 0 - 1
      have band : ∀ s < r, ∀ t : ℕ, B < partialSum a s t →
          ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i := by
        intro s hs t ht
        obtain ⟨j,d,hd,ed⟩ := b s hs t ht
        exact ⟨j,d,by omega,ed⟩
      have ex : ∃ A : ℕ, ∀ s < r, ∀ t : ℕ, A < partialSum a s t →
          ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i := ⟨B,band⟩
      have least := Nat.find_spec ex
      obtain ⟨k,hB,big,hl,hk⟩ := test a g r hr h (by omega) (by omega)
        (Nat.find ex) least (fun _ u => Nat.find_min ex u)
      refine ⟨by omega,partialSum a r k,?_⟩
      intro s hs t ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hs) with v|v
      · obtain ⟨j,d,hd,ed⟩ := least s v t (by omega)
        exact ⟨j,d,by omega,ed⟩
      subst s
      have kt : k ≤ t := by
        by_contra! htk
        exact (not_le.mpr ht) (sum_le_sum_of_subset (range_mono htk.le))
      obtain ⟨l,_,el,_⟩ := tail g (by omega) tri least hB big (by omega) hl hk t kt
      exact ⟨l,h,by omega,el⟩
  refine ⟨a,g,?_⟩
  intro r hr
  obtain ⟨hf,B,b⟩ := step r hr
  let h := a r 0 - 1
  have band : ∀ s < r, ∀ t : ℕ, B < partialSum a s t →
      ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i := by
    intro s hs t ht
    obtain ⟨j,d,hd,ed⟩ := b s hs t ht
    exact ⟨j,d,by omega,ed⟩
  have ex : ∃ A : ℕ, ∀ s < r, ∀ t : ℕ, A < partialSum a s t →
      ∃ j d : ℕ, d < h ∧ partialSum a s t + d = ∑ i ∈ range j, i := ⟨B,band⟩
  have least := Nat.find_spec ex
  obtain ⟨k,hB,big,hl,hk⟩ := test a g r hr h (by omega) (by omega)
    (Nat.find ex) least (fun _ u => Nat.find_min ex u)
  have forever := tail g (by omega) tri least hB big (by omega) hl hk
  refine ⟨h,⟨⟨by omega,?_⟩,?_⟩,by omega⟩
  · rintro ⟨i,ei⟩
    obtain ⟨l,_,_,prev,_⟩ := forever (k+i+1) (by omega)
    exact (prev i (by omega)).2 ei
  · intro x hx
    by_contra! lt
    obtain ⟨l,ll,_,_,all⟩ := forever k le_rfl
    obtain ⟨i,_,ei⟩ := all x hx.1 (by omega) (by omega)
    exact hx.2 ⟨i,ei⟩

end OMA.R_oeis_a399908_R3

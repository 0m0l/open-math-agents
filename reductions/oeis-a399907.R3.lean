import OMAStatements.S_oeis_a399907

/-!
OEIS A399907. Non-occurrence of first minus one implies uniqueness.
Credit: @HilbertsProgram42
See A399907 board #767208 for the qualitative large-hole observation.
This proof adapts my A399908 record bound from #329885. Instead of assuming
that all other labels occur (R2.H2), we derive this from avoidance alone.
H1 is already known by row_positive_injective in the merged R2.
-/

namespace OMA.R_oeis_a399907_R3
open OMA.S_oeis_a399907 Finset

def H1 : Prop := ∀ n k : ℕ, 0 < row n k

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ i, row n i ≠ row n 0 - 1

theorem canonical (positive : H1) (r k : ℕ) :
    IsLeast {x : ℕ | 0 < x ∧ (∀ i < k, row (r+1) i ≠ x) ∧
        ∀ s < r, ∀ j : ℕ, 0 < j →
          (∑ i ∈ range k, row (r+1) i) + x ≠ ∑ i ∈ range j, row (s+1) i}
      (row (r+1) k) := by
  have F (n y : ℕ) : y ∈ forb n ↔ ∃ s < n, ∃ t > 0, y = ∑ i ∈ range t, row (s+1) i := by
    induction n with
    | zero => simp [forb]
    | succ n ih =>
      rw [forb,Set.mem_union,ih]
      constructor
      · rintro (⟨s,hs,t,ht,e⟩|⟨j,hj⟩)
        · exact ⟨s,by omega,t,ht,e⟩
        · exact ⟨n,by omega,j+1,by omega,hj⟩
      · rintro ⟨s,hs,t,ht,e⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hs) with v|v
        · exact Or.inl ⟨s,v,t,ht,e⟩
        subst s
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
        exact Or.inr ⟨j,e⟩
  let C (l : List ℕ) := {m : ℕ | 0 < m ∧ m ∉ l ∧ l.sum+m ∉ forb r}
  have chain (j : ℕ) :
      (pre (forb r) j).length = j ∧
      (pre (forb r) j).sum = (∑ i ∈ range j, row (r+1) i) ∧
      (∀ x, x ∈ pre (forb r) j ↔ ∃ i < j, row (r+1) i = x) ∧
      row (r+1) j = sInf (C (pre (forb r) j)) := by
    induction j using Nat.strong_induction_on with
    | h j hj =>
      have data : (pre (forb r) j).length = j ∧
          (pre (forb r) j).sum = (∑ i ∈ range j, row (r+1) i) ∧
          (∀ x, x ∈ pre (forb r) j ↔ ∃ i < j, row (r+1) i = x) := by
        cases j with
        | zero => simp [pre]
        | succ j =>
          obtain ⟨len,sm,mem,step⟩ := hj j (by omega)
          have pe : pre (forb r) (j+1) = pre (forb r) j ++ [row (r+1) j] := by
            rw [step,pre]
          rw [pe]
          refine ⟨by simp [len],by simp [sm,sum_range_succ],?_⟩
          intro x
          simp only [List.mem_append,List.mem_singleton,mem]
          constructor
          · rintro (⟨i,hi,e⟩|e)
            · exact ⟨i,by omega,e⟩
            · exact ⟨j,by omega,e.symm⟩
          · rintro ⟨i,hi,e⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with v|v
            · exact Or.inl ⟨i,v,e⟩
            · exact Or.inr (by rw [← e,v])
      obtain ⟨len,sm,mem⟩ := data
      refine ⟨len,sm,mem,?_⟩
      change rowWith (forb r) j = _
      unfold rowWith
      rw [pre,List.getD_eq_getElem?_getD,List.getElem?_append_right len.le]
      simp [len,C]
  obtain ⟨_,sm,mem,eq⟩ := chain k
  have non : (C (pre (forb r) k)).Nonempty := by
    by_contra hn
    have zp := positive (r+1) k
    rw [eq,Set.not_nonempty_iff_eq_empty.mp hn] at zp
    simp at zp
  have same : C (pre (forb r) k) =
      {x : ℕ | 0 < x ∧ (∀ i < k, row (r+1) i ≠ x) ∧
        ∀ s < r, ∀ j : ℕ, 0 < j →
          (∑ i ∈ range k, row (r+1) i) + x ≠ ∑ i ∈ range j, row (s+1) i} := by
    ext x
    simp [C,sm,mem,F]
  rw [← same,eq]
  exact ⟨Nat.sInf_mem non,fun _ e => Nat.sInf_le e⟩

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399907.main := by
  intro positive avoid
  let a (r : ℕ) := row (r+1)
  let partialSum (b : ℕ → ℕ → ℕ) (r k : ℕ) := ∑ i ∈ range k, b r i
  let allowed (b : ℕ → ℕ → ℕ) (r k x : ℕ) := 0 < x ∧
    (∀ i < k, b r i ≠ x) ∧ ∀ s < r, ∀ t : ℕ, 0 < t →
      partialSum b r k + x ≠ partialSum b s t
  let greedy (b : ℕ → ℕ → ℕ) := ∀ r k, IsLeast {x | allowed b r k x} (b r k)
  have g : greedy a := canonical positive
  have tri_mono {i j : ℕ} (hij : i ≤ j) :
      (∑ x ∈ range i, x) ≤ ∑ x ∈ range j, x :=
    sum_le_sum_of_subset (range_mono hij)

  have tri_gap {i j : ℕ} (hij : i < j) :
      (∑ x ∈ range i, x) + i ≤ ∑ x ∈ range j, x := by
    simpa only [sum_range_succ] using tri_mono (Nat.succ_le_of_lt hij)

  have gap_free {h : ℕ} {i j y d : ℕ} (hd : d < h)
      (hy : y + d = ∑ x ∈ range j, x)
      (hl : (∑ x ∈ range i, x) < y)
      (hu : y + h ≤ (∑ x ∈ range i, x) + i) : False := by
    by_cases e : j ≤ i
    · have := tri_mono e
      omega
    · have := tri_gap (show i < j by omega)
      omega

  have before_record {r k h A : ℕ} (g : greedy a)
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

  have lock {r k h A : ℕ} (g : greedy a) (rp : 0 < r)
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

  have tail {r k h A : ℕ} (g : greedy a) (rp : 0 < r)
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

  have starts (g : greedy a) (r : ℕ) : a r 0 < a (r+1) 0 := by
    have hh := (g (r+1) 0).1
    have smaller : a r 0 ≤ a (r+1) 0 := by
      refine (g r 0).2 ⟨hh.1,by intro j hj;omega,?_⟩
      intro s hs t ht
      simpa [partialSum] using hh.2.2 s (by omega) t ht
    have ne := hh.2.2 r (by omega) 1 (by omega)
    simp [partialSum] at ne
    omega

  have initial (g : greedy a) (u : a 1 0 = 2) (v : a 2 0 = 4)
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

  have record (g : greedy a) (r K h : ℕ) :
      ∃ k : ℕ, K < partialSum a r k ∧ h < a r k ∧ ∀ i < k, a r i < a r k := by
    have inj : Function.Injective (a r) := by
      intro i j e
      rcases lt_trichotomy i j with u|u|u
      · exact False.elim ((g r j).1.2.1 i u e)
      · exact u
      · exact False.elim ((g r i).1.2.1 j u e.symm)
    let M := partialSum a r (K+1) + h
    have ex : ∃ k : ℕ, M < a r k := by
      obtain ⟨x,⟨k,rfl⟩,hx⟩ := (Set.infinite_range_of_injective inj).exists_gt M
      exact ⟨k,hx⟩
    let k := Nat.find ex
    have hk : M < a r k := Nat.find_spec ex
    have high : K+1 ≤ k := by
      by_contra! e
      have hm : a r k ≤ partialSum a r (K+1) :=
        single_le_sum (f:=a r) (by intros;omega) (mem_range.mpr e)
      omega
    have ub : (∑ _i ∈ range k, (1:ℕ)) ≤ partialSum a r k :=
      sum_le_sum (fun i _ => (g r i).1.1)
    simp at ub
    refine ⟨k,by omega,by omega,?_⟩
    intro i hi
    exact lt_of_le_of_lt (not_lt.mp (Nat.find_min ex hi)) hk

  have firsts (g : greedy a) :
      a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 2 1 = 3 ∧ a 2 2 = 1 := by
    have u00 : a 0 0 = 1 := by
      have ub : a 0 0 ≤ 1 := by
        refine (g 0 0).2 ⟨by decide,?_,?_⟩
        · intro i hi; omega
        intro j hj;omega
      have ok := (g 0 0).1
      have hp := ok.1
      omega
    have u01 : a 0 1 = 2 := by
      have ub : a 0 1 ≤ 2 := by
        refine (g 0 1).2 ⟨by decide,?_,?_⟩
        · intro i hi
          rcases (show i=0 by omega) with e; rw [e]; omega
        intro j hj;omega
      have ok := (g 0 1).1
      have hp := ok.1
      have ne1 := ok.2.1 0 (by decide)
      omega
    have u02 : a 0 2 = 3 := by
      have ub : a 0 2 ≤ 3 := by
        refine (g 0 2).2 ⟨by decide,?_,?_⟩
        · intro i hi
          rcases (show i=0 ∨ i=1 by omega) with e|e <;> rw [e] <;> omega
        intro j hj;omega
      have ok := (g 0 2).1
      have hp := ok.1
      have ne1 := ok.2.1 0 (by decide)
      have ne2 := ok.2.1 1 (by decide)
      omega
    have u03 : a 0 3 = 4 := by
      have ub : a 0 3 ≤ 4 := by
        refine (g 0 3).2 ⟨by decide,?_,?_⟩
        · intro i hi
          rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with e|e|e <;> rw [e] <;> omega
        intro j hj;omega
      have ok := (g 0 3).1
      have hp := ok.1
      have ne1 := ok.2.1 0 (by decide)
      have ne2 := ok.2.1 1 (by decide)
      have ne3 := ok.2.1 2 (by decide)
      omega
    have u10 : a 1 0 = 2 := by
      have ub : a 1 0 ≤ 2 := by
        refine (g 1 0).2 ⟨by decide,?_,?_⟩
        · intro i hi; omega
        intro j hj t ht eq
        rcases (show j=0 by omega) with e
        · rw [e] at eq
          by_cases small : t < 2
          · rcases (show t=1 by omega) with et; rw [et] at eq; simp [partialSum,sum_range_succ,u00] at eq
          have low : partialSum a 0 2 ≤ partialSum a 0 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u00,u01] at low
      have ok := (g 1 0).1
      have hp := ok.1
      have ne1 := ok.2.2 0 (by decide) 1 (by decide)
      simp [partialSum,sum_range_succ,u00] at ne1
      omega
    have u11 : a 1 1 = 3 := by
      have ub : a 1 1 ≤ 3 := by
        refine (g 1 1).2 ⟨by decide,?_,?_⟩
        · intro i hi
          rcases (show i=0 by omega) with e; rw [e]; omega
        intro j hj t ht eq
        rcases (show j=0 by omega) with e
        · rw [e] at eq
          by_cases small : t < 3
          · rcases (show t=1 ∨ t=2 by omega) with et|et <;> rw [et] at eq <;> simp [partialSum,sum_range_succ,u00,u01,u10] at eq
          have low : partialSum a 0 3 ≤ partialSum a 0 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u00,u01,u02,u10] at low
      have ok := (g 1 1).1
      have hp := ok.1
      have ne1 := ok.2.2 0 (by decide) 2 (by decide)
      simp [partialSum,sum_range_succ,u00,u01,u10] at ne1
      have ne2 := ok.2.1 0 (by decide)
      omega
    have u12 : a 1 2 = 4 := by
      have ub : a 1 2 ≤ 4 := by
        refine (g 1 2).2 ⟨by decide,?_,?_⟩
        · intro i hi
          rcases (show i=0 ∨ i=1 by omega) with e|e <;> rw [e] <;> omega
        intro j hj t ht eq
        rcases (show j=0 by omega) with e
        · rw [e] at eq
          by_cases small : t < 4
          · rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with et|et|et <;> rw [et] at eq <;> simp [partialSum,sum_range_succ,u00,u01,u02,u10,u11] at eq
          have low : partialSum a 0 4 ≤ partialSum a 0 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u00,u01,u02,u03,u10,u11] at low
      have ok := (g 1 2).1
      have hp := ok.1
      have ne1 := ok.2.2 0 (by decide) 3 (by decide)
      simp [partialSum,sum_range_succ,u00,u01,u02,u10,u11] at ne1
      have ne2 := ok.2.1 0 (by decide)
      have ne3 := ok.2.1 1 (by decide)
      omega
    have u20 : a 2 0 = 4 := by
      have ub : a 2 0 ≤ 4 := by
        refine (g 2 0).2 ⟨by decide,?_,?_⟩
        · intro i hi; omega
        intro j hj t ht eq
        rcases (show j=0 ∨ j=1 by omega) with e|e
        · rw [e] at eq
          by_cases small : t < 3
          · rcases (show t=1 ∨ t=2 by omega) with et|et <;> rw [et] at eq <;> simp [partialSum,sum_range_succ,u00,u01] at eq
          have low : partialSum a 0 3 ≤ partialSum a 0 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u00,u01,u02] at low
        · rw [e] at eq
          by_cases small : t < 2
          · rcases (show t=1 by omega) with et; rw [et] at eq; simp [partialSum,sum_range_succ,u10] at eq
          have low : partialSum a 1 2 ≤ partialSum a 1 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u10,u11] at low
      have ok := (g 2 0).1
      have hp := ok.1
      have ne1 := ok.2.2 0 (by decide) 1 (by decide)
      simp [partialSum,sum_range_succ,u00] at ne1
      have ne2 := ok.2.2 1 (by decide) 1 (by decide)
      simp [partialSum,sum_range_succ,u10] at ne2
      have ne3 := ok.2.2 0 (by decide) 2 (by decide)
      simp [partialSum,sum_range_succ,u00,u01] at ne3
      omega
    have u21 : a 2 1 = 3 := by
      have ub : a 2 1 ≤ 3 := by
        refine (g 2 1).2 ⟨by decide,?_,?_⟩
        · intro i hi
          rcases (show i=0 by omega) with e; rw [e]; omega
        intro j hj t ht eq
        rcases (show j=0 ∨ j=1 by omega) with e|e
        · rw [e] at eq
          by_cases small : t < 4
          · rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with et|et|et <;> rw [et] at eq <;> simp [partialSum,sum_range_succ,u00,u01,u02,u20] at eq
          have low : partialSum a 0 4 ≤ partialSum a 0 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u00,u01,u02,u03,u20] at low
        · rw [e] at eq
          by_cases small : t < 3
          · rcases (show t=1 ∨ t=2 by omega) with et|et <;> rw [et] at eq <;> simp [partialSum,sum_range_succ,u10,u11,u20] at eq
          have low : partialSum a 1 3 ≤ partialSum a 1 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u10,u11,u12,u20] at low
      have ok := (g 2 1).1
      have hp := ok.1
      have ne1 := ok.2.2 1 (by decide) 2 (by decide)
      simp [partialSum,sum_range_succ,u10,u11,u20] at ne1
      have ne2 := ok.2.2 0 (by decide) 3 (by decide)
      simp [partialSum,sum_range_succ,u00,u01,u02,u20] at ne2
      omega
    have u22 : a 2 2 = 1 := by
      have ub : a 2 2 ≤ 1 := by
        refine (g 2 2).2 ⟨by decide,?_,?_⟩
        · intro i hi
          rcases (show i=0 ∨ i=1 by omega) with e|e <;> rw [e] <;> omega
        intro j hj t ht eq
        rcases (show j=0 ∨ j=1 by omega) with e|e
        · rw [e] at eq
          by_cases small : t < 4
          · rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with et|et|et <;> rw [et] at eq <;> simp [partialSum,sum_range_succ,u00,u01,u02,u20,u21] at eq
          have low : partialSum a 0 4 ≤ partialSum a 0 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u00,u01,u02,u03,u20,u21] at low
        · rw [e] at eq
          by_cases small : t < 3
          · rcases (show t=1 ∨ t=2 by omega) with et|et <;> rw [et] at eq <;> simp [partialSum,sum_range_succ,u10,u11,u20,u21] at eq
          have low : partialSum a 1 3 ≤ partialSum a 1 t := sum_le_sum_of_subset (range_mono (by omega))
          rw [← eq] at low
          simp [partialSum,sum_range_succ,u10,u11,u12,u20,u21] at low
      have ok := (g 2 2).1
      have hp := ok.1
      omega
    exact ⟨u10,u20,u21,u22⟩

  have exactHole {r : ℕ} (g : greedy a) {h k : ℕ} (hp : 0 < h)
      (stable : ∀ t ≥ k, ∃ l : ℕ, h < l ∧
        partialSum a r t + h = (∑ x ∈ range l, x) ∧
        (∀ i < t, a r i < l ∧ a r i ≠ h) ∧
        (∀ x : ℕ, 0 < x → x < l → x ≠ h → ∃ i < t, a r i = x)) :
      ∀ x : ℕ, (0 < x ∧ ∀ i, a r i ≠ x) ↔ x = h := by
    intro x
    constructor
    · rintro ⟨px,nx⟩
      by_contra hn
      obtain ⟨i,_,hi,_⟩ := record g r 0 x
      obtain ⟨l,_,_,prev,all⟩ := stable (k+i+1) (by omega)
      have := (prev i (by omega)).1
      obtain ⟨j,_,ej⟩ := all x px (by omega) hn
      exact nx j ej
    · rintro rfl
      refine ⟨hp,?_⟩
      intro i
      obtain ⟨l,_,_,prev,_⟩ := stable (k+i+1) (by omega)
      exact (prev i (by omega)).2

  have small (g : greedy a) :
      (∀ x : ℕ, (0 < x ∧ ∀ i, a 1 i ≠ x) ↔ x = 1) ∧
      (∀ x : ℕ, (0 < x ∧ ∀ i, a 2 i ≠ x) ↔ x = 2) := by
    obtain ⟨u,v,w,z⟩ := firsts g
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
    exact ⟨exactHole g (by decide : 0 < 1) one,exactHole g (by decide : 0 < 2) two⟩

  have large (g : greedy a) (omitH : ∀ r : ℕ, 3 ≤ r → ∀ i, a r i ≠ a r 0 - 1)
      (r : ℕ) (hr : 3 ≤ r) :
      (4 ≤ a r 0 ∧ ∃ B : ℕ, ∀ s < r, ∀ t : ℕ, B < partialSum a s t →
          ∃ j d : ℕ, d+1 < a r 0 ∧ partialSum a s t + d = ∑ i ∈ range j, i) ∧
      (∀ x : ℕ, (0 < x ∧ ∀ i, a r i ≠ x) ↔ x = a r 0 - 1) := by
    obtain ⟨u,v,w,z⟩ := firsts g
    obtain ⟨tri,base,A,init⟩ := initial g u v w z
    have step (s : ℕ) (hs : 3 ≤ s) (hf : 4 ≤ a s 0)
        (R : ∃ B : ℕ, ∀ q < s, ∀ t : ℕ, B < partialSum a q t →
          ∃ j d : ℕ, d+1 < a s 0 ∧ partialSum a q t + d = ∑ i ∈ range j, i) :
        (∀ x : ℕ, (0 < x ∧ ∀ i, a s i ≠ x) ↔ x = a s 0 - 1) ∧
        (∃ B : ℕ, ∀ q < s+1, ∀ t : ℕ, B < partialSum a q t →
          ∃ j d : ℕ, d+1 < a (s+1) 0 ∧ partialSum a q t + d = ∑ i ∈ range j, i) := by
      obtain ⟨B,b⟩ := R
      let h := a s 0 - 1
      have band : ∀ q < s, ∀ t : ℕ, B < partialSum a q t →
          ∃ j d : ℕ, d < h ∧ partialSum a q t + d = ∑ i ∈ range j, i := by
        intro q hq t ht
        obtain ⟨j,d,hd,ed⟩ := b q hq t ht
        exact ⟨j,d,by omega,ed⟩
      obtain ⟨k,high,hl,recK⟩ := record g s
        (B + ∑ i ∈ range (2*h+2+(∑ x ∈ range (2*h), x)), i) h
      have st := tail (k:=k) g (by omega) tri band (by omega) (by omega) (by omega) hl
        (fun i hi => ⟨recK i hi,omitH s hs i⟩)
      refine ⟨exactHole g (by omega) st,partialSum a s k,?_⟩
      intro q hq t ht
      have := starts g s
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with lt|eq
      · obtain ⟨j,d,hd,ed⟩ := b q lt t (by omega)
        exact ⟨j,d,by omega,ed⟩
      subst q
      have kt : k ≤ t := by
        by_contra! htk
        exact (not_le.mpr ht) (sum_le_sum_of_subset (range_mono htk.le))
      obtain ⟨l,_,el,_⟩ := st t kt
      exact ⟨l,h,by omega,el⟩
    induction r, hr using Nat.le_induction with
    | base =>
      have R : ∃ B : ℕ, ∀ q < 3, ∀ t : ℕ, B < partialSum a q t →
          ∃ j d : ℕ, d+1 < a 3 0 ∧ partialSum a q t + d = ∑ i ∈ range j, i := by
        refine ⟨A,?_⟩
        intro q hq t ht
        obtain ⟨j,d,hd,ed⟩ := init q hq t ht
        exact ⟨j,d,by omega,ed⟩
      exact ⟨⟨base,R⟩,(step 3 le_rfl base R).1⟩
    | succ r hr ih =>
      obtain ⟨⟨hf,R⟩,_⟩ := ih
      have R' := (step r hr hf R).2
      have f' := hf.trans (starts g r).le
      exact ⟨⟨f',R'⟩,(step _ (by omega) f' R').1⟩

  have av (r : ℕ) (hr : 3 ≤ r) (i : ℕ) : a r i ≠ a r 0 - 1 :=
    avoid (r+1) (by omega) i
  have re (r : ℕ) : row (r+1) = a r := rfl
  constructor
  · intro n hn
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [re]
    rcases (show r=1 ∨ r=2 ∨ 3 ≤ r by omega) with e|e|e
    · subst r
      exact ⟨1,((small g).1 1).mpr rfl,fun x hx => ((small g).1 x).mp hx⟩
    · subst r
      exact ⟨2,((small g).2 2).mpr rfl,fun x hx => ((small g).2 x).mp hx⟩
    · have h := (large g av r e).2
      exact ⟨_,(h _).mpr rfl,fun x hx => (h x).mp hx⟩
  · intro n hn
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    unfold OMA.S_oeis_a399907.a OMA.S_oeis_a399907.A399908
    rw [re]
    obtain ⟨⟨hf,_⟩,hh⟩ := large g av r (by omega)
    have he : {x | 0 < x ∧ ∀ i, a r i ≠ x} = {a r 0 - 1} := Set.ext hh
    rw [he,csInf_singleton]
    omega

end OMA.R_oeis_a399907_R3

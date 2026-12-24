import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1

-- Step LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.H1.R1
-- Credit: @minimumnz
/-!
# Latin tableaux with two distinct row lengths

Write the occupied rectangles as X (top left), Y (top right) and Z
(bottom left). If the row counts are a,b and the column counts c,d,
each color can occur at most a times in X and Y together, at most c
times in X and Z together, d times in Y, and b times in Z.

The function F in schedule is the minimum of eight affine upper bounds
on the size covered by k independent sets. Its decreasing increments
specify the desired color sizes. Allocate each color among the blocks,
first filling Y up to the point where it would cost a possible position
in Z. Integer interval interpolation finishes both arms.

To realize this numerical schedule, apply Hall twice. First detach
individual rows, keeping both column groups intact, then detach the
columns. This produces a Latin filling with all prefixes optimal.
The final supremum comparison follows the hook proof in the parent
reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.
-/

namespace TwoLengthTableau

open Finset

-- Split a matrix into layers of row sum one, padding with a dummy column if necessary.
lemma layer {K B : Type} [Fintype K] [Fintype B] {m : ℕ} (hm : 0 < m)
    (w : B → ℕ) (M : K → B → ℕ) (r : ∀ i, ∑ j, M i j = m)
    (c : ∀ j, ∑ i, M i j = m*w j) :
    ∃ D : K → B → ℕ, (∀ i j, D i j ≤ M i j) ∧
      (∀ i, ∑ j, D i j = 1) ∧ (∀ j, ∑ i, D i j = w j) := by
  classical
  let T := (j : B) × Fin (w j)
  let ng (i : K) := univ.filter fun j : T => 0 < M i j.1
  have hall (s : Finset K) : #s ≤ #(s.biUnion ng) := by
    let ok (j : B) := ∃ i ∈ s, 0 < M i j
    have heq : #(s.biUnion ng) = ∑ j, if ok j then w j else 0 := by
      have hh : s.biUnion ng = univ.filter (fun j : T => ok j.1) := by
        ext j; simp [ng,ok]
      rw [hh,← Nat.cast_id (card _),← sum_boole]
      unfold T
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      by_cases h : ok j <;> simp [h]
    rw [heq]
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      m * #s = ∑ i ∈ s, ∑ j, M i j := by simp [r,mul_comm]
      _ = ∑ j, ∑ i ∈ s, M i j := sum_comm
      _ ≤ m * ∑ j, if ok j then w j else 0 := by
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        split_ifs with h
        · rw [← c]
          exact sum_le_sum_of_subset (subset_univ _)
        · rw [mul_zero]
          exact le_of_eq (sum_eq_zero fun i hi => Nat.eq_zero_of_not_pos (fun hh => h ⟨i,hi,hh⟩))
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' ng).mp hall
  have hc : Fintype.card K = Fintype.card T := by
    unfold T
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_left hm
    calc
      m * Fintype.card K = ∑ i, ∑ j, M i j := by simp [r,mul_comm]
      _ = ∑ j, ∑ i, M i j := sum_comm
      _ = _ := by simp [c,mul_sum]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩)
  refine ⟨fun i j => if (e i).1 = j then 1 else 0, ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    split_ifs with h
    · subst j
      exact (mem_filter.mp (hs i)).2
    exact Nat.zero_le _
  · intro i
    simp
  intro j
  rw [Equiv.sum_comp e (fun t : T => if t.1=j then (1:ℕ) else 0)]
  unfold T
  rw [Fintype.sum_sigma]
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

lemma layers {K B I : Type} [Fintype K] [Fintype B] (s : Finset I)
    (w : B → ℕ) (M : K → B → ℕ) (r : ∀ i, ∑ j, M i j = #s)
    (c : ∀ j, ∑ i, M i j = #s*w j) :
    ∃ D : I → K → B → ℕ, (∀ i j, ∑ a ∈ s, D a i j = M i j) ∧
      (∀ a ∈ s, ∀ i, ∑ j, D a i j = 1) ∧ (∀ a ∈ s, ∀ j, ∑ i, D a i j = w j) := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    refine ⟨fun _ _ _ => 0,?_,by simp,by simp⟩
    intro i j
    have h := single_le_sum (f:=M i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [r,card_empty] at h
    simpa using (Nat.eq_zero_of_le_zero h).symm
  | @insert a s ha ih =>
    obtain ⟨F,hF,rF,cF⟩ := layer (card_pos.mpr (insert_nonempty a s)) w M r c
    let R := fun i j => M i j - F i j
    have rR (i) : ∑ j, R i j = #s := by
      unfold R
      rw [sum_tsub_distrib _ (fun j _ => hF i j),r,rF,card_insert_of_notMem ha]
      omega
    have cR (j) : ∑ i, R i j = #s*w j := by
      unfold R
      rw [sum_tsub_distrib _ (fun i _ => hF i j),c,cF,card_insert_of_notMem ha,add_mul,one_mul]
      omega
    obtain ⟨D,hD,rD,cD⟩ := ih R rR cR
    refine ⟨fun b => if b=a then F else D b,?_,?_,?_⟩
    · intro i j
      simp only [sum_insert ha]
      have hh : ∑ b ∈ s, (if b=a then F else D b) i j = R i j := by
        rw [← hD]
        exact sum_congr rfl fun b hb => by rw [if_neg (ne_of_mem_of_not_mem hb ha)]
      rw [hh]
      exact Nat.add_sub_of_le (hF i j)
    · intro b hb i
      rcases mem_insert.mp hb with rfl | h
      · simpa using rF i
      simpa [ne_of_mem_of_not_mem h ha] using rD b h i
    · intro b hb j
      rcases mem_insert.mp hb with rfl | h
      · simpa using cF j
      simpa [ne_of_mem_of_not_mem h ha] using cD b h j

lemma detach {K B I : Type} [Fintype K] [Fintype B] (s : Finset I)
    (w : B → ℕ) (M : K → B → ℕ) (r : ∀ i, ∑ j, M i j ≤ #s)
    (c : ∀ j, ∑ i, M i j = #s*w j) :
    ∃ D : I → K → B → ℕ, (∀ i j, ∑ a ∈ s, D a i j = M i j) ∧
      (∀ a ∈ s, ∀ i, ∑ j, D a i j ≤ 1) ∧ (∀ a ∈ s, ∀ j, ∑ i, D a i j = w j) := by
  classical
  let L (i : K) : Option B → ℕ := fun o => Option.elim o (#s-∑ j, M i j) (M i)
  let W : Option B → ℕ := fun o => Option.elim o (Fintype.card K - ∑ j, w j) w
  have row (i) : ∑ j, L i j = #s := by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel (r i)
  have col (j) : ∑ i, L i j = #s*W j := by
    cases j with
    | some j => exact c j
    | none =>
      change (∑ i, (#s-∑ j, M i j)) = #s*(Fintype.card K - ∑ j, w j)
      rw [sum_tsub_distrib _ (fun i _ => r i),sum_const,card_univ,smul_eq_mul,mul_comm,
        sum_comm, Nat.mul_sub, mul_sum]
      simp_rw [c]
  obtain ⟨D,hD,hR,hC⟩ := layers s W L row col
  refine ⟨fun a i j => D a i (some j),fun i j => hD i (some j),?_,fun a ha j => hC a ha (some j)⟩
  intro a ha i
  have hh := hR a ha i
  rw [Fintype.sum_option] at hh
  exact le_trans (Nat.le_add_left _ _) hh.le

-- Assign color counts to the three rectangles.
lemma fill {K : Type} (s : Finset K) (l u : K → ℕ)
    (h : ∀ i, l i ≤ u i) (a : ℕ) (ha : ∑ i ∈ s, l i ≤ a)
    (hb : a ≤ ∑ i ∈ s, u i) :
    ∃ f : K → ℕ, (∀ i, l i ≤ f i ∧ f i ≤ u i) ∧ ∑ i ∈ s, f i = a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp at hb
    exact ⟨l,fun i => ⟨le_rfl,h i⟩,by simp [hb]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at ha hb
    have hl := h i
    have hs : ∑ j ∈ s,l j ≤ ∑ j ∈ s,u j := sum_le_sum (fun j _ => h j)
    let b := max (l i) (a-∑ j ∈ s,u j)
    obtain ⟨f,hf,hf'⟩ := ih (a-b) (by unfold b;omega) (by unfold b;omega)
    refine ⟨fun j => if j=i then b else f j,fun j => ?_,?_⟩
    · dsimp only
      split_ifs with e
      · subst j;unfold b;omega
      exact hf j
    rw [sum_insert hi]
    have hh : ∑ j ∈ s,(if j=i then b else f j) = a-b :=
      (sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)).trans hf'
    simp only [hh,↓reduceIte]
    unfold b
    omega

lemma allocate {K : Type} [Fintype K] (T : K → ℕ)
    (a c u v U V W : ℕ) (hu : u ≤ a) (hv : v ≤ c)
    (cap : ∀ i, T i ≤ a+v ∧ T i ≤ c+u)
    (total : ∑ i,T i = W+U+V)
    (lu : ∑ i,(T i-c) ≤ U) (lv : ∑ i,(T i-a) ≤ V)
    (uu : U ≤ ∑ i,min (T i) u) (uv : V ≤ ∑ i,min (T i) v)
    (both : U+V ≤ ∑ i,min (T i) (u+v)) :
    ∃ X Y Z : K → ℕ, ∑ i,X i = W ∧ ∑ i,Y i = U ∧ ∑ i,Z i = V ∧
      ∀ i, X i+Y i+Z i=T i ∧ X i+Y i≤a ∧ X i+Z i≤c ∧ Y i≤u ∧ Z i≤v := by
  let free (i) := min u (T i-v)
  have hY : ∃ Y : K → ℕ, (∀ i, T i-c ≤ Y i ∧ Y i ≤ min (T i) u) ∧
      ∑ i,Y i = U ∧ V ≤ ∑ i,min v (T i-Y i) := by
    by_cases h : U ≤ ∑ i,free i
    · obtain ⟨Y,hY,eY⟩ := fill univ (fun i => T i-c) free
        (fun i => by have := cap i;unfold free;omega) U lu h
      refine ⟨Y,fun i => ?_,eY,uv.trans (sum_le_sum fun i _ => ?_)⟩
      · have := hY i; unfold free at this; omega
      · have := hY i; unfold free at this; omega
    · obtain ⟨Y,hY,eY⟩ := fill univ free (fun i => min (T i) u)
        (fun i => by unfold free;omega) U (le_of_not_ge h) uu
      refine ⟨Y,fun i => ?_,eY,?_⟩
      · have := hY i; have := cap i; specialize hY i; unfold free at hY;omega
      have hh : ∑ i,min (T i) (u+v) = U+∑ i,min v (T i-Y i) := by
        rw [← eY,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by have := hY i;unfold free at this;omega
      omega
  obtain ⟨Y,hY,eY,hV⟩ := hY
  obtain ⟨Z,hZ,eZ⟩ := fill univ (fun i => T i-a) (fun i => min v (T i-Y i))
    (fun i => by have := cap i; specialize hY i;omega) V lv hV
  let X (i) := T i-Y i-Z i
  have spec (i) : X i+Y i+Z i=T i ∧ X i+Y i≤a ∧ X i+Z i≤c ∧ Y i≤u ∧ Z i≤v := by
    specialize hY i; specialize hZ i;unfold X;omega
  refine ⟨X,Y,Z,?_,eY,eZ,spec⟩
  have ht : ∑ i,(X i+Y i+Z i)=∑ i,T i := sum_congr rfl fun i _ => (spec i).1
  rw [sum_add_distrib,sum_add_distrib,eY,eZ,total] at ht
  omega

-- Construct one schedule that meets a prefix bound for every k.
lemma peak {f g : ℕ → ℕ}
    (hf : ∀ k, f k ≤ f (k+1) ∧ f (k+2)+f k ≤ 2*f (k+1))
    (hg : ∀ k, g k ≤ g (k+1) ∧ g (k+2)+g k ≤ 2*g (k+1)) :
    ∀ k, min (f k) (g k) ≤ min (f (k+1)) (g (k+1)) ∧
      min (f (k+2)) (g (k+2))+min (f k) (g k) ≤ 2*min (f (k+1)) (g (k+1)) := by
  intro k; specialize hf k;specialize hg k;omega

lemma line (r s : ℕ) :
    ∀ k : ℕ, r*k+s ≤ r*(k+1)+s ∧ r*(k+2)+s+(r*k+s) ≤ 2*(r*(k+1)+s) := by
  intro k
  simp only [mul_add,mul_one,mul_two]
  omega

lemma excess (T : ℕ → ℕ) (ht : Antitone T) (r s : ℕ)
    (ub : ∀ k, ∑ i ∈ range k, T i ≤ r*k+s) (n : ℕ) :
    ∑ i ∈ range n,(T i-r) ≤ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : T n ≤ r
    · rwa [sum_range_succ,Nat.sub_eq_zero_of_le h,add_zero]
    rw [sum_tsub_distrib _ (fun i hi => (le_of_not_ge h).trans (ht (Nat.le_of_lt_succ (mem_range.mp hi)))),
      sum_const,card_range,smul_eq_mul,mul_comm]
    exact Nat.sub_le_iff_le_add.mpr (by rw [add_comm s];exact ub _)

set_option maxHeartbeats 2000000 in
lemma schedule (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let u := min a d
    let v := min b c
    let U := a*d
    let V := b*c
    let W := a*c
    let N := W+U+V
    ∃ X Y Z : Fin N → ℕ,
      (∑ i,X i = W ∧ ∑ i,Y i = U ∧ ∑ i,Z i = V ∧
        ∀ i, X i+Y i≤a ∧ X i+Z i≤c ∧ Y i≤d ∧ Z i≤b) ∧
      ∀ k x y z : ℕ, x ≤ W → y ≤ U → z ≤ V →
        x+y ≤ a*k → x+z ≤ c*k → y ≤ d*k → z ≤ b*k →
        x+y+z ≤ ∑ i : Fin N, if i.val < k then X i+Y i+Z i else 0 := by
  intro u v U V W N
  let F := fun k : ℕ =>
    min (0*k+N) (min ((a+v)*k+0) (min ((c+u)*k+0) (min (a*k+V)
      (min (c*k+U) (min (u*k+(V+W)) (min (v*k+(U+W)) ((u+v)*k+W)))))))
  have hp : ∀ k, F k ≤ F (k+1) ∧ F (k+2)+F k ≤ 2*F (k+1) :=
    peak (line 0 N) (peak (line (a+v) 0) (peak (line (c+u) 0) (peak (line a V)
      (peak (line c U) (peak (line u (V+W)) (peak (line v (U+W)) (line (u+v) W)))))))
  let T (i) := F (i+1) - F i
  have ht : Antitone T := by
    apply antitone_nat_of_succ_le
    intro i
    have aux (x y z : ℕ) (hx : x ≤ y) (hy : z+x ≤ 2*y) : z-y ≤ y-x := by omega
    exact aux _ _ _ (hp i).1 (hp i).2
  have hsum (k) : ∑ i ∈ range k,T i = F k := by
    induction k with
    | zero => simp only [range_zero,sum_empty,F,mul_zero,zero_add,min_eq_left (Nat.zero_le _),min_eq_right (Nat.zero_le _)]
    | succ k ih =>
      rw [sum_range_succ,ih]
      exact Nat.add_sub_of_le (hp k).1
  have he (r s : ℕ) (h : ∀ k, F k ≤ r*k+s) :
      ∑ i : Fin N,(T i.val-r) ≤ s := by
    rw [Fin.sum_univ_eq_sum_range (fun i => T i-r)]
    exact excess T ht r s (fun k => by rw [hsum];exact h k) N
  have htotal : ∑ i : Fin N,T i.val = W+U+V := by
    rw [Fin.sum_univ_eq_sum_range T,hsum]
    have hu : 1 ≤ u := by unfold u;omega
    have hv : 1 ≤ v := by unfold v;omega
    have h (m : ℕ) (hm : 1 ≤ m) : N ≤ m*N := Nat.le_mul_of_pos_left N hm
    change F N = N
    unfold F
    rw [zero_mul,zero_add]
    apply min_eq_left
    simp only [le_min_iff]
    repeat' apply And.intro
    all_goals apply le_trans _ (Nat.le_add_right _ _); exact h _ (by omega)
  have low (r s t : ℕ) (h : ∀ k, F k ≤ r*k+s) (hh : t+s=W+U+V) :
      t ≤ ∑ i : Fin N,min (T i.val) r := by
    have hh' : (∑ i : Fin N,min (T i.val) r) + ∑ i : Fin N,(T i.val-r) = W+U+V := by
      rw [← htotal,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by omega
    have := he r s h
    omega
  have cap (i : Fin N) : T i.val ≤ a+v ∧ T i.val ≤ c+u := by
    have h := ht (Nat.zero_le i.val)
    have h₀ : T 0 ≤ a+v ∧ T 0 ≤ c+u := by
      have he₀ : T 0 ≤ F 1 := Nat.sub_le _ _
      apply And.intro <;> refine he₀.trans ?_ <;> unfold F <;> simp only [mul_one,add_zero,min_le_iff] <;> tauto
    omega
  obtain ⟨X,Y,Z,eX,eY,eZ,hs⟩ := allocate (fun i : Fin N => T i.val) a c u v U V W
    (min_le_left _ _) (min_le_right _ _) cap htotal
    (he c U (by intro k;unfold F;simp only [min_le_iff];tauto)) (he a V (by intro k;unfold F;simp only [min_le_iff];tauto))
    (low u (V+W) U (by intro k;unfold F;simp only [min_le_iff];tauto) (by omega))
    (low v (U+W) V (by intro k;unfold F;simp only [min_le_iff];tauto) (by omega))
    (low (u+v) W (U+V) (by intro k;unfold F;simp only [min_le_iff];tauto) (by omega))
  refine ⟨X,Y,Z,⟨eX,eY,eZ,fun i => ?_⟩,?_⟩
  · specialize hs i;unfold u v at hs;omega
  intro k x y z hx hy hz hxy hxz hyd hzb
  have hy' : y ≤ u*k := by
    unfold u
    rcases le_total a d with e|e
    · rw [min_eq_left e]; omega
    rw [min_eq_right e]; omega
  have hz' : z ≤ v*k := by
    unfold v
    rcases le_total b c with e|e
    · rw [min_eq_left e]; omega
    rw [min_eq_right e]; omega
  have eq : ∀ i, X i+Y i+Z i=T i.val := fun i => (hs i).1
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then T i else 0)]
  by_cases h : k ≤ N
  · have f : ((range N).filter fun i => i < k) = range k := by ext; simp;omega
    rw [← sum_filter,f,hsum]
    unfold F
    simp only [zero_mul,zero_add,add_mul,add_zero,le_min_iff]
    unfold N
    omega
  have hh : ((range N).filter fun i => i < k) = range N := by ext; simp;omega
  rw [← sum_filter,hh,← Fin.sum_univ_eq_sum_range T]
  exact le_trans (Nat.add_le_add (Nat.add_le_add hx hy) hz) htotal.ge

-- Realize the counts by successive detachment of rows and columns.
lemma groups {K B I : Type} [Fintype K] [Fintype B] [Fintype I]
    (A : I → Bool) (w : Bool → B → ℕ) (M : Bool → K → B → ℕ)
    (r : ∀ a k, ∑ b, M a k b ≤ #(univ.filter fun i => A i = a))
    (c : ∀ a b, ∑ k, M a k b = #(univ.filter fun i => A i = a)*w a b) :
    ∃ D : I → K → B → ℕ, (∀ a k b, ∑ i with A i = a, D i k b = M a k b) ∧
      (∀ i k, ∑ b, D i k b ≤ 1) ∧ (∀ i b, ∑ k, D i k b = w (A i) b) := by
  classical
  choose F hF hR hC using fun a => detach _ (w a) (M a) (r a) (c a)
  refine ⟨fun i => F (A i) i,?_,fun i => hR _ _ (mem_filter.mpr ⟨mem_univ _,rfl⟩),
    fun i => hC _ _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  intro a k b
  rw [← hF]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [(mem_filter.mp hi).2]

lemma grid {K I J : Type} [Fintype K] [Fintype I] [Fintype J]
    (A : I → Bool) (B : J → Bool) (E : Bool → Bool → ℕ)
    (M : Bool → K → Bool → ℕ)
    (r : ∀ a k, ∑ b, M a k b ≤ #(univ.filter fun i => A i = a))
    (c : ∀ b k, ∑ a, M a k b ≤ #(univ.filter fun j => B j = b))
    (tot : ∀ a b, ∑ k, M a k b =
      #(univ.filter fun i => A i = a) * (#(univ.filter fun j => B j = b)*E a b)) :
    ∃ D : I → J → K → ℕ, (∀ i j, ∑ k,D i j k = E (A i) (B j)) ∧
      (∀ i k, ∑ j, D i j k ≤ 1) ∧ (∀ j k, ∑ i, D i j k ≤ 1) ∧
      (∀ k, ∑ i, ∑ j,D i j k = ∑ a,∑ b,M a k b) := by
  classical
  obtain ⟨F,hF,hR,hC⟩ := groups A
    (fun a b => #(univ.filter fun j => B j = b)*E a b) M r tot
  let G (b : Bool) (k : K) (i : I) := F i k b
  have gr (b k) : ∑ i, G b k i ≤ #(univ.filter fun j => B j = b) := by
    unfold G
    rw [← sum_fiberwise univ A (fun i => F i k b)]
    simp_rw [hF]
    exact c _ _
  obtain ⟨D,hD,hr,hc⟩ := groups B (fun b i => E (A i) b) G gr (fun b i => hC i b)
  refine ⟨fun i j k => D j k i,fun i j => hc j i,?_,hr,?_⟩
  · intro i k
    rw [← sum_fiberwise univ B (fun j => D j k i)]
    simp_rw [hD]
    exact hR i k
  intro k
  have eq (i) : ∑ j,D j k i = ∑ b,F i k b := by
    rw [← sum_fiberwise univ B (fun j => D j k i)]
    exact sum_congr rfl (fun b _ => hD b k i)
  simp_rw [eq]
  rw [← sum_fiberwise univ A (fun i => ∑ b,F i k b)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl (fun b _ => hF a k b)

open scoped Classical

-- Count cells of arbitrary unions of independent sets.
lemma lineBound {V I : Type} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (r : V → I) (A : I → Bool)
    (hr : ∀ x y, x ≠ y → r x = r y → G.Adj x y)
    {k : ℕ} (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) (a : Bool) :
    let s := (⋃ i,f i).toFinset;
    #(s.filter fun v => A (r v) = a) ≤ #(univ.filter fun i => A i=a)*k := by
  classical
  intro s
  let P : Set V := {v | A (r v)=a}
  let m := #(univ.filter fun i => A i=a)
  have hh (i) : (f i ∩ P).ncard ≤ m := by
    have inj : Set.InjOn r (f i ∩ P) := by
      intro x hx y hy he
      by_contra h
      exact hf i hx.1 hy.1 h (hr x y h he)
    rw [← inj.ncard_image]
    have sub : r '' (f i ∩ P) ⊆ (↑(univ.filter fun j => A j = a) : Set I) := by
      rintro _ ⟨x,hx,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,hx.2⟩
    simpa only [Set.ncard_coe_finset,m] using Set.ncard_le_ncard sub
  have he : (↑(s.filter fun v => A (r v)=a) : Set V) = ⋃ i,f i ∩ P := by
    ext v
    simp [s,P,exists_and_right]
  rw [← Set.ncard_coe_finset,he]
  exact (Set.ncard_iUnion_le_of_fintype _).trans
    ((sum_le_sum fun i _ => hh i).trans (by simp [m,mul_comm]))

lemma split_sum {V : Type} (s : Finset V) (g : V → Bool) :
    #(s.filter fun v => g v=true) + #(s.filter fun v => g v=false) = #s := by
  simpa using card_filter_add_card_filter_not (s:=s) (fun v => g v=true)

lemma upper {V I J : Type} [Fintype V] [Fintype I] [Fintype J]
    (G : SimpleGraph V) (r : V → I) (c : V → J) (A : I → Bool) (B : J → Bool)
    (adj : ∀ x y, G.Adj x y ↔ x≠y ∧ (r x=r y ∨ c x=c y))
    (inj : Function.Injective fun v => (r v,c v))
    (cover : ∀ v, A (r v)=true ∨ B (c v)=true)
    {k : ℕ} (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) :
    let a := #(univ.filter fun i => A i=true)
    let b := #(univ.filter fun i => A i=false)
    let c' := #(univ.filter fun j => B j=true)
    let d := #(univ.filter fun j => B j=false)
    ∃ x y z : ℕ, x≤a*c' ∧ y≤a*d ∧ z≤b*c' ∧
      x+y≤a*k ∧ x+z≤c'*k ∧ y≤d*k ∧ z≤b*k ∧ (⋃ i,f i).ncard=x+y+z := by
  classical
  intro a b c' d
  let s := (⋃ i,f i).toFinset
  let R := fun u => s.filter (fun v => A (r v)=u)
  let C := fun u => s.filter (fun v => B (c v)=u)
  let W (u v : Bool) := (R u).filter fun x => B (c x)=v
  have comm (u v : Bool) : (C v).filter (fun x => A (r x)=u) = W u v := by
    ext x; simp [C,W,R,and_comm,and_left_comm]
  have size (u v) : #(W u v) ≤ #(univ.filter fun i => A i=u)*#(univ.filter fun j => B j=v) := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun x => (r x,c x)) ?_ inj.injOn
    intro x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have empty : W false false = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := cover x
    simp only [W,R,mem_filter] at hx
    grind
  have hr (u) := lineBound G r A (fun x y h e => (adj x y).mpr ⟨h,.inl e⟩) f hf u
  have hc (u) := lineBound G c B (fun x y h e => (adj x y).mpr ⟨h,.inr e⟩) f hf u
  have hR (u) : #(W u true)+#(W u false)=#(R u) := split_sum _ (fun x => B (c x))
  have hC (v) : #(W true v)+#(W false v)=#(C v) := by
    rw [← comm,← comm];exact split_sum _ (fun x => A (r x))
  refine ⟨#(W true true),#(W true false),#(W false true),size _ _,size _ _,size _ _,?_,?_,?_,?_,?_⟩
  · rw [hR];exact hr _
  · rw [hC];exact hc _
  · exact (Nat.le_add_right _ _).trans ((hC false).le.trans (hc false))
  · exact (Nat.le_add_right _ _).trans ((hR false).le.trans (hr false))
  have h₀ := hR false
  rw [empty,card_empty,add_zero] at h₀
  rw [hR,h₀,Set.ncard_eq_toFinset_card']
  exact (split_sum s (fun x => A (r x))).symm

-- Read a proper coloring from the zero-one array.
lemma uniqueSlot {K : Type} [Fintype K] (f : K → ℕ) (h : ∑ i,f i ≤ 1)
    (i j : K) (hi : f i ≠ 0) (hj : f j ≠ 0) : i = j := by
  classical
  by_contra ne
  have hh : ∑ k ∈ ({i,j} : Finset K), f k ≤ 1 :=
    (sum_le_sum_of_subset (subset_univ _)).trans h
  rw [sum_pair ne] at hh
  omega

lemma cardFormula {V : Type} [Fintype V] {G : SimpleGraph V} (C : G.Coloring ℕ) (k : ℕ) :
    ∑ i ∈ range k,(C.colorClass i).ncard = ∑ v, if C v < k then 1 else 0 := by
  classical
  have hc (i) : (C.colorClass i).ncard = ∑ v,if C v = i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    rw [Set.mem_toFinset,mem_filter]
    simp [SimpleGraph.Coloring.colorClass]
  simp_rw [hc]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [sum_ite_eq,mem_range]

lemma paint {V I J : Type} [Fintype V] [Fintype I] [Fintype J]
    {N : ℕ} (G : SimpleGraph V) (r : V → I) (c : V → J)
    (adj : ∀ x y, G.Adj x y ↔ x≠y ∧ (r x=r y ∨ c x=c y))
    (inj : Function.Injective fun v => (r v,c v))
    (D : I → J → Fin N → ℕ)
    (here : ∀ v, ∑ k,D (r v) (c v) k = 1)
    (away : ∀ i j, (¬ ∃ v,r v=i ∧ c v=j) → ∑ k,D i j k = 0)
    (row : ∀ i k, ∑ j,D i j k ≤ 1)
    (col : ∀ j k, ∑ i,D i j k ≤ 1) :
    ∃ C : G.Coloring ℕ, ∀ k,
      ∑ i ∈ range k,(C.colorClass i).ncard =
      ∑ l : Fin N, if l.val < k then ∑ i,∑ j,D i j l else 0 := by
  classical
  have ex (v) : ∃ l, D (r v) (c v) l ≠ 0 := by
    obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero ((here v).trans_ne one_ne_zero)
    exact ⟨l,hl⟩
  choose q hq using ex
  have valid {x y} (h : G.Adj x y) : (q x).val ≠ (q y).val := by
    intro eq
    have hy := hq y
    rw [← Fin.ext eq] at hy
    obtain ⟨hne,hr|hc⟩ := (adj x y).mp h
    · rw [← hr] at hy
      exact hne (inj (Prod.ext hr (uniqueSlot _ (row (r x) (q x)) _ _ (hq x) hy)))
    · rw [← hc] at hy
      exact hne (inj (Prod.ext (uniqueSlot _ (col (c x) (q x)) _ _ (hq x) hy) hc))
  let C : G.Coloring ℕ := SimpleGraph.Coloring.mk (fun v => (q v).val) valid
  have sumV (l) : ∑ i,∑ j,D i j l = ∑ v,D (r v) (c v) l := by
    let p := fun v => (r v,c v)
    let f := fun x : I × J => D x.1 x.2 l
    rw [← sum_product' univ univ (fun i j => D i j l)]
    change ∑ x ∈ univ ×ˢ univ,f x = ∑ v,f (p v)
    rw [← sum_image (f:=f) (g:=p) inj.injOn]
    symm
    apply sum_subset (by simp)
    rintro ⟨i,j⟩ _ hh
    have hz := away i j (by simpa [p] using hh)
    have := single_le_sum (f:=D i j) (fun _ _ => Nat.zero_le _) (mem_univ l)
    exact Nat.eq_zero_of_le_zero (this.trans hz.le)
  have exactD (v l) : D (r v) (c v) l = if q v=l then 1 else 0 := by
    split_ifs with h
    · have hl := hq v
      rw [h] at hl
      have hh := single_le_sum (f:=D (r v) (c v)) (fun _ _ => Nat.zero_le _) (mem_univ l)
      rw [here] at hh
      omega
    exact Classical.byContradiction (fun hn => h (uniqueSlot _ (here v).le _ _ (hq v) hn))
  refine ⟨C,fun k => ?_⟩
  rw [cardFormula]
  simp_rw [sumV,exactD]
  have swap (l : Fin N) : (if l.val < k then ∑ v,if q v=l then 1 else 0 else 0) =
      ∑ v,if q v=l then (if l.val < k then 1 else 0) else 0 := by
    by_cases h : l.val < k <;> simp [h]
  simp_rw [swap]
  rw [sum_comm (s:=(univ : Finset (Fin N)))]
  apply sum_congr rfl
  intro v _
  rw [sum_ite_eq,if_pos (mem_univ _)]
  rfl

-- Apply the construction to the diagram.
-- The last supremum step follows the hook proof in the parent reduction.
lemma cds {V : Type} [Fintype V] (G : SimpleGraph V) (C : G.Coloring ℕ)
    (h : ∀ k : ℕ, ∀ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) →
      (⋃ i, f i).ncard ≤ ∑ i ∈ range k, (C.colorClass i).ncard) :
    G.CDSColorable := by
  classical
  refine ⟨C,fun k => ?_⟩
  have hsum : (⋃ i : Fin k, C.colorClass i.val).ncard = ∑ i < k, (C.colorClass i).ncard := by
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  let sizes : Set ℕ := {n | ∃ f : Fin k → Set V,
    (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have hbdd : BddAbove sizes := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨f, _, rfl⟩
    simpa using Set.ncard_le_ncard (Set.subset_univ (⋃ i, f i))
  change _ = sSup sizes
  apply le_antisymm
  · apply le_csSup hbdd
    exact ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, hsum⟩
  · apply csSup_le
    · exact ⟨0, fun _ => ∅, by simp⟩
    rintro n ⟨f, hf, rfl⟩
    rw [Nat.Iio_eq_range]
    exact h k f hf

lemma twoBlocks {V I J : Type} [Fintype V] [Fintype I] [Fintype J]
    (G : SimpleGraph V) (r : V → I) (c : V → J) (A : I → Bool) (B : J → Bool)
    (adj : ∀ x y, G.Adj x y ↔ x≠y ∧ (r x=r y ∨ c x=c y))
    (inj : Function.Injective fun v => (r v,c v))
    (shape : ∀ i j, (∃ v,r v=i ∧ c v=j) ↔ A i=true ∨ B j=true)
    (ha : ∀ a, ∃ i, A i=a) (hb : ∀ b, ∃ j, B j=b) : G.CDSColorable := by
  classical
  let R (a) := #(univ.filter fun i => A i=a)
  let S (b) := #(univ.filter fun j => B j=b)
  have rp (a) : 0 < R a := by
    obtain ⟨i,hi⟩ := ha a
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have cp (b) : 0 < S b := by
    obtain ⟨j,hj⟩ := hb b
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let N := R true*S true + R true*S false + R false*S true
  obtain ⟨X,Y,Z,⟨eX,eY,eZ,hcap⟩,hs⟩ :=
    schedule _ _ _ _ (rp true) (rp false) (cp true) (cp false)
  let M (a : Bool) (i : Fin N) (b : Bool) :=
    if a then (if b then X i else Y i) else (if b then Z i else 0)
  let E (a b : Bool) : ℕ := if a || b then 1 else 0
  have row (a i) : ∑ b,M a i b ≤ R a := by
    obtain ⟨h,_,_,h'⟩ := hcap i
    cases a
    · simpa [Fintype.sum_bool,M] using h'
    · simpa [Fintype.sum_bool,M] using h
  have col (b i) : ∑ a,M a i b ≤ S b := by
    obtain ⟨_,h,h',_⟩ := hcap i
    cases b
    · simpa [Fintype.sum_bool,M] using h'
    · simpa [Fintype.sum_bool,M] using h
  have total (a b) : ∑ i,M a i b = R a*(S b * E a b) := by
    cases a <;> cases b <;> simp [M,E] <;> assumption
  obtain ⟨D,eD,rD,cD,tD⟩ := grid A B E M row col total
  have cover (v) : A (r v)=true ∨ B (c v)=true := (shape _ _).mp ⟨v,rfl,rfl⟩
  have here (v) : ∑ i,D (r v) (c v) i = 1 := by
    rw [eD];simp [E,cover v]
  have away (i j) (h : ¬∃ v,r v=i ∧ c v=j) : ∑ k,D i j k = 0 := by
    rw [eD];rw [shape] at h;simp [E,h]
  obtain ⟨C,hC⟩ := paint G r c adj inj D here away rD cD
  apply cds G C
  intro k f hf
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyd,hzb,eq⟩ := upper G r c A B adj inj cover f hf
  have td (l : Fin N) : ∑ i,∑ j,D i j l = X l+Y l+Z l := by
    rw [tD];simp [M]
  rw [eq,hC]
  simp_rw [td]
  exact hs k x y z hx hy hz hxy hxz hyd hzb

lemma diagram (μ : YoungDiagram) (h : ℕ) (hh : 2 ≤ h) (ht : h < μ.colLen 0)
    (hp : 0 < μ.rowLen h) (hs : μ.rowLen h < μ.rowLen 0)
    (top : ∀ i, i < h → μ.rowLen i = μ.rowLen 0)
    (bot : ∀ i, h ≤ i → i < μ.colLen 0 → μ.rowLen i = μ.rowLen h) :
    μ.toSimpleGraph.CDSColorable := by
  let r : μ.Cell → Fin (μ.colLen 0) := fun x => ⟨x.val.1,
    YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) x.property)⟩
  let c : μ.Cell → Fin (μ.rowLen 0) := fun x => ⟨x.val.2,
    YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl x.property)⟩
  let A := fun i : Fin (μ.colLen 0) => decide (i.val<h)
  let B := fun j : Fin (μ.rowLen 0) => decide (j.val<μ.rowLen h)
  refine twoBlocks μ.toSimpleGraph r c A B ?_ ?_ ?_ ?_ ?_
  · intro x y
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    simp only [r,c,Fin.mk.injEq]
    grind
  · intro x y he
    apply Subtype.ext
    exact Prod.ext (congrArg Fin.val (congrArg Prod.fst he))
      (congrArg Fin.val (congrArg Prod.snd he))
  · intro i j
    have sh : (i.val,j.val) ∈ μ ↔ A i=true ∨ B j=true := by
      simp only [YoungDiagram.mem_iff_lt_rowLen,A,B,decide_eq_true_eq]
      by_cases hi : i.val<h
      · rw [top _ hi]; exact iff_of_true j.isLt (.inl hi)
      rw [bot _ (by omega) i.isLt]
      simp [hi]
    rw [← sh]
    constructor
    · rintro ⟨v,rfl,rfl⟩; exact v.property
    intro hm
    exact ⟨⟨(i.val,j.val),hm⟩,Fin.ext rfl,Fin.ext rfl⟩
  · rintro (_|_)
    · exact ⟨⟨h,ht⟩,by simp [A]⟩
    · exact ⟨⟨0,by omega⟩,by simp [A];omega⟩
  · rintro (_|_)
    · exact ⟨⟨μ.rowLen h,hs⟩,by simp [B]⟩
    · exact ⟨⟨0,by omega⟩,by simpa [B] using hp⟩

end TwoLengthTableau

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1.H1 := by
  intro μ h htop hbot
  obtain ⟨hh,_,ht,hp,hs,he⟩ := htop
  exact TwoLengthTableau.diagram μ h hh ht hp hs he hbot

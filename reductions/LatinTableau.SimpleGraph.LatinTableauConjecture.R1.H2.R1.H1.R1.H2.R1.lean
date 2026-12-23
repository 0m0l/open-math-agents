import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1

-- Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.H1.R1.H2.R1 of step LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.H1.R1.H2
-- Credit: @minimumnz

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction to schedules on the distinct row lengths

First dispose of every diagram whose shortest row has length at least
the number of rows, or dually for columns. In row i use the cyclic shift
by i modulo that row's length. In a fixed column the unwrapped values
increase, wrapped values increase, and no wrapped value can meet a
nonwrapped value. Every row attains its own prefix bound.

Pass to a finite chain of distinct row lengths. R counts their
multiplicities and S gives successive increases in length. Block (i,j)
is present iff j ≤ i. It has R i * S j cells. The two residual questions
are entirely about integer matrices, with three or at least four levels.
P represents an arbitrary packing, M the desired schedule. No cell
identities, permutations, Latin fillings or graph hypotheses remain.

A double application of Hall realizes the schedule, first splitting
row groups and then column groups without losing color counts.
This generalizes the two-length argument by @minimumnz (receipt 86801).
The layer and coloring lemmas are reused here because sibling proofs
are not imports. The supremum argument follows the parent hook proof.
-/

open Finset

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

lemma groups {K B I L : Type} [Fintype L] [DecidableEq L] [Fintype K] [Fintype B] [Fintype I]
    (A : I → L) (w : L → B → ℕ) (M : L → K → B → ℕ)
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

lemma grid {K I J L : Type} [Fintype L] [DecidableEq L] [Fintype K] [Fintype I] [Fintype J]
    (A : I → L) (B : J → L) (E : L → L → ℕ)
    (M : L → K → L → ℕ)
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
  let G (b : L) (k : K) (i : I) := F i k b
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

lemma lineBound {V I L : Type} [DecidableEq L] [Fintype V] [Fintype I]
    (G : SimpleGraph V) (r : V → I) (A : I → L)
    (hr : ∀ x y, x ≠ y → r x = r y → G.Adj x y)
    {k : ℕ} (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) (a : L) :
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


lemma pack {V I J L : Type} [Fintype V] [Fintype I] [Fintype J]
    [Fintype L] [LinearOrder L]
    (G : SimpleGraph V) (r : V → I) (c : V → J) (A : I → L) (B : J → L)
    (adj : ∀ x y, G.Adj x y ↔ x≠y ∧ (r x=r y ∨ c x=c y))
    (inj : Function.Injective fun v => (r v,c v))
    (cover : ∀ v, B (c v) ≤ A (r v))
    {k : ℕ} (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) :
    let R (a : L) := #(univ.filter fun i => A i=a)
    let S (b : L) := #(univ.filter fun j => B j=b)
    ∃ P : L → L → ℕ, (∀ i j, P i j ≤ if j ≤ i then R i*S j else 0) ∧
      (∀ i, ∑ j,P i j ≤ R i*k) ∧ (∀ j, ∑ i,P i j ≤ S j*k) ∧
      (⋃ i,f i).ncard=∑ i,∑ j,P i j := by
  classical
  intro R S
  let s := (⋃ i,f i).toFinset
  let U := fun u => s.filter (fun v => A (r v)=u)
  let T := fun u => s.filter (fun v => B (c v)=u)
  let W (u v : L) := (U u).filter fun x => B (c x)=v
  have comm (u v : L) : (T v).filter (fun x => A (r x)=u) = W u v := by
    ext x; simp [T,W,U,and_comm,and_left_comm]
  have splitCard (t : Finset V) (g : V → L) :
      ∑ x,#(t.filter fun v => g v=x) = #t := by
    simpa using sum_fiberwise t g (fun _ => (1:ℕ))
  have re (u) : ∑ v,#(W u v) = #(U u) := splitCard _ (fun v => B (c v))
  refine ⟨fun i j => #(W i j),?_,?_,?_,?_⟩
  · intro u v
    dsimp only
    split_ifs with h
    · unfold R S
      rw [← card_product]
      refine card_le_card_of_injOn (fun x => (r x,c x)) ?_ inj.injOn
      intro x hx
      obtain ⟨hx,hv⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,
        mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    · have empty : W u v = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hx,hv⟩ := mem_filter.mp hx
        apply h
        rw [← hv,← (mem_filter.mp hx).2]
        exact cover x
      simp [empty]
  · intro i
    rw [re]
    exact lineBound G r A (fun x y h e => (adj x y).mpr ⟨h,.inl e⟩) f hf i
  · intro j
    have he : ∑ i,#(W i j) = #(T j) := by
      simp_rw [← comm]
      exact splitCard _ (fun v => A (r v))
    rw [he]
    exact lineBound G c B (fun x y h e => (adj x y).mpr ⟨h,.inr e⟩) f hf j
  simp_rw [re]
  rw [Set.ncard_eq_toFinset_card']
  exact (splitCard s (fun v => A (r v))).symm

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

lemma cyclic {V : Type} [Fintype V] {R D : ℕ}
    (G : SimpleGraph V) (r : V → Fin R) (c : V → Fin D) (L : ℕ → ℕ)
    (adj : ∀ x y, G.Adj x y ↔ x≠y ∧ (r x=r y ∨ c x=c y))
    (inj : Function.Injective fun v => (r v,c v))
    (size : ∀ v,(c v).val < L (r v).val)
    (full : ∀ (i : Fin R) j, j < L i.val → ∃ v,r v=i ∧ (c v).val=j)
    (anti : Antitone L)
    (long : ∀ i : Fin R, R ≤ L i.val) : G.CDSColorable := by
  classical
  let g (i : Fin R) (j : ℕ) := if j+i.val < L i.val then j+i.val else j+i.val-L i.val
  have row (i : Fin R) (j j' : ℕ) (hj : j < L i.val) (hj' : j' < L i.val)
      (e : g i j=g i j') : j=j' := by
    unfold g at e
    split_ifs at e <;> omega
  have col (i i' : Fin R) (j : ℕ) (h : i < i') (hj : j < L i'.val) : g i j ≠ g i' j := by
    have := anti (show i.val ≤ i'.val from h.le)
    have := long i'
    have hm : i.val < i'.val := h
    have hl := anti hm.le
    unfold g
    split_ifs <;> omega
  let q (v : V) := g (r v) (c v).val
  have valid {x y} (h : G.Adj x y) : q x ≠ q y := by
    intro e
    unfold q at e
    obtain ⟨ne,he|he⟩ := (adj x y).mp h
    · have hx := size x
      rw [he] at hx e
      exact ne (inj (Prod.ext he (Fin.ext (row _ _ _ hx (size y) e))))
    rw [he] at e
    rcases lt_trichotomy (r x) (r y) with hl|hl|hl
    · exact col _ _ _ hl (size y) e
    · exact ne (inj (Prod.ext hl he))
    have hx := size x
    rw [he] at hx
    exact col _ _ _ hl hx e.symm
  let C : G.Coloring ℕ := SimpleGraph.Coloring.mk q valid
  apply cds G C
  intro k f hf
  rw [cardFormula,← sum_fiberwise univ r (fun v => if C v<k then (1:ℕ) else 0)]
  let s := (⋃ i,f i).toFinset
  have eq : (⋃ i,f i).ncard = ∑ i,#(s.filter fun v => r v=i) := by
    rw [Set.ncard_eq_toFinset_card']
    simpa [s] using (sum_fiberwise s r (fun _ => (1:ℕ))).symm
  rw [eq]
  apply sum_le_sum
  intro i _
  rw [sum_boole,Nat.cast_id]
  let S := s.filter fun v => r v=i
  let T := (univ.filter fun v => r v=i).filter fun v => C v<k
  have hk : #S ≤ k := by
    have h := lineBound G r id (fun x y ne he => (adj x y).mpr ⟨ne,.inl he⟩) f hf i
    have one : (univ.filter (fun x : Fin R => x = i)) = {i} := by ext; simp
    simpa [S,s,one] using h
  have hm : #S ≤ L i.val := by
    rw [← card_range (L i.val)]
    apply card_le_card_of_injOn (fun v => (c v).val)
    · intro v hv
      have h := size v
      rw [(mem_filter.mp hv).2] at h
      exact mem_range.mpr h
    intro x hx y hy he
    exact inj (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (Fin.ext he))
  have sub : range (min k (L i.val)) ⊆ T.image C := by
    intro l hl
    rw [mem_range,lt_min_iff] at hl
    let j := if i.val ≤ l then l-i.val else l+L i.val-i.val
    have hi := long i
    have hj : j < L i.val := by unfold j; split_ifs <;> omega
    obtain ⟨v,hv,hj'⟩ := full i j hj
    have hq : C v=l := by
      change g (r v) (c v).val=l
      rw [hv,hj']
      dsimp [g,j]
      split_ifs <;> omega
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,hq ▸ hl.1⟩,hq⟩
  have ht := (card_le_card sub).trans card_image_le
  rw [card_range] at ht
  exact (le_min hk hm).trans ht

lemma liftSchedule {V I J L : Type} [Fintype V] [Fintype I] [Fintype J]
    [Fintype L] [LinearOrder L]
    (G : SimpleGraph V) (r : V → I) (c : V → J) (A : I → L) (B : J → L)
    (adj : ∀ x y, G.Adj x y ↔ x≠y ∧ (r x=r y ∨ c x=c y))
    (inj : Function.Injective fun v => (r v,c v))
    (shape : ∀ i j, (∃ v,r v=i ∧ c v=j) ↔ B j ≤ A i) :
    let R (a : L) := #(univ.filter fun i => A i=a)
    let S (b : L) := #(univ.filter fun j => B j=b)
    (∃ (N : ℕ) (M : L → Fin N → L → ℕ),
      (∀ i j, ∑ t,M i t j = if j ≤ i then R i*S j else 0) ∧
      (∀ i t, ∑ j,M i t j ≤ R i) ∧ (∀ j t, ∑ i,M i t j ≤ S j) ∧
      ∀ (k : ℕ) (P : L → L → ℕ),
        (∀ i j, P i j ≤ if j ≤ i then R i*S j else 0) →
        (∀ i, ∑ j,P i j ≤ R i*k) → (∀ j, ∑ i,P i j ≤ S j*k) →
        ∑ i,∑ j,P i j ≤ ∑ t : Fin N, if t.val < k then ∑ i,∑ j,M i t j else 0) → G.CDSColorable := by
  classical
  rintro R S ⟨N,M,hM,hR,hS,hOpt⟩
  let E (i j : L) := if j ≤ i then 1 else 0
  have total (i j) : ∑ t,M i t j= R i*(S j*E i j) := by
    rw [hM]; unfold E;split_ifs <;>simp
  obtain ⟨D,eD,rD,cD,tD⟩ := grid A B E M hR hS total
  have cover (v) : B (c v) ≤ A (r v) := (shape _ _).mp ⟨v,rfl,rfl⟩
  have here (v) : ∑ i,D (r v) (c v) i = 1 := by
    rw [eD];simp [E,cover v]
  have away (i j) (h : ¬∃ v,r v=i ∧ c v=j) : ∑ k,D i j k = 0 := by
    rw [eD];rw [shape] at h;simp [E,h]
  obtain ⟨C,hC⟩ := paint G r c adj inj D here away rD cD
  apply cds G C
  intro k f hf
  obtain ⟨P,hp,hr,hc,eq⟩ := pack G r c A B adj inj cover f hf
  rw [eq,hC]
  simp_rw [tD]
  exact hOpt k P hp hr hc

lemma countFib {I L : Type} [Fintype I] [Fintype L] [DecidableEq L] (A : I → L) :
    ∑ a,#(univ.filter fun i => A i=a) = Fintype.card I := by
  simpa using sum_fiberwise univ A (fun _ => (1:ℕ))

lemma compression (hyp : ∀ (L : Type) [Fintype L] [LinearOrder L], 3 ≤ Fintype.card L →
    ∀ R S : L → ℕ, (∀ i, 0 < R i) → (∀ i, 0 < S i) →
    (∀ i, (∀ j, j ≤ i) → 2 ≤ R i ∧ R i < ∑ j,S j) →
    (∀ j, (∀ i, j ≤ i) → S j < ∑ i,R i) →
    ∃ (N : ℕ) (M : L → Fin N → L → ℕ),
      (∀ i j, ∑ t,M i t j = if j ≤ i then R i*S j else 0) ∧
      (∀ i t, ∑ j,M i t j ≤ R i) ∧ (∀ j t, ∑ i,M i t j ≤ S j) ∧
      ∀ (k : ℕ) (P : L → L → ℕ),
        (∀ i j, P i j ≤ if j ≤ i then R i*S j else 0) →
        (∀ i, ∑ j,P i j ≤ R i*k) → (∀ j, ∑ i,P i j ≤ S j*k) →
        ∑ i,∑ j,P i j ≤ ∑ t : Fin N, if t.val < k then ∑ i,∑ j,M i t j else 0)
    (μ : YoungDiagram) (h : ℕ) (hh : 2 ≤ h) (ht : h < μ.colLen 0)
    (hp : 0 < μ.rowLen h) (hs : μ.rowLen h < μ.rowLen 0)
    (top : ∀ i, i < h → μ.rowLen i = μ.rowLen 0)
    (bot : ∃ i, h ≤ i ∧ i < μ.colLen 0 ∧ μ.rowLen i < μ.rowLen h) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let m := μ.colLen 0
  let n := μ.rowLen 0
  have hm : 2 < m := hh.trans_lt ht
  have hn : 0 < n := hp.trans hs
  let r : μ.Cell → Fin m := fun x => ⟨x.val.1,
    YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) x.property)⟩
  let c : μ.Cell → Fin n := fun x => ⟨x.val.2,
    YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl x.property)⟩
  have adj (x y) : μ.toSimpleGraph.Adj x y ↔ x≠y ∧ (r x=r y ∨ c x=c y) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    simp only [r,c,Fin.mk.injEq]
    grind
  have inj : Function.Injective fun v => (r v,c v) := by
    intro x y he
    apply Subtype.ext
    exact Prod.ext (congrArg Fin.val (congrArg Prod.fst he))
      (congrArg Fin.val (congrArg Prod.snd he))
  by_cases wl : ∀ i : Fin m, m ≤ μ.rowLen i.val
  · refine cyclic _ r c μ.rowLen adj inj
      (fun v => YoungDiagram.mem_iff_lt_rowLen.mp v.property) ?_
      (fun _ _ => μ.rowLen_anti _ _) wl
    exact fun i j hj => ⟨⟨(i.val,j),YoungDiagram.mem_iff_lt_rowLen.mpr hj⟩,Fin.ext rfl,rfl⟩
  by_cases tl : ∀ j : Fin n, n ≤ μ.colLen j.val
  · refine cyclic _ c r μ.colLen (by intro x y;rw [adj,or_comm]) ?_
      (fun v => YoungDiagram.mem_iff_lt_colLen.mp v.property) ?_
      (fun _ _ => μ.colLen_anti _ _) tl
    · exact fun _ _ he => inj (congrArg Prod.swap he)
    exact fun i j hj => ⟨⟨(j,i.val),YoungDiagram.mem_iff_lt_colLen.mpr hj⟩,Fin.ext rfl,rfl⟩
  push Not at wl tl
  obtain ⟨ir,hir⟩ := wl
  obtain ⟨jc,hjc⟩ := tl
  let s := univ.image (fun i : Fin m => μ.rowLen i.val)
  have mem (i : Fin m) : μ.rowLen i.val ∈ s := mem_image_of_mem _ (mem_univ i)
  have topmem : n ∈ s := mem ⟨0,by omega⟩
  have card : 3 ≤ Fintype.card (↥s) := by
    obtain ⟨i,_,hi,hi'⟩ := bot
    rw [Fintype.card_coe]
    apply two_lt_card.mpr
    exact ⟨_,topmem,_,mem ⟨h,ht⟩,_,mem ⟨i,hi⟩,hs.ne', (hi'.trans hs).ne',hi'.ne'⟩
  let A (i : Fin m) : ↥s := ⟨μ.rowLen i.val,mem i⟩
  let T (j : Fin n) := s.filter fun l => j.val < l
  have nt (j) : (T j).Nonempty := ⟨n,mem_filter.mpr ⟨topmem,j.isLt⟩⟩
  let B (j : Fin n) : ↥s :=
    ⟨(T j).min' (nt j), (mem_filter.mp ((T j).min'_mem (nt j))).1⟩
  have bigger (j) : j.val < (B j).val :=
    (mem_filter.mp ((T j).min'_mem (nt j))).2
  have cut (j) (l : ↥s) : B j ≤ l ↔ j.val < l.val := by
    constructor
    · exact fun h => lt_of_lt_of_le (bigger j) h
    exact fun h => (T j).min'_le _ (mem_filter.mpr ⟨l.property,h⟩)
  have shape (i j) : (∃ x,r x=i ∧ c x=j) ↔ B j ≤ A i := by
    rw [cut]
    constructor
    · rintro ⟨v,rfl,rfl⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mp v.property
    exact fun h => ⟨⟨(i.val,j.val),YoungDiagram.mem_iff_lt_rowLen.mpr h⟩,Fin.ext rfl,Fin.ext rfl⟩
  let R (l : ↥s) := #(univ.filter fun i => A i=l)
  let S (l : ↥s) := #(univ.filter fun j => B j=l)
  have onto (l : ↥s) : ∃ i, A i=l := by
    obtain ⟨i,_,hi⟩ := mem_image.mp l.property
    exact ⟨i,Subtype.ext hi⟩
  have rp (l) : 0 < R l := by
    obtain ⟨i,hi⟩ := onto l
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have sp (l) : 0 < S l := by
    obtain ⟨i,rfl⟩ := onto l
    have hp' : 0 < (A i).val := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
    have hle : (A i).val ≤ n := μ.rowLen_anti _ _ (Nat.zero_le _)
    let j : Fin n := ⟨(A i).val-1,by omega⟩
    apply card_pos.mpr
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,le_antisymm ((cut j _).mpr (by unfold j;simp;omega)) ?_⟩⟩
    have := bigger j
    change (A i).val ≤ (B j).val
    change (A i).val-1 < (B j).val at this
    omega
  apply liftSchedule _ r c A B adj inj shape
  apply hyp _ card R S rp sp
  · intro l hl
    rw [countFib B,Fintype.card_fin]
    have high : ∀ i : Fin m, i.val < h → A i=l := by
      intro i hi
      apply le_antisymm (hl _)
      obtain ⟨i',rfl⟩ := onto l
      change μ.rowLen i'.val ≤ μ.rowLen i.val
      rw [top _ hi]
      exact μ.rowLen_anti _ _ (Nat.zero_le _)
    constructor
    · apply one_lt_card.mpr
      exact ⟨⟨0,by omega⟩,mem_filter.mpr ⟨mem_univ _,high _ (by simp;omega)⟩,
        ⟨1,by omega⟩,mem_filter.mpr ⟨mem_univ _,high _ (by simp;omega)⟩,by simp⟩
    apply lt_of_le_of_lt _ hjc
    rw [← card_range (μ.colLen jc.val)]
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    apply mem_range.mpr
    have hlt : B jc ≤ A i := by rw [(mem_filter.mp hi).2];exact hl _
    exact YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr ((cut jc _).mp hlt))
  · intro l hl
    rw [countFib A,Fintype.card_fin]
    apply lt_of_le_of_lt _ hir
    rw [← card_range (μ.rowLen ir.val)]
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro j hj
    apply mem_range.mpr
    change j.val < (A ir).val
    rw [← cut,(mem_filter.mp hj).2]
    exact hl _

def H1 : Prop :=
  ∀ (L : Type) [Fintype L] [LinearOrder L], Fintype.card L = 3 →
    ∀ R S : L → ℕ, (∀ i, 0 < R i) → (∀ i, 0 < S i) →
    (∀ i, (∀ j, j ≤ i) → 2 ≤ R i ∧ R i < ∑ j,S j) →
    (∀ j, (∀ i, j ≤ i) → S j < ∑ i,R i) →
    ∃ (N : ℕ) (M : L → Fin N → L → ℕ),
      (∀ i j, ∑ t,M i t j = if j ≤ i then R i*S j else 0) ∧
      (∀ i t, ∑ j,M i t j ≤ R i) ∧ (∀ j t, ∑ i,M i t j ≤ S j) ∧
      ∀ (k : ℕ) (P : L → L → ℕ),
        (∀ i j, P i j ≤ if j ≤ i then R i*S j else 0) →
        (∀ i, ∑ j,P i j ≤ R i*k) → (∀ j, ∑ i,P i j ≤ S j*k) →
        ∑ i,∑ j,P i j ≤ ∑ t : Fin N, if t.val < k then ∑ i,∑ j,M i t j else 0

def H2 : Prop :=
  ∀ (L : Type) [Fintype L] [LinearOrder L], 4 ≤ Fintype.card L →
    ∀ R S : L → ℕ, (∀ i, 0 < R i) → (∀ i, 0 < S i) →
    (∀ i, (∀ j, j ≤ i) → 2 ≤ R i ∧ R i < ∑ j,S j) →
    (∀ j, (∀ i, j ≤ i) → S j < ∑ i,R i) →
    ∃ (N : ℕ) (M : L → Fin N → L → ℕ),
      (∀ i j, ∑ t,M i t j = if j ≤ i then R i*S j else 0) ∧
      (∀ i t, ∑ j,M i t j ≤ R i) ∧ (∀ j t, ∑ i,M i t j ≤ S j) ∧
      ∀ (k : ℕ) (P : L → L → ℕ),
        (∀ i j, P i j ≤ if j ≤ i then R i*S j else 0) →
        (∀ i, ∑ j,P i j ≤ R i*k) → (∀ j, ∑ i,P i j ≤ S j*k) →
        ∑ i,∑ j,P i j ≤ ∑ t : Fin N, if t.val < k then ∑ i,∑ j,M i t j else 0

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ μ h htop hbot
  obtain ⟨hh,_,ht,hp,hs,he⟩ := htop
  refine compression ?_ μ h hh ht hp hs he hbot
  intro L _ _ hL
  rcases hL.eq_or_lt with h3 | h4
  · exact h₁ L h3.symm
  · exact h₂ L h4

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1

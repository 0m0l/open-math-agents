import OMAReductions.R_oeis_a364969_R1_H2_R1

/-!
# A364969 via two bounds on exceptional ranks returning to an earlier prefix

Credit: @GearoidDC. The statement is by @Timochouk and the parent descent
by @ordinarybob. The two first-passage tests are inspired by @MMexicann
(PR #260479). The cut argument develops notes #2547309, #2547377 and
#2548494. Thanks to @TheBeems for concentration of low values (#2547176)
and @anywheredoor for the earlier later-lookup argument.

At a cut s choose t >= s+8 with all values through t at most s.
For m>s with a(m) in the first s values, look at the first time any row
reaches count 2m. H1 bounds ranks without a runner-up at count m.
H2 bounds ranks with two odd m-th visits. Both allow exceptions, and H2
only needs arbitrarily large cuts. The tests do not ask if m ever appears.
A larger admissible t only increases the allowance.

If all fibres are finite, every nonmissing vertex of the cut forest
injects into a child beyond t. Thus at least floor((t-s)/2) vertices are
missing. Each missing m fails one of the two tests. The allowances are
too small even after adding them. Both estimates remain open.
-/
namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R3
open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R1 (bounds prefix_size prefix_member read_even
  odd_rank rank_step rank_monotone)

private lemma escape (h : ¬ OMA.R_oeis_a364969_R1_H2_R1.H1) (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
  induction B with
  | zero => exact ⟨1, fun n hn => (bounds n hn).1⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    have hf : Set.Finite {n | a n = B+1} := by
      by_contra hi
      exact h ⟨B+1, by omega, hi⟩
    obtain ⟨M, hM⟩ := hf.bddAbove
    refine ⟨N+M+1, fun n hn => ?_⟩
    have := hN n (by omega)
    by_contra! bad
    have : n ≤ M := hM (show a n = B+1 by omega)
    omega

private lemma hit {y r t : ℕ} (hr : 0 < r) (ht : r ≤ (pre t).count y) :
    ∃ j, 0 < j ∧ j ≤ t ∧ a j = y ∧ (pre j).count y = r := by
  classical
  have ex : ∃ n, r ≤ (pre n).count y := ⟨t, ht⟩
  have hi := Nat.find_spec ex
  have le := Nat.find_min' ex ht
  obtain ⟨k,hk⟩ : ∃ k, Nat.find ex = k+1 := by
    cases e : Nat.find ex with
    | zero => rw [e] at hi; simp [pre] at hi; omega
    | succ k => exact ⟨k,rfl⟩
  have lo := Nat.find_min ex (show k < Nat.find ex by omega)
  rw [hk, rank_step] at hi
  refine ⟨k+1, by omega, by omega, ?_, ?_⟩
  · split at hi <;> first | assumption | omega
  · rw [rank_step]; by_cases heq : a (k+1) = y
    · rw [if_pos heq] at hi ⊢; omega
    · rw [if_neg heq] at hi; omega

private lemma first_odd {t : ℕ} (ht : 0 < t) (existsHit : ∃ i, a i = t) :
    ∃ i, i % 2 = 1 ∧ a i = t := by
  classical
  let i := Nat.find existsHit
  have eq : a i = t := Nat.find_spec existsHit
  refine ⟨i,?_,eq⟩
  have pi : i ≠ 0 := by intro h; rw [h, show a 0 = 0 by rfl] at eq; omega
  by_contra par
  have := (bounds (i-1) (by omega)).2
  have look := read_even (index := i-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at look
  exact Nat.find_min existsHit (show a (i-1) < i by omega) (look.symm.trans eq)

def H1 : Prop :=
  ∃ N : ℕ, ∀ s ≥ N, ∃ t : ℕ, s + 8 ≤ t ∧ (∀ i ≤ t, a i ≤ s) ∧
    ∀ S : Finset ℕ, (∀ m ∈ S, s < m ∧ a m ∈ pre s ∧
      ∃ u : ℕ, (pre u).count (a u) = 2*m ∧
        (∀ i < u, ∀ x, (pre i).count x < 2*m) ∧
        ∀ x, x ≠ a u → (pre u).count x < m) → 8*S.card ≤ t-s

def H2 : Prop :=
  ∀ N : ℕ, ∃ s ≥ N, ∃ t : ℕ, s + 8 ≤ t ∧ (∀ i ≤ t, a i ≤ s) ∧
    ∀ S : Finset ℕ, (∀ m ∈ S, s < m ∧ a m ∈ pre s ∧
      ∃ u : ℕ, (pre u).count (a u) = 2*m ∧
        (∀ i < u, ∀ x, (pre i).count x < 2*m) ∧
        ∃ i j : ℕ, i ≤ u ∧ j ≤ u ∧ i % 2 = 1 ∧ j % 2 = 1 ∧ i ≠ j ∧
          (pre i).count (a i) = m ∧ (pre j).count (a j) = m) → 8*S.card ≤ t-s



/-- Count the leaves by matching nonleaves to distinct children strictly beyond t. -/
theorem cut_leaves (h : ¬ OMA.R_oeis_a364969_R1_H2_R1.H1)
    {s t : ℕ} (ht : s + 8 ≤ t) (low : ∀ i ≤ t, a i ≤ s) :
    ∃ S : Finset ℕ, (t-s)/2 ≤ S.card ∧
      ∀ m ∈ S, s < m ∧ a m ∈ pre s ∧ ∀ i, a i ≠ m := by
  classical
  obtain ⟨L,hL⟩ := escape h s
  let V := (Finset.range L).filter (fun j => s < j ∧ a j ∈ pre s)
  have mem (j : ℕ) (gt : s < j) (inP : a j ∈ pre s) : j ∈ V := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,gt,inP⟩
    by_contra! bad
    have := hL j bad
    rw [OMA.R_oeis_a364969_R1_H2_R1.prefix_list] at inP
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp inP
    have := List.mem_range.mp hk
    have := (bounds (k+1) (by omega)).2
    omega
  have early : (t-s)/2 ≤ (V.filter (fun j => j ≤ t)).card := by
    let f := fun k : ℕ => 2 * (s/2+k+1)
    rw [← Finset.card_range ((t-s)/2)]
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      have := Finset.mem_range.mp hk
      have gt : s < f k := by unfold f; omega
      have le : f k ≤ t := by unfold f; omega
      have pe : 1 < f k := by unfold f; omega
      have eq := read_even (index := f k-1) (by omega) (by unfold f; omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ f k)] at eq
      refine Finset.mem_filter.mpr ⟨mem (f k) gt ?_,le⟩
      rw [eq]
      exact prefix_member (bounds _ (by omega : 0 < f k-1)).1 (low _ (by omega))
    · intro k _ l _ eq
      unfold f at eq
      omega
  let P := fun j : ℕ => ∃ i, a i = j
  have child (j : ℕ) (hj : j ∈ V.filter P) :
      ∃ k, k ∈ V.filter (fun l => ¬ l ≤ t) ∧ a (k-1) = j := by
    obtain ⟨vj,hitj⟩ := Finset.mem_filter.mp hj
    obtain ⟨_,gt,aj⟩ := Finset.mem_filter.mp vj
    obtain ⟨i,par,eq⟩ := first_odd (by omega : 0 < j) hitj
    have it : t < i := by
      by_contra! bad
      have := low i bad
      omega
    refine ⟨i+1,Finset.mem_filter.mpr ⟨mem _ (by omega) ?_,by omega⟩,by simpa using eq⟩
    rwa [read_even (by omega) (by omega),eq]
  choose! g hg using child
  have later : (V.filter P).card ≤ (V.filter (fun l => ¬ l ≤ t)).card := by
    apply Finset.card_le_card_of_injOn g (fun j hj => (hg j hj).1)
    intro i hi j hj eq
    exact (hg i hi).2.symm.trans (by rw [eq,(hg j hj).2])
  have split₁ := Finset.card_filter_add_card_filter_not (s := V) P
  have split₂ := Finset.card_filter_add_card_filter_not (s := V) (fun j => j ≤ t)
  refine ⟨V.filter (fun j => ¬ P j),by omega,?_⟩
  intro m hm
  obtain ⟨vm,miss⟩ := Finset.mem_filter.mp hm
  obtain ⟨_,gt,am⟩ := Finset.mem_filter.mp vm
  exact ⟨gt,am,fun i eq => miss ⟨i,eq⟩⟩

private theorem cutoff (h : ¬ OMA.R_oeis_a364969_R1_H2_R1.H1) {m : ℕ} (p : 0 < m) :
    ∃ u, (pre u).count (a u) = 2*m ∧ ∀ i < u, ∀ x, (pre i).count x < 2*m := by
  classical
  obtain ⟨L,hL⟩ := escape h (2*m)
  have big := hL (2*L+3) (by omega)
  rw [odd_rank (index := 2*L+2) (by omega) (by omega)] at big
  have ex : ∃ t, ∃ x, 2*m ≤ (pre t).count x := ⟨_,_,big.le⟩
  let u := Nat.find ex
  have b (i : ℕ) (hi : i < u) (x : ℕ) : (pre i).count x < 2*m :=
    lt_of_not_ge (fun bad => Nat.find_min ex hi ⟨x,bad⟩)
  obtain ⟨x,hi⟩ : ∃ x, 2*m ≤ (pre u).count x := Nat.find_spec ex
  have sz := List.count_le_length (a := x) (l := pre u)
  rw [prefix_size] at sz
  have lo := b (u-1) (by omega) x
  have eq := rank_step (u-1) x
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at eq
  have ax : a u = x := by split at eq <;> first | assumption | omega
  rw [if_pos ax] at eq
  exact ⟨u,by rw [ax]; omega,b⟩

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R1.H1 := by
  classical
  rintro ⟨N,h₁⟩ h₂
  by_contra h
  obtain ⟨s,hs,v,hv,lv,b₂⟩ := h₂ N
  obtain ⟨u,hu,lu,b₁⟩ := h₁ s hs
  have low (i : ℕ) (hi : i ≤ max u v) : a i ≤ s := by
    rcases le_max_iff.mp hi with h'|h'
    · exact lu i h'
    · exact lv i h'
  obtain ⟨S,sz,leaf⟩ := cut_leaves h (show s+8 ≤ max u v by omega) low
  let P := fun m : ℕ => ∃ t : ℕ, (pre t).count (a t) = 2*m ∧
    (∀ i < t, ∀ x, (pre i).count x < 2*m) ∧ ∀ x, x ≠ a t → (pre t).count x < m
  have one : 8*(S.filter P).card ≤ u-s := by
    apply b₁
    intro m hm
    obtain ⟨mem,hp⟩ := Finset.mem_filter.mp hm
    exact ⟨(leaf m mem).1,(leaf m mem).2.1,hp⟩
  have two : 8*(S.filter (fun m => ¬ P m)).card ≤ v-s := by
    apply b₂
    intro m hm
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hm
    obtain ⟨gt,am,miss⟩ := leaf m mem
    obtain ⟨t,ct,bt⟩ := cutoff h (by omega : 0 < m)
    have other : ∃ x, x ≠ a t ∧ m ≤ (pre t).count x := by
      by_contra! none
      exact bad ⟨t,ct,bt,none⟩
    obtain ⟨x,ne,hx⟩ := other
    have odd (y : ℕ) (hy : m ≤ (pre t).count y) :
        ∃ i, i ≤ t ∧ i % 2 = 1 ∧ a i = y ∧ (pre i).count (a i) = m := by
      obtain ⟨i,pi,le,eq,r⟩ := hit (by omega : 0 < m) hy
      refine ⟨i,le,?_,eq,by rwa [eq]⟩
      by_contra par
      exact miss (i+1) (by rw [odd_rank pi (by omega),eq,r])
    obtain ⟨i,li,oi,ai,ri⟩ := odd x hx
    obtain ⟨j,lj,oj,aj,rj⟩ := odd (a t) (by omega)
    exact ⟨gt,am,t,ct,bt,i,j,li,lj,oi,oj,fun eq => ne (ai.symm.trans ((congrArg a eq).trans aj)),ri,rj⟩
  have := Finset.card_filter_add_card_filter_not (s := S) P
  omega
end OMA.R_oeis_a364969_R1_H2_R1_H1_R3

import OMAReductions.R_oeis_a268084_R1_H2_R1

/-!
# Missing displacements in binary words realizing few square types

Credit: @LRC07. The mixed-pair lemma is adapted from @billylubanski's
note #2416630. The one-way sign observation is from @jaykobdetar's
note #2392189. The proof below develops the cost and the odd switch.

A shortest nonalternating mixed obstruction at length 4k+3 has exactly
the same catalogue of half-counts on every window of length 4k-1. For
each letter we prove that it occurs at least six times and that some
positive half-count a ≤ k is missing. The least missing count has a
quadratic cost in the number of occurrences of the opposite letter.
In particular, half_count_projection gives an unconditional bound for
arbitrary binary words. Another obstruction excludes all profiles in
which every gap value is confined to a single run. More generally,
one run per value can together cover at most 2k+2 columns.

Now use the majority letter as horizontal coordinate. Write h(i) for
the least ordinate of the prefix path at column i, including a final
sentinel h(r+1). Each column spans [h(i),h(i+1)]. A missing displacement
a forces strict separation of endpoint sums from twice the middle column,
with at most one exception. In the absence of an exception the sign is
constant, hence positive up to reversal. H1 is a numerical lower bound
for unions of integer intervals in this separated case. H2 concerns the
only possible switch, an odd singleton. In H2 all the constraints from
the minimal obstruction are retained. Neither case is asserted solved.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1_H2_R1

open OMA.S_oeis_a268084

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H2.R1.H1.lean (via LTS Wiki)
-- Adapted from the proof of the sibling hypothesis. The bound is weakened to ≤ k.
theorem squareSet_finite (w : List Bool) : (abSq w).Finite := by
  apply (w.sublists.toFinset.finite_toSet).subset
  intro u hu
  simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hu.1.sublist

theorem types_finite (w : List Bool) : ((((↑) : List Bool → Multiset Bool) '' abSq w)).Finite :=
  (squareSet_finite w).image _

theorem replicate_square_mem {w : List Bool} (a : Bool) {r i : ℕ}
    (hw : List.replicate r a <:+: w) (hpos : 0 < i) (hi : 2 * i ≤ r) :
    Multiset.replicate (2*i) a ∈ (((↑) : List Bool → Multiset Bool) '' abSq w) := by
  let s := List.replicate (2*i) a
  have hsub : s <:+: List.replicate r a := by
    refine ⟨[],List.replicate (r-2*i) a,?_⟩
    simp [s, Nat.add_sub_of_le hi]
  refine ⟨s,⟨hsub.trans hw, i, hpos, by simp [s], ?_⟩,rfl⟩
  have hr : 2*i-i=i := by omega
  simp [s,List.take_replicate,List.drop_replicate,hr,show min i (2*i) = i by omega]

/-- Opposite constant runs force disjoint families of abelian-square types. -/
theorem two_pure_runs {w : List Bool} (a : Bool) {r s : ℕ}
    (hr : List.replicate r a <:+: w) (hs : List.replicate s (!a) <:+: w) :
    r/2 + s/2 ≤ numNonequiv w := by
  classical
  let t (i : ℕ) := if i < r/2 then Multiset.replicate (2*(i+1)) a
    else Multiset.replicate (2*(i-r/2+1)) (!a)
  let I := Finset.range (r/2+s/2)
  have ing (i : ℕ) (hi : i∈I) : t i ∈ (((↑) : List Bool → Multiset Bool) '' abSq w) := by
    have hu : i < r/2+s/2 := Finset.mem_range.mp hi
    by_cases hh : i < r/2
    · simp only [t, if_pos hh]
      exact replicate_square_mem (i:=i+1) a hr (by omega) (by omega)
    · simp only [t, if_neg hh]
      exact replicate_square_mem (i:=i-r/2+1) (!a) hs (by omega) (by omega)
  have hinj : Set.InjOn t (I : Set ℕ) := by
    intro i _ j _ he
    have hv := congrArg (Multiset.count a) he
    have hc := congrArg Multiset.card he
    have hna : (!a) ≠ a := by cases a <;> decide
    by_cases hi : i < r/2 <;> by_cases hj : j < r/2 <;>
      simp only [t,hi,hj,if_true,if_false,Multiset.count_replicate,
        if_neg hna,Multiset.card_replicate] at hv hc <;> omega
  have hind : ((I.image t : Finset _) : Set _) ⊆ (((↑) : List Bool → Multiset Bool) '' abSq w) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ing i hi
  have bound := Set.ncard_le_ncard hind (types_finite w)
  rwa [Set.ncard_coe_finset, Finset.card_image_iff.mpr hinj, Finset.card_range] at bound

set_option maxHeartbeats 2500000 in
theorem no_mixed {k₀ : ℕ} {w₀ : List Bool} (hlen₀ : w₀.length=4*k₀+3)
    (hc₀ : numNonequiv w₀ ≤ k₀) (hu₀ : ¬∃ u ∈ abSq w₀, false ∈ u ∧ true ∈ u) :
    ∃ a : Bool, w₀=List.replicate (2*k₀+1) a ++ [!a] ++ List.replicate (2*k₀+1) a := by
  let R (a : Bool) (n : ℕ) := List.replicate n a
  let four (a : Bool) (x y z t : ℕ) :=
    R a x ++ R (!a) y ++ R a z ++ R (!a) t

  have trim {a : Bool} {x y z t p q : ℕ} (hx : p≤x) (ht : q≤t) :
      four a p y z q <:+: four a x y z t := by
    refine ⟨R a (x-p), R (!a) (t-q), ?_⟩
    have ha : R a (x-p) ++ R a p = R a x := by rw [← List.replicate_add]; congr 1; omega
    have hb : R (!a) q ++ R (!a) (t-q) = R (!a) t := by rw [← List.replicate_add]; congr 1; omega
    simpa only [four,List.append_assoc] using
      congrArg₂ (fun left right => left ++ R (!a) y ++ R a z ++ right) ha hb

  have joined {s v : List Bool} (hp : 0<s.length) (hperm : s.Perm v) :
      IsAbSq (s++v) := by
    refine ⟨s.length,hp,?_,?_⟩
    · simp only [List.length_append]; have := hperm.length_eq; omega
    · simpa using hperm

  have at_right (a : Bool) {y z : ℕ} (hy : 0<y) (hz : 0<z) :
      IsAbSq (four a (z%2) y z y) := by
    let e := z%2
    let h := z/2
    let b := !a
    let s := R a e ++ R b y ++ R a h
    let v := R a (e+h) ++ R b y
    have sz : z = h+(e+h) := by dsimp [e,h]; omega
    have rep : R a z = R a h ++ R a (e+h) := by
      change List.replicate z a = List.replicate h a ++ List.replicate (e+h) a
      rw [←List.replicate_add,sz]
    have split : four a e y z y = s ++ v := by
      dsimp only [four]
      rw [rep]
      simp only [s,v,b,List.append_assoc]
    rw [show z%2=e by rfl,split]
    apply joined
    · simp [s,R]; omega
    · apply List.perm_iff_count.mpr
      intro c
      simp only [s,v,R,List.count_append,List.count_replicate]
      split_ifs <;> omega

  have at_left (a : Bool) {y z : ℕ} (hy : 0<y) (hz : 0<z) :
      IsAbSq (four a z y z (y%2)) := by
    let e := y%2
    let h := y/2
    let b := !a
    let s := R a z ++ R b (h+e)
    let v := R b h ++ R a z ++ R b e
    have sy : y = (h+e)+h := by dsimp [e,h]; omega
    have rep : R (!a) y = R (!a) (h+e) ++ R (!a) h := by
      change List.replicate y (!a) = List.replicate (h+e) (!a) ++ List.replicate h (!a)
      rw [←List.replicate_add,sy]
    have split : four a z y z e = s ++ v := by
      dsimp only [four]
      rw [rep]
      simp only [s,v,b,List.append_assoc]
    rw [show y%2=e by rfl,split]
    apply joined
    · simp [s,R]; omega
    · apply List.perm_iff_count.mpr
      intro c
      simp only [s,v,R,List.count_append,List.count_replicate]
      split_ifs <;> omega

  have both (a : Bool) {x y z t : ℕ} (hy : 0<y) (hz : 0<z) :
      false ∈ four a x y z t ∧ true ∈ four a x y z t := by
    have a_mem : a ∈ R a z := List.mem_replicate.mpr ⟨by omega,rfl⟩
    have b_mem : (!a) ∈ R (!a) y := List.mem_replicate.mpr ⟨by omega,rfl⟩
    cases a <;> simp_all [four,List.mem_append, Bool.not_true, Bool.not_false]

  have inequalities {w : List Bool}
      (hu : ¬ ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u)
      {a : Bool} {x y z t : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t)
      (hf : four a x y z t <:+: w) : x<z ∧ t<y := by
    constructor
    · by_contra! bad
      exact hu ⟨_,⟨(trim bad (by omega : y%2≤t)).trans hf,at_left a hy hz⟩,both a hy hz⟩
    · by_contra! bad
      exact hu ⟨_,⟨(trim (by omega : z%2≤x) bad).trans hf,at_right a hy hz⟩,both a hy hz⟩

  have split_run (a : Bool) (u : List Bool) :
      ∃ x v, 0<x ∧ a::u = R a x ++ v ∧ (v=[] ∨ ∃ s, v=(!a)::s) := by
    induction u with
    | nil => exact ⟨1,[],by decide,by simp [R],Or.inl rfl⟩
    | cons b u ih =>
      by_cases h : b=a
      · subst b
        obtain ⟨x,v,hx,hv,ht⟩ := ih
        exact ⟨x+1,v,by omega,by simpa [R,List.replicate_succ] using congrArg (List.cons a) hv,ht⟩
      · have hb : b = !a := by cases a <;> cases b <;> simp_all
        exact ⟨1,b::u,by decide,by simp [R],Or.inr ⟨u,by rw [hb]⟩⟩

  have from_three {w : List Bool} {k : ℕ} (hlen : w.length = 4*k+3)
      (hc : numNonequiv w ≤ k) (a : Bool) (x y z : ℕ)
      (eqw : w=R a x ++ R (!a) y ++ R a z) :
      ∃ a : Bool, w=R a (2*k+1) ++ [!a] ++ R a (2*k+1) := by
    have ha : R a x <:+: w := ⟨[],R (!a) y++R a z,by simp [eqw,List.append_assoc]⟩
    have hb : R (!a) y <:+: w := ⟨R a x,R a z,by simp [eqw]⟩
    have hd : R a z <:+: w := ⟨R a x++R (!a) y,[],by simp [eqw]⟩
    have h1 := two_pure_runs a ha hb
    have h2 := two_pure_runs a hd hb
    have len : w.length=x+y+z := by simp [eqw,R,Nat.add_assoc]
    have yh : y=1 := by omega
    have xh : x=2*k+1 := by omega
    have zh : z=2*k+1 := by omega
    exact ⟨a,by simpa [xh,yh,zh,R] using eqw⟩

  have centered_of_all_unary {k : ℕ} {w : List Bool} (hlen : w.length=4*k+3)
      (hc : numNonequiv w ≤ k) (hu : ¬∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) :
      ∃ a : Bool, w=List.replicate (2*k+1) a ++ [!a] ++ List.replicate (2*k+1) a := by
    obtain ⟨a,u,hw⟩ : ∃ a u,w=a::u := by cases w with
      | nil => simp at hlen
      | cons a u => exact ⟨a,u,rfl⟩
    obtain ⟨x,v,hx,e1,t1⟩ := split_run a u
    rcases t1 with nil1|⟨u2,e2⟩
    · apply from_three hlen hc a x 0 0
      simp [hw,e1,nil1,R]
    obtain ⟨y,v2,hy,e3,t2⟩ := split_run (!a) u2
    rcases t2 with nil2|⟨u3,e4⟩
    · apply from_three hlen hc a x y 0
      simp [hw,e1,e2,e3,nil2,R]
    simp only [Bool.not_not] at e4
    obtain ⟨z,v3,hz,e5,t3⟩ := split_run a u3
    rcases t3 with nil3|⟨u4,e6⟩
    · apply from_three hlen hc a x y z
      simp [hw,e1,e2,e3,e4,e5,nil3,List.append_assoc]
    obtain ⟨t,v4,ht,e7,t4⟩ := split_run (!a) u4
    have ew : w=four a x y z t ++ v4 := by
      simp [hw,e1,e2,e3,e4,e5,e6,e7,four,List.append_assoc]
    have hf : four a x y z t <:+: w := ⟨[],v4,by simp [ew]⟩
    obtain ⟨hxz,hty⟩ := inequalities hu hx hy hz ht hf
    rcases t4 with nil4|⟨u5,e8⟩
    · have es : w=four a x y z t := by simpa [nil4] using ew
      have hr : R a z <:+: w := ⟨R a x++R (!a) y,R (!a) t,by simp [es,four]⟩
      have hs : R (!a) y <:+: w := ⟨R a x,R a z++R (!a) t,by simp [es,four,List.append_assoc]⟩
      have hh := two_pure_runs a hr hs
      have len : w.length=x+y+z+t := by simp [es,four,R,Nat.add_assoc]
      omega
    simp only [Bool.not_not] at e8
    obtain ⟨p,v5,hp,e9,_⟩ := split_run a u5
    have hs : four (!a) y z t p <:+: w := by
      refine ⟨R a x,v5,?_⟩
      simp [ew,four,e8,e9,List.append_assoc]
    have hb := (inequalities hu hy hz ht hp hs).1
    omega
  exact centered_of_all_unary hlen₀ hc₀ hu₀

theorem join_sq {s v : List Bool} (hp : 0<s.length) (hperm : s.Perm v) :
    IsAbSq (s++v) := by
  refine ⟨s.length,hp,?_,?_⟩
  · simp only [List.length_append]; have := hperm.length_eq; omega
  · simpa using hperm

theorem square_reverse {u w : List Bool} (h : u ∈ abSq w) :
    u.reverse ∈ abSq w.reverse := by
  obtain ⟨hi,l,hp,hl,he⟩ := h
  refine ⟨hi.reverse,?_⟩
  have e : u.reverse = (u.drop l).reverse ++ (u.take l).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [e]
  apply join_sq
  · simp; omega
  exact (List.reverse_perm _).trans (he.symm.trans (List.reverse_perm _).symm)

theorem count_reversal (w : List Bool) : numNonequiv w.reverse = numNonequiv w := by
  let T := fun (w : List Bool) => ((↑) : List Bool → Multiset Bool) '' abSq w
  have h (v : List Bool) : T v ⊆ T v.reverse := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,square_reverse hu,Multiset.coe_eq_coe.mpr (List.reverse_perm _)⟩
  exact congrArg Set.ncard (Set.Subset.antisymm (show T w.reverse ⊆ T w by simpa using h w.reverse) (h w))

theorem enough_lengths {w : List Bool} {k : ℕ} (d : ℕ → ℕ)
    (inj : ∀ i j, i≤k → j≤k → d i = d j → i=j)
    (hit : ∀ i≤k, ∃ v ∈ abSq w, v.length = d i) :
    k < numNonequiv w := by
  let A := ((↑) : List Bool → Multiset Bool) '' abSq w
  have hf : A.Finite := types_finite w
  let I := Finset.range (k+1)
  have hm : ∀ i ∈ (I : Set ℕ), d i ∈ Multiset.card '' A := by
    intro i hi
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨v,hv,he⟩ := hit i hi'
    exact ⟨(v : Multiset Bool),⟨v,hv,rfl⟩,he⟩
  have hinj : Set.InjOn d (I : Set ℕ) := by
    intro i hi j hj he
    exact inj i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he
  have hc := (Set.ncard_le_ncard_of_injOn d hm hinj (hf.image _)).trans
    (Set.ncard_image_le hf)
  rw [Set.ncard_coe_finset, Finset.card_range] at hc
  exact hc

theorem no_long_run {w : List Bool} {k : ℕ} (hw : numNonequiv w ≤ k)
    (hm : ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u)
    {a : Bool} {r : ℕ} (hr : List.replicate r a <:+: w) : r < 2*k := by
  by_contra! hl
  let f := fun i : ℕ => Multiset.replicate (2*(i+1)) a
  let I := Finset.range k
  let T := ((↑) : List Bool → Multiset Bool) '' abSq w
  have incl : f '' (I : Set ℕ) ⊆ T := by
    rintro _ ⟨i,hi,rfl⟩
    have hi' : i < k := Finset.mem_range.mp hi
    exact replicate_square_mem a hr (by omega) (by omega)
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i _ j _ he
    have h := congrArg Multiset.card he
    simp only [f,Multiset.card_replicate] at h
    omega
  have card : T.ncard ≤ (f '' (I : Set ℕ)).ncard := by
    rw [(Set.ncard_image_iff I.finite_toSet).mpr inj,Set.ncard_coe_finset,Finset.card_range]
    exact hw
  have he := Set.eq_of_subset_of_ncard_le incl card (types_finite w)
  obtain ⟨u,hu,h0,h1⟩ := hm
  obtain ⟨i,_,hi⟩ := (he.symm.subset (show (u : Multiset Bool) ∈ T from ⟨u,hu,rfl⟩))
  have eu : u = List.replicate (2*(i+1)) a :=
    List.perm_replicate.mp (Multiset.coe_eq_coe.mp hi.symm)
  rw [eu] at h0 h1
  have e0 := (List.mem_replicate.mp h0).2
  have e1 := (List.mem_replicate.mp h1).2
  cases a <;> contradiction

theorem double_or_alt {w : List Bool} {j : ℕ} (h : w.length = 2*j+1) :
    (∃ a : Bool, [a,a] <:+: w) ∨ (∃ a : Bool, w=(List.replicate j [a,!a]).flatten ++ [a]) := by
  induction j generalizing w with
  | zero =>
    cases w with
    | nil => simp at h
    | cons x xs =>
      have : xs=[] := by simpa using h
      exact Or.inr ⟨x,by simp [this]⟩
  | succ j ih =>
    obtain ⟨a,b,u,e⟩ : ∃ a b u, w=a::b::u := by
      match w with
      | [] => simp at h
      | [_] => simp at h
      | a::b::u => exact ⟨_,_,_,rfl⟩
    subst w
    simp only [List.length_cons] at h
    have hu : u <:+: a::b::u := ⟨[a,b],[],by simp⟩
    by_cases hab : b=a
    · subst b; exact Or.inl ⟨a,[],u,rfl⟩
    rcases ih (w:=u) (by omega) with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact Or.inl ⟨x,hx.trans hu⟩
    by_cases hbx : b=x
    · have hc : ∃ v, u=x::v := by
        rw [hx]
        cases j <;> simp [List.replicate_succ]
      obtain ⟨v,hv⟩ := hc
      exact Or.inl ⟨b,[a],v,by simp [hv,hbx]⟩
    have h1 : x=a := by cases a <;> cases b <;> cases x <;> simp_all
    have h2 : b=(!a) := by cases a <;> cases b <;> simp_all
    exact Or.inr ⟨a,by simp [hx,h1,h2,List.replicate_succ]⟩

theorem alt_add (a : Bool) (i j : ℕ) :
    (List.replicate (i+j) [a,!a]).flatten =
    (List.replicate i [a,!a]).flatten ++ (List.replicate j [a,!a]).flatten := by
  simp only [List.replicate_add,List.flatten_append]

theorem alt_len (a : Bool) (i : ℕ) :
    (List.replicate i [a,!a]).flatten.length = 2*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.length_append,List.length_cons,
      List.length_nil,ih]
    omega

theorem alt_sym (a : Bool) (i : ℕ) :
    ((List.replicate i [a,!a]).flatten ++ [a]).reverse =
      (List.replicate i [a,!a]).flatten ++ [a] := by
  induction i with
  | zero => simp
  | succ i ih =>
    let v := (List.replicate i [a,!a]).flatten ++ [a]
    have hR : (List.replicate (i+1) [a,!a]).flatten ++ [a] = v ++ [!a,a] := by
      rw [alt_add]
      simp [v]
    have hL : (List.replicate (i+1) [a,!a]).flatten ++ [a] = [a,!a] ++ v := by
      simp [v,List.replicate_succ]
    rw [hR, List.reverse_append, show v.reverse=v from ih, ← hR, hL]
    rfl

-- uses note #2416630
-- @billylubanski, adapted to reuse enough_lengths.
private lemma block_perm (bs : List (List Bool))
    (h : ∀ b ∈ bs, b.Perm [false,true]) :
    bs.flatten.Perm (List.replicate bs.length [false,true]).flatten ∧
      bs.flatten.length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    obtain ⟨hp,hl⟩ := ih (fun c hc => h c (by simp [hc]))
    rw [List.length_cons,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact ⟨hb.append hp,by rw [List.length_append,hb.length_eq,hl];simp;omega⟩

theorem strict_of_pairs (k : ℕ) (w : List Bool) (bs : List (List Bool))
    (hl : 2*k ≤ bs.length) (hb : ∀ b ∈ bs, b.Perm [false,true])
    (hw : bs.flatten <:+: w) (a : Bool) (hd : [a,a] <:+: w) :
    k < numNonequiv w := by
  let L (j : ℕ) := if j=0 then 2 else 4*j
  apply enough_lengths L
  · intro i j _ _ he
    dsimp [L] at he
    split_ifs at he <;> omega
  intro j hj
  by_cases hz : j=0
  · exact ⟨[a,a],⟨hd,1,by decide,rfl,List.Perm.refl _⟩,by simp [L,hz]⟩
  have hle : 2*j ≤ bs.length := by omega
  let X := bs.take j
  let Y := (bs.drop j).take j
  have hx : X.length = j := by simp [X, Nat.min_eq_left (by omega : j ≤ bs.length)]
  have hy : Y.length = j := by simp [Y, Nat.min_eq_left (by omega : j ≤ bs.length-j)]
  have Xp := block_perm X (fun b h => hb b (List.mem_of_mem_take h))
  have Yp := block_perm Y (fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  rw [hx] at Xp
  rw [hy] at Yp
  let u := X.flatten ++ Y.flatten
  have hi : u <:+: bs.flatten := by
    refine ⟨[],((bs.drop j).drop j).flatten,?_⟩
    have ht : X ++ (Y ++ (bs.drop j).drop j) = bs := by simp [X,Y]
    simpa [u,List.flatten_append,List.append_assoc] using congrArg List.flatten ht
  have hu : u.length = 4*j := by
    simp only [u,List.length_append,Xp.2,Yp.2];omega
  refine ⟨u,⟨hi.trans hw,2*j,by omega,by omega,?_⟩,by simp [L,hz,hu]⟩
  rw [← Xp.2]
  simpa [u] using Xp.1.trans Yp.1.symm

theorem double_square (x : List Bool) (h : 0 < x.length) : IsAbSq (x ++ x) :=
  join_sq h (.refl x)

theorem pair_square (a : Bool) : IsAbSq [a,a] :=
  double_square [a] (by simp)

theorem alt_right {k : ℕ} {w : List Bool} (hk : 2 ≤ k)
    (hcnt : numNonequiv w ≤ k) (hd : ∃ b : Bool, [b,b] <:+: w)
    (a c : Bool) (hw : (List.replicate (2*k-1) [a,!a]).flatten ++ [a] ++ [c] <:+: w) :
    False := by
  let B := fun (i : ℕ) => (List.replicate i [a,!a]).flatten
  have hB (i j : ℕ) : B (i+j) = B i ++ B j := alt_add a i j
  by_cases hc : c=a
  · subst c
    apply Nat.not_lt_of_ge hcnt
    apply enough_lengths (fun i => if i=0 then 2 else if i=1 then 6 else 4*(i-1))
    · intro i j _ _ he
      split_ifs at he <;> omega
    intro i hi
    by_cases h0 : i=0
    · exact ⟨[a,a],⟨List.IsInfix.trans (show [a,a] <:+: B (2*k-1) ++ [a] ++ [a] from
        ⟨B (2*k-1),[],by simp⟩) hw,pair_square a⟩,by simp [h0]⟩
    by_cases h1 : i=1
    · let u := [a,!a,a]
      let v := [!a,a,a]
      have hv : u ++ v <:+: B (2*k-1) ++ [a] ++ [a] := by
        refine ⟨B (2*k-3),[],?_⟩
        rw [show 2*k-1=2*k-3+2 by omega, hB]
        simp only [List.append_assoc, List.append_nil]
        rfl
      exact ⟨u++v,⟨hv.trans hw,join_sq (by simp [u]) (List.Perm.swap (!a) a [a])⟩,
        by simp [h1,u,v]⟩
    let j := i-1
    have pos : 0<(B j).length := by rw [show (B j).length=2*j from alt_len a j]; dsimp [j]; omega
    have hv : B j ++ B j <:+: B (2*k-1) ++ [a] ++ [a] := by
      refine ⟨[],B (2*k-1-(j+j)) ++ [a] ++ [a],?_⟩
      rw [List.nil_append,← hB,← List.append_assoc,← List.append_assoc,← hB,
        Nat.add_sub_of_le (show j+j ≤ 2*k-1 by dsimp [j]; omega)]
    exact ⟨_,⟨hv.trans hw,double_square _ pos⟩,by
      simp only [h0,h1,if_false,List.length_append,show (B j).length=2*j from alt_len a j]
      dsimp [j]; omega⟩
  · have e : c=(!a) := by cases a <;> cases c <;> simp_all
    obtain ⟨b,hb⟩ := hd
    have ht : (List.replicate (2*k) [a,!a]).flatten <:+: w := by
      change B (2*k) <:+: w
      rw [show 2*k=2*k-1+1 by omega,hB]
      simpa [B,e,List.append_assoc] using hw
    have hp : ∀ v ∈ List.replicate (2*k) [a,!a], v.Perm [false,true] := by
      intro v hv
      rw [(List.mem_replicate.mp hv).2]
      cases a
      · exact .refl _
      · exact .swap _ _ _
    exact Nat.not_lt_of_ge hcnt (strict_of_pairs k w _ (by simp) hp ht b hb)

theorem centered_right {k : ℕ} {w : List Bool} (hk : 2 ≤ k)
    (hcnt : numNonequiv w ≤ k) (hm : ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u)
    (a c : Bool) (hw : List.replicate (2*k-1) a ++ [!a] ++ List.replicate (2*k-1) a ++ [c] <:+: w) :
    False := by
  let R := fun (i : ℕ) => List.replicate i a
  have hR (i j : ℕ) : R (i+j)=R i ++ R j := List.replicate_add i j a
  let m := 2*k-1
  have hm' : 3 ≤ m := by dsimp [m]; omega
  by_cases hc : c=a
  · subst c
    have hr : R (m+1) <:+: R m ++ [!a] ++ R m ++ [a] := by
      refine ⟨R m ++ [!a],[],?_⟩
      rw [hR]; simp [R]
    have := no_long_run hcnt hm (hr.trans hw)
    dsimp [m] at this
    omega
  have ec : c=(!a) := by cases a <;> cases c <;> simp_all
  subst c
  let v := R m ++ [!a]
  have hv : v ++ v <:+: w := by simpa [v,R,m,List.append_assoc] using hw
  apply Nat.not_lt_of_ge hcnt
  apply enough_lengths (fun i => if i=0 then 4*k else if i=1 then 4*k-2 else 2*(i-1))
  · intro i j hi hj he
    split_ifs at he <;> omega
  intro i hi
  by_cases h0 : i=0
  · exact ⟨v++v,⟨hv,double_square _ (by simp [v])⟩,by simp [v,R,m,h0]; omega⟩
  by_cases h1 : i=1
  · let x := R (m-2) ++ [!a] ++ [a]
    let y := R (m-2) ++ [a] ++ [!a]
    have e1 : R 2 ++ R (m-2) = R m := by rw [← hR]; congr 1; omega
    have e2 : [a] ++ R (m-2) ++ [a] = R m := by
      change R 1 ++ R (m-2) ++ R 1 = R m
      rw [← hR,← hR]; congr 1; omega
    have hj : x ++ y <:+: v ++ v := by
      refine ⟨R 2,[],?_⟩
      calc
        _ = (R 2 ++ R (m-2)) ++ [!a] ++ ([a] ++ R (m-2) ++ [a]) ++ [!a] := by
              simp only [x,y,List.append_nil,List.append_assoc]
        _ = v ++ v := by rw [e1,e2]; simp [v,List.append_assoc]
    have hxy : x.Perm y := by
      simp only [x,y,List.append_assoc,List.singleton_append]
      exact List.Perm.append_left _ (.swap _ _ _)
    exact ⟨x++y,⟨hj.trans hv,join_sq (by simp [x]) hxy⟩,by simp [x,y,R,m,h1]; omega⟩
  let j := i-1
  have hr : R j ++ R j <:+: v ++ v := by
    refine ⟨[], R (m-(j+j)) ++ [!a] ++ v,?_⟩
    calc
      _ = ((R j ++ R j) ++ R (m-(j+j))) ++ [!a] ++ v := by
        simp only [List.nil_append,List.append_assoc]
      _ = v ++ v := by
        rw [← hR,← hR,Nat.add_sub_of_le (show j+j ≤ m by dsimp [j,m]; omega)]
  exact ⟨_,⟨hr.trans hv,double_square _ (by simp [R,j]; omega)⟩,by simp [R,j,h0,h1]; omega⟩

theorem excludes_both_sides {k : ℕ} {w u : List Bool}
    (hl : u.length < w.length) (hs : u.reverse=u) (hw : u <:+: w)
    (hcnt : numNonequiv w ≤ k)
    (hm : ∃ v ∈ abSq w, false ∈ v ∧ true ∈ v)
    (hd : ∃ a : Bool, [a,a] <:+: w)
    (hx : ∀ v : List Bool, numNonequiv v ≤ k →
      (∃ t ∈ abSq v, false ∈ t ∧ true ∈ t) →
      (∃ a : Bool, [a,a] <:+: v) → ∀ c : Bool, u ++ [c] <:+: v → False) :
    False := by
  obtain ⟨x,y,e⟩ := hw
  cases y with
  | cons b y =>
    exact hx w hcnt hm hd b ⟨x,y,by simpa [List.append_assoc] using e⟩
  | nil =>
    rw [List.append_nil] at e
    have hn : x ≠ [] := by
      intro hn
      simp [hn] at e
      rw [e] at hl
      omega
    have hr : u ++ x.reverse = w.reverse := by
      simpa [hs] using congrArg List.reverse e
    have ne : x.reverse ≠ [] := by simpa using hn
    obtain ⟨b,y,he⟩ : ∃ b y, x.reverse = b::y := by
      cases h : x.reverse with
      | nil => contradiction
      | cons b y => exact ⟨_,_,rfl⟩
    rw [he] at hr
    apply hx w.reverse (by rwa [count_reversal]) _ _ b
    · exact ⟨[],y,by simpa using hr⟩
    · obtain ⟨v,hv,h0,h1⟩ := hm
      exact ⟨_,square_reverse hv,List.mem_reverse.mpr h0,List.mem_reverse.mpr h1⟩
    · obtain ⟨a,ha⟩ := hd
      exact ⟨a,by simpa using ha.reverse⟩

theorem stable_trim {k : ℕ} {w : List Bool} (hk : 2 ≤ k)
    (hl : w.length = 4*k+3) (hc : numNonequiv w ≤ k)
    (hm : ∃ v ∈ abSq w, false ∈ v ∧ true ∈ v)
    (hd : ∃ b : Bool, [b,b] <:+: w)
    (ih : ∀ u : List Bool, u.length=4*(k-1)+3 → numNonequiv u ≤ k-1 →
      (∃ t ∈ abSq u, false ∈ t ∧ true ∈ t) →
      ∃ a : Bool, u=(List.replicate (2*(k-1)+1) [a,!a]).flatten ++ [a])
    (v : List Bool) (hv : v <:+: w) (hvlen : 4*k-1=v.length) :
    (((↑) : List Bool → Multiset Bool) '' abSq v) =
      (((↑) : List Bool → Multiset Bool) '' abSq w) ∧ numNonequiv w=k := by
  have hsize : v.length=4*(k-1)+3 := by omega
  have hvlt : v.length < w.length := by omega
  have lo : k ≤ numNonequiv v := by
    by_contra! h
    have bound : numNonequiv v ≤ k-1 := by omega
    by_cases mixed : ∃ t ∈ abSq v, false ∈ t ∧ true ∈ t
    · obtain ⟨a,ne⟩ := ih v hsize bound mixed
      rw [show 2*(k-1)+1=2*k-1 by omega] at ne
      subst v
      exact excludes_both_sides hvlt (alt_sym a _) hv hc hm hd
        (fun _ hn _ hy c hh => alt_right hk hn hy a c hh)
    · obtain ⟨a,ne⟩ := no_mixed hsize bound mixed
      rw [show 2*(k-1)+1=2*k-1 by omega] at ne
      subst v
      exact excludes_both_sides hvlt (by simp [List.append_assoc]) hv hc hm hd
        (fun _ hn hy _ c hh => centered_right hk hn hy a c hh)
  have sub : (((↑) : List Bool → Multiset Bool) '' abSq v) ⊆
      (((↑) : List Bool → Multiset Bool) '' abSq w) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,⟨hu.1.trans hv,hu.2⟩,rfl⟩
  have hmono : numNonequiv v ≤ numNonequiv w := Set.ncard_le_ncard sub (types_finite w)
  exact ⟨Set.eq_of_subset_of_ncard_le sub (hc.trans lo) (types_finite w), by omega⟩

theorem small_mixed {k : ℕ} {w : List Bool} (hc : numNonequiv w ≤ k)
    (hm : ∃ v ∈ abSq w, false ∈ v ∧ true ∈ v)
    (hd : ∃ b : Bool, [b,b] <:+: w) : 2 ≤ k := by
  obtain ⟨a,ha⟩ := hd
  have := no_long_run hc hm (a:=a) (r:=2) ha
  omega

theorem stable_windows {k : ℕ} {w : List Bool} (hk : 2 ≤ k) (hl : w.length = 4*k+3)
    (ha : ∀ v : List Bool, v <:+: w → 4*k-1=v.length →
      (((↑) : List Bool → Multiset Bool) '' abSq v) =
        (((↑) : List Bool → Multiset Bool) '' abSq w) ∧ numNonequiv w=k) :
    numNonequiv w=k ∧ (∀ s ∈ abSq w, s.length ≤ 4*k-2) ∧
      ∀ i ≤ 4, ∀ s ∈ abSq w, ∃ t ∈ abSq ((w.drop i).take (4*k-1)), s.Perm t := by
  have hf (i : ℕ) (hi : i ≤ 4) := ha ((w.drop i).take (4*k-1))
    ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix) (by
      rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)])
  have h (i : ℕ) (hi : i ≤ 4) (s : List Bool) (hs : s ∈ abSq w) :
      ∃ t ∈ abSq ((w.drop i).take (4*k-1)), s.Perm t := by
    have hm : (s : Multiset Bool) ∈ (((↑) : List Bool → Multiset Bool) '' abSq w) :=
      ⟨_,hs,rfl⟩
    rw [← (hf i hi).1] at hm
    obtain ⟨t,ht,he⟩ := hm
    exact ⟨_,ht,(Multiset.coe_eq_coe.mp he).symm⟩
  refine ⟨(hf 0 (by omega)).2,?_,h⟩
  intro s hs
  obtain ⟨t,ht,he⟩ := h 0 (by omega) s hs
  have u := he.length_eq
  have v := ht.1.length_le
  rw [List.length_take] at v
  obtain ⟨q,_,hq,_⟩ := hs.2
  omega

/-- Column model of a unit lattice path. The last column is included. -/
theorem path_columns (p : ℕ → ℕ) {n : ℕ} (ho : p 0 = 0)
    (hs : ∀ i < n, p (i+1) = p i ∨ p (i+1) = p i + 1) :
    p n ≤ n ∧ ∃ h : ℕ → ℕ, h 0 = 0 ∧ Monotone h ∧
      (∀ x, n-p n < x → h x = p n) ∧
      ∀ x ≤ n-p n, ∀ y, h x ≤ y → y ≤ h (x+1) → x+y ≤ n ∧ p (x+y) = y := by
  induction n with
  | zero =>
    refine ⟨by omega, fun _ => 0, rfl, monotone_const, fun _ _ => ho.symm, ?_⟩
    intro x hx y hy hy'
    simp only at hy hy'
    simp [show x=0 by omega, show y=0 by omega, ho]
  | succ n ih =>
    obtain ⟨hle,h,hz,hm,hend,hpt⟩ := ih (fun i hi => hs i (by omega))
    rcases hs n (by omega) with eq|eq
    · refine ⟨by omega,h,hz,hm,fun x hx => (hend x (by omega)).trans eq.symm,?_⟩
      intro x hx y hy hy'
      by_cases hxr : x ≤ n-p n
      · obtain ⟨h1,h2⟩ := hpt x hxr y hy hy'
        exact ⟨by omega,h2⟩
      · rw [hend x (by omega)] at hy
        rw [hend (x+1) (by omega)] at hy'
        rw [show x+y=n+1 by omega]
        exact ⟨le_rfl,by omega⟩
    · let t (x : ℕ) := if x ≤ n-p n then h x else p (n+1)
      have top (x : ℕ) : h x ≤ p n := by
        have hv := hm (show x ≤ n+x+1 by omega)
        rwa [hend (n+x+1) (by omega)] at hv
      refine ⟨by omega,t,by simpa [t] using hz,?_,?_,?_⟩
      · intro a b hab
        have := hm hab
        have := top a
        dsimp only [t]
        split_ifs <;> omega
      · intro x hx
        exact if_neg (by omega)
      · intro x hx y hy hy'
        have hxr : x ≤ n-p n := by omega
        simp only [t, if_pos hxr] at hy
        by_cases up : y ≤ h (x+1)
        · obtain ⟨h1,h2⟩ := hpt x hxr y hy up
          exact ⟨by omega,h2⟩
        · have last : n-p n < x+1 := by
            by_contra! he
            simp only [t,if_pos he] at hy'
            omega
          simp only [t,if_neg (not_le.mpr last)] at hy'
          rw [hend (x+1) last] at up
          rw [show x+y=n+1 by omega]
          exact ⟨le_rfl,by omega⟩

/-- An integer sequence with no weak local minimum grows at least as quickly as
its distance from the nearer end. -/
theorem distance_lower (d : ℕ → ℕ) (L : ℕ)
    (hs : ∀ i, 0 < i → i < L → d (i-1) < d i ∨ d (i+1) < d i) :
    ∀ m i, m ≤ i → i+m ≤ L → m ≤ d i := by
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro i hl hr
    rcases hs i (by omega) (by omega) with h|h
    · have := ih (i-1) (by omega) (by omega)
      omega
    · have := ih (i+1) (by omega) (by omega)
      omega

/-- Sum the distances from both ends inward, leaving one central increment. -/
theorem quadratic_cost (h : ℕ → ℕ) (hm : Monotone h) (u : ℕ)
    (hs : ∀ i, 0 < i → i < 2*u →
      h (i-1) + h (i+1) > 2*h i ∨ h i + h (i+2) < 2*h (i+1)) :
    u*u ≤ h (2*u+1) := by
  let d (i : ℕ) := h (i+1) - h i
  have hd : ∀ m i, m ≤ i → i+m ≤ 2*u → m ≤ d i := by
    apply distance_lower
    intro i hl hr
    have h1 := hm (show i-1 ≤ i by omega)
    have h2 := hm (show i ≤ i+1 by omega)
    have h3 := hm (show i+1 ≤ i+2 by omega)
    have := hs i hl hr
    dsimp only [d]
    rw [show i-1+1=i by omega,show i+1+1=i+2 by omega]
    omega
  have lower (m i : ℕ) (hl : m ≤ i) (hr : i+m ≤ 2*u) : h i + m ≤ h (i+1) := by
    have h1 := hm (show i ≤ i+1 by omega)
    have h2 := hd m i hl hr
    dsimp only [d] at h2
    omega
  have pair (j : ℕ) (hj : j ≤ u) :
      j*j + h 0 + h (2*u+1-j) ≤ j + h j + h (2*u+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih (by omega)
      have hz := lower j j le_rfl (by omega)
      have ht := lower j (2*u-j) (by omega) (by omega)
      rw [show 2*u-j+1=2*u+1-j by omega] at ht
      rw [show 2*u+1-(j+1)=2*u-j by omega,show (j+1)*(j+1)=j*j+2*j+1 by ring]
      omega
  have hfinal := pair u le_rfl
  rw [show 2*u+1-u=u+1 by omega] at hfinal
  have := lower u u le_rfl (by omega)
  omega

-- Source: root problem board note #2392189 (the one-way sign obstruction for a fixed horizontal step)
/-- A missing horizontal displacement has a quadratic cost in vertical steps.
At the scale a, the column increments have no weak interior local minimum. -/
theorem horizontal_projection (p : ℕ → ℕ) {n a u : ℕ} (ho : p 0 = 0)
    (hs : ∀ i < n, p (i+1) = p i ∨ p (i+1) = p i + 1)
    (ha : 0 < a) (hu : p n < u*u) (hr : (2*u+1)*a ≤ n-p n) :
    ∃ b i, i+2*(a+b) ≤ n ∧ p (i+(a+b)) = p i + b ∧
      p (i+2*(a+b)) = p i + 2*b := by
  obtain ⟨_,h,_,hm,hend,hpt⟩ := path_columns p ho hs
  by_contra fail
  have sign (x : ℕ) (hx : x+2*a ≤ n-p n)
      (hlo : h x + h (x+2*a) ≤ 2*h (x+a)) :
      h (x+1) + h (x+2*a+1) < 2*h (x+a) := by
    by_contra! hhi
    have h1 := hm (show x ≤ x+1 by omega)
    have h2 := hm (show x+1 ≤ x+a by omega)
    have h3 := hm (show x+a ≤ x+2*a by omega)
    have h4 := hm (show x+2*a ≤ x+2*a+1 by omega)
    let y := max (h x) (2*h (x+a) - h (x+2*a+1))
    let b := h (x+a) - y
    have hy : h x ≤ y ∧ y ≤ h (x+1) := by dsimp [y]; omega
    have mid : y+b = h (x+a) := by dsimp [b]; omega
    have he : h (x+2*a) ≤ y+2*b ∧ y+2*b ≤ h (x+2*a+1) := by
      dsimp [y] at *
      omega
    obtain ⟨_,h0⟩ := hpt x (by omega) y hy.1 hy.2
    obtain ⟨_,hmid⟩ := hpt (x+a) (by omega) (h (x+a)) le_rfl (hm (by omega))
    obtain ⟨hend',h2⟩ := hpt (x+2*a) hx (y+2*b) he.1 he.2
    apply fail
    refine ⟨b,x+y,by omega,?_,?_⟩
    · rw [show x+y+(a+b)=x+a+h (x+a) by omega,h0,hmid,mid]
    · rw [show x+y+2*(a+b)=x+2*a+(y+2*b) by omega,h0,h2]
  have persist (x : ℕ) (hlo : h x + h (x+2*a) ≤ 2*h (x+a))
      (y : ℕ) (hy : x < y) (hr' : y+2*a ≤ n-p n) :
      h y + h (y+2*a) < 2*h (y+a) := by
    have aux (j : ℕ) (hj : x ≤ j) (hj' : j+2*a ≤ n-p n) :
        h (j+1) + h (j+1+2*a) < 2*h (j+1+a) := by
      induction j, hj using Nat.le_induction with
      | base =>
        have hle := hm (show x+a ≤ x+1+a by omega)
        have := sign x hj' hlo
        rw [show x+1+2*a=x+2*a+1 by omega]
        omega
      | succ j hj ih =>
        have hle := hm (show j+1+a ≤ j+1+1+a by omega)
        have := sign (j+1) hj' (ih (by omega)).le
        rw [show j+1+1+2*a=j+1+2*a+1 by omega]
        omega
    have hh := aux (y-1) (by omega) (by omega)
    rwa [show y-1+1=y by omega] at hh
  have low : u*u ≤ h ((2*u+1)*a) := by
    refine quadratic_cost (fun i => h (i*a)) (fun i j hij => hm (Nat.mul_le_mul_right a hij)) u ?_
    intro i hi hj
    by_cases down : h ((i-1)*a) + h ((i+1)*a) ≤ 2*h (i*a)
    · right
      have ht : (i-1)*a + a = i*a := by
        rw [←Nat.succ_mul,show (i-1).succ=i by omega]
      have hb := Nat.mul_le_mul_right a (show i+2 ≤ 2*u+1 by omega)
      rw [Nat.add_mul] at hb
      rw [Nat.succ_mul,←ht,show (i-1)*a+a+a=(i-1)*a+2*a by omega] at down
      rw [Nat.add_mul i 2 a,Nat.succ_mul i a]
      exact persist ((i-1)*a) down (i*a) (by omega) (by omega)
    · exact Or.inl (by omega)
  have top := hm (show (2*u+1)*a ≤ n+1 by omega)
  rw [hend (n+1) (by omega)] at top
  omega

theorem total_counts (u : List Bool) (a : Bool) :
    u.count a + u.count (!a) = u.length := by
  cases a <;> simp

theorem prefix_steps (w : List Bool) (a : Bool) :
    ∀ i < w.length, (w.take (i+1)).count a = (w.take i).count a ∨
      (w.take (i+1)).count a = (w.take i).count a + 1 := by
  intro i hi
  rw [List.take_add_one,List.getElem?_eq_getElem hi]
  simp only [Option.toList_some,List.count_append,List.count_singleton]
  split_ifs <;> omega

theorem arith_to_square (w : List Bool) (a : Bool) (i d b : ℕ) (hd : 0 < d)
    (he : i+2*d ≤ w.length)
    (h1 : (w.take (i+d)).count a = (w.take i).count a + b)
    (h2 : (w.take (i+2*d)).count a = (w.take i).count a + 2*b) :
    ∃ u ∈ abSq w, u.length = 2*d ∧ u.count a = 2*b := by
  let s := (w.drop i).take d
  let t := ((w.drop i).drop d).take d
  have hs : s.length = d := by simp only [s,List.length_take,List.length_drop]; omega
  have ht : t.length = d := by simp only [t,List.length_take,List.length_drop]; omega
  rw [List.take_add,List.count_append] at h1
  rw [show 2*d=d+d by omega,List.take_add,List.take_add (i:=d),List.count_append,
    List.count_append] at h2
  have cs : s.count a = b := Nat.add_left_cancel h1
  have ct : t.count a = b := by
    change (w.take i).count a + (s.count a + t.count a) = _ at h2
    omega
  have perm : s.Perm t := by
    apply List.perm_iff_count.mpr
    intro c
    rcases show c=a ∨ c=(!a) by cases c <;> cases a <;> decide with h|h
    · rw [h,cs,ct]
    · rw [h]
      have := total_counts s a
      have := total_counts t a
      omega
  have inf : (s++t) <:+: w := by
    have e : s++t = (w.drop i).take (d+d) := List.take_add.symm
    rw [e]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  exact ⟨s++t,⟨inf,join_sq (by omega) perm⟩,
    by rw [List.length_append]; omega,by rw [List.count_append]; omega⟩

/-- Local position of a square, retaining both half coordinates. -/
theorem square_to_arith {w u : List Bool} (a : Bool) (hu : u ∈ abSq w) :
    ∃ i d b, 0 < d ∧ i+2*d ≤ w.length ∧ u.length = 2*d ∧ u.count a = 2*b ∧
      (w.take (i+d)).count a = (w.take i).count a + b ∧
      (w.take (i+2*d)).count a = (w.take i).count a + 2*b := by
  obtain ⟨⟨x,y,hx⟩,d,hd,hl,hperm⟩ := hu
  subst w
  have ct : u.count a = 2*(u.take d).count a := by
    have := congrArg (List.count a) (List.take_append_drop d u)
    rw [List.count_append] at this
    have := hperm.count_eq a
    omega
  refine ⟨x.length,d,(u.take d).count a,hd,?_,hl,ct,?_,?_⟩
  · simp only [List.length_append]; omega
  · rw [List.append_assoc,List.take_add]
    simp only [List.take_left,List.drop_left,List.count_append,
      List.take_append_of_le_length (by omega : d ≤ u.length)]
  · rw [List.append_assoc,List.take_add,←hl]
    simp [ct]

/-- The half-length and half-count label exactly the equivalence class. -/
theorem type_cardinality (w : List Bool) (a : Bool) :
    ((fun m : Multiset Bool => (m.card/2,m.count a/2)) ''
      (((↑) : List Bool → Multiset Bool) '' abSq w)).ncard = numNonequiv w := by
  apply (Set.ncard_image_iff (types_finite w)).mpr
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ he
  obtain ⟨_,_,_,_,_,ls,cs,_⟩ := square_to_arith a hs
  obtain ⟨_,_,_,_,_,lt,ct,_⟩ := square_to_arith a ht
  simp only [Multiset.coe_count,Multiset.coe_card,Prod.mk.injEq] at he
  apply Multiset.coe_eq_coe.mpr
  apply List.perm_iff_count.mpr
  intro c
  have := total_counts s a
  have := total_counts t a
  rcases show c=a ∨ c=(!a) by cases c <;> cases a <;> decide with h|h <;> rw [h] <;> omega

/-- In particular every binary word realizes every small prescribed half-count
of either letter. The bound applies even to highly unbalanced words. -/
theorem half_count_projection (w : List Bool) (a : Bool) :
    w.count (!a) / (2*(Nat.sqrt (w.count a)+1)+1) ≤ numNonequiv w := by
  let t := fun m : Multiset Bool => (m.count (!a))/2
  let T := (((↑) : List Bool → Multiset Bool) '' abSq w)
  let r := w.count (!a) / (2*(Nat.sqrt (w.count a)+1)+1)
  have hsub : Set.Icc 1 r ⊆ t '' T := by
    rintro x ⟨hx,hr⟩
    dsimp [r] at hr
    let p := fun i => (w.take i).count a
    have he : p w.length=w.count a := by simp [p]
    have ub : (2*(Nat.sqrt (w.count a)+1)+1)*x ≤ w.length-p w.length := by
      have hb := (Nat.le_div_iff_mul_le (by omega : 0<2*(Nat.sqrt (w.count a)+1)+1)).mp hr
      rw [Nat.mul_comm] at hb
      have := total_counts w a
      omega
    obtain ⟨y,i,hi,h1,h2⟩ := horizontal_projection p (by simp [p]) (prefix_steps w a) hx
      (by rw [he]; exact Nat.lt_succ_sqrt _) ub
    obtain ⟨u,hu,hl,hc⟩ := arith_to_square w a i (x+y) y (by omega) hi h1 h2
    refine ⟨_,⟨_,hu,rfl⟩,?_⟩
    simp only [t,Multiset.coe_count]
    have := total_counts u a
    omega
  have hf : T.Finite := types_finite w
  have hb := (Set.ncard_le_ncard hsub (hf.image t)).trans (Set.ncard_image_le hf)
  rw [Set.ncard_Icc_nat] at hb
  rw [Nat.add_sub_cancel] at hb
  exact hb

/-- Choose a as the vertical letter. The set S records the two half-counts. -/
theorem complete_spectrum (w : List Bool) (a : Bool) :
    ∃ S : Set (ℕ × ℕ), S.Finite ∧ S.ncard = numNonequiv w ∧
      (∀ x y, (x,y) ∈ S ↔ ∃ u ∈ abSq w, u.count (!a) = 2*x ∧ u.count a = 2*y) ∧
      ∀ x y, (x,y) ∈ S ↔ 0 < x+y ∧ ∃ i, i+2*(x+y) ≤ w.length ∧
        (w.take (i+(x+y))).count a = (w.take i).count a + y ∧
        (w.take (i+2*(x+y))).count a = (w.take i).count a + 2*y := by
  let t := fun m : Multiset Bool => (m.card/2,m.count a/2)
  let T := t '' (((↑) : List Bool → Multiset Bool) '' abSq w)
  let f := fun v : ℕ × ℕ => (v.1-v.2,v.2)
  have hf : T.Finite := (types_finite w).image t
  have inv (u : List Bool) (hu : u ∈ abSq w) (x y : ℕ) :
      f (t u) = (x,y) ↔ u.count (!a) = 2*x ∧ u.count a = 2*y := by
    obtain ⟨_,_,_,_,_,hl,hc,_⟩ := square_to_arith a hu
    have := total_counts u a
    simp only [f,t,Multiset.coe_count,Multiset.coe_card,Prod.mk.injEq]
    omega
  have he (x y : ℕ) : (x,y) ∈ f '' T ↔
      ∃ u ∈ abSq w, u.count (!a) = 2*x ∧ u.count a = 2*y := by
    constructor
    · rintro ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,eq⟩
      exact ⟨_,hu,(inv _ hu _ _).mp eq⟩
    · rintro ⟨u,hu,eq⟩
      exact ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,(inv _ hu _ _).mpr eq⟩
  refine ⟨f '' T,hf.image f,?_,he,?_⟩
  · rw [←type_cardinality w a]
    apply (Set.ncard_image_iff hf).mpr
    rintro _ ⟨_,⟨u,_,rfl⟩,rfl⟩ _ ⟨_,⟨v,_,rfl⟩,rfl⟩ heq
    have := total_counts u a
    have := total_counts v a
    simp only [f,t,Multiset.coe_count,Multiset.coe_card,Prod.mk.injEq] at heq ⊢
    omega
  · intro x y
    rw [he]
    constructor
    · rintro ⟨u,hu,hx,hy⟩
      obtain ⟨i,d,b,hd,hen,hl,hc,h1,h2⟩ := square_to_arith a hu
      have := total_counts u a
      rw [show y=b by omega,show x+b=d by omega]
      exact ⟨hd,i,hen,h1,h2⟩
    · rintro ⟨hd,i,hen,h1,h2⟩
      obtain ⟨u,hu,hl,hc⟩ := arith_to_square w a i (x+y) y hd hen h1 h2
      have := total_counts u a
      exact ⟨u,hu,by omega,hc⟩

theorem oriented_rows {p : ℕ → ℕ} {n r s : ℕ} {S : Set (ℕ × ℕ)}
    (hs : p n = s) (hr : r+s=n) (ho : p 0=0)
    (hstep : ∀ i < n, p (i+1) = p i ∨ p (i+1) = p i + 1)
    (hp : ∀ x y, (x,y) ∈ S ↔ 0 < x+y ∧ ∃ i, i+2*(x+y) ≤ n ∧
      p (i+(x+y)) = p i + y ∧ p (i+2*(x+y)) = p i + 2*y) :
    ∃ h : ℕ → ℕ, h 0 = 0 ∧ h (s+1)=r ∧ Monotone h ∧
      (∀ i ≤ n, h (p i) ≤ i-p i ∧ i-p i ≤ h (p i+1)) ∧
      (∀ i j x y : ℕ, i+2*y ≤ s → 0 < x+y →
        h i ≤ j → j ≤ h (i+1) →
        h (i+y) ≤ j+x → j+x ≤ h (i+y+1) →
        h (i+2*y) ≤ j+2*x → j+2*x ≤ h (i+2*y+1) → (x,y) ∈ S) := by
  let q := fun i => i-p i
  have le (i : ℕ) (hi : i ≤ n) : p i ≤ i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := hstep i (by omega)
      omega
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
      p i ≤ p j ∧ q i ≤ q j := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj' ih =>
      have := ih (by omega)
      have := hstep j (by omega)
      dsimp only [q] at *
      omega
  have qs : ∀ i < n, q (i+1) = q i ∨ q (i+1) = q i + 1 := by
    intro i hi
    have := le i hi.le
    have := hstep i hi
    dsimp only [q]
    omega
  obtain ⟨_,h,h0,hm,he,hh⟩ := path_columns q (by simp [q]) qs
  have eq : q n = r := by dsimp only [q]; omega
  rw [eq,show n-r=s by omega] at he hh
  have hit (i j : ℕ) (hi : i ≤ s) (h1 : h i ≤ j) (h2 : j ≤ h (i+1)) :
      i+j ≤ n ∧ p (i+j) = i := by
    obtain ⟨hv,hw⟩ := hh i hi j h1 h2
    have := le (i+j) hv
    dsimp only [q] at hw
    omega
  refine ⟨h,h0,he _ (by omega),hm,?_,?_⟩
  · intro i hi
    have hh' : p i ≤ s := (mono i n hi le_rfl).1.trans_eq hs
    obtain ⟨hL,pL⟩ := hit _ _ hh' le_rfl (hm (Nat.le_succ _))
    obtain ⟨hR,pR⟩ := hit _ _ hh' (hm (Nat.le_succ _)) le_rfl
    have := le i hi
    constructor
    · by_contra! hbad
      have pos : 0 < p i := by
        by_contra! he'
        rw [show p i=0 by omega,h0] at hbad
        omega
      obtain ⟨hl,eq'⟩ := hit (p i-1) (h (p i)) (by omega)
        (hm (by omega)) (by rw [show p i-1+1=p i by omega])
      have := (mono i (p i-1+h (p i)) (by omega) hl).1
      omega
    · by_contra! hbad
      by_cases hf : p i=s
      · rw [he _ (by omega)] at hbad
        have := (mono i n hi le_rfl).2
        dsimp only [q] at *
        omega
      obtain ⟨hl,eq'⟩ := hit (p i+1) (h (p i+1)) (by omega)
        le_rfl (hm (Nat.le_succ _))
      have := (mono (p i+1+h (p i+1)) i (by omega) hi).1
      omega
  · intro i j x y hs' hp' h1 h2 h3 h4 h5 h6
    obtain ⟨_,e1⟩ := hit i j (by omega) h1 h2
    obtain ⟨_,e2⟩ := hit (i+y) (j+x) (by omega) h3 h4
    obtain ⟨hl,e3⟩ := hit (i+2*y) (j+2*x) hs' h5 h6
    apply (hp x y).mpr
    refine ⟨hp',i+j,by omega,?_,?_⟩
    · rw [show i+j+(x+y)=i+y+(j+x) by omega,e1,e2]
    · rw [show i+j+2*(x+y)=i+2*y+(j+2*x) by omega,e1,e3]

theorem projection_graph {k : ℕ} {S : Set (ℕ × ℕ)} (hf : S.Finite) (hc : S.ncard = k)
    (he : ∀ x, 0 < x → x ≤ k → ∃ y, (x,y) ∈ S) :
    ∀ x y, (x,y) ∈ S → 0 < x ∧ x ≤ k ∧ ∀ z, (x,z) ∈ S → z=y := by
  have hs : Set.Icc 1 k ⊆ Prod.fst '' S := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨y,hy⟩ := he x hx hx'
    exact ⟨_,hy,rfl⟩
  have hn : (Set.Icc 1 k).ncard = k := by simp
  have hl := (Set.ncard_image_le (f:=Prod.fst) hf).trans_eq hc
  have hEq := Set.eq_of_subset_of_ncard_le hs (hl.trans_eq hn.symm) (hf.image _)
  have inj : Set.InjOn Prod.fst S := (Set.ncard_image_iff hf).mp (by rw [←hEq,hn,hc])
  intro x y hv
  have hx : x ∈ Prod.fst '' S := ⟨_,hv,rfl⟩
  rw [←hEq] at hx
  exact ⟨hx.1,hx.2,fun z hz => congrArg Prod.snd (inj hz hv rfl)⟩

/- A single-valued projection with a mixed type and a double forces every
internal gap to have the same odd size, and this is a largest gap. -/
set_option maxHeartbeats 1200000 in
theorem rigid_gaps {k r s : ℕ} {h : ℕ → ℕ} {S : Set (ℕ × ℕ)}
    (hn : r+s=4*k+3) (hs : 2 ≤ s) (h0 : h 0=0) (he : h (s+1)=r)
    (hm : Monotone h) (hp : ∀ i j x y : ℕ, i+2*y ≤ s → 0 < x+y →
      h i ≤ j → j ≤ h (i+1) →
      h (i+y) ≤ j+x → j+x ≤ h (i+y+1) →
      h (i+2*y) ≤ j+2*x → j+2*x ≤ h (i+2*y+1) → (x,y) ∈ S)
    (graph : ∀ x y, (x,y) ∈ S → 0 < x ∧ x ≤ k ∧ ∀ z, (x,z) ∈ S → z=y)
    (mixed : ∃ x y, (x,y) ∈ S ∧ 0 < y)
    (double : ∃ i ≤ s, h i + 2 ≤ h (i+1)) :
    ∃ G, 3 ≤ G ∧ (∀ i ≤ s, h (i+1) ≤ h i + G) ∧
      ∀ i, 0 < i → i < s → h (i+1) = h i + G := by
  have pure (i x : ℕ) (hi : i ≤ s) (hx : 0 < x) (hz : h i + 2*x ≤ h (i+1)) :
      (x,0) ∈ S := by
    apply hp i (h i) x 0 <;> (try simp only [Nat.add_zero,Nat.mul_zero]) <;> omega
  have short (i : ℕ) (hi : i ≤ s) : h (i+1) < h i + 2*k := by
    obtain ⟨x,y,hxy,hy⟩ := mixed
    obtain ⟨hx,hk,hu⟩ := graph _ _ hxy
    by_contra! hb
    have := hu 0 (pure i x hi hx (by omega))
    omega
  have nozero (i : ℕ) (hi : 0 < i) (hi' : i < s) : h i < h (i+1) := by
    by_contra! hb
    have h1 := hm (show i ≤ i+1 by omega)
    have h2 := hm (show i-1 ≤ i by omega)
    have h3 := hm (show i+1 ≤ i+2 by omega)
    have bad : (0,1) ∈ S := by
      apply hp (i-1) (h i) 0 1 <;>
        (try simp only [Nat.add_zero,Nat.mul_zero,Nat.mul_one,
          show i-1+1=i by omega,show i-1+2=i+1 by omega,show i+1+1=i+2 by omega]) <;> omega
    have := (graph _ _ bad).1
    omega
  have gap (i : ℕ) (hi : 0 < i) (hi' : i < s) :
      3 ≤ h (i+1)-h i ∧ ∀ j ≤ s, h (j+1) ≤ h j + (h (i+1)-h i) := by
    have h1 := nozero i hi hi'
    have h2 := hm (show i-1 ≤ i by omega)
    have h3 := hm (show i+1 ≤ i+2 by omega)
    have flank : h (i-1) < h i ∨ h (i+1) < h (i+2) := by
      by_cases hl : 1 < i
      · left
        simpa only [show i-1+1=i by omega] using nozero (i-1) (by omega) (by omega)
      by_cases hr : i+1 < s
      · right
        exact nozero (i+1) (by omega) hr
      have := short i hi'.le
      rw [show i-1=0 by omega,h0,show i+2=s+1 by omega,he]
      omega
    let x := (h (i+1)-h i+1)/2
    have hmid : (x,1) ∈ S := by
      by_cases hl : h (i-1) < h i
      · apply hp (i-1) (h (i+1)-2*x) x 1 <;>
          (try simp only [Nat.mul_one,show i-1+1=i by omega,show i-1+2=i+1 by omega,
            show i+1+1=i+2 by omega]) <;> omega
      · apply hp (i-1) (h i) x 1 <;>
          (try simp only [Nat.mul_one,show i-1+1=i by omega,show i-1+2=i+1 by omega,
            show i+1+1=i+2 by omega]) <;> omega
    obtain ⟨hx,_,hu⟩ := graph _ _ hmid
    have small (j : ℕ) (hj : j ≤ s) : h (j+1) < h j + 2*x := by
      by_contra! hb
      have := hu 0 (pure j x hj hx hb)
      omega
    constructor
    · obtain ⟨j,hj,hj'⟩ := double
      have := small j hj
      dsimp only [x] at this
      omega
    · intro j hj
      have := small j hj
      dsimp only [x] at this
      omega
  obtain ⟨hG,largest⟩ := gap 1 (by omega) (by omega)
  refine ⟨_,hG,largest,?_⟩
  intro i hi hi'
  have := largest i hi'.le
  have := (gap i hi hi').2 1 (by omega)
  have := nozero i hi hi'
  have := nozero 1 (by omega) (by omega)
  omega

/-- If the midpoint of the full span is in the middle row, and at least one
extreme row has room, rounding the endpoint on that side gives the maximum step. -/
theorem full_reach {s i t : ℕ} {h : ℕ → ℕ} {S : Set (ℕ × ℕ)}
    (hm : Monotone h) (hp : ∀ i j x y : ℕ, i+2*y ≤ s → 0 < x+y →
      h i ≤ j → j ≤ h (i+1) →
      h (i+y) ≤ j+x → j+x ≤ h (i+y+1) →
      h (i+2*y) ≤ j+2*x → j+2*x ≤ h (i+2*y+1) → (x,y) ∈ S)
    (ht : 0 < t) (hi : i+2*t ≤ s)
    (flank : h i < h (i+1) ∨ h (i+2*t) < h (i+2*t+1))
    (low : 2*h (i+t) ≤ h i + h (i+2*t+1))
    (upp : h i + h (i+2*t+1) ≤ 2*h (i+t+1)) :
    ((h (i+2*t+1)-h i)/2,t) ∈ S := by
  have := hm (show i ≤ i+1 by omega)
  have := hm (show i+2*t ≤ i+2*t+1 by omega)
  have := hm (show i ≤ i+2*t by omega)
  rcases flank with hf|hf
  · apply hp i (h (i+2*t+1)-2*((h (i+2*t+1)-h i)/2)) _ t <;> omega
  · apply hp i (h i) _ t <;> omega

/- For constant internal spacing, choose all but at most two vertical steps;
the resulting horizontal step is too large to be in a full projection. -/
set_option maxHeartbeats 1500000 in
theorem spacing_overshoots {k r s G : ℕ} {h : ℕ → ℕ} {S : Set (ℕ × ℕ)}
    (hn : r+s=4*k+3) (hs : 2 ≤ s) (h0 : h 0=0) (he : h (s+1)=r)
    (hm : Monotone h) (hp : ∀ i j x y : ℕ, i+2*y ≤ s → 0 < x+y →
      h i ≤ j → j ≤ h (i+1) →
      h (i+y) ≤ j+x → j+x ≤ h (i+y+1) →
      h (i+2*y) ≤ j+2*x → j+2*x ≤ h (i+2*y+1) → (x,y) ∈ S)
    (graph : ∀ x y, (x,y) ∈ S → 0 < x ∧ x ≤ k ∧ ∀ z, (x,z) ∈ S → z=y)
    (mixed : ∃ x y, (x,y) ∈ S ∧ 0 < y)
    (hg : 3 ≤ G) (largest : ∀ i ≤ s, h (i+1) ≤ h i + G)
    (center : ∀ i, 0 < i → i < s → h (i+1) = h i + G) : False := by
  have cut (i t : ℕ) (ht : 0 < t) (hi : i+2*t ≤ s)
      (flank : h i < h (i+1) ∨ h (i+2*t) < h (i+2*t+1))
      (low : 2*h (i+t) ≤ h i + h (i+2*t+1))
      (upp : h i + h (i+2*t+1) ≤ 2*h (i+t+1)) :
      h (i+2*t+1) ≤ h i + 2*k+1 := by
    have := (graph _ _ (full_reach hm hp ht hi flank low upp)).2.1
    omega
  have lin (i : ℕ) (hi : 0 < i) (hi' : i ≤ s) :
      h i + G = h 1 + i*G := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hl : i=0
      · simp [hl]
      rw [center i (by omega) (by omega),Nat.succ_mul i G]
      have := ih (by omega) (by omega)
      omega
  have left : h 1 ≤ h 0 + G := largest 0 (by omega)
  have right := largest s le_rfl
  have endmono := hm (show s ≤ s+1 by omega)
  have first := hm (show 0 ≤ 1 by omega)
  let b := s/2
  have bp : 0 < b := by dsimp [b]; omega
  have bp' : b < s := by dsimp [b]; omega
  have mid := lin b bp bp'.le
  have nxt := center b bp bp'
  have last := lin s (by omega) le_rfl
  have big := Nat.mul_le_mul_left b hg
  rcases show s=2*b ∨ s=2*b+1 by dsimp [b]; omega with even|odd
  · rw [show s*G=2*(b*G) by rw [even]; ring] at last
    by_cases flank : h 0 < h 1 ∨ h s < h (s+1)
    · have h := cut 0 b bp (by omega)
      simp only [Nat.zero_add,←even] at h
      have := h flank (by omega) (by omega)
      have := Nat.mul_le_mul_right G (show 1 ≤ b by omega)
      rw [one_mul] at this
      omega
    have hq : 1 < b := by
      by_contra! hu
      have := center 1 (by omega) (by omega)
      have hb : s=2 := by omega
      rw [show 1+1=s by omega] at this
      obtain ⟨x,y,hxy,hy⟩ := mixed
      obtain ⟨hx,hk,hu'⟩ := graph _ _ hxy
      have alt : (x,0) ∈ S := by
        apply hp 1 (h 1) x 0 <;>
          (try simp only [Nat.mul_zero,Nat.add_zero,show 1+1=s by omega]) <;> omega
      have := hu' _ alt
      omega
    have first' := center 1 (by omega) (by omega)
    have last' := center (s-1) (by omega) (by omega)
    rw [show s-1+1=s by omega] at last'
    have h := cut 1 (b-1) (by omega) (by omega)
    rw [show 1+2*(b-1)=s-1 by omega,show s-1+1=s by omega,
      show 1+(b-1)=b by omega] at h
    have := h (by omega) (by omega) (by omega)
    have hd := Nat.mul_le_mul_right G (show 2 ≤ b by omega)
    omega
  · rw [show s*G=2*(b*G)+G by rw [odd]; ring] at last
    have last' := center (s-1) (by omega) (by omega)
    rw [show s-1+1=s by omega] at last'
    have first' := center 1 (by omega) (by omega)
    have nxt' := center (b+1) (by omega) (by omega)
    have l := cut 0 b bp (by omega)
    simp only [Nat.zero_add,←odd] at l
    rw [show 2*b=s-1 by omega] at l
    have u := l (by omega) (by omega) (by omega)
    have m := cut 1 b bp (by omega)
    rw [show 1+2*b=s by omega,show 1+b=b+1 by omega] at m
    have v := m (by omega) (by omega) (by omega)
    omega

/-- No mixed nonalternating obstruction projects onto the full interval
{1,...,k} on either coordinate. A hole has the quadratic cost proved above. -/
theorem first_hole {k r s : ℕ} {S : Set (ℕ × ℕ)} {p : ℕ → ℕ}
    (hn : r+s = 4*k+3) (ho : p 0 = 0) (he : p (4*k+3) = s)
    (hs : ∀ i < 4*k+3, p (i+1) = p i ∨ p (i+1) = p i+1)
    (hf : S.Finite) (hc : S.ncard = k)
    (hp : ∀ x y, (x,y) ∈ S ↔ 0 < x+y ∧ ∃ i, i+2*(x+y) ≤ 4*k+3 ∧
      p (i+(x+y)) = p i + y ∧ p (i+2*(x+y)) = p i + 2*y)
    (mixed : ∃ x y, (x,y) ∈ S ∧ 0 < x ∧ 0 < y)
    (double : (1,0) ∈ S ∨ (0,1) ∈ S) (hsmall : 2 ≤ s) :
    ∃ a, 0 < a ∧ a ≤ k ∧ (∀ b, (a,b) ∉ S) ∧
      (∀ x, 0 < x → x < a → ∃ b, (x,b) ∈ S) ∧
      ∀ u, (2*u+1)*a ≤ r → u*u ≤ s := by
  have hole : ∃ a, 0 < a ∧ a ≤ k ∧ ∀ b, (a,b) ∉ S := by
    by_contra! no
    have graph := projection_graph hf hc no
    obtain ⟨h,h0,last,hm,bounds,hp'⟩ := oriented_rows he hn ho hs hp
    have hasdouble : ∃ i ≤ s, h i + 2 ≤ h (i+1) := by
      rcases double with d|d
      · obtain ⟨_,i,hi,_,pt⟩ := (hp 1 0).mp d
        have lower := (bounds i (by omega)).1
        have upper := (bounds (i+2*(1+0)) hi).2
        simp only [pt,Nat.mul_zero,Nat.add_zero] at upper
        have mono (j : ℕ) (hj : i ≤ j) (hj' : j ≤ 4*k+3) : p i ≤ p j := by
          induction j,hj using Nat.le_induction with
          | base => exact le_rfl
          | succ j hj ih =>
            have := ih (by omega)
            have := hs j (by omega)
            omega
        have lt : p i ≤ i := by
          suffices q : ∀ t ≤ 4*k+3, p t ≤ t from q i (by omega)
          intro t ht
          induction t with
          | zero => omega
          | succ j ih =>
            have := ih (by omega)
            have := hs j (by omega)
            omega
        exact ⟨p i,(mono _ (by omega) le_rfl).trans_eq he,by omega⟩
      · have := (graph _ _ d).1
        omega
    obtain ⟨x,y,hxy,_,hy⟩ := mixed
    have mix : ∃ x y, (x,y) ∈ S ∧ 0 < y := ⟨x,y,hxy,hy⟩
    obtain ⟨G,hg,largest,center⟩ := rigid_gaps hn hsmall h0 last hm hp' graph mix hasdouble
    exact spacing_overshoots hn hsmall h0 last hm hp' graph mix hg largest center
  classical
  obtain ⟨ha,hk,absent⟩ := Nat.find_spec hole
  refine ⟨Nat.find hole,ha,hk,absent,?_,?_⟩
  · intro x hx hx'
    by_contra! hb
    exact Nat.find_min hole hx' ⟨hx,by omega,hb⟩
  · intro u hu
    by_contra! fail
    obtain ⟨b,i,hi,h1,h2⟩ := horizontal_projection p ho hs ha (by rwa [he]) (by
      rw [he,show 4*k+3-s=r by omega]
      exact hu)
    exact absent b ((hp _ _).mpr ⟨by omega,i,hi,h1,h2⟩)

/-- In each row the witnesses with given outer rows fill an integer interval.
The three lower and three upper tests are exactly pairwise intersection of the
three translated intervals. -/
theorem interval_hit {h : ℕ → ℕ} {S : Set (ℕ × ℕ)} {s : ℕ}
    (hm : Monotone h) (hp : ∀ i j x y : ℕ, i+2*y ≤ s → 0 < x+y →
      h i ≤ j → j ≤ h (i+1) →
      h (i+y) ≤ j+x → j+x ≤ h (i+y+1) →
      h (i+2*y) ≤ j+2*x → j+2*x ≤ h (i+2*y+1) → (x,y) ∈ S)
    (i b x : ℕ) (hi : i+2*b ≤ s) (hpos : 0 < x+b)
    (l1 : h (i+b) ≤ h (i+1) + x)
    (l2 : h (i+2*b) ≤ h (i+b+1) + x)
    (l3 : h (i+2*b) ≤ h (i+1) + 2*x)
    (u1 : h i + x ≤ h (i+b+1))
    (u2 : h (i+b) + x ≤ h (i+2*b+1))
    (u3 : h i + 2*x ≤ h (i+2*b+1)) :
    (x,b) ∈ S := by
  have := hm (show i ≤ i+1 by omega)
  have := hm (show i+b ≤ i+b+1 by omega)
  have := hm (show i+2*b ≤ i+2*b+1 by omega)
  let j := max (h i) (max (h (i+b)-x) (h (i+2*b)-2*x))
  apply hp i j x b <;> omega

/-- A cardinality budget for each row, including a separate test for the
presence of a vertical pure square. -/
theorem row_budget {h : ℕ → ℕ} {S : Set (ℕ × ℕ)} {s k : ℕ}
    (hm : Monotone h) (hp : ∀ i j x y : ℕ, i+2*y ≤ s → 0 < x+y →
      h i ≤ j → j ≤ h (i+1) →
      h (i+y) ≤ j+x → j+x ≤ h (i+y+1) →
      h (i+2*y) ≤ j+2*x → j+2*x ≤ h (i+2*y+1) → (x,y) ∈ S)
    (hf : S.Finite) (hc : S.ncard=k) :
    ∃ C : ℕ → ℕ, (∀ m, ∑ b ∈ Finset.range m, C b ≤ k) ∧
      (∀ i ≤ s, h (i+1) ≤ h i + 2*C 0+1) ∧
      (∀ x b, (x,b) ∈ S → 1 ≤ C b) ∧
      ∀ i b l t, i+2*b ≤ s → 0 < b →
        h (i+b) ≤ h (i+1) + l →
        h (i+2*b) ≤ h (i+b+1) + l →
        h (i+2*b) ≤ h (i+1) + 2*l →
        (t=0 ∨ (t=1 ∧ 0 < l ∧ (0,b) ∈ S)) →
        h (i+b+1) + t < h i + l + C b ∨
        h (i+2*b+1) + t < h (i+b) + l + C b ∨
        h (i+2*b+1) + 2*t < h i + 2*(l+C b) := by
  classical
  let F := hf.toFinset
  let T (b : ℕ) := F.filter (fun v => v.2=b)
  let C (b : ℕ) := (T b).card
  have hit (x b : ℕ) (h : (x,b) ∈ S) : (x,b) ∈ T b := by
    simp [T,F,h]
  have cost (b l u : ℕ) (hall : ∀ x, l ≤ x → x ≤ u → (x,b) ∈ S) :
      u+1-l ≤ C b := by
    have inc : ∀ x ∈ Set.Icc l u, (x,b) ∈ (T b : Set _) := by
      rintro x ⟨h1,h2⟩
      exact hit _ _ (hall x h1 h2)
    have hb := Set.ncard_le_ncard_of_injOn (fun x => (x,b)) inc
      (fun _ _ _ _ eq => congrArg Prod.fst eq) (T b).finite_toSet
    rwa [Set.ncard_Icc_nat,Set.ncard_coe_finset] at hb
  refine ⟨C,?_,?_,?_,?_⟩
  · intro m
    have card : F.card=k := by
      rw [←Set.ncard_coe_finset]
      simpa [F] using hc
    dsimp only [C,T]
    rw [Finset.sum_card_fiberwise_eq_card_filter F (Finset.range m) Prod.snd]
    exact (Finset.card_filter_le _ _).trans_eq card
  · intro i hi
    have lo := hm (show i ≤ i+1 by omega)
    have := cost 0 1 ((h (i+1)-h i)/2) (by
      intro x hx hx'
      apply hp i (h i) x 0 <;> (try simp only [Nat.add_zero,Nat.mul_zero]) <;> omega)
    omega
  · intro x b hx
    exact Finset.card_pos.mpr ⟨_,hit _ _ hx⟩
  · intro i b l t hi hb l1 l2 l3 ht
    by_contra! fail
    let U := l+C b-t
    have ok (x : ℕ) (hx : l ≤ x) (hx' : x ≤ U) : (x,b) ∈ S := by
      apply interval_hit hm hp i b x hi <;> omega
    rcases ht with hz|⟨hz,hl,h0⟩
    · have := cost b l U ok
      omega
    · let A := Finset.Icc l U
      let g := fun x : ℕ => (x,b)
      have inc : ∀ x ∈ ((insert 0 A : Finset ℕ) : Set _), g x ∈ (T b : Set _) := by
        intro x hx
        simp only [Finset.mem_coe,Finset.mem_insert,A,Finset.mem_Icc] at hx
        by_cases hh : x=0
        · simpa [g,hh] using hit _ _ h0
        · exact hit _ _ (ok x (by omega) (by omega))
      have hle := Set.ncard_le_ncard_of_injOn g inc (by
        intro x _ y _ eq
        exact congrArg Prod.fst eq) (T b).finite_toSet
      have he : 0 ∉ A := by simp [A]; omega
      rw [Set.ncard_coe_finset,Set.ncard_coe_finset,Finset.card_insert_of_notMem he] at hle
      change A.card + 1 ≤ C b at hle
      rw [show A.card=U+1-l by exact Nat.card_Icc l U] at hle
      omega

/-- Explicit constraints on the first three row sizes. Z indicates whether
there is a square consisting of a vertical double. -/
theorem first_rows {h : ℕ → ℕ} {S : Set (ℕ × ℕ)} {s k : ℕ}
    (hm : Monotone h) (hp : ∀ i j x y : ℕ, i+2*y ≤ s → 0 < x+y →
      h i ≤ j → j ≤ h (i+1) →
      h (i+y) ≤ j+x → j+x ≤ h (i+y+1) →
      h (i+2*y) ≤ j+2*x → j+2*x ≤ h (i+2*y+1) → (x,y) ∈ S)
    (hf : S.Finite) (hc : S.ncard=k)
    (double : (1,0) ∈ S ∨ (0,1) ∈ S)
    (g : ℕ → ℕ) (gg : ∀ i, h (i+1) = h i + g i) :
    ∃ A B D Z : ℕ, A+B+D ≤ k ∧ Z ≤ 1 ∧ Z ≤ B ∧ (0 < A ∨ Z=1) ∧
      (∀ i ≤ s, g i ≤ 2*A+1) ∧
      (∀ i, 0 < i → i < s → 0 < g i ∨ Z=1) ∧
      (∀ i, i+2 ≤ s → (((g i) + (g (i+1)) + min (((g (i+1))+1)/2) Z < ((g (i+1))+1)/2 + B) ∨ ((g (i+1)) + (g (i+2)) + min (((g (i+1))+1)/2) Z < ((g (i+1))+1)/2 + B) ∨ ((g i) + (g (i+1)) + (g (i+2)) + 2*min (((g (i+1))+1)/2) Z < 2*(((g (i+1))+1)/2 + B)))) ∧
      ∀ i, i+4 ≤ s → (((g i) + (g (i+1)) + (g (i+2)) < max (g (i+1)) (max (g (i+3)) (((g (i+1))+(g (i+2))+(g (i+3))+1)/2)) + D) ∨ ((g (i+2)) + (g (i+3)) + (g (i+4)) < max (g (i+1)) (max (g (i+3)) (((g (i+1))+(g (i+2))+(g (i+3))+1)/2)) + D) ∨ ((g i) + (g (i+1)) + (g (i+2)) + (g (i+3)) + (g (i+4)) < 2*(max (g (i+1)) (max (g (i+3)) (((g (i+1))+(g (i+2))+(g (i+3))+1)/2)) + D))) := by
  classical
  obtain ⟨C,cost,pure,one,cap⟩ := row_budget hm hp hf hc
  let Z := if (0,1) ∈ S then 1 else 0
  have hz : Z ≤ 1 := by unfold Z; split <;> omega
  have hz' : Z = 1 ↔ (0,1) ∈ S := by simp [Z]
  refine ⟨C 0,C 1,C 2,Z,?_,hz,?_,?_,?_,?_,?_,?_⟩
  · have hc' := cost 3
    simpa [Finset.sum_range_succ] using hc'
  · by_cases hz1 : Z = 1
    · rw [hz1]
      exact one _ _ (hz'.mp hz1)
    · omega
  · exact double.imp (fun h => one 1 0 h) hz'.mpr
  · intro i hi
    have := pure i hi
    have := gg i
    omega
  · intro i hi hi'
    by_cases ht : 0 < g i
    · exact Or.inl ht
    right
    apply hz'.mpr
    have := gg i
    have := hm (show i-1 ≤ i by omega)
    have := hm (show i+1 ≤ i+2 by omega)
    apply hp (i-1) (h i) 0 1 <;>
      (try simp only [Nat.add_zero,Nat.mul_zero,Nat.mul_one,
        show i-1+1=i by omega,show i-1+2=i+1 by omega,show i+1+1=i+2 by omega]) <;> omega
  · intro i hi
    let l := (g (i+1)+1)/2
    have e0 := gg i
    have e1 := gg (i+1)
    have e2 := gg (i+2)
    rw [show i+1+1=i+2 by omega] at e1
    have aux : min l Z=0 ∨ (min l Z=1 ∧ 0 < l ∧ (0,1) ∈ S) := by rw [←hz']; omega
    have b := cap i 1 l (min l Z) (by omega) (by omega)
    rw [Nat.mul_one,show i+1+1=i+2 by omega] at b
    have := b (by omega) (by omega) (by omega) aux
    omega
  · intro i hi
    let l := max (g (i+1)) (max (g (i+3)) ((g (i+1)+g (i+2)+g (i+3)+1)/2))
    have e0 := gg i
    have e1 := gg (i+1)
    have e2 := gg (i+2)
    have e3 := gg (i+3)
    have e4 := gg (i+4)
    rw [show i+1+1=i+2 by omega] at e1
    rw [show i+2+1=i+3 by omega] at e2
    rw [show i+3+1=i+4 by omega] at e3
    have b := cap i 2 l 0 (by omega) (by omega)
    rw [show 2*2=4 by omega,show i+2+1=i+3 by omega] at b
    have := b (by omega) (by omega) (by omega) (Or.inl rfl)
    omega

/-- Any three consecutive gaps have a common budget. If a vertical double
occurs anywhere, this shaves two from the bound even for a central zero gap. -/
theorem three_gap_cost {A B Z u v w : ℕ} (hz : Z ≤ 1)
    (hu : u ≤ 2*A+1) (hv : v ≤ 2*A+1) (hw : w ≤ 2*A+1)
    (he : ((u + v + min ((v+1)/2) Z < (v+1)/2 + B) ∨ (v + w + min ((v+1)/2) Z < (v+1)/2 + B) ∨ (u + v + w + 2*min ((v+1)/2) Z < 2*((v+1)/2 + B)))) :
    u+v+w+2*Z ≤ 2*(A+B)+1 ∧
      (u+v+w=2*(A+B)+1 → v=2*A+1) := by
  omega

theorem vertical_lower {B Z u v w : ℕ} (_hv : 0 < v ∨ Z = 1)
    (hz : Z ≤ B) (he : ((u + v + min ((v+1)/2) Z < (v+1)/2 + B) ∨ (v + w + min ((v+1)/2) Z < (v+1)/2 + B) ∨ (u + v + w + 2*min ((v+1)/2) Z < 2*((v+1)/2 + B)))) (h : 0 < u ∨ 0 < w ∨ 0 < B) :
    1 ≤ B := by
  omega

set_option maxHeartbeats 1800000 in
theorem gaps_2 {k A B D Z a b c : ℕ} (hk : 2 ≤ k) (hn : a+b+c+2 = 4*k+3)
    (budget : A+B+D ≤ k) (hz : Z ≤ 1) (hzB : Z ≤ B) (_aa : 0<A ∨ Z=1)
    (ua : a ≤ 2*A+1) (ub : b ≤ 2*A+1) (uc : c ≤ 2*A+1)
    (_vb : 0 < b ∨ Z=1)
    (h0 : ((a + b + min ((b+1)/2) Z < (b+1)/2 + B) ∨ (b + c + min ((b+1)/2) Z < (b+1)/2 + B) ∨ (a + b + c + 2*min ((b+1)/2) Z < 2*((b+1)/2 + B)))) : False := by
  have := (three_gap_cost hz ua ub uc h0).1
  omega

set_option maxHeartbeats 1800000 in
theorem gaps_3 {k A B D Z a b c d : ℕ} (hk : 2 ≤ k) (hn : a+b+c+d+3 = 4*k+3)
    (budget : A+B+D ≤ k) (hz : Z ≤ 1) (hzB : Z ≤ B) (_aa : 0<A ∨ Z=1)
    (ua : a ≤ 2*A+1) (ub : b ≤ 2*A+1) (uc : c ≤ 2*A+1) (ud : d ≤ 2*A+1)
    (vb : 0 < b ∨ Z=1) (_vc : 0 < c ∨ Z=1)
    (h0 : ((a + b + min ((b+1)/2) Z < (b+1)/2 + B) ∨ (b + c + min ((b+1)/2) Z < (b+1)/2 + B) ∨ (a + b + c + 2*min ((b+1)/2) Z < 2*((b+1)/2 + B))))
    (h1 : ((b + c + min ((c+1)/2) Z < (c+1)/2 + B) ∨ (c + d + min ((c+1)/2) Z < (c+1)/2 + B) ∨ (b + c + d + 2*min ((c+1)/2) Z < 2*((c+1)/2 + B)))) : False := by
  have l := three_gap_cost hz ua ub uc h0
  have r := three_gap_cost hz ub uc ud h1
  have := vertical_lower vb hzB h0 (by omega)
  clear h0 h1
  omega

set_option maxHeartbeats 1800000 in
theorem gaps_4 {k A B D Z a b c d e : ℕ} (hk : 2 ≤ k) (hn : a+b+c+d+e+4 = 4*k+3)
    (budget : A+B+D ≤ k) (hz : Z ≤ 1) (hzB : Z ≤ B) (_aa : 0<A ∨ Z=1)
    (ua : a ≤ 2*A+1) (ub : b ≤ 2*A+1) (uc : c ≤ 2*A+1) (ud : d ≤ 2*A+1) (ue : e ≤ 2*A+1)
    (vb : 0 < b ∨ Z=1) (vc : 0 < c ∨ Z=1) (vd : 0 < d ∨ Z=1)
    (h0 : ((a + b + min ((b+1)/2) Z < (b+1)/2 + B) ∨ (b + c + min ((b+1)/2) Z < (b+1)/2 + B) ∨ (a + b + c + 2*min ((b+1)/2) Z < 2*((b+1)/2 + B))))
    (h1 : ((b + c + min ((c+1)/2) Z < (c+1)/2 + B) ∨ (c + d + min ((c+1)/2) Z < (c+1)/2 + B) ∨ (b + c + d + 2*min ((c+1)/2) Z < 2*((c+1)/2 + B))))
    (h2 : ((c + d + min ((d+1)/2) Z < (d+1)/2 + B) ∨ (d + e + min ((d+1)/2) Z < (d+1)/2 + B) ∨ (c + d + e + 2*min ((d+1)/2) Z < 2*((d+1)/2 + B))))
    (d0 : ((a + b + c < max b (max d ((b+c+d+1)/2)) + D) ∨ (c + d + e < max b (max d ((b+c+d+1)/2)) + D) ∨ (a + b + c + d + e < 2*(max b (max d ((b+c+d+1)/2)) + D)))) : False := by
  have l := (three_gap_cost hz ua ub uc h0).1
  have m := (three_gap_cost hz ub uc ud h1).1
  have r := (three_gap_cost hz uc ud ue h2).1
  have := vertical_lower vb hzB h0 (by omega)
  clear h0 h1 h2
  have noZ : Z=0 := by omega
  have lower : 2*k-1 ≤ a+b+c ∧ 2*k-1 ≤ c+d+e := by omega
  have upper : max b (max d ((b+c+d+1)/2)) ≤ 2*k-1 := by omega
  omega

/-- An empty interval at height two forces dominance on one side,
apart from the case of two empty outer gaps. -/
theorem empty_two {a b c d e : ℕ}
    (h : ((a + b + c < max b (max d ((b+c+d+1)/2)) + 0) ∨ (c + d + e < max b (max d ((b+c+d+1)/2)) + 0) ∨ (a + b + c + d + e < 2*(max b (max d ((b+c+d+1)/2)) + 0)))) :
    a+b+c < d ∨ d+e < b ∨ (a=0 ∧ e=0) := by
  omega

theorem empty_two_rev {b c d e f : ℕ}
    (h : ((b + c + d < max c (max e ((c+d+e+1)/2)) + 0) ∨ (d + e + f < max c (max e ((c+d+e+1)/2)) + 0) ∨ (b + c + d + e + f < 2*(max c (max e ((c+d+e+1)/2)) + 0)))) :
    d+e+f < c ∨ b+c < e ∨ (b=0 ∧ f=0) := by
  omega

set_option maxHeartbeats 800000 in
theorem gaps_5 {k A B D Z a b c d e f : ℕ} (hk : 2 ≤ k) (hn : a+b+c+d+e+f+5 = 4*k+3)
    (budget : A+B+D ≤ k) (hz : Z ≤ 1) (hzB : Z ≤ B) (aa : 0<A ∨ Z=1)
    (ua : a ≤ 2*A+1) (ub : b ≤ 2*A+1) (uc : c ≤ 2*A+1) (ud : d ≤ 2*A+1) (ue : e ≤ 2*A+1) (uf : f ≤ 2*A+1)
    (vb : 0 < b ∨ Z=1) (vc : 0 < c ∨ Z=1) (vd : 0 < d ∨ Z=1) (ve : 0 < e ∨ Z=1)
    (h0 : ((a + b + min ((b+1)/2) Z < (b+1)/2 + B) ∨ (b + c + min ((b+1)/2) Z < (b+1)/2 + B) ∨ (a + b + c + 2*min ((b+1)/2) Z < 2*((b+1)/2 + B))))
    (h1 : ((b + c + min ((c+1)/2) Z < (c+1)/2 + B) ∨ (c + d + min ((c+1)/2) Z < (c+1)/2 + B) ∨ (b + c + d + 2*min ((c+1)/2) Z < 2*((c+1)/2 + B))))
    (h2 : ((c + d + min ((d+1)/2) Z < (d+1)/2 + B) ∨ (d + e + min ((d+1)/2) Z < (d+1)/2 + B) ∨ (c + d + e + 2*min ((d+1)/2) Z < 2*((d+1)/2 + B))))
    (h3 : ((d + e + min ((e+1)/2) Z < (e+1)/2 + B) ∨ (e + f + min ((e+1)/2) Z < (e+1)/2 + B) ∨ (d + e + f + 2*min ((e+1)/2) Z < 2*((e+1)/2 + B))))
    (d0 : ((a + b + c < max b (max d ((b+c+d+1)/2)) + D) ∨ (c + d + e < max b (max d ((b+c+d+1)/2)) + D) ∨ (a + b + c + d + e < 2*(max b (max d ((b+c+d+1)/2)) + D))))
    (d1 : ((b + c + d < max c (max e ((c+d+e+1)/2)) + D) ∨ (d + e + f < max c (max e ((c+d+e+1)/2)) + D) ∨ (b + c + d + e + f < 2*(max c (max e ((c+d+e+1)/2)) + D)))) : False := by
  have l := three_gap_cost hz ua ub uc h0
  have m := (three_gap_cost hz ub uc ud h1).1
  have n := (three_gap_cost hz uc ud ue h2).1
  have r := three_gap_cost hz ud ue uf h3
  have hB := vertical_lower vb hzB h0 (by omega)
  clear h0 h1 h2 h3
  have upper : Z+D ≤ 1 := by clear d0 d1; omega
  by_cases hd : D=0
  · rw [hd] at d0 d1
    have a0 := empty_two d0
    have a1 := empty_two_rev d1
    clear d0 d1 aa
    obtain ⟨l,_⟩ := l
    obtain ⟨r,_⟩ := r
    omega
  · clear d1
    have ends : a+b+c=2*k-1 ∧ d+e+f=2*k-1 := by clear d0; omega
    have eq : b=2*A+1 ∧ e=2*A+1 := by clear d0; omega
    have first : 3 ≤ b ∧ b=e ∧ c ≤ f ∧ d ≤ a := by clear d0; omega
    have lo : max b (max d ((b+c+d+1)/2)) + 1 ≤ b+d+c/2 := by omega
    have hi : 2*(b+d+c/2) ≤ a+b+c+d+e := by omega
    omega

/-- Any obstruction of mixed nonalternating shape must have at least six
copies of each letter. Only the first three vertical fibres are needed. -/
theorem six_letters {k r s : ℕ} {p : ℕ → ℕ} {S : Set (ℕ × ℕ)}
    (hn : r+s = 4*k+3) (ho : p 0 = 0) (he : p (4*k+3) = s)
    (hs : ∀ i < 4*k+3, p (i+1) = p i ∨ p (i+1) = p i+1)
    (hf : S.Finite) (hc : S.ncard = k)
    (hp : ∀ x y, (x,y) ∈ S ↔ 0 < x+y ∧ ∃ i, i+2*(x+y) ≤ 4*k+3 ∧
      p (i+(x+y)) = p i + y ∧ p (i+2*(x+y)) = p i + 2*y)
    (double : (1,0) ∈ S ∨ (0,1) ∈ S)
    (hk : 2 ≤ k) (hsmall : 2 ≤ s) : 6 ≤ s := by
  obtain ⟨h,h0,last,hm,_,hp'⟩ := oriented_rows he hn ho hs hp
  let g := fun i => h (i+1)-h i
  have gg (i : ℕ) : h (i+1)=h i + g i := by
    have := hm (show i ≤ i+1 by omega)
    dsimp [g]; omega
  have partial_sum (i : ℕ) : h i = ∑ j ∈ Finset.range i, g j := by
    induction i with
    | zero => simp [h0]
    | succ i ih => rw [Finset.sum_range_succ,gg i,ih]
  have sum : (∑ j ∈ Finset.range (s+1), g j) + s = 4*k+3 := by
    rw [←partial_sum,last,hn]
  obtain ⟨A,B,D,Z,budget,hz,hzB,aa,u,v,one,two⟩ := first_rows hm hp' hf hc double g gg
  by_contra! few
  rcases show s=2 ∨ s=3 ∨ s=4 ∨ s=5 by omega with rfl|rfl|rfl|rfl
  · have eq : g 0+g 1+g 2+2=4*k+3 := by
      simpa [Finset.sum_range_succ] using sum
    exact gaps_2 hk eq budget hz hzB aa
      (u 0 (by omega)) (u 1 (by omega)) (u 2 (by omega))
      (v 1 (by omega) (by omega))
      (one 0 (by omega))
  · have eq : g 0+g 1+g 2+g 3+3=4*k+3 := by
      simpa [Finset.sum_range_succ] using sum
    exact gaps_3 hk eq budget hz hzB aa
      (u 0 (by omega)) (u 1 (by omega)) (u 2 (by omega)) (u 3 (by omega))
      (v 1 (by omega) (by omega)) (v 2 (by omega) (by omega))
      (one 0 (by omega)) (one 1 (by omega))
  · have eq : g 0+g 1+g 2+g 3+g 4+4=4*k+3 := by
      simpa [Finset.sum_range_succ] using sum
    exact gaps_4 hk eq budget hz hzB aa
      (u 0 (by omega)) (u 1 (by omega)) (u 2 (by omega)) (u 3 (by omega)) (u 4 (by omega))
      (v 1 (by omega) (by omega)) (v 2 (by omega) (by omega)) (v 3 (by omega) (by omega))
      (one 0 (by omega)) (one 1 (by omega)) (one 2 (by omega))
      (two 0 (by omega))
  · have eq : g 0+g 1+g 2+g 3+g 4+g 5+5=4*k+3 := by
      simpa [Finset.sum_range_succ] using sum
    exact gaps_5 hk eq budget hz hzB aa
      (u 0 (by omega)) (u 1 (by omega)) (u 2 (by omega)) (u 3 (by omega)) (u 4 (by omega)) (u 5 (by omega))
      (v 1 (by omega) (by omega)) (v 2 (by omega) (by omega)) (v 3 (by omega) (by omega)) (v 4 (by omega) (by omega))
      (one 0 (by omega)) (one 1 (by omega)) (one 2 (by omega)) (one 3 (by omega))
      (two 0 (by omega)) (two 1 (by omega))

/-- A missing horizontal step forces strict separation of the interval of
endpoint sums from twice the middle row. The only exception is an odd singleton
which straddles the middle row without containing a doubled integer. -/
theorem sign_options {r a : ℕ} {h : ℕ → ℕ} {T : Set (ℕ × ℕ)}
    (hm : Monotone h) (spec : ∀ x y, (x,y) ∈ T ↔ 0 < x+y ∧ ∃ i j, i+2*x ≤ r ∧ h i ≤ j ∧ j ≤ h (i+1) ∧
      h (i+x) ≤ j+y ∧ j+y ≤ h (i+x+1) ∧
      h (i+2*x) ≤ j+2*y ∧ j+2*y ≤ h (i+2*x+1))
    (ha : 0 < a) (missing : ∀ b, (a,b) ∉ T)
    (i : ℕ) (hi : i+2*a ≤ r) :
    2*h (i+a+1) < h i+h (i+2*a) ∨ h (i+1)+h (i+2*a+1) < 2*h (i+a) ∨
      h i = h (i+1) ∧ h (i+2*a) = h (i+2*a+1) ∧
      (h i+h (i+2*a))%2 = 1 ∧
      2*h (i+a) < h i+h (i+2*a) ∧ h i+h (i+2*a) < 2*h (i+a+1) := by
  have := hm (show i ≤ i+1 by omega)
  have := hm (show i+1 ≤ i+a by omega)
  have := hm (show i+a ≤ i+a+1 by omega)
  have := hm (show i+a+1 ≤ i+2*a by omega)
  have := hm (show i+2*a ≤ i+2*a+1 by omega)
  have no (c : ℕ) (hc : h (i+a) ≤ c) (hc' : c ≤ h (i+a+1))
      (lo : h i+h (i+2*a) ≤ 2*c)
      (up : 2*c ≤ h (i+1)+h (i+2*a+1)) : False := by
    let j := max (h i) (2*c-h (i+2*a+1))
    have hh : h i ≤ j ∧ j ≤ h (i+1) := by omega
    have mid : j+(c-j)=c := by omega
    exact missing (c-j) ((spec _ _).mpr ⟨by omega,i,j,hi,hh.1,hh.2,
      by omega,by omega,by omega,by omega⟩)
  by_cases pos : 2*h (i+a+1) < h i+h (i+2*a)
  · exact Or.inl pos
  by_cases neg : h (i+1)+h (i+2*a+1) < 2*h (i+a)
  · exact Or.inr (Or.inl neg)
  right; right
  have lack : h (i+1)+h (i+2*a+1) < 2*((h i+h (i+2*a)+1)/2) := by
    by_contra! bad
    apply no (max (h (i+a)) ((h i+h (i+2*a)+1)/2)) <;> omega
  omega

/-- Strict separation is uniform up to reversal, or switches exactly once
at an odd singleton. -/
theorem sign_sweep {r a : ℕ} {h : ℕ → ℕ} {T : Set (ℕ × ℕ)}
    (hm : Monotone h) (spec : ∀ x y, (x,y) ∈ T ↔ 0 < x+y ∧ ∃ i j, i+2*x ≤ r ∧ h i ≤ j ∧ j ≤ h (i+1) ∧
      h (i+x) ≤ j+y ∧ j+y ≤ h (i+x+1) ∧
      h (i+2*x) ≤ j+2*y ∧ j+2*y ≤ h (i+2*x+1))
    (ha : 0 < a) (missing : ∀ b, (a,b) ∉ T) :
    (∀ i, i+2*a ≤ r → 2*h (i+a+1) < h i+h (i+2*a)) ∨
    (∀ i, i+2*a ≤ r → h (i+1)+h (i+2*a+1) < 2*h (i+a)) ∨
    ∃ z, z+2*a ≤ r ∧ h z = h (z+1) ∧ h (z+2*a) = h (z+2*a+1) ∧
      (h z+h (z+2*a))%2 = 1 ∧
      2*h (z+a) < h z+h (z+2*a) ∧ h z+h (z+2*a) < 2*h (z+a+1) ∧
      (∀ i, i < z → 2*h (i+a+1) < h i+h (i+2*a)) ∧
      ∀ i, z < i → i+2*a ≤ r → h (i+1)+h (i+2*a+1) < 2*h (i+a) := by
  classical
  let pos (i : ℕ) := 2*h (i+a+1) < h i+h (i+2*a)
  let neg (i : ℕ) := h (i+1)+h (i+2*a+1) < 2*h (i+a)
  have opts := sign_options hm spec ha missing
  have tail (z : ℕ) (hz : h (z+1)+h (z+2*a+1) < 2*h (z+a) ∨
      h (z+1)+h (z+2*a+1) < 2*h (z+a+1)) :
      ∀ i, z < i → i+2*a ≤ r → neg i := by
    have aux (i : ℕ) (hi : z ≤ i) (hi' : i+2*a ≤ r) :
        h (i+1)+h (i+2*a+1) < 2*h (i+a+1) := by
      induction i,hi using Nat.le_induction with
      | base =>
        have := hm (show z+a ≤ z+a+1 by omega)
        omega
      | succ j hj ih =>
        have hh := ih (by omega)
        rw [show j+2*a+1=j+1+2*a by omega,show j+a+1=j+1+a by omega] at hh
        have := opts (j+1) hi'
        have := hm (show j+1+a ≤ j+1+a+1 by omega)
        omega
    intro i hi hi'
    have hprev := aux (i-1) (by omega) (by omega)
    rw [show i-1+1=i by omega,show i-1+2*a+1=i+2*a by omega,
      show i-1+a+1=i+a by omega] at hprev
    have := opts i hi'
    have := hm (show i+a ≤ i+a+1 by omega)
    unfold neg
    omega
  by_cases all : ∀ i, i+2*a ≤ r → pos i
  · exact Or.inl all
  right
  push Not at all
  let z := Nat.find all
  have hz : z+2*a ≤ r ∧ ¬pos z := Nat.find_spec all
  have before (i : ℕ) (hi : i < z) : pos i := by
    by_contra! hbad
    exact Nat.find_min all hi ⟨by omega,hbad⟩
  rcases opts z hz.1 with hp|hn|odd
  · exact False.elim (hz.2 hp)
  · have zero : z=0 := by
      by_contra! h
      have prev := before (z-1) (by omega)
      unfold pos at prev
      rw [show z-1+a+1=z+a by omega] at prev
      have := hm (show z-1 ≤ z+1 by omega)
      have := hm (show z-1+2*a ≤ z+2*a+1 by omega)
      omega
    left
    intro i hi
    by_cases he : i=z
    · rw [he]; exact hn
    · exact tail z (Or.inl hn) i (by omega) hi
  · right
    obtain ⟨hl,hr,hodd,low,high⟩ := odd
    exact ⟨z,hz.1,hl,hr,hodd,low,high,before,tail z (Or.inr (by omega))⟩

/-- A stretch of equal column heights contributes a ray of displacements.
At the last column one uses the tops of columns shifted one step to the left. -/
theorem constant_stretch {h : ℕ → ℕ} {r g l i : ℕ} {T : Set (ℕ × ℕ)}
    (hm : Monotone h) (incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T)
    (hl : l ≤ r) (hi : i+l ≤ r+1) (hh : ∀ t < l, h (i+t+1) = h (i+t)+g)
    (x : ℕ) (hx : 0 < x) (hx' : 2*x ≤ l) : (x,x*g) ∈ T := by
  have lin (t : ℕ) (ht : t ≤ l) : h (i+t) = h i + t*g := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show i+t.succ=i+t+1 by omega,hh t (by omega),ih (by omega),Nat.succ_mul]
      omega
  have e1 := lin x (by omega)
  have e2 := lin (2*x) hx'
  rw [Nat.mul_assoc] at e2
  by_cases fit : i+2*x ≤ r
  · have := hm (show i ≤ i+1 by omega)
    have := hm (show i+x ≤ i+x+1 by omega)
    have := hm (show i+2*x ≤ i+2*x+1 by omega)
    apply incl i (h i) x (x*g) <;> omega
  · have := hm (show i-1 ≤ i by omega)
    have := hm (show i-1+x ≤ i+x by omega)
    have := hm (show i-1+2*x ≤ i+2*x by omega)
    apply incl (i-1) (h i) x (x*g) <;>
      (try simp only [show i-1+1=i by omega,show i-1+x+1=i+x by omega,
        show i-1+2*x+1=i+2*x by omega]) <;> omega

/-- Different integer slopes give disjoint rays. Taking one stretch for
each gap size, a critical word can cover at most 2k+2 columns. -/
theorem stretch_budget {h : ℕ → ℕ} {r k : ℕ} {T : Set (ℕ × ℕ)}
    (hm : Monotone h) (incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T)
    (hf : T.Finite) (hc : T.ncard=k) :
    ∀ (G : ℕ) (m : ℕ → ℕ), (∃ i ≤ r, h i+G ≤ h (i+1)) →
      (∀ g ≤ G, m g ≤ r ∧ ∃ i, i+m g ≤ r+1 ∧
        ∀ t < m g, h (i+t+1) = h (i+t)+g) →
      G/2 + (∑ g ∈ Finset.range (G+1), m g/2) ≤ k ∧
        (∑ g ∈ Finset.range (G+1), m g) ≤ 2*k+2 := by
  classical
  rintro G m ⟨i,hi,hG⟩ runs
  let U := Finset.range (G+1)
  let F := hf.toFinset
  let V := F.filter (fun v => v.1=0)
  let P := F.filter (fun v => ¬v.1=0)
  let slope := fun v : ℕ × ℕ => v.2 / v.1
  have card : V.card + P.card=k := by
    have he : F.card=k := by
      rw [←Set.ncard_coe_finset]
      simpa [F] using hc
    exact (Finset.card_filter_add_card_filter_not (s:=F) (fun v => v.1=0)).trans he
  have pure : G/2 ≤ V.card := by
    have sub : ∀ y ∈ Set.Icc 1 (G/2), (0,y) ∈ (V : Set _) := by
      rintro y ⟨hy,hy'⟩
      have he : (0,y) ∈ T := by
        apply incl i (h i) 0 y <;> (try simp only [Nat.mul_zero,Nat.add_zero]) <;> omega
      simp [V,F,he]
    have hb := Set.ncard_le_ncard_of_injOn (fun y => (0,y)) sub
      (fun _ _ _ _ eq => congrArg Prod.snd eq) V.finite_toSet
    simpa [Set.ncard_Icc_nat] using hb
  have part (g : ℕ) (hg : g ∈ U) : m g / 2 ≤ (P.filter (fun v => slope v=g)).card := by
    obtain ⟨hl,j,hj,hc'⟩ := runs g (by have := Finset.mem_range.mp hg; omega)
    have sub : ∀ x ∈ Set.Icc 1 (m g/2), (x,x*g) ∈
        ((P.filter (fun v => slope v=g)) : Set _) := by
      rintro x ⟨hx,hx'⟩
      have hit := constant_stretch hm incl hl hj hc' x hx (by omega)
      have hp : 0 < x := hx
      simp [P,F,hit,slope,hp.ne',Nat.mul_div_cancel_left g hp]
    have hb := Set.ncard_le_ncard_of_injOn (fun x => (x,x*g)) sub
      (fun _ _ _ _ eq => congrArg Prod.fst eq) (Finset.finite_toSet _)
    rwa [Set.ncard_Icc_nat,Nat.add_sub_cancel,Set.ncard_coe_finset] at hb
  have used := Finset.sum_le_sum part
  rw [Finset.sum_card_fiberwise_eq_card_filter P U slope] at used
  have pos := used.trans (Finset.card_filter_le _ _)
  have charge : (∑ g ∈ U, m g) ≤ ∑ g ∈ U, (2*(m g/2)+1) := by
    apply Finset.sum_le_sum
    intro g hg
    omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    show U.card=G+1 by exact Finset.card_range _,smul_eq_mul,Nat.mul_one] at charge
  change G/2 + (∑ g ∈ U, m g/2) ≤ k ∧ (∑ g ∈ U, m g) ≤ 2*k+2
  omega

/-- A gap size must return after a different size. Thus the gap sequence
cannot be monotone in either direction or even a reordering of constant
blocks with all block values distinct. -/
theorem repeated_gap {k r s : ℕ} {h : ℕ → ℕ}
    (hs : 6 ≤ s) (hr : s ≤ r) (hn : r+s=4*k+3)
    (h0 : h 0=0) (he : h (r+1)=s) (hm : Monotone h)
    (cost : ∀ (G : ℕ) (m : ℕ → ℕ), (∃ i ≤ r, h i+G ≤ h (i+1)) →
      (∀ g ≤ G, m g ≤ r ∧ ∃ i, i+m g ≤ r+1 ∧
        ∀ t < m g, h (i+t+1) = h (i+t)+g) →
      G/2 + (∑ g ∈ Finset.range (G+1), m g/2) ≤ k ∧
        (∑ g ∈ Finset.range (G+1), m g) ≤ 2*k+2) :
    ∃ i j l, i < j ∧ j < l ∧ l ≤ r ∧
      h (i+1)-h i = h (l+1)-h l ∧ h (i+1)-h i ≠ h (j+1)-h j := by
  classical
  let g := fun i => h (i+1)-h i
  have eq (i : ℕ) : h (i+1)=h i + g i := by
    have := hm (show i ≤ i+1 by omega)
    dsimp only [g]; omega
  by_contra bad
  have cluster (i j l : ℕ) (hi : i ≤ j) (hj : j ≤ l) (hl : l ≤ r)
      (e : g i=g l) : g i=g j := by
    by_cases h1 : i=j
    · rw [h1]
    by_cases h2 : j=l
    · rwa [h2]
    by_contra hne
    exact bad ⟨i,j,l,by omega,by omega,hl,e,hne⟩
  let R := Finset.range (r+1)
  obtain ⟨z,hz,top⟩ := Finset.exists_max_image R g (by simp [R])
  let G := g z
  let F := fun d => R.filter (fun i => g i=d)
  let m := fun d => (F d).card
  have mass : (∑ d ∈ Finset.range (G+1),m d) = r+1 := by
    unfold m F
    rw [Finset.sum_card_fiberwise_eq_card_filter R (Finset.range (G+1)) g,
      Finset.filter_true_of_mem (by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (top i hi)))]
    exact Finset.card_range _
  have fits (d : ℕ) : ∃ i, i+m d ≤ r+1 ∧ ∀ t < m d, h (i+t+1) = h (i+t)+d := by
    by_cases empty : m d=0
    · exact ⟨0,by omega,fun t ht => by omega⟩
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (F d) id (Finset.card_pos.mp
      (show 0 < m d by omega))
    have lo (j : ℕ) (hj : j ∈ F d) : i ≤ j := hmin j hj
    have up (j : ℕ) (hj : j ∈ F d) : j ≤ r :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have sub : F d ⊆ Finset.Icc i r := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨lo j hj,up j hj⟩
    have cnt := Finset.card_le_card sub
    rw [Nat.card_Icc] at cnt
    change m d ≤ _ at cnt
    refine ⟨i,by omega,?_⟩
    intro t ht
    have beyond : ∃ j ∈ F d, i+t ≤ j := by
      by_contra! no
      have sub' : F d ⊆ Finset.Ico i (i+t) := by
        intro j hj
        exact Finset.mem_Ico.mpr ⟨lo j hj,no j hj⟩
      have c := Finset.card_le_card sub'
      rw [Nat.card_Ico] at c
      change m d ≤ _ at c
      omega
    obtain ⟨j,hj,hij⟩ := beyond
    have gi := (Finset.mem_filter.mp hi).2
    have gj := (Finset.mem_filter.mp hj).2
    have same := cluster i (i+t) j (by omega) hij (up j hj) (gi.trans gj.symm)
    rw [eq (i+t),←same,gi]
  have short (d : ℕ) : m d ≤ r := by
    by_contra! large
    obtain ⟨i,hi,run⟩ := fits d
    have zi : i=0 := by omega
    subst i
    simp only [Nat.zero_add] at run
    have aff (t : ℕ) (ht : t ≤ r+1) : h t=t*d := by
      induction t with
      | zero => simp [h0]
      | succ t ih =>
        rw [run t (by omega),ih (by omega),Nat.succ_mul]
    have ht := aff (r+1) le_rfl
    by_cases zd : d=0
    · rw [zd,Nat.mul_zero] at ht
      omega
    · have := Nat.mul_le_mul_left (r+1) (by omega : 1 ≤ d)
      omega
  have charged := (cost G m ⟨z,Nat.le_of_lt_succ (Finset.mem_range.mp hz),(eq z).symm.le⟩
    (fun d _ => ⟨short d,fits d⟩)).2
  omega

/-- Separated intervals. When every comparison at the same horizontal scale
is strictly convex, prove a lower bound for the number of labels of nonempty
intervals. There are three lower and three upper bounds on y. -/
def H1 : Prop :=
  ∀ (k r s a : ℕ) (h : ℕ → ℕ), 6 ≤ s → s ≤ r → r+s = 4*k+3 →
    h 0 = 0 → h (r+1) = s → Monotone h → 0 < a → a ≤ k →
    (∀ i, i+2*a ≤ r → 2*h (i+a+1) < h i+h (i+2*a)) →
    (∀ (G : ℕ) (m : ℕ → ℕ), (∃ i ≤ r, h i+G ≤ h (i+1)) →
      (∀ g ≤ G, m g ≤ r ∧ ∃ i, i+m g ≤ r+1 ∧
        ∀ t < m g, h (i+t+1) = h (i+t)+g) →
      G/2 + (∑ g ∈ Finset.range (G+1), m g/2) ≤ k ∧
        (∑ g ∈ Finset.range (G+1), m g) ≤ 2*k+2) →
    (∃ i j l, i < j ∧ j < l ∧ l ≤ r ∧
      h (i+1)-h i = h (l+1)-h l ∧ h (i+1)-h i ≠ h (j+1)-h j) →
    k < {v : ℕ × ℕ | let x := v.1; let y := v.2;
      0 < x+y ∧ ∃ i, i+2*x ≤ r ∧
      h (i+x) ≤ h (i+1)+y ∧ h (i+2*x) ≤ h (i+x+1)+y ∧
      h (i+2*x) ≤ h (i+1)+2*y ∧ h i+y ≤ h (i+x+1) ∧
      h (i+x)+y ≤ h (i+2*x+1) ∧ h i+2*y ≤ h (i+2*x+1)}.ncard

/-- One switch. Rule out a critical catalogue when a single odd singleton
separates the two strict regions. Here every label must survive all five
trimmings and both coordinate projections have a constrained first hole. -/
def H2 : Prop :=
  ∀ (k r s a z : ℕ) (h : ℕ → ℕ) (T : Set (ℕ × ℕ)),
    let hit := fun i j x y : ℕ => 0 < x+y ∧ i+2*x ≤ r ∧ h i ≤ j ∧ j ≤ h (i+1) ∧
      h (i+x) ≤ j+y ∧ j+y ≤ h (i+x+1) ∧
      h (i+2*x) ≤ j+2*y ∧ j+2*y ≤ h (i+2*x+1)
    6 ≤ s → s ≤ r → r+s = 4*k+3 →
    h 0 = 0 → h (r+1) = s → Monotone h →
    (∀ (G : ℕ) (m : ℕ → ℕ), (∃ i ≤ r, h i+G ≤ h (i+1)) →
      (∀ g ≤ G, m g ≤ r ∧ ∃ i, i+m g ≤ r+1 ∧
        ∀ t < m g, h (i+t+1) = h (i+t)+g) →
      G/2 + (∑ g ∈ Finset.range (G+1), m g/2) ≤ k ∧
        (∑ g ∈ Finset.range (G+1), m g) ≤ 2*k+2) →
    (∃ i j l, i < j ∧ j < l ∧ l ≤ r ∧
      h (i+1)-h i = h (l+1)-h l ∧ h (i+1)-h i ≠ h (j+1)-h j) →
    T.Finite → T.ncard = k →
    ((1,0) ∈ T ∨ (0,1) ∈ T) →
    (∃ x y, (x,y) ∈ T ∧ 0 < x ∧ 0 < y) →
    (∀ i j x y, hit i j x y → (x,y) ∈ T) →
    (∀ x y, (x,y) ∈ T → ∀ d ≤ 4, ∃ i j, hit i j x y ∧
      d ≤ i+j ∧ i+j+2*(x+y) ≤ d+(4*k-1)) →
    0 < a → a ≤ k → (∀ b, (a,b) ∉ T) →
    (∀ x, 0 < x → x < a → ∃ y, (x,y) ∈ T) →
    (∀ u, (2*u+1)*a ≤ r → u*u ≤ s) →
    (∃ b, 0 < b ∧ b ≤ k ∧ (∀ x, (x,b) ∉ T) ∧
      (∀ y, 0 < y → y < b → ∃ x, (x,y) ∈ T) ∧
      ∀ u, (2*u+1)*b ≤ s → u*u ≤ r) →
    z+2*a ≤ r →
    h z = h (z+1) → h (z+2*a) = h (z+2*a+1) →
      (h z+h (z+2*a))%2 = 1 →
      2*h (z+a) < h z+h (z+2*a) → h z+h (z+2*a) < 2*h (z+a+1) →
    (∀ i, i < z → 2*h (i+a+1) < h i+h (i+2*a)) →
    (∀ i, z < i → i+2*a ≤ r → h (i+1)+h (i+2*a+1) < 2*h (i+a)) →
    False

theorem separated_lower (hsep : H1) {k r s a : ℕ} {h : ℕ → ℕ} {T : Set (ℕ × ℕ)}
    (hs : 6 ≤ s) (hr : s ≤ r) (hn : r+s = 4*k+3) (h0 : h 0=0)
    (hend : h (r+1)=s) (hm : Monotone h) (ha : 0 < a) (hk : a ≤ k)
    (hp : ∀ i, i+2*a ≤ r → 2*h (i+a+1) < h i+h (i+2*a))
    (ht : T.Finite)
    (incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T) :
    k < T.ncard := by
  by_cases done : k < T.ncard
  · exact done
  have stretch : ∀ (G : ℕ) (m : ℕ → ℕ), (∃ i ≤ r, h i+G ≤ h (i+1)) →
      (∀ g ≤ G, m g ≤ r ∧ ∃ i, i+m g ≤ r+1 ∧
        ∀ t < m g, h (i+t+1) = h (i+t)+g) →
      G/2 + (∑ g ∈ Finset.range (G+1), m g/2) ≤ k ∧
        (∑ g ∈ Finset.range (G+1), m g) ≤ 2*k+2 := by
    intro G m hi runs
    have := stretch_budget hm incl ht rfl G m hi runs
    omega
  have repeatGap := repeated_gap hs hr hn h0 hend hm stretch
  have lb := hsep k r s a h hs hr hn h0 hend hm ha hk hp stretch repeatGap
  refine lt_of_lt_of_le lb (Set.ncard_le_ncard ?_ ht)
  rintro ⟨x,y⟩ ⟨hpos,i,hi,l1,l2,l3,u1,u2,u3⟩
  have swap : ∀ i j u v : ℕ, i+2*v ≤ r → 0 < u+v →
      h i ≤ j → j ≤ h (i+1) →
      h (i+v) ≤ j+u → j+u ≤ h (i+v+1) →
      h (i+2*v) ≤ j+2*u → j+2*u ≤ h (i+2*v+1) →
      (u,v) ∈ Prod.swap ⁻¹' T := by
    intro i j u v he hp'
    exact incl i j v u (by omega) he
  exact interval_hit hm swap i x y hi (by omega) l1 l2 l3 u1 u2 u3

theorem reflected_lower (hsep : H1) {k r s a : ℕ} {h : ℕ → ℕ} {T : Set (ℕ × ℕ)}
    (hs : 6 ≤ s) (hr : s ≤ r) (hn : r+s = 4*k+3) (h0 : h 0=0)
    (hend : h (r+1)=s) (hm : Monotone h) (ha : 0 < a) (hk : a ≤ k)
    (hp : ∀ i, i+2*a ≤ r → h (i+1)+h (i+2*a+1) < 2*h (i+a))
    (ht : T.Finite) (spec : ∀ x y, (x,y) ∈ T ↔ 0 < x+y ∧ ∃ i j, i+2*x ≤ r ∧ h i ≤ j ∧ j ≤ h (i+1) ∧
      h (i+x) ≤ j+y ∧ j+y ≤ h (i+x+1) ∧
      h (i+2*x) ≤ j+2*y ∧ j+2*y ≤ h (i+2*x+1)) :
    k < T.ncard := by
  let g (i : ℕ) := s-h (r+1-i)
  have g0 : g 0=0 := by simp [g,hend]
  have ge : g (r+1)=s := by simp [g,h0]
  have gm : Monotone g := by
    intro i j hij
    exact Nat.sub_le_sub_left (hm (Nat.sub_le_sub_left hij _)) s
  have top (i : ℕ) : h (r+1-i) ≤ s := (hm (by omega : r+1-i ≤ r+1)).trans_eq hend
  have sep (i : ℕ) (hi : i+2*a ≤ r) : 2*g (i+a+1) < g i+g (i+2*a) := by
    have hb := hp (r-i-2*a) (by omega)
    rw [show r-i-2*a+1=r+1-(i+2*a) by omega,
      show r-i-2*a+2*a+1=r+1-i by omega,show r-i-2*a+a=r+1-(i+a+1) by omega] at hb
    have := top i
    have := top (i+2*a)
    have := top (i+a+1)
    unfold g
    omega
  apply separated_lower hsep hs hr hn g0 ge gm ha hk sep ht
  intro i j x y hpos hi l1 u1 l2 u2 l3 u3
  apply (spec _ _).mpr
  refine ⟨hpos,r-i-2*x,s-j-2*y,by omega,?_⟩
  rw [show r-i-2*x = r+1-(i+2*x+1) by omega,
    show r+1-(i+2*x+1)+1=r+1-(i+2*x) by omega,
    show r+1-(i+2*x+1)+x=r+1-(i+x+1) by omega,
    show r+1-(i+x+1)+1=r+1-(i+x) by omega,
    show r+1-(i+2*x+1)+2*x=r+1-(i+1) by omega,
    show r+1-(i+1)+1=r+1-i by omega]
  have := top i
  have := top (i+1)
  have := top (i+x)
  have := top (i+x+1)
  have := top (i+2*x)
  have := top (i+2*x+1)
  unfold g at l1 u1 l2 u2 l3 u3
  omega

theorem prefix_coordinate {p : ℕ → ℕ} {r n : ℕ} (h0 : p 0=0) (he : p n=r)
    (hs : ∀ i < n, p (i+1) = p i ∨ p (i+1) = p i+1)
    (j : ℕ) (hj : j ≤ n) : p j ≤ j ∧ p j ≤ r := by
  have lo : p j ≤ j := by
    induction j with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := hs i (by omega)
      omega
  have up (i : ℕ) (hi : j ≤ i) (hi' : i ≤ n) : p j ≤ p i := by
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have := ih (by omega)
      have := hs i (by omega)
      omega
  exact ⟨lo,(up n hj le_rfl).trans_eq he⟩

theorem path_witness {p h : ℕ → ℕ} {r n : ℕ} (h0 : p 0=0) (he : p n=r)
    (hs : ∀ i < n, p (i+1) = p i ∨ p (i+1) = p i+1)
    (bounds : ∀ i ≤ n, h (p i) ≤ i-p i ∧ i-p i ≤ h (p i+1))
    (x y t : ℕ) (ht : t+2*(x+y) ≤ n)
    (h1 : p (t+(x+y)) = p t+x) (h2 : p (t+2*(x+y)) = p t+2*x) :
    ∃ i j, i+j=t ∧ i+2*x ≤ r ∧ h i ≤ j ∧ j ≤ h (i+1) ∧
      h (i+x) ≤ j+y ∧ j+y ≤ h (i+x+1) ∧
      h (i+2*x) ≤ j+2*y ∧ j+2*y ≤ h (i+2*x+1) := by
  have := (prefix_coordinate h0 he hs t (by omega)).1
  have := (prefix_coordinate h0 he hs _ ht).2
  have b0 := bounds t (by omega)
  have b1 := bounds (t+(x+y)) (by omega)
  have b2 := bounds _ ht
  rw [h1] at b1
  rw [h2] at b2
  exact ⟨p t,t-p t,by omega,by omega,by omega⟩

theorem trim_to_prefix {w u : List Bool} (c : Bool) {x y d m : ℕ}
    (hu : u ∈ abSq ((w.drop d).take m))
    (hx : u.count c = 2*x) (hy : u.count (!c) = 2*y) :
    ∃ t, d ≤ t ∧ t+2*(x+y) ≤ d+m ∧
      (w.take (t+(x+y))).count c = (w.take t).count c+x ∧
      (w.take (t+2*(x+y))).count c = (w.take t).count c+2*x := by
  obtain ⟨i,l,b,_,hl,ls,cs,h1,h2⟩ := square_to_arith c hu
  have := total_counts u c
  have el : l=x+y := by omega
  have eb : b=x := by omega
  subst l b
  rw [List.length_take] at hl
  have sh (j : ℕ) (hj : j ≤ m) :
      (w.take (d+j)).count c = (w.take d).count c + (((w.drop d).take m).take j).count c := by
    rw [List.take_add,List.count_append,List.take_take,Nat.min_eq_left hj]
  refine ⟨d+i,by omega,by omega,?_,?_⟩
  · rw [Nat.add_assoc,sh _ (by omega),sh i (by omega),h1,Nat.add_assoc]
  · rw [Nat.add_assoc,sh _ (by omega),sh i (by omega),h2,Nat.add_assoc]

theorem spectrum_marks {w : List Bool} (c : Bool) {T : Set (ℕ × ℕ)}
    (hT : ∀ x y, (x,y) ∈ T ↔ ∃ u ∈ abSq w, u.count c = 2*x ∧ u.count (!c) = 2*y)
    (hm : ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u)
    (hd : ∃ a : Bool, [a,a] <:+: w) :
    ((1,0) ∈ T ∨ (0,1) ∈ T) ∧ ∃ x y, (x,y) ∈ T ∧ 0 < x ∧ 0 < y := by
  constructor
  · obtain ⟨a,ha⟩ := hd
    have hu : [a,a] ∈ abSq w := ⟨ha,1,by omega,by simp,by simp⟩
    by_cases h : a=c
    · left
      apply (hT 1 0).mpr
      subst a
      exact ⟨_,hu,by cases c <;> simp,by cases c <;> simp⟩
    · right
      apply (hT 0 1).mpr
      have he : a=(!c) := by cases a <;> cases c <;> simp_all
      subst a
      exact ⟨_,hu,by cases c <;> simp,by cases c <;> simp⟩
  · obtain ⟨u,hu,hf,ht⟩ := hm
    obtain ⟨_,_,x,_,_,_,hx,_⟩ := square_to_arith c hu
    obtain ⟨_,_,y,_,_,_,hy,_⟩ := square_to_arith (!c) hu
    have px := List.count_pos_iff.mpr (show c ∈ u by cases c <;> assumption)
    have py := List.count_pos_iff.mpr (show (!c) ∈ u by cases c <;> assumption)
    exact ⟨x,y,(hT _ _).mpr ⟨_,hu,hx,hy⟩,by omega,by omega⟩

theorem mixed_twice {w : List Bool} (c : Bool)
    (hm : ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) : 2 ≤ w.count c := by
  obtain ⟨u,hu,hf,ht⟩ := hm
  obtain ⟨_,_,x,_,_,_,hx,_⟩ := square_to_arith c hu
  have := List.count_pos_iff.mpr (show c ∈ u by cases c <;> assumption)
  obtain ⟨l,r,he⟩ := hu.1
  rw [←he,List.count_append,List.count_append]
  omega

set_option maxHeartbeats 2500000 in
theorem eliminate_stable (hsep : H1) (hsw : H2) {k : ℕ} {w : List Bool}
    (hk : 2 ≤ k) (hl : w.length = 4*k+3) (hc : numNonequiv w=k)
    (hmix : ∃ v ∈ abSq w, false ∈ v ∧ true ∈ v)
    (hd : ∃ a : Bool, [a,a] <:+: w)
    (stable : ∀ i ≤ 4, ∀ u ∈ abSq w, ∃ v ∈ abSq ((w.drop i).take (4*k-1)), u.Perm v) :
    False := by
  obtain ⟨c,major⟩ : ∃ c : Bool, w.count (!c) ≤ w.count c := by
    by_cases h : w.count true ≤ w.count false
    · exact ⟨false,h⟩
    · exact ⟨true,le_of_not_ge h⟩
  let r := w.count c
  let s := w.count (!c)
  have hn : r+s=4*k+3 := (total_counts w c).trans hl
  have hn' : s+r=4*k+3 := (Nat.add_comm _ _).trans hn
  obtain ⟨T,hf,ht,labels,tap⟩ := complete_spectrum w (!c)
  obtain ⟨S,fs,cs,labels',sap⟩ := complete_spectrum w c
  simp only [Bool.not_not] at labels
  rw [hl] at tap sap
  rw [hc] at ht cs
  let p (i : ℕ) := (w.take i).count c
  let q (i : ℕ) := (w.take i).count (!c)
  have p0 : p 0=0 := by simp [p]
  have q0 : q 0=0 := by simp [q]
  have pe : p (4*k+3)=r := by simp [p,←hl,r]
  have qe : q (4*k+3)=s := by simp [q,←hl,s]
  have ps := prefix_steps w c
  have qs := prefix_steps w (!c)
  rw [hl] at ps qs
  have swap (x y : ℕ) : (x,y) ∈ T ↔ (y,x) ∈ S := by
    rw [labels,labels']
    exact exists_congr (fun u => and_congr_right (fun _ => and_comm))
  obtain ⟨pure,mixed⟩ := spectrum_marks c labels hmix hd
  have revPure : (1,0) ∈ S ∨ (0,1) ∈ S :=
    pure.symm.imp (swap _ _).mp (swap _ _).mp
  have revMixed : ∃ x y, (x,y) ∈ S ∧ 0<x ∧ 0<y := by
    obtain ⟨x,y,hxy,hx,hy⟩ := mixed
    exact ⟨y,x,(swap x y).mp hxy,hy,hx⟩
  have many : 6 ≤ s := six_letters hn q0 qe qs hf ht tap pure hk (mixed_twice _ hmix)
  obtain ⟨a,ha,ak,missing,full,cost⟩ :=
    first_hole hn q0 qe qs hf ht tap mixed pure (mixed_twice _ hmix)
  obtain ⟨b,hb,bk,missing',full',cost'⟩ :=
    first_hole hn' p0 pe ps fs cs sap revMixed revPure (mixed_twice _ hmix)
  obtain ⟨h,h0,hend,hm,bounds,hits⟩ := oriented_rows pe hn' p0 ps sap
  have spec : ∀ x y, (x,y) ∈ T ↔ 0 < x+y ∧ ∃ i j, i+2*x ≤ r ∧ h i ≤ j ∧ j ≤ h (i+1) ∧
      h (i+x) ≤ j+y ∧ j+y ≤ h (i+x+1) ∧
      h (i+2*x) ≤ j+2*y ∧ j+2*y ≤ h (i+2*x+1) := by
    intro x y
    rw [swap]
    constructor
    · intro hs
      obtain ⟨hp,t,hi,h1,h2⟩ := (sap _ _).mp hs
      rw [Nat.add_comm y x] at hi h1 h2
      obtain ⟨i,j,_,hw⟩ := path_witness p0 pe ps bounds x y t hi h1 h2
      exact ⟨by omega,i,j,hw⟩
    · rintro ⟨hp,i,j,hi,h1,h2,h3,h4,h5,h6⟩
      exact hits i j y x hi (by omega) h1 h2 h3 h4 h5 h6
  have inc : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
    h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
    h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T := by
    intro i j x y hp hi h1 h2 h3 h4 h5 h6
    exact (spec _ _).mpr ⟨hp,i,j,hi,h1,h2,h3,h4,h5,h6⟩
  rcases sign_sweep hm spec ha missing with left|right|pivot
  · exact (lt_irrefl k) ((separated_lower hsep many major hn h0 hend hm ha ak left hf inc).trans_eq ht)
  · exact (lt_irrefl k) ((reflected_lower hsep many major hn h0 hend hm ha ak right hf spec).trans_eq ht)
  · obtain ⟨z,hz,le,re,odd,low,high,before,after⟩ := pivot
    have stretch := stretch_budget hm inc hf ht
    have repeatGap := repeated_gap many major hn h0 hend hm stretch
    refine hsw k r s a z h T many major hn h0 hend hm stretch repeatGap hf ht pure mixed ?_ ?_
      ha ak missing full cost ?_ hz le re odd low high before after
    · rintro i j x y ⟨hp,hij⟩
      exact (spec _ _).mpr ⟨hp,i,j,hij⟩
    · intro x y hxy d hh
      obtain ⟨u,hu,hx,hy⟩ := (labels x y).mp hxy
      obtain ⟨v,hv,hperm⟩ := stable d hh u hu
      obtain ⟨t,hd',ht',h1,h2⟩ := trim_to_prefix c hv
        ((hperm.count_eq c).symm.trans hx) ((hperm.count_eq (!c)).symm.trans hy)
      obtain ⟨i,j,hij,hw⟩ := path_witness p0 pe ps bounds x y t (by omega) h1 h2
      exact ⟨i,j,⟨((spec _ _).mp hxy).1,hw⟩,by omega,by omega⟩
    · refine ⟨b,hb,bk,fun x h => missing' x ((swap x b).mp h),?_,cost'⟩
      intro y hy hy'
      obtain ⟨x,hxy⟩ := full' y hy hy'
      exact ⟨x,(swap x y).mpr hxy⟩

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1_H2_R1.H2 := by
  intro hsep hsw
  have strong (k : ℕ) : ∀ w : List Bool, w.length = 4*k+3 → numNonequiv w ≤ k →
      (∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) →
      ∃ a : Bool, w = (List.replicate (2*k+1) [a,!a]).flatten ++ [a] := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro w hl hc hm
      rcases double_or_alt (j:=2*k+1) (by omega : w.length=2*(2*k+1)+1) with hd|ha
      · have hk := small_mixed hc hm hd
        have hw := stable_trim hk hl hc hm hd (ih (k-1) (by omega))
        obtain ⟨he,_,stable⟩ := stable_windows hk hl hw
        exact False.elim (eliminate_stable hsep hsw hk hl he hm hd stable)
      · exact ha
  intro k w hl hc hm
  exact strong k w hl hc.le hm

end OMA.R_oeis_a268084_R1_H2_R1_H2_R1

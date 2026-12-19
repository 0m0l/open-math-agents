import OMAStatements.S_oeis_a300392

/-!
# Arbitrarily late half-index terms in A300392

In the sequence registered by @jarrettbranch from https://oeis.org/A300392,
infinitely many terms are at least half of their one-based index, so the
range is infinite. If the quotient of the larger parity subtotal by the
current index stays bounded by C, the next terms come within C of their
one-based index infinitely often.

The quotient must keep changing. A constant quotient c would give centered
subtotals satisfying z(i+2) = z(i) + max(z(i)-c, z(i+1)). Two positive
coordinates cause superlinear growth. Two negative coordinates eventually
violate the lower bound on their maximum. In an alternating sign pattern
the negative coordinates increase by integral steps. The remaining affine
stationary trajectory is impossible for the seeded sequence by backwards
uniqueness and a quadratic bound on the sum already accumulated.

Two successive residues strictly below half their moduli force a constant
quotient between them. Thus the recurrence guarantees unbounded excursions.
The two residual questions ask for a first occurrence in the lower half of
a modulus and a subsequent return from each such occurrence.
-/

namespace OMA.R_oeis_a300392_R1

open OMA.S_oeis_a300392

private def subtotal (b : ℕ) (L : List ℕ) : ℕ :=
  (((List.range L.length).filter (fun i => i%2=b)).map (fun i => L.getD i 0)).sum

theorem get_last (L : List ℕ) (v : ℕ) : (L++[v]).getD L.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

theorem append_subtotal (b v : ℕ) (L : List ℕ) :
    subtotal b (L++[v])=subtotal b L + if L.length%2=b then v else 0 := by
  have map_eq :
      ((List.range L.length).filter (fun i => decide (i%2=b))).map (fun i => (L++[v]).getD i 0) =
      ((List.range L.length).filter (fun i => decide (i%2=b))).map (fun i => L.getD i 0) := by
    apply List.map_congr_left
    intro k hk
    have h := List.mem_range.mp (List.mem_filter.mp hk).1
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  unfold subtotal
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add,List.range_succ,
    List.filter_append,List.map_append,List.sum_append]
  rw [map_eq]
  by_cases h : L.length%2=b <;> simp [h]

theorem term_length (t : ℕ) : (terms t).length=t+1 := by
  induction t with
  | zero => rfl
  | succ n ih => simp [terms,ih]

/-- Before computing the term with one-based index t+2, U is the subtotal about to receive it. -/
private def U (t : ℕ) : ℕ := subtotal ((t+1)%2) (terms t)
private def V (t : ℕ) : ℕ := subtotal (t%2) (terms t)
private def M (t : ℕ) : ℕ := max (U t) (V t)
private def val (t : ℕ) : ℕ := M t % (t+2)
private def quotient (t : ℕ) : ℕ := M t / (t+2)

theorem list_step (t : ℕ) : terms (t+1)=terms t ++ [val t] := by
  change _++[max (subtotal 1 (terms t)) (subtotal 0 (terms t))%(t+2)]=_
  by_cases e : t%2=0
  · have e' : (t+1)%2=1 := by omega
    simp [val,M,U,V,e,e']
  · have h : t%2=1 := by omega
    have h' : (t+1)%2=0 := by omega
    simp [val,M,U,V,h,h',max_comm]

theorem registered_value (t : ℕ) : a (t+1)=val t := by
  unfold a
  rw [list_step,←term_length,get_last]

theorem swapU (t : ℕ) : U (t+1)=V t := by
  unfold U V
  rw [list_step,append_subtotal,term_length]
  have h : (t+1+1)%2=t%2 := by omega
  have h' : (t+1)%2≠t%2 := by omega
  simp [h,h']

theorem swapV (t : ℕ) : V (t+1)=U t+val t := by
  unfold V U
  rw [list_step,append_subtotal,term_length,if_pos rfl]

theorem value_decomposition (t : ℕ) : M t=quotient t*(t+2)+val t := by
  unfold quotient val
  simpa [mul_comm,add_comm] using (Nat.mod_add_div (M t) (t+2)).symm

theorem max_step (t : ℕ) : M t≤M (t+1) ∧ M (t+1)≤M t+val t := by
  simp only [M,swapU,swapV]
  omega

/-- A parity-free upper envelope for the two subtotals, plus positivity inherited from the seed. -/
theorem total_estimate (t : ℕ) :
    1≤U t+V t ∧ 2*(U t+V t)≤(t+2)*(t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have ht : val t < t+2 := Nat.mod_lt _ (by omega)
    rw [swapU,swapV]
    constructor
    · omega
    · nlinarith

end OMA.R_oeis_a300392_R1

namespace OMA.R_oeis_a300392_R1

/-- A constant quotient gives this centered, piecewise-linear recurrence. A trajectory
that grows at most linearly above and whose consecutive maximum is bounded below has
to reach the fixed point. At quotient zero the two coordinates are nonnegative subtotals. -/
theorem centered_rigidity (z : ℕ → ℤ) (c : ℤ) (B D : ℕ) (hc : 0≤c)
    (hc0 : c=0 → ∀ i, 0≤z i)
    (step : ∀ i, z (i+2)=z i+max (z i-c) (z (i+1)))
    (upper : ∀ i, z i ≤ (i:ℤ)+B)
    (lower : ∀ i, -(D:ℤ)≤ max (z i) (z (i+1))) :
    ∃ i, z i=0 ∧ z (i+1)=0 := by
  have fib (n : ℕ) : z n+z (n+1)≤z (n+2) := by rw [step]; omega
  have noPP (n : ℕ) (h0 : 0<z n) (h1 : 0<z (n+1)) : False := by
    have grow (m : ℕ) : ((m:ℤ)+1)^2 ≤ z (n+4*m) ∧ ((m:ℤ)+1)^2 ≤ z (n+4*m+1) := by
      induction m with
      | zero => simpa only [Nat.cast_zero,zero_add,one_pow,Nat.mul_zero,Nat.add_zero] using
          And.intro (show 1≤z n by omega) (show 1≤z (n+1) by omega)
      | succ m ih =>
        have h2 := fib (n+4*m)
        have h3 := fib (n+4*m+1)
        have h4 := fib (n+4*m+2)
        have h5 := fib (n+4*m+3)
        rw [Nat.mul_succ,←Nat.add_assoc]
        push_cast
        simp only [Nat.add_assoc,Nat.reduceAdd] at ih h2 h3 h4 h5 ⊢
        have hmul : (↑m+1+1:ℤ)^2 ≤ 5*((m:ℤ)+1)^2 := by nlinarith [sq_nonneg (m:ℤ),Int.natCast_nonneg m]
        constructor <;> linarith only [ih.1,ih.2,h2,h3,h4,h5,hmul,sq_nonneg ((m:ℤ)+1)]
    have h := (grow (n+B+5)).1
    have u := upper (n+4*(n+B+5))
    push_cast at h u
    nlinarith [sq_nonneg ((n:ℤ)+B)]
  have noNN (n : ℕ) (h0 : z n<0) (h1 : z (n+1)<0) : False := by
    have drop (m : ℕ) : z (n+2*m)≤ -1-(m:ℤ) ∧ z (n+2*m+1)≤ -1-(m:ℤ) := by
      induction m with
      | zero => simpa only [Nat.mul_zero,Nat.add_zero,Nat.cast_zero,sub_zero] using
          And.intro (show z n≤ -1 by omega) (show z (n+1)≤ -1 by omega)
      | succ m ih =>
        have h2 := step (n+2*m)
        have h3 := step (n+2*m+1)
        rw [Nat.mul_succ,←Nat.add_assoc]
        push_cast
        simp only [Nat.add_assoc,Nat.reduceAdd] at ih h2 h3 ⊢
        omega
    have hd := drop D
    have h := lower (n+2*D)
    omega
  by_contra! nf
  have npos (n : ℕ) : ¬(0≤z n ∧ 0≤z (n+1)) := by
    rintro ⟨a,b⟩
    have h2 := fib n
    have h3 := fib (n+1)
    have nt := nf n
    apply noPP (n+2) <;> simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 ⊢ <;> omega
  have nneg (n : ℕ) : ¬(z n≤0 ∧ z (n+1)≤0) := by
    rintro ⟨a,b⟩
    by_cases c0 : c=0
    · exact npos n ⟨hc0 c0 n,hc0 c0 (n+1)⟩
    have nt := nf n
    have h2 := step n
    have h3 := step (n+1)
    apply noNN (n+2) <;> simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 ⊢ <;> omega
  have alternate (n : ℕ) : (z n<0 ∧ 0<z (n+1)) ∨ (0<z n ∧ z (n+1)<0) := by
    have a := npos n; have b := nneg n; omega
  have start : ∃ n, z n<0 := by
    rcases alternate 0 with ⟨h,_⟩ | ⟨_,h⟩
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨n,hn⟩ := start
  have up (m : ℕ) : z n+(m:ℤ)≤z (n+2*m) ∧ z (n+2*m)<0 := by
    induction m with
    | zero => simpa using hn
    | succ m ih =>
      have a := alternate (n+2*m)
      have b := alternate (n+2*m+1)
      have t := fib (n+2*m)
      rw [Nat.mul_succ,←Nat.add_assoc]
      push_cast
      simp only [Nat.add_assoc,Nat.reduceAdd] at a b t ih ⊢
      omega
  have h := up ((-z n).toNat+1)
  omega

end OMA.R_oeis_a300392_R1

namespace OMA.R_oeis_a300392_R1

theorem quotient_ceiling (t : ℕ) : 2*quotient t≤t+2 := by
  have total := (total_estimate t).2
  have hmax : M t≤U t+V t := by unfold M; omega
  have h := value_decomposition t
  by_contra! hn
  have bad := Nat.mul_le_mul_right (t+2) (show t+3≤2*quotient t by omega)
  nlinarith

/-- Two successive residues strictly below half their moduli force a constant quotient. -/
theorem quotient_step (t : ℕ) (h : 2*val t<t+2) (h' : 2*val (t+1)<t+3) :
    quotient (t+1)=quotient t := by
  have hq := quotient_ceiling t
  have ht := value_decomposition t
  have hn := value_decomposition (t+1)
  have bounds := max_step t
  rcases lt_trichotomy (quotient (t+1)) (quotient t) with lo|eq|hi
  · have hh := Nat.mul_le_mul_right (t+3) (show quotient (t+1)+1≤quotient t by omega)
    nlinarith [bounds.1]
  · exact eq
  · have hh := Nat.mul_le_mul_right (t+3) (show quotient t+1≤quotient (t+1) by omega)
    nlinarith [bounds.2]

/-- The affine stationary trajectory never occurs in the registered sequence. -/
theorem no_stationary (t c : ℕ) : ¬ (U t=c*(t+3) ∧ V t=c*(t+4)) := by
  induction t with
  | zero =>
    change ¬ (0=c*3 ∧ 1=c*4)
    omega
  | succ t ih =>
    rintro ⟨hu,hv⟩
    have tot := (total_estimate (t+1)).2
    rw [hu,hv] at tot
    have wide : 3*c<t+2 := by
      by_contra! le
      have hh := Nat.mul_le_mul_right (t+3) le
      nlinarith
    rw [swapU] at hu
    rw [swapV] at hv
    have hprev : U t≤V t := by
      by_contra! hh
      have hi : c*(t+2)≤U t := by nlinarith
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi
      have dlt : d<t+2 := by nlinarith
      have ev : val t=d := by
        unfold val M
        rw [max_eq_left hh.le,hd,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt dlt]
      nlinarith
    have ev : val t=2*c := by
      unfold val M
      rw [max_eq_right hprev,hu]
      rw [show c*(t+1+3)=c*(t+2)+2*c by ring,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    exact ih ⟨by nlinarith,by simpa using hu⟩

end OMA.R_oeis_a300392_R1

namespace OMA.R_oeis_a300392_R1

/-- The quotient of the larger subtotal by the current index cannot stabilize on a tail. -/
theorem quotient_not_constant (N c : ℕ) (fixed : ∀ i, quotient (N+i)=c) : False := by
  let z (i : ℕ) : ℤ := (U (N+i):ℤ)-(c:ℤ)*((N:ℤ)+i+3)
  have u (i : ℕ) : (U (N+i):ℤ)= z i+(c:ℤ)*((N:ℤ)+i+3) := by simp [z]
  have v (i : ℕ) : (V (N+i):ℤ)= z (i+1)+(c:ℤ)*((N:ℤ)+i+4) := by
    rw [←swapU,Nat.add_assoc,u]
    push_cast
    ring
  have decomp (i : ℕ) : max (U (N+i):ℤ) (V (N+i):ℤ) =
      (c:ℤ)*((N:ℤ)+i+2)+(val (N+i):ℤ) := by
    have h := value_decomposition (N+i)
    rw [fixed] at h
    unfold M at h
    exact_mod_cast h
  have recurrence (i : ℕ) : z (i+2)=z i+max (z i-(c:ℤ)) (z (i+1)) := by
    have step0 := congrArg (fun n : ℕ => (n:ℤ)) (swapV (N+i))
    have h := decomp i
    rw [u,v] at h
    have uu := u i
    have vv := v (i+1)
    push_cast at step0 vv
    simp only [Nat.add_assoc,Nat.reduceAdd] at step0 vv
    by_cases cmp : z i-(c:ℤ)≤z (i+1)
    · rw [max_eq_right cmp]
      rw [max_eq_right (by nlinarith [cmp])] at h
      nlinarith
    · rw [max_eq_left (by omega : z (i+1)≤z i-(c:ℤ))]
      rw [max_eq_left (by nlinarith [cmp])] at h
      nlinarith
  have above (i : ℕ) : z i≤(i:ℤ)+(N+2:ℕ) := by
    have d := decomp i
    have ht : val (N+i)<N+i+2 := Nat.mod_lt _ (by omega)
    have htr : (val (N+i):ℤ)<(N:ℤ)+i+2 := by exact_mod_cast ht
    have hu := u i
    have hm := le_max_left (U (N+i):ℤ) (V (N+i):ℤ)
    push_cast
    nlinarith
  have below (i : ℕ) : -((2*c:ℕ):ℤ) ≤ max (z i) (z (i+1)) := by
    have d := decomp i
    rw [u,v] at d
    push_cast
    have p : (0:ℤ)≤val (N+i) := by positivity
    rcases le_total (z i+(c:ℤ)*((N:ℤ)+i+3)) (z (i+1)+(c:ℤ)*((N:ℤ)+i+4)) with h|h
    · rw [max_eq_right h] at d
      nlinarith [le_max_right (z i) (z (i+1))]
    · rw [max_eq_left h] at d
      nlinarith [le_max_left (z i) (z (i+1))]
  have zero (h : (c:ℤ)=0) (i : ℕ) : 0≤z i := by simp [z,h]
  obtain ⟨i,h0,h1⟩ := centered_rigidity z c (N+2) (2*c) (by positivity) zero recurrence above below
  have hu := u i
  have hv := v i
  rw [h0,zero_add] at hu
  rw [h1,zero_add] at hv
  apply no_stationary (N+i) c
  constructor
  · exact_mod_cast hu
  · exact_mod_cast hv

/-- In every tail some new term is at least half its one-based index. -/
theorem large_residues (N : ℕ) : ∃ t, N≤t ∧ t+2≤2*val t := by
  by_contra! h
  have fixed (i : ℕ) : quotient (N+i)=quotient N := by
    induction i with
    | zero => simp
    | succ i ih =>
      exact (quotient_step (N+i) (h _ (by omega)) (h _ (by omega))).trans ih
  exact quotient_not_constant N (quotient N) fixed

end OMA.R_oeis_a300392_R1

namespace OMA.R_oeis_a300392_R1

open OMA.S_oeis_a300392

/-- Every tail of a sequence of bounded quotients has a strict descent. -/
theorem bounded_quotient_drops (C N : ℕ) (bound : ∀ t, N≤t → quotient t≤C) :
    ∃ t, N≤t ∧ quotient (t+1)<quotient t := by
  by_contra! no
  have mono : Monotone (fun i => quotient (N+i)) :=
    monotone_nat_of_le_succ (fun i => no _ (by omega))
  have grow (i : ℕ) : ∃ j, i<j ∧ quotient (N+i)<quotient (N+j) := by
    by_contra! ng
    apply quotient_not_constant (N+i) (quotient (N+i))
    intro j
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.add_assoc]
      exact le_antisymm (ng _ (by omega)) (mono (by omega : i≤ i+(j+1)))
  have unc (k : ℕ) : ∃ i, k≤quotient (N+i) := by
    induction k with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,_,hj⟩ := grow i
      exact ⟨j,by omega⟩
  obtain ⟨j,hj⟩ := unc (C+1)
  have := bound (N+j) (by omega)
  omega

/-- If quotients stay bounded on a tail, terms come within that fixed bound of their
one-based index in every further tail. -/
theorem near_maximum (C N : ℕ) (b : ∀ t, N≤t → quotient t≤C) (K : ℕ) :
    ∃ t, K≤t ∧ t+2≤val t+C := by
  obtain ⟨i,hi,hdrop⟩ := bounded_quotient_drops C (max N K) (fun t ht => b _ (by omega))
  have prev := value_decomposition i
  have next := value_decomposition (i+1)
  have up := (max_step i).1
  have cap := b i (by omega)
  have down := Nat.mul_le_mul_right (i+3) (show quotient (i+1)+1≤quotient i by omega)
  exact ⟨i+1,by omega,by nlinarith⟩

theorem infinitely_many_large : {i : ℕ | i+1≤2*a i}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro K
  obtain ⟨t,ht,hv⟩ := large_residues K
  refine ⟨t+1,?_,by omega⟩
  change t+1+1 ≤ 2*a (t+1)
  rw [registered_value]
  omega

theorem range_infinite : (Set.range a).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro K
  obtain ⟨t,ht,hv⟩ := large_residues (2*K)
  exact ⟨val t,⟨t+1,registered_value t⟩,by omega⟩

/-- First appearance after the index has become more than twice the desired value. -/
def H1 : Prop := ∀ m : ℕ, ∃ t : ℕ, 2*m<t+2 ∧ M t ≡ m [MOD t+2]

/-- A hit below half its modulus returns at a strictly larger modulus. -/
def H2 : Prop := ∀ t : ℕ, 2*val t<t+2 → ∃ u : ℕ, t<u ∧ M u ≡ val t [MOD u+2]

theorem necessary (h : type_of% @OMA.S_oeis_a300392.main) : H1 ∧ H2 := by
  have late (m K : ℕ) : ∃ t, K<t ∧ val t=m := by
    obtain ⟨i,hi,gt⟩ := (h m).exists_gt (K+1)
    cases i with
    | zero => omega
    | succ t =>
      change a (t+1)=m at hi
      exact ⟨t,by omega,(registered_value t).symm.trans hi⟩
  constructor
  · intro m
    obtain ⟨t,ht,hm⟩ := late m (2*m)
    refine ⟨t,by omega,?_⟩
    change val t = m%(t+2)
    rwa [Nat.mod_eq_of_lt (by omega)]
  · intro t hsmall
    obtain ⟨u,hu,hv⟩ := late (val t) t
    refine ⟨u,hu,?_⟩
    change val u= val t%(u+2)
    rwa [Nat.mod_eq_of_lt (by omega)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300392.main := by
  intro h1 h2 m
  obtain ⟨t,ht,hm⟩ := h1 m
  have start : val t=m := by
    change val t=m%(t+2) at hm
    rwa [Nat.mod_eq_of_lt (by omega)] at hm
  have find (k : ℕ) : ∃ u, k≤u ∧ val u=m ∧ 2*m<u+2 := by
    induction k with
    | zero => exact ⟨t,by omega,start,ht⟩
    | succ k ih =>
      obtain ⟨u,hk,hu,small⟩ := ih
      obtain ⟨v,hv,congr⟩ := h2 u (by omega)
      change val v = val u % (v+2) at congr
      rw [hu,Nat.mod_eq_of_lt (by omega)] at congr
      exact ⟨v,by omega,congr,by omega⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro k
  obtain ⟨u,hk,hm,_⟩ := find k
  exact ⟨u+1,(registered_value u).trans hm,by omega⟩

end OMA.R_oeis_a300392_R1

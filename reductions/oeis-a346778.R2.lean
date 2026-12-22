import OMAStatements.S_oeis_a346778

-- Reduction oeis-a346778.R2 of A346778: Least k >= 1 such that {b(1), b(2), ..., b(k)} = {n, n-1, ..., n-k+1} and b(k+1) = n-k where b(1..n) is row n of A088643, or k = 0
-- Credit: @i-qedaudit

/-!
The sequence of M. F. Hasler records where a greedy prime-sum row first restarts.
The target asks for a positive restart at every start from 2 onward. Desk note
1060786 connects that universal claim to complete rows ending at 1. The other
proposed reduction, PR 163554, treats the prime first-move case.

Here short_formula decides all positive widths below eight, using only five
primality tests. The zero-density result applies even when the search width is
allowed to grow sublogarithmically. The progression result supplies explicit
blocks without short positive restarts. The last section reduces the remaining
starts to two properties of the greedy walk restricted to the vertices 2 to n.
The coverage and the primality of its endpoint plus one remain open.
-/

namespace CutLengths
open OMA.S_oeis_a346778 (a goodK candidates nextTerm rowAux row)

lemma next_info {n x y : ℕ} {used : Finset ℕ} (h : nextTerm n used x=some y) :
    y < n ∧ (y+x).Prime ∧ y∉used ∧ ∀ z, z<n → (z+x).Prime → z∉used → z≤y := by
  unfold nextTerm at h
  split at h
  next nonempty =>
    have eq := Option.some.inj h
    subst y
    have mem := Finset.mem_filter.mp (Finset.max'_mem _ nonempty)
    refine ⟨Finset.mem_range.mp mem.1,mem.2.1,mem.2.2,?_⟩
    intro z zn pr unused
    exact Finset.le_max' _ z (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr zn,pr,unused⟩)
  next => contradiction

lemma next_none_iff {n x : ℕ} {used : Finset ℕ} :
    nextTerm n used x=none ↔ ∀ z, z<n → (z+x).Prime → z∈used := by
  unfold nextTerm
  split
  next pos =>
    simp only [reduceCtorEq,false_iff]
    intro claimed
    obtain ⟨z,hz⟩ := pos
    obtain ⟨inRange,prime,absent⟩ := Finset.mem_filter.mp hz
    exact absent (claimed z (Finset.mem_range.mp inRange) prime)
  next empty =>
    simp only [true_iff]
    intro z zn prime
    by_contra unused
    exact empty ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr zn,prime,unused⟩⟩

lemma row_start {n : ℕ} (hn : 0 < n) :
    row n = match nextTerm n {n} n with
    | none => [n]
    | some y => n::y::rowAux n (n-1) (insert y {n}) y := by
  cases n with
  | zero => omega
  | succ n => simp only [row,rowAux,Nat.succ_sub_one]; cases nextTerm (n+1) {n+1} (n+1) <;> rfl

lemma pos_mem {n : ℕ} (hn : a n≠0) : a n∈goodK n := by
  unfold a at hn ⊢
  split
  next z => exact False.elim (hn (by rw [dif_pos z]))
  next z => exact Finset.min'_mem _ _

lemma cut_prime {n k : ℕ} (hk : k∈goodK n) :
    ∃ y, n-k ≤ y ∧ y<n ∧ (n+y).Prime ∧ nextTerm n {n} n=some y := by
  obtain ⟨rng,initial,atK⟩ := Finset.mem_filter.mp hk
  obtain ⟨kp,kn⟩ := Finset.mem_Icc.mp rng
  have np : 0<n := by omega
  cases h : nextTerm n {n} n with
  | none =>
    have eq : row n=[n] := by rw [row_start np,h]
    rw [eq,List.getElem?_eq_none (by simp; omega)] at atK
    contradiction
  | some y =>
    obtain ⟨yn,prime,_,_⟩ := next_info h
    refine ⟨y,?_,yn,by simpa [Nat.add_comm] using prime,rfl⟩
    have eq : row n = n::y::rowAux n (n-1) (insert y {n}) y := by rw [row_start np,h]
    by_cases one : k=1
    · subst k
      rw [eq] at atK
      have e : y=n-1 := Option.some.inj atK
      omega
    · obtain ⟨j,hj⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
      have mem : y∈((row n).take k).toFinset := by rw [eq,hj]; simp
      rw [initial] at mem
      have := (Finset.mem_Icc.mp mem).1
      omega

theorem no_short_cut {n K : ℕ}
    (gap : ∀ y, n-K ≤ y → y<n → ¬(n+y).Prime) : a n=0 ∨ K < a n := by
  by_cases zero : a n=0
  · exact Or.inl zero
  · right
    by_contra! short
    obtain ⟨y,lo,hi,pr,_⟩ := cut_prime (pos_mem zero)
    exact gap y (by omega) hi pr

end CutLengths

namespace CutLengths
open OMA.S_oeis_a346778 (a)

theorem block_progression (K L q j : ℕ) (hq : 1 ≤ q) (hj : j ≤ L) :
    let B := K+2*L+3
    let n := q*primorial B+(K+3)/2+j
    a n=0 ∨ K < a n := by
  dsimp only
  let B := K+2*L+3
  let z := q*primorial B
  let s := (K+3)/2
  let n := z+s+j
  change a n=0 ∨ K < a n
  apply no_short_cut
  intro y yl yr
  let d := n+y-2*z
  have zp : 0 < z := Nat.mul_pos hq (primorial_pos _)
  have sl : K+2 ≤ 2*s := by dsimp [s]; omega
  have sh : 2*s ≤ K+3 := by dsimp [s]; omega
  have dl : 2 ≤ d := by dsimp [d,n] at *; omega
  have dh : d ≤ B := by dsimp [d,n,B] at *; omega
  have sum : n+y=2*z+d := by dsimp [d,n] at *; omega
  let p := d.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega : d≠1)
  have pd : p ∣ d := Nat.minFac_dvd d
  have le : p ≤ d := Nat.le_of_dvd (by omega) pd
  have pp : p ∣ primorial B := pr.dvd_primorial_iff.mpr (le.trans dh)
  have dz : p ∣ z := dvd_mul_of_dvd_right pp q
  rw [sum]
  exact Nat.not_prime_of_dvd_of_lt (dvd_add (dvd_mul_of_dvd_right dz 2) pd) pr.two_le (by omega)

theorem arbitrarily_long_blocks (K L T : ℕ) :
    ∃ N ≥ T, ∀ j ≤ L, a (N+j)=0 ∨ K < a (N+j) := by
  let B := K+2*L+3
  refine ⟨(T+1)*primorial B+(K+3)/2,?_,?_⟩
  · have one : 1 ≤ primorial B := primorial_pos B
    have := Nat.mul_le_mul_left (T+1) one
    omega
  · intro j hj
    exact block_progression K L (T+1) j (by omega) hj

theorem logarithmic_blocks (K : ℕ) :
    ∃ N ≥ K, ∀ j ≤ K, N+j ≤ 4^(3*K+4) ∧ (a (N+j)=0 ∨ K < a (N+j)) := by
  let B := K+2*K+3
  let N := primorial B+(K+3)/2
  have lower : B ≤ primorial B := le_primorial_self
  have upper : primorial B ≤ 4^B := primorial_le_four_pow B
  refine ⟨N,?_,?_⟩
  · dsimp [N,B] at *
    omega
  · intro j hj
    constructor
    · have extra : (K+3)/2+j ≤ B := by dsimp [B]; omega
      have index : 3*K+4=B+1 := by dsimp [B]; omega
      rw [index,pow_succ]
      dsimp [N]
      omega
    · simpa [N,B] using block_progression K K 1 j (by decide) hj

end CutLengths

namespace CutLengths
open OMA.S_oeis_a346778 (a goodK nextTerm rowAux row)


lemma choose_original {n x y : ℕ} {used : Finset ℕ} (yn : y<n) (pr : (y+x).Prime)
    (yu : y∉used) (largest : ∀ z, z<n → (z+x).Prime → z∉used → z≤y) :
    nextTerm n used x=some y := by
  cases h : nextTerm n used x with
  | none => exact False.elim (yu ((next_none_iff.mp h) y yn pr))
  | some z =>
    obtain ⟨zn,zp,zu,maximal⟩ := next_info h
    exact congrArg some (Nat.le_antisymm (largest z zn zp zu) (maximal y yn pr yu))

lemma take_aux (n fuel i : ℕ) (hi : i≤fuel) (s : Finset ℕ) (x : ℕ) :
    (rowAux n fuel s x).take i = rowAux n i s x := by
  induction i generalizing fuel s x with
  | zero => simp [rowAux]
  | succ i ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [rowAux]
      cases h : nextTerm n s x with
      | none => simp
      | some y => simp [ih f (by omega)]

lemma translated_interval {B K k : ℕ} (kk : k≤K) (s : Finset ℕ) :
    s.image (B+·)=Finset.Icc (B+K-k+1) (B+K) ↔ s=Finset.Icc (K-k+1) K := by
  constructor
  · intro eq
    apply Finset.ext
    intro v
    have mem := Finset.ext_iff.mp eq (B+v)
    simp only [Finset.mem_image,Finset.mem_Icc] at mem
    constructor
    · intro h
      have := mem.mp ⟨v,h,rfl⟩
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro h
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
      obtain ⟨x,hx,e⟩ := mem.mpr ⟨by omega,by omega⟩
      have : x=v := by omega
      exact this ▸ hx
  · intro eq
    apply Finset.ext
    intro v
    simp only [eq,Finset.mem_image,Finset.mem_Icc]
    constructor
    · rintro ⟨x,⟨xl,xh⟩,rfl⟩
      omega
    · rintro ⟨lo,hi⟩
      exact ⟨v-B,⟨by omega,by omega⟩,by omega⟩

set_option maxRecDepth 30000 in
theorem short_formula (n : ℕ) (hn : 9 ≤ n) :
    (if a n ≤ 7 then a n else 0) =
    if (2*n-1).Prime then 1 else if (2*n-3).Prime ∧ (2*n-5).Prime then 4 else
    if (¬(2*n-3).Prime ∧ (2*n-5).Prime ∧ (2*n-7).Prime) ∨
       ((2*n-3).Prime ∧ ¬(2*n-5).Prime ∧ (2*n-7).Prime ∧ (2*n-9).Prime) then 6 else 0 := by
  let windowChoices (K : ℕ) (word used : Finset ℕ) (x : ℕ) : Finset ℕ :=
    (Finset.range K).filter fun y => y+x∈word ∧ y∉used
  let windowNext (K : ℕ) (word used : Finset ℕ) (x : ℕ) : Option ℕ :=
    if h : (windowChoices K word used x).Nonempty then some ((windowChoices K word used x).max' h) else none
  let windowTail (K : ℕ) (word : Finset ℕ) (f : ℕ) : Finset ℕ → ℕ → List ℕ :=
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → List ℕ) (fun _ _ => [])
      (fun _ prev used x => match windowNext K word used x with
        | none => []
        | some y => y::prev (insert y used) y) f
  have winStep (K : ℕ) (word : Finset ℕ) (f : ℕ) (used : Finset ℕ) (x : ℕ) :
      windowTail K word (f+1) used x = match windowNext K word used x with
      | none => []
      | some y => y::windowTail K word f (insert y used) y := rfl
  let goodAt (n k : ℕ) (r : List ℕ) : Prop :=
    (r.take k).toFinset=Finset.Icc (n-k+1) n ∧ r[k]?=some (n-k)
  let (n k : ℕ) (r : List ℕ) : Decidable (goodAt n k r) := by dsimp only [goodAt]; infer_instance
  let minOrZero (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0
  have win_some {K x y : ℕ} {word used : Finset ℕ} (h : windowNext K word used x=some y) :
      y<K ∧ y+x∈word ∧ y∉used ∧ ∀ z, z<K → z+x∈word → z∉used → z≤y := by
    dsimp only [windowNext] at h
    split at h
    next pos =>
      have e := Option.some.inj h
      subst y
      obtain ⟨yn,good,free⟩ := Finset.mem_filter.mp (Finset.max'_mem _ pos)
      exact ⟨Finset.mem_range.mp yn,good,free,fun z zn hm hu =>
        Finset.le_max' _ z (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr zn,hm,hu⟩)⟩
    next => contradiction
  have win_none {K x : ℕ} {word used : Finset ℕ} (h : windowNext K word used x=none)
      {y : ℕ} (yn : y<K) (pr : y+x∈word) : y∈used := by
    dsimp only [windowNext] at h
    split at h
    next => contradiction
    next empty =>
      by_contra absent
      exact empty ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr yn,pr,absent⟩⟩
  have lift_choice {B K x y : ℕ} {word used seen : Finset ℕ} (xk : x≤K)
      (mask : ∀ u < K, ∀ v ≤ K, u+v∈word ↔ ((B+u)+(B+v)).Prime)
      (agree : ∀ z, z≤K → (z∈used ↔ B+z∈seen)) (h : windowNext K word used x=some y) :
      nextTerm (B+K) seen (B+x)=some (B+y) := by
    obtain ⟨yk,ok,unused,maximal⟩ := win_some h
    apply choose_original (by omega) ((mask y yk x xk).mp ok) (fun hm => unused ((agree y yk.le).mpr hm))
    intro z zn pr zu
    by_cases lo : B≤z
    · let u := z-B
      have e : B+u=z := by dsimp [u]; omega
      have uk : u<K := by omega
      have eligible := (mask u uk x xk).mpr (by simpa only [e] using pr)
      have notUsed : u∉used := fun hm => zu (e ▸ (agree u uk.le).mp hm)
      have := maximal u uk eligible notUsed
      omega
    · omega
  have clip_tail (B K : ℕ) (word : Finset ℕ)
      (mask : ∀ u < K, ∀ v ≤ K, u+v∈word ↔ ((B+u)+(B+v)).Prime)
      (f : ℕ) (used seen : Finset ℕ) (x : ℕ) (xk : x≤K)
      (agree : ∀ z, z≤K → (z∈used ↔ B+z∈seen)) :
      (rowAux (B+K) f seen (B+x)).takeWhile (fun v => decide (B≤v)) =
        (windowTail K word f used x).map (B+·) := by
    induction f generalizing used seen x with
    | zero => rfl
    | succ f ih =>
      cases h : windowNext K word used x with
      | none =>
        cases realStep : nextTerm (B+K) seen (B+x) with
        | none => simp [rowAux,winStep,realStep,h]
        | some z =>
          have info := next_info realStep
          have low : ¬ B≤z := by
            intro high
            let y := z-B
            have eq : B+y=z := by dsimp [y]; omega
            have yk : y<K := by have := info.1; omega
            have pr := (mask y yk x xk).mpr (by simpa only [eq] using info.2.1)
            exact info.2.2.1 (eq ▸ (agree y yk.le).mp (win_none h yk pr))
          simp [rowAux,winStep,realStep,h,low]
      | some y =>
        have yk := (win_some h).1
        have realStep := lift_choice xk mask agree h
        have nextAgree (z : ℕ) (zk : z≤K) : z∈insert y used ↔ B+z∈insert (B+y) seen := by
          simp only [Finset.mem_insert,Nat.add_right_inj,agree z zk]
        have recur := ih (insert y used) (insert (B+y) seen) y yk.le nextAgree
        simp only [rowAux,winStep,h,realStep,List.map_cons,List.takeWhile_cons]
        simp [recur]
  have good_form (n k : ℕ) (r : List ℕ) : goodAt n k r ↔
      ∃ front rest : List ℕ, front.length=k ∧ front.toFinset=Finset.Icc (n-k+1) n ∧
        r=front++(n-k)::rest := by
    constructor
    · rintro ⟨covered,atK⟩
      have kl : k<r.length := by
        by_contra! high
        rw [List.getElem?_eq_none high] at atK
        contradiction
      have val : r[k]=n-k := by simpa [List.getElem?_eq_getElem kl] using atK
      refine ⟨r.take k,r.drop (k+1),by simp [Nat.min_eq_left kl.le],covered,?_⟩
      conv_lhs => rw [←List.take_append_drop k r]
      rw [List.drop_eq_getElem_cons kl,val]
    · rintro ⟨front,rest,rfl,covered,rfl⟩
      constructor
      · simpa using covered
      · simp
  have good_short (n k j : ℕ) (kj : k<j) (r : List ℕ) :
      goodAt n k (r.take j) ↔ goodAt n k r := by
    simp [goodAt,List.take_take,kj,Nat.min_eq_left kj.le]
  have good_clip {B n k : ℕ} (low : B≤n-k) (r : List ℕ) :
      goodAt n k (r.takeWhile (fun x => decide (B≤x))) ↔ goodAt n k r := by
    rw [good_form,good_form]
    constructor
    · rintro ⟨front,rest,len,covered,split⟩
      refine ⟨front,rest++r.dropWhile (fun x => decide (B≤x)),len,covered,?_⟩
      calc
        r = r.takeWhile (fun x => decide (B≤x))++r.dropWhile (fun x => decide (B≤x)) :=
          List.takeWhile_append_dropWhile.symm
        _ = _ := by rw [split]; simp [List.append_assoc]
    · rintro ⟨front,rest,len,covered,split⟩
      have large (x : ℕ) (hx : x∈front) : decide (B≤x)=true := by
        have mem : x∈front.toFinset := by simpa using hx
        rw [covered] at mem
        have lo := (Finset.mem_Icc.mp mem).1
        exact decide_eq_true (by omega)
      refine ⟨front,rest.takeWhile (fun x => decide (B≤x)),len,covered,?_⟩
      rw [split,List.takeWhile_append_of_pos large]
      simp [low]
  have good_map {B K k : ℕ} (kk : k≤K) (r : List ℕ) :
      goodAt (B+K) k (r.map (B+·)) ↔ goodAt K k r := by
    dsimp only [goodAt]
    have image (s : List ℕ) : (s.map (B+·)).toFinset = s.toFinset.image (B+·) := by ext v; simp
    rw [←List.map_take,image,translated_interval kk,List.getElem?_map]
    cases e : r[k]? with
    | none => simp
    | some y => simp; omega
  have good_window {B K k : ℕ} (bp : 1 ≤ B) (kp : 1 ≤ k) (kk : k≤K)
      (word : Finset ℕ)
      (mask : ∀ u<K, ∀ v≤K, u+v∈word ↔ ((B+u)+(B+v)).Prime) :
      k∈goodK (B+K) ↔ goodAt K k (K::windowTail K word K {K} K) := by
    have rng : k∈Finset.Icc 1 (B+K-1) := Finset.mem_Icc.mpr ⟨kp,by omega⟩
    have full : k∈goodK (B+K) ↔ goodAt (B+K) k (row (B+K)) := by simp [goodK,goodAt,rng]
    rw [full,←good_short (B+K) k (K+1) (by omega),←good_clip (B:=B) (by omega : B≤B+K-k)]
    have short : (row (B+K)).take (K+1) = (B+K)::rowAux (B+K) K {B+K} (B+K) := by
      simp [row,take_aux (B+K) (B+K) K (by omega)]
    have truncated := clip_tail B K word mask K {K} {B+K} K le_rfl (by simp)
    rw [short,List.takeWhile_cons_of_pos (by simp),truncated]
    apply (good_map kk (K::windowTail K word K {K} K))
  have subset_min (s : Finset ℕ) (K : ℕ) :
      minOrZero (s.filter (·≤K)) = if minOrZero s ≤ K then minOrZero s else 0 := by
    by_cases ne : s.Nonempty
    · have mem := Finset.min'_mem s ne
      by_cases small : s.min' ne ≤ K
      · have member : s.min' ne ∈ s.filter (·≤K) := Finset.mem_filter.mpr ⟨mem,small⟩
        have ne' : (s.filter (·≤K)).Nonempty := ⟨_,member⟩
        simp only [minOrZero,dif_pos ne,dif_pos ne',if_pos small]
        exact Nat.le_antisymm (Finset.min'_le _ _ member)
          (Finset.min'_le _ _ (Finset.mem_filter.mp (Finset.min'_mem _ ne')).1)
      · have empty : ¬(s.filter (·≤K)).Nonempty := by
          rintro ⟨v,hv⟩
          obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hv
          exact small ((Finset.min'_le s v hs).trans hk)
        simp [minOrZero,empty,ne,small]
    · have emp : s=∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [emp,minOrZero]
  have a_as_min (n : ℕ) : a n=minOrZero (goodK n) := by
    by_cases h : (goodK n).Nonempty
    · simp [a,minOrZero,h,Finset.card_ne_zero.mpr h]
    · simp [a,minOrZero,Finset.not_nonempty_iff_eq_empty.mp h]
  have window_value {B K : ℕ} (bp : 1 ≤ B) (word : Finset ℕ)
      (mask : ∀ u<K, ∀ v≤K, u+v∈word ↔ ((B+u)+(B+v)).Prime) :
      minOrZero ((Finset.Icc 1 K).filter fun k => goodAt K k (K::windowTail K word K {K} K)) =
        if a (B+K) ≤ K then a (B+K) else 0 := by
    rw [a_as_min,←subset_min]
    congr 1
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨kp,kk⟩,g⟩
      exact ⟨(good_window bp kp kk word mask).mpr g,kk⟩
    · rintro ⟨g,kk⟩
      have kp := (Finset.mem_Icc.mp (Finset.mem_filter.mp g).1).1
      exact ⟨⟨kp,kk⟩,(good_window bp kp kk word mask).mp g⟩
  have short_table : ∀ w∈((Finset.range 14).filter fun j => j%2=1).powerset,
      minOrZero ((Finset.Icc 1 7).filter fun k => goodAt 7 k (7::windowTail 7 w 7 {7} 7)) =
      if 13∈w then 1 else if 11∈w ∧ 9∈w then 4 else
      if (11∉w ∧ 9∈w ∧ 7∈w) ∨ (11∈w ∧ 9∉w ∧ 7∈w ∧ 5∈w) then 6 else 0 := by decide
  let B := n-7
  let w := (Finset.range 14).filter fun j => (2*B+j).Prime
  have mask (u : ℕ) (hu : u<7) (v : ℕ) (hv : v≤7) :
      u+v∈w ↔ ((B+u)+(B+v)).Prime := by
    simp only [w,Finset.mem_filter,Finset.mem_range,show u+v<14 by omega,true_and]
    rw [show (B+u)+(B+v) = 2*B+(u+v) by omega]
  have sub : w⊆(Finset.range 14).filter fun j => j%2=1 := by
    intro j hj
    obtain ⟨range,pr⟩ := Finset.mem_filter.mp hj
    obtain ⟨k,h⟩ := pr.odd_of_ne_two (by dsimp [B]; omega)
    exact Finset.mem_filter.mpr ⟨range,by omega⟩
  have value := window_value (B:=B) (K:=7) (by dsimp [B]; omega) w mask
  rw [show B+7=n by dsimp [B]; omega] at value
  rw [←value,short_table w (Finset.mem_powerset.mpr sub)]
  have entry (i : ℕ) (ih : i<14) : i∈w ↔ (2*n-(14-i)).Prime := by
    simp only [w,Finset.mem_filter,Finset.mem_range,ih,true_and]
    rw [show 2*B+i=2*n-(14-i) by dsimp [B]; omega]
  simp only [entry 13 (by decide),entry 11 (by decide),entry 9 (by decide),entry 7 (by decide),entry 5 (by decide)]

end CutLengths

namespace CutLengths
open OMA.S_oeis_a346778 (a)

theorem short_spectrum (n : ℕ) : a n=0 ∨ a n=1 ∨ a n=4 ∨ a n=6 ∨ 8≤a n := by
  by_cases small : n<9
  · have finite : ∀ j∈Finset.range 9, a j=0 ∨ a j=1 ∨ a j=4 ∨ a j=6 ∨ 8≤a j := by decide
    exact finite n (Finset.mem_range.mpr small)
  · have eq := short_formula n (by omega)
    by_cases short : a n≤7
    · rw [if_pos short] at eq
      split at eq
      · exact Or.inr (Or.inl eq)
      · split at eq
        · exact Or.inr (Or.inr (Or.inl eq))
        · split at eq
          · exact Or.inr (Or.inr (Or.inr (Or.inl eq)))
          · exact Or.inl eq
    · omega

end CutLengths

namespace CutLengths
open Filter
open OMA.S_oeis_a346778 (a)

theorem short_count_le (N K : ℕ) :
    ((Finset.range N).filter fun n => 0<a n ∧ a n≤K).card ≤ Nat.primeCounting (2*N)*K := by
  let primes := Nat.primesLE (2*N)
  let offsets := Finset.Icc 1 K
  have cover : ((Finset.range N).filter fun n => 0<a n ∧ a n≤K) ⊆
      Finset.image₂ (fun p j : ℕ => (p+j)/2) primes offsets := by
    intro n mem
    obtain ⟨ns,pos,short⟩ := Finset.mem_filter.mp mem
    have nN := Finset.mem_range.mp ns
    obtain ⟨y,lo,hi,pr,_⟩ := cut_prime (pos_mem pos.ne')
    apply Finset.mem_image₂.mpr
    refine ⟨n+y,Nat.mem_primesLE.mpr ⟨by omega,pr⟩,n-y,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have h := (Finset.card_le_card cover).trans (Finset.card_image₂_le ..)
  simpa [primes,offsets,Nat.primesLE_card_eq_primeCounting,Nat.card_Icc] using h

theorem short_proportion_bound (K : ℕ → ℕ) :
    ∀ᶠ N : ℕ in atTop,
    ((((Finset.range N).filter fun n => 0<a n ∧ a n≤K N).card : ℝ) / N) ≤
      (2*(Real.log 4+1))*((K N:ℝ)/Real.log (2*(N:ℝ))) := by
  have grows : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have cheb := grows.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  filter_upwards [cheb,eventually_ge_atTop 1] with N analytic hn
  have pn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have floor : ⌊2*(N:ℝ)⌋₊=2*N := by exact_mod_cast Nat.floor_natCast (R:=ℝ) (2*N)
  rw [floor] at analytic
  have count : (((Finset.range N).filter fun n => 0<a n ∧ a n≤K N).card : ℝ) ≤
      (Nat.primeCounting (2*N):ℝ)*(K N:ℝ) := by exact_mod_cast short_count_le N (K N)
  calc
    _ ≤ ((Nat.primeCounting (2*N):ℝ)*(K N:ℝ))/N := div_le_div_of_nonneg_right count pn.le
    _ ≤ (((Real.log 4+1)*(2*(N:ℝ))/Real.log (2*(N:ℝ)))*(K N:ℝ))/N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right analytic (by positivity)) pn.le
    _ = _ := by field_simp

theorem sublog_short_density (K : ℕ → ℕ)
    (slow : Tendsto (fun N : ℕ => (K N:ℝ)/Real.log (2*(N:ℝ))) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => 0<a n ∧ a n≤K N).card : ℝ) / N)
      atTop (nhds 0) := by
  have upper := slow.const_mul (2*(Real.log 4+1))
  rw [mul_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Filter.Eventually.of_forall (fun N => by positivity)
  · exact short_proportion_bound K

theorem short_density_zero (K : ℕ) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => 0<a n ∧ a n≤K).card : ℝ) / N)
      atTop (nhds 0) := by
  apply sublog_short_density (fun _ => K)
  have grows : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  exact (Real.tendsto_log_atTop.comp grows).const_div_atTop (K:ℝ)

end CutLengths

namespace CutLengths
open OMA.S_oeis_a346778 (a)

theorem unit_cut (n : ℕ) : a n=1 ↔ (2*n-1).Prime := by
  by_cases large : 9≤n
  · have eq := short_formula n large
    constructor
    · intro one
      by_contra no
      rw [one,if_neg no] at eq
      split_ifs at eq <;> omega
    · intro prime
      rw [if_pos prime] at eq
      split at eq <;> omega
  · have finite : ∀ j∈Finset.range 9, a j=1 ↔ (2*j-1).Prime := by decide
    exact finite n (Finset.mem_range.mpr (by omega))

theorem unit_count (N : ℕ) (hN : 2≤N) :
    ((Finset.range N).filter fun n => a n=1).card+1=(2*N-1).primeCounting' := by
  let P := (2*N-1).primesBelow
  have two : 2∈P := Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩
  have pic : ((Finset.range N).filter fun n => a n=1).image (fun n => 2*n-1)=P.erase 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨n,good,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨small,cut⟩ := Finset.mem_filter.mp good
      have nN := Finset.mem_range.mp small
      have prime := (unit_cut n).mp cut
      exact Finset.mem_erase.mpr ⟨by omega,Nat.mem_primesBelow.mpr ⟨by omega,prime⟩⟩
    · intro hp
      obtain ⟨nt,inP⟩ := Finset.mem_erase.mp hp
      obtain ⟨small,pr⟩ := Nat.mem_primesBelow.mp inP
      obtain ⟨t,ht⟩ := pr.odd_of_ne_two nt
      have pos := pr.two_le
      refine Finset.mem_image.mpr ⟨(p+1)/2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,by omega⟩
      apply (unit_cut _).mpr
      rwa [show 2*((p+1)/2)-1=p by omega]
  have card := congrArg Finset.card pic
  rw [Finset.card_image_of_injective _ (fun x y (h : 2*x-1=2*y-1) => by omega)] at card
  rw [card,Finset.card_erase_add_one two,Nat.primesBelow_card_eq_primeCounting']

theorem short_count_bounds (N K : ℕ) (hN : 2≤N) (hK : 1≤K) :
    (2*N-1).primeCounting' ≤ ((Finset.range N).filter fun n => 0<a n ∧ a n≤K).card+1 ∧
    ((Finset.range N).filter fun n => 0<a n ∧ a n≤K).card ≤ Nat.primeCounting (2*N)*K := by
  refine ⟨?_,short_count_le N K⟩
  rw [←unit_count N hN]
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro n good
  obtain ⟨hn,unit⟩ := Finset.mem_filter.mp good
  exact Finset.mem_filter.mpr ⟨hn,by rw [unit]; exact ⟨by decide,hK⟩⟩

end CutLengths

namespace CutLengths
open OMA.S_oeis_a346778 (a goodK nextTerm rowAux row)

lemma lift_high {n x y : ℕ} {used : Finset ℕ}
    (h : nextTerm n (insert 0 (insert 1 used)) x=some y) : nextTerm n used x=some y := by
  obtain ⟨yn,prime,free,largest⟩ := next_info h
  have fy : y≠0 ∧ y≠1 ∧ y∉used := by simpa using free
  apply choose_original yn prime fy.2.2
  intro z zn pr unused
  by_cases small : z≤1
  · omega
  · exact largest z zn pr (by simp [show z≠0 by omega,show z≠1 by omega,unused])

lemma high_front (n f : ℕ) (used : Finset ℕ) (x : ℕ) :
    let R := rowAux n f (insert 0 (insert 1 used)) x
    rowAux n f used x = R ++ rowAux n (f-R.length) (used ∪ R.toFinset) (x::R).getLast! := by
  induction f generalizing used x with
  | zero => simp [rowAux]
  | succ f ih =>
    dsimp only
    cases h : nextTerm n (insert 0 (insert 1 used)) x with
    | none =>
      have cutoff : rowAux n (f+1) (insert 0 (insert 1 used)) x=[] := by rw [rowAux,h]
      rw [cutoff]
      simp
    | some y =>
      let R := rowAux n f (insert 0 (insert 1 (insert y used))) y
      have sy : insert y (insert 0 (insert 1 used)) = insert 0 (insert 1 (insert y used)) := by
        ext z; simp [or_left_comm]
      have before : rowAux n (f+1) (insert 0 (insert 1 used)) x=y::R := by
        rw [rowAux,h]
        change y::rowAux n f (insert y (insert 0 (insert 1 used))) y=y::R
        rw [sy]
      have mainStep : rowAux n (f+1) used x=y::rowAux n f (insert y used) y := by
        rw [rowAux,lift_high h]
      have tail := ih (insert y used) y
      change rowAux n f (insert y used) y= R ++ rowAux n (f-R.length)
        (insert y used ∪ R.toFinset) (y::R).getLast! at tail
      have sets : used ∪ insert y R.toFinset = insert y used ∪ R.toFinset := by
        ext t; simp
      rw [before,mainStep,tail]
      simp only [List.cons_append,List.length_cons,Nat.succ_sub_succ_eq_sub,List.toFinset_cons,sets]
      rfl

lemma aux_fresh (n f : ℕ) (used : Finset ℕ) (x : ℕ) :
    (rowAux n f used x).Nodup ∧ ∀ y∈rowAux n f used x, y<n ∧ y∉used := by
  induction f generalizing used x with
  | zero => simp [rowAux]
  | succ f ih =>
    rw [rowAux]
    cases h : nextTerm n used x with
    | none => simp
    | some y =>
      obtain ⟨yn,_,yu,_⟩ := next_info h
      obtain ⟨nd,free⟩ := ih (insert y used) y
      constructor
      · exact List.nodup_cons.mpr ⟨fun hy => (free y hy).2 (Finset.mem_insert_self ..),nd⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | tail
        · exact ⟨yn,yu⟩
        · obtain ⟨vn,vu⟩ := free v tail
          exact ⟨vn,fun mem => vu (Finset.mem_insert_of_mem mem)⟩

lemma nonzero_of_good {n k : ℕ} (g : k∈goodK n) : a n≠0 := by
  have ne : (goodK n).Nonempty := ⟨k,g⟩
  have h := Finset.min'_mem _ ne
  have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  simp [a,Finset.card_ne_zero.mpr ne]
  omega

theorem high_front_row {n : ℕ} (hn : 2 ≤ n) :
    let W := n::rowAux n n {0,1,n} n
    W.toFinset = Finset.Icc 2 n → (1+W.getLast!).Prime → W.length=n-1 ∧ row n=W++[1] := by
  dsimp only
  let R := rowAux n n {0,1,n} n
  let W := n::R
  intro covered terminal
  change W.toFinset = Finset.Icc 2 n at covered
  change (1+W.getLast!).Prime at terminal
  obtain ⟨nd,fresh⟩ := aux_fresh n n {0,1,n} n
  have distinct : W.Nodup := List.nodup_cons.mpr ⟨fun hy => (fresh n hy).2 (by simp),nd⟩
  have card := congrArg Finset.card covered
  rw [List.toFinset_card_of_nodup distinct,Nat.card_Icc] at card
  have size : W.length=n-1 := by omega
  have len : W.length=R.length+1 := rfl
  have sofar : {n} ∪ R.toFinset = W.toFinset := by simp [W]
  have front := high_front n n {n} n
  change rowAux n n {n} n = R ++ rowAux n (n-R.length) ({n} ∪ R.toFinset) W.getLast! at front
  rw [show n-R.length=2 by omega,sofar] at front
  have one : nextTerm n W.toFinset W.getLast!=some 1 := by
    apply choose_original (by omega) terminal (by rw [covered]; simp)
    intro z zn _ zu
    rw [covered] at zu
    by_contra! large
    exact zu (Finset.mem_Icc.mpr ⟨by omega,zn.le⟩)
  have eq : row n = W ++ 1::rowAux n 1 (insert 1 W.toFinset) 1 := by
    unfold row
    rw [front]
    change W ++ rowAux n 2 W.toFinset W.getLast! = _
    rw [rowAux,one]
  have stop : nextTerm n (insert 1 W.toFinset) 1=none := by
    apply next_none_iff.mpr
    intro z zn pr
    by_cases z0 : z=0
    · subst z; norm_num at pr
    by_cases z1 : z=1
    · simp [z1]
    · apply Finset.mem_insert_of_mem
      rw [covered]
      exact Finset.mem_Icc.mpr ⟨by omega,zn.le⟩
  refine ⟨size,?_⟩
  rw [eq,rowAux,stop]

theorem high_front_suffices {n : ℕ} (hn : 2 ≤ n) :
    let W := n::rowAux n n {0,1,n} n
    W.toFinset = Finset.Icc 2 n → (1+W.getLast!).Prime → a n≠0 := by
  dsimp only
  let W := n::rowAux n n {0,1,n} n
  intro covered terminal
  change W.toFinset=Finset.Icc 2 n at covered
  obtain ⟨size,eq⟩ := high_front_row hn covered terminal
  change W.length=n-1 at size
  change row n=W++[1] at eq
  apply nonzero_of_good (k:=n-1)
  have target : n-(n-1)=1 := by omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,?_,?_⟩
  · rw [eq,←size,List.take_left,size,target]
    exact covered
  · rw [eq,List.getElem?_append_right size.le, size,target]
    simp

end CutLengths

namespace CutLengths
open OMA.S_oeis_a346778 (nextTerm rowAux row)

lemma clip_two (n f : ℕ) (used : Finset ℕ) (x : ℕ) :
    (rowAux n f used x).takeWhile (fun y => decide (2≤y)) =
      rowAux n f (insert 0 (insert 1 used)) x := by
  induction f generalizing used x with
  | zero => rfl
  | succ f ih =>
    cases realStep : nextTerm n used x with
    | none =>
      have stop : nextTerm n (insert 0 (insert 1 used)) x=none := by
        apply next_none_iff.mpr
        intro z zn pr
        have h := (next_none_iff.mp realStep) z zn pr
        simp [h]
      simp [rowAux,realStep,stop]
    | some y =>
      obtain ⟨yn,pr,yu,best⟩ := next_info realStep
      by_cases high : 2≤y
      · have chosen : nextTerm n (insert 0 (insert 1 used)) x=some y := by
          apply choose_original yn pr (by simp [show y≠0 by omega,show y≠1 by omega,yu])
          intro z zn zp zu
          exact best z zn zp (fun mem => zu (by simp [mem]))
        have sets : insert y (insert 0 (insert 1 used))=insert 0 (insert 1 (insert y used)) := by
          ext z; simp [or_left_comm]
        simp [rowAux,realStep,chosen,high,sets,ih]
      · have stop : nextTerm n (insert 0 (insert 1 used)) x=none := by
          apply next_none_iff.mpr
          intro z zn zp
          by_contra unused
          have lo : 2≤z := by
            have z0 : z≠0 := fun e => unused (by simp [e])
            have z1 : z≠1 := fun e => unused (by simp [e])
            omega
          have bound := best z zn zp (fun mem => unused (by simp [mem]))
          omega
        simp [rowAux,realStep,stop,high]

theorem high_conditions_of_complete {n : ℕ} (hn : 2≤n)
    (covered : (row n).toFinset=Finset.Icc 1 n) (last : (row n).getLast!=1) :
    let W := n::rowAux n n {0,1,n} n
    W.toFinset=Finset.Icc 2 n ∧ (1+W.getLast!).Prime := by
  dsimp only
  let W := n::rowAux n n {0,1,n} n
  change W.toFinset=Finset.Icc 2 n ∧ (1+W.getLast!).Prime
  have ne : row n≠[] := by simp [row]
  have gLast : (row n).getLast ne=1 := by
    simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_eq_some_getLast ne,Option.getD_some] using last
  let front := (row n).dropLast
  have split : row n=front++[1] := by simpa only [front,gLast] using (List.dropLast_append_getLast ne).symm
  obtain ⟨nd,free⟩ := aux_fresh n n {n} n
  have origND : (row n).Nodup := List.nodup_cons.mpr ⟨fun mem => (free n mem).2 (by simp),nd⟩
  rw [split] at origND
  have positive (v : ℕ) (mem : v∈front) : 2≤v ∧ v≤n := by
    have seen : v∈(row n).toFinset := List.mem_toFinset.mpr (split ▸ List.mem_append_left [1] mem)
    rw [covered] at seen
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp seen
    have v1 : v≠1 := fun e => (List.nodup_append.mp origND).2.2 v mem v (by simp [e]) rfl
    omega
  have cut : (row n).takeWhile (fun y => decide (2≤y))=W := by
    simp [row,W,hn,clip_two]
  have frontEq : front=W := by
    rw [split,List.takeWhile_append_of_pos (fun v mem => decide_eq_true (positive v mem).1)] at cut
    simpa using cut
  have eq : row n=W++[1] := split.trans (congrArg (·++[1]) frontEq)
  constructor
  · apply Finset.ext
    intro v
    have orig := Finset.ext_iff.mp covered v
    rw [split] at orig
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton,Finset.mem_Icc] at orig ⊢
    rw [←frontEq]
    constructor
    · exact positive v
    · intro bounds
      rcases orig.mpr ⟨by omega,bounds.2⟩ with h | e
      · exact h
      · omega
  · let R := rowAux n n {0,1,n} n
    have factor := high_front n n {n} n
    have curve : row n = W ++ rowAux n (n-R.length) ({n} ∪ R.toFinset) W.getLast! :=
      congrArg (List.cons n) factor
    have short := (List.append_right_inj W).mp (curve.symm.trans eq)
    cases h : n-R.length with
    | zero => simp [h,rowAux] at short
    | succ k =>
      rw [h,rowAux] at short
      cases step : nextTerm n ({n}∪R.toFinset) W.getLast! with
      | none => rw [step] at short; contradiction
      | some y =>
        rw [step] at short
        have one : y=1 := (List.cons.inj short).1
        exact one ▸ (next_info step).2.1

theorem complete_iff_high_conditions {n : ℕ} (hn : 2≤n) :
    let W := n::rowAux n n {0,1,n} n
    ((row n).toFinset=Finset.Icc 1 n ∧ (row n).getLast!=1) ↔
      (W.toFinset=Finset.Icc 2 n ∧ (1+W.getLast!).Prime) := by
  dsimp only
  constructor
  · rintro ⟨hc,hl⟩
    exact high_conditions_of_complete hn hc hl
  · rintro ⟨hc,hp⟩
    obtain ⟨_,formula⟩ := high_front_row hn hc hp
    rw [formula]
    constructor
    · rw [List.toFinset_append,hc]
      ext v
      simp only [Finset.mem_union,Finset.mem_Icc,List.mem_toFinset,List.mem_singleton]
      omega
    · simp only [List.getLast!_eq_getLast?_getD,List.getLast?_append]
      rfl

end CutLengths

namespace OMA.R_oeis_a346778_R2
open OMA.S_oeis_a346778 (a rowAux)
open CutLengths

/-- At starts without a cut of width at most seven, the descending-choice walk restricted to
the vertices from 2 to n visits every one of them. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → ¬(2*n-1).Prime → ¬((2*n-3).Prime ∧ (2*n-5).Prime) →
    ¬((¬(2*n-3).Prime ∧ (2*n-5).Prime ∧ (2*n-7).Prime) ∨
      ((2*n-3).Prime ∧ ¬(2*n-5).Prime ∧ (2*n-7).Prime ∧ (2*n-9).Prime)) →
    (n::rowAux n n {0,1,n} n).toFinset=Finset.Icc 2 n

/-- At those same starts, the high-vertex walk ends at a vertex adjacent to 1. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → ¬(2*n-1).Prime → ¬((2*n-3).Prime ∧ (2*n-5).Prime) →
    ¬((¬(2*n-3).Prime ∧ (2*n-5).Prime ∧ (2*n-7).Prime) ∨
      ((2*n-3).Prime ∧ ¬(2*n-5).Prime ∧ (2*n-7).Prime ∧ (2*n-9).Prime)) →
    (1+(n::rowAux n n {0,1,n} n).getLast!).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346778.main := by
  intro h1 h2 n hn zero
  by_cases n9 : 9≤n
  · have eq := short_formula n n9
    rw [zero] at eq
    by_cases p1 : (2*n-1).Prime
    · simp [p1] at eq
    by_cases p4 : (2*n-3).Prime ∧ (2*n-5).Prime
    · simp [p1,p4] at eq
    by_cases p6 : (¬(2*n-3).Prime ∧ (2*n-5).Prime ∧ (2*n-7).Prime) ∨
        ((2*n-3).Prime ∧ ¬(2*n-5).Prime ∧ (2*n-7).Prime ∧ (2*n-9).Prime)
    · simp [p1,p4,p6] at eq
    exact (high_front_suffices hn (h1 n n9 p1 p4 p6) (h2 n n9 p1 p4 p6)) zero
  · have finite : ∀ j∈Finset.Icc 2 8, a j≠0 := by decide
    exact finite n (Finset.mem_Icc.mpr ⟨hn,by omega⟩) zero

end OMA.R_oeis_a346778_R2

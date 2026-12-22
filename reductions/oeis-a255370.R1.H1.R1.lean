import OMAReductions.R_oeis_a255370_R1

/-! A zero after the final seed propagates along the spiral forever. A finite search among labels p*g, where p is a fresh prime and g divides B!, detects any admissible positive label. The remaining questions concern horizontal and vertical divisibility constraints and whether knight-move prime supports block every axial candidate. -/

namespace SpiralProgress
open OMA.S_oeis_a255370

theorem length_tab (n : ℕ) : (tab n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab,ih]

theorem term_next (n : ℕ) : a (n+1)=next (tab n) := by
  simp [a,tab,List.getD_eq_getElem?_getD,length_tab]

private theorem mem_before (i t : ℕ) (h : i < t) : a (i+1) ∈ tab t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [tab,List.mem_append]
    by_cases eq : i=t
    · subst i; exact Or.inr (by simp [term_next])
    · exact Or.inl (ih (by omega))

theorem no_seed {n : ℕ} (h : 23 ≤ n) : initVal n=0 := by
  unfold initVal
  split_ifs <;> omega

private def allowed (L : List ℕ) := {m : ℕ | 0 < m ∧ m ∉ L ∧ (∀ j, initVal j ≠ m) ∧ Ok L m}

theorem mem_allowed {n : ℕ} (late : 23 ≤ n) (pos : 0 < a (n+1)) :
    a (n+1) ∈ allowed (tab n) := by
  have eq : a (n+1)=sInf (allowed (tab n)) := by
    rw [term_next,next,length_tab,if_neg (by simp [no_seed late])]
    rfl
  have existsVal : (allowed (tab n)).Nonempty := by
    by_contra! h
    rw [eq,h,Nat.sInf_empty] at pos
    omega
  rw [eq]
  exact Nat.sInf_mem existsVal

theorem fresh {i n : ℕ} (late : 23 ≤ n) (earlier : i < n) (pos : 0 < a (n+1)) :
    a (i+1) ≠ a (n+1) := by
  intro eq
  apply (mem_allowed late pos).2.1
  exact eq ▸ mem_before i n earlier

private def alive := {i : ℕ | 23 ≤ i ∧ 0 < a (i+1)}

private theorem positive_inj : Set.InjOn (fun i => a (i+1)) alive := by
  intro i hi n hn eq
  rcases lt_trichotomy i n with h|h|h
  · exact (fresh hn.1 h hn.2 eq).elim
  · exact h
  · exact (fresh hi.1 h hi.2 eq.symm).elim

/-- An infinite supply of nonzero entries forces unboundedness quantitatively
through injectivity on the positive tail. The converse holds without injectivity. -/
theorem unbounded_iff_arbitrarily_late :
    OMA.R_oeis_a255370_R1.H1 ↔ ∀ b : ℕ, ∃ i : ℕ, b ≤ i ∧ 0 < a (i+1) := by
  constructor
  · intro unbounded b
    let vals := (Finset.range (b+2)).image a
    obtain ⟨n,hn,above⟩ := unbounded (vals.sup id)
    have large : b+2 ≤ n := by
      by_contra! small
      have mem : a n ∈ vals := Finset.mem_image_of_mem a (Finset.mem_range.mpr small)
      have bound := Finset.le_sup (f:=id) mem
      change a n ≤ vals.sup id at bound
      omega
    exact ⟨n-1,by omega,by simpa [Nat.sub_add_cancel hn] using (show 0 < a n by omega)⟩
  · intro often b
    have inf : alive.Infinite := by
      apply Set.infinite_iff_exists_gt.mpr
      intro c
      obtain ⟨i,hi,pos⟩ := often (max 23 (c+1))
      exact ⟨i,⟨by omega,pos⟩,by omega⟩
    obtain ⟨v,⟨i,hi,rfl⟩,gt⟩ := (inf.image positive_inj).exists_gt b
    exact ⟨i+1,by omega,gt⟩

end SpiralProgress
namespace SpiralGeometry
open OMA.S_oeis_a255370 SpiralProgress

private theorem moves_succ (r : ℕ) :
    moves (r+1)=moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves,List.range_succ]

private theorem long (r : ℕ) : r ≤ (moves r).length := by
  induction r with
  | zero => omega
  | succ r ih => rw [moves_succ,List.length_append,List.length_replicate]; omega

private theorem two_more (r : ℕ) : ∃ tail, moves (r+2)=moves r ++ tail := by
  rw [moves_succ,moves_succ,List.append_assoc]
  exact ⟨_,rfl⟩

private theorem unit_of_mem {d : ℤ × ℤ} {r : ℕ} (mem : d ∈ moves r) :
    d.1.natAbs + d.2.natAbs = 1 := by
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
  unfold dir
  split_ifs <;> decide

theorem consecutive (i : ℕ) :
    (pos i-pos (i+1)).1.natAbs + (pos i-pos (i+1)).2.natAbs=1 := by
  let r := 2*i+2
  have lng := long r
  have idx : i < (moves r).length := by
    have small : i < r := by dsimp [r]; omega
    exact small.trans_le lng
  obtain ⟨tail,ext⟩ := two_more r
  have val := unit_of_mem (List.getElem_mem (l:=moves r) idx)
  have succpos : pos (i+1)=pos i+(moves r)[i] := by
    change ((moves (2*(i+1)+2)).take (i+1)).sum= _ 
    rw [show 2*(i+1)+2=r+2 by dsimp [r];omega,ext,
      List.take_append_of_le_length (by omega),List.take_succ_eq_append_getElem idx,List.sum_append]
    simp [pos,r]
  rw [succpos]
  rw [sub_add_cancel_left]
  change (-((moves r)[i]).1).natAbs + (-((moves r)[i]).2).natAbs = 1
  simpa only [Int.natAbs_neg] using val

/-- After the last seed, one failed position forces the next to fail as well:
the next admissible integer would have to be coprime to zero, hence equal to
the reserved integer one. -/
theorem zero_next {i : ℕ} (hlate : 22 ≤ i) (hz : a (i+1)=0) : a ((i+1)+1)=0 := by
  by_contra! h
  have chosen := mem_allowed (by omega : 23 ≤ i+1) (Nat.pos_of_ne_zero h)
  have v : val (tab (i+1)) i=a (i+1) := by simp [val,a,length_tab]
  have ok := chosen.2.2.2 i (by rw [length_tab];omega) (Or.inl (by rw [length_tab];omega))
  have near := consecutive i
  rw [length_tab] at ok
  have cop := ok.1 near
  rw [v,hz,Nat.coprime_zero_right] at cop
  exact chosen.2.2.1 0 (by simpa only [cop] using (show initVal 0=1 by decide))

theorem zero_tail {i : ℕ} (late : 22 ≤ i) (hz : a (i+1)=0) (t : ℕ) : a ((i+t)+1)=0 := by
  induction t with
  | zero => simpa using hz
  | succ t ih => exact zero_next (i:=i+t) (late.trans (Nat.le_add_right i t)) ih

theorem unbounded_iff_never_halts :
    OMA.R_oeis_a255370_R1.H1 ↔ ∀ i : ℕ, 22 ≤ i → 0 < a (i+1) := by
  rw [unbounded_iff_arbitrarily_late]
  constructor
  · intro often i tail
    by_contra! hz
    obtain ⟨j,ij,positive⟩ := often i
    have zero := zero_tail tail (by omega : a (i+1)=0) (j-i)
    rw [show i+(j-i)=j by omega] at zero
    omega
  · intro allpos b
    exact ⟨max b 22,le_max_left _ _,allpos _ (le_max_right _ _)⟩

end SpiralGeometry
namespace SpiralSupport

open OMA.S_oeis_a255370 SpiralProgress SpiralGeometry

private def ceiling (L : List ℕ) := max 9 (L.toFinset.sup id)

theorem bound_member {L : List ℕ} {u : ℕ} (h : u ∈ L) : u ≤ ceiling L := by
  have bound := Finset.le_sup (f:=id) (List.mem_toFinset.mpr h)
  exact (show u ≤ L.toFinset.sup id from bound).trans (le_max_right _ _)

private theorem seed_bound (j : ℕ) : initVal j ≤ 9 := by
  unfold initVal
  split_ifs <;> decide

private theorem val_bound (L : List ℕ) (j : ℕ) : val L j ≤ ceiling L := by
  by_cases hj : j < L.length
  · have eq : val L j=L[j] := by simp [val,hj,List.getD_eq_getElem?_getD]
    rw [eq]
    exact bound_member (List.getElem_mem hj)
  · rw [val,if_neg hj]
    exact (seed_bound j).trans (show 9 ≤ ceiling L from le_max_left _ _)

private def newPrime (L : List ℕ) := ((ceiling L).factorial+1).minFac

theorem large_prime (L : List ℕ) : (newPrime L).Prime ∧ ceiling L < newPrime L := by
  let b := ceiling L
  let p := newPrime L
  have fp := Nat.factorial_pos b
  have prime : p.Prime := Nat.minFac_prime (by change b.factorial+1 ≠ 1;omega)
  have dv : p ∣ b.factorial+1 := Nat.minFac_dvd _
  refine ⟨prime,?_⟩
  by_contra! h
  have d : p ∣ b.factorial := Nat.dvd_factorial prime.pos h
  exact prime.not_dvd_one ((Nat.dvd_add_iff_right d).mpr dv)

private theorem preserve_prime {b p m r : ℕ} (rp : r.Prime) (small : r ≤ b) (prime : p.Prime)
    (newp : b < p) : r ∣ p * Nat.gcd m b.factorial ↔ r ∣ m := by
  have diff : ¬ r ∣ p := fun h => (by have eq := (Nat.prime_dvd_prime_iff_eq rp prime).mp h; omega)
  rw [rp.dvd_mul,or_iff_right diff,Nat.dvd_gcd_iff]
  exact and_iff_left (Nat.dvd_factorial rp.pos small)

private theorem preserve_coprime {b p m v : ℕ} (small : v ≤ b) (prime : p.Prime)
    (newp : b < p) (m1 : 1 < m) : (p * Nat.gcd m b.factorial).Coprime v ↔ m.Coprime v := by
  have gp : 0 < Nat.gcd m b.factorial := Nat.gcd_pos_of_pos_left _ (by omega)
  have big := Nat.mul_le_mul_left p (show 1 ≤ Nat.gcd m b.factorial by omega)
  by_cases z : v=0
  · subst v
    rw [Nat.coprime_zero_right,Nat.coprime_zero_right]
    have := prime.one_lt
    omega
  rw [← not_iff_not,Nat.Prime.not_coprime_iff_dvd,Nat.Prime.not_coprime_iff_dvd]
  constructor <;> rintro ⟨r,rp,rd,rv⟩
  · exact ⟨r,rp,(preserve_prime rp ((Nat.le_of_dvd (by omega) rv).trans small) prime newp).mp rd,rv⟩
  · exact ⟨r,rp,(preserve_prime rp ((Nat.le_of_dvd (by omega) rv).trans small) prime newp).mpr rd,rv⟩

private theorem preserve_strict {b p m v : ℕ} (small : v ≤ b) (prime : p.Prime)
    (newp : b < p) (m1 : 1 < m) :
    StrictConn (p * Nat.gcd m b.factorial) v → StrictConn m v := by
  have gp := Nat.gcd_pos_of_pos_left b.factorial (show 0 < m by omega)
  have pp := Nat.mul_pos prime.pos gp
  rintro ⟨_,v1,sub|sub⟩
  · have mem : p ∈ (p * Nat.gcd m b.factorial).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨prime,dvd_mul_right _ _,pp.ne'⟩
    have le := Nat.le_of_dvd (show 0 < v by omega) (Nat.dvd_of_mem_primeFactors (sub mem))
    omega
  · refine ⟨m1,v1,Or.inr ?_⟩
    intro r rv
    have rp := Nat.prime_of_mem_primeFactors rv
    have rb := (Nat.le_of_dvd (show 0 < v by omega) (Nat.dvd_of_mem_primeFactors rv)).trans small
    exact Nat.mem_primeFactors.mpr ⟨rp,(preserve_prime rp rb prime newp).mp
      (Nat.dvd_of_mem_primeFactors (sub rv)),by omega⟩

theorem bounded_candidate {L : List ℕ} {m : ℕ} (m1 : 1 < m) (ok : Ok L m) :
    Ok L (newPrime L * Nat.gcd m (ceiling L).factorial) := by
  obtain ⟨prime,big⟩ := large_prime L
  intro j hj occupied
  obtain ⟨near,far,knight⟩ := ok j hj occupied
  have iff' := preserve_coprime (val_bound L j) prime big m1
  exact ⟨fun h => iff'.mpr (near h),fun h co => far h (iff'.mp co),
    fun h conn => knight h (preserve_strict (val_bound L j) prime big m1 conn)⟩

/-- All previously unused positive labels can be replaced by a single fresh
prime times a divisor of B!, with B the largest permitted old value.
This makes the search for the next positive label finite. -/
theorem finite_test {n : ℕ} (late : 23 ≤ n) :
    0 < a (n+1) ↔ ∃ g ∈ (ceiling (tab n)).factorial.divisors, Ok (tab n) (newPrime (tab n)*g) := by
  let L := tab n
  let b := ceiling L
  let p := newPrime L
  have eq : a (n+1)=sInf (allowed L) := by
    rw [term_next,next,length_tab,if_neg (by simp [no_seed late])]
    rfl
  constructor
  · intro pos
    have chosen := mem_allowed late pos
    have m1 : 1 < a (n+1) := by
      have seed := chosen.2.2.1 0
      have one : initVal 0=1 := by decide
      omega
    exact ⟨Nat.gcd (a (n+1)) b.factorial,Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_right _ _,(Nat.factorial_pos b).ne'⟩,bounded_candidate m1 chosen.2.2.2⟩
  · rintro ⟨g,hg,ok⟩
    obtain ⟨prime,large⟩ := large_prime L
    have gp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 (Nat.factorial_pos b)
    have lower := Nat.mul_le_mul_left p (show 1 ≤ g by omega)
    have big : b < p*g := by change b < p at large; omega
    have candidate : p*g ∈ allowed L := by
      refine ⟨by omega,fun mem => ?_,fun j collide => ?_,ok⟩
      · exact (not_le_of_gt big) (bound_member mem)
      · have val9 := seed_bound j
        have b9 : 9 ≤ b := le_max_left _ _
        omega
    rw [eq]
    exact (Nat.sInf_mem (show (allowed L).Nonempty from ⟨_,candidate⟩)).1

end SpiralSupport

namespace SpiralSplit
open OMA.S_oeis_a255370 SpiralSupport SpiralProgress

private def occupied (L : List ℕ) (j : ℕ) := j ≠ L.length ∧ (j < L.length ∨ initVal j ≠ 0)
private def extent (L : List ℕ) := max L.length 23
private def offset (L : List ℕ) (j : ℕ) := pos j-pos L.length
private def beside (d : ℤ × ℤ) := d.1.natAbs+d.2.natAbs=1
private def farther (d : ℤ × ℤ) := (d.1.natAbs=2 ∧ d.2=0) ∨ (d.1=0 ∧ d.2.natAbs=2)
private def knight (d : ℤ × ℤ) := (d.1.natAbs=1 ∧ d.2.natAbs=2) ∨ (d.1.natAbs=2 ∧ d.2.natAbs=1)

/-- The horizontal and vertical constraints only. -/
private def axial (L : List ℕ) (g : ℕ) := ∀ j : Fin (extent L), occupied L j →
  (beside (offset L j) → (newPrime L*g).Coprime (val L j)) ∧
  (farther (offset L j) → ¬ (newPrime L*g).Coprime (val L j))

private noncomputable def candidates (L : List ℕ) : Finset ℕ := by
  classical
  exact (ceiling L).factorial.divisors.filter (axial L)

/-- A knight blocks a divisor precisely when all its old prime factors are
already contained in that divisor. The fresh added prime cannot be an old factor. -/
private def killed (L : List ℕ) (g : ℕ) := ∃ j : Fin (extent L), occupied L j ∧ knight (offset L j) ∧
  1 < val L j ∧ (val L j).primeFactors ⊆ g.primeFactors

private theorem index_bound {L : List ℕ} {j : ℕ} (h : occupied L j) : j < extent L := by
  rcases h.2 with small|seed
  · exact small.trans_le (le_max_left _ _)
  · have lt : j < 23 := by by_contra! h; exact seed (no_seed h)
    exact lt.trans_le (le_max_right _ _)

private theorem subset_blocks {L : List ℕ} {g j : ℕ} (gpos : 0 < g) (old : 1 < val L j)
    (conn : StrictConn (newPrime L*g) (val L j)) : (val L j).primeFactors ⊆ g.primeFactors := by
  obtain ⟨prime,large⟩ := large_prime L
  let p := newPrime L
  have pp := Nat.mul_pos prime.pos gpos
  have small := SpiralSupport.val_bound L j
  rcases conn.2.2 with bad|sub
  · have pm : p∈(p*g).primeFactors := Nat.mem_primeFactors.mpr ⟨prime,dvd_mul_right _ _,pp.ne'⟩
    have le := Nat.le_of_dvd (show 0 < val L j by omega) (Nat.dvd_of_mem_primeFactors (bad pm))
    change ceiling L < p at large
    omega
  · intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have rsmall := Nat.le_of_dvd (show 0 < val L j by omega) (Nat.dvd_of_mem_primeFactors hr)
    rcases rp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors (sub hr)) with divides|divides
    · have eq := (Nat.prime_dvd_prime_iff_eq rp prime).mp divides
      omega
    · exact Nat.mem_primeFactors.mpr ⟨rp,divides,gpos.ne'⟩

private theorem full_ok {L : List ℕ} {g : ℕ} (gpos : 0 < g) (ax : axial L g)
    (survives : ¬killed L g) : Ok L (newPrime L*g) := by
  intro j hj place
  let i : Fin (extent L) := ⟨j,index_bound ⟨hj,place⟩⟩
  have hax := ax i ⟨hj,place⟩
  refine ⟨hax.1,hax.2,?_⟩
  intro reach conn
  exact survives ⟨i,⟨hj,place⟩,reach,conn.2.1,subset_blocks gpos conn.2.1 conn⟩

theorem positive_of_escape {n g : ℕ} (late : 23 ≤ n) (can : g∈candidates (tab n))
    (survives : ¬killed (tab n) g) : 0 < a (n+1) := by
  classical
  obtain ⟨divs,ax⟩ := Finset.mem_filter.mp (show g∈(ceiling (tab n)).factorial.divisors.filter (axial (tab n)) from can)
  have gp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp divs).1 (Nat.factorial_pos _)
  exact (finite_test late).mpr ⟨g,divs,full_ok gp ax survives⟩

end SpiralSplit

namespace OMA.R_oeis_a255370_R1_H1_R1
open OMA.S_oeis_a255370 SpiralSplit SpiralProgress SpiralGeometry

/-- At each live position after the last seed, the axial neighbors permit at
least one divisor of B! as the old part of a candidate label. -/
def H1 : Prop := ∀ n : ℕ, 23 ≤ n → 0 < a n →
  let L := tab n
  let B := max 9 (L.toFinset.sup id)
  let p := (B.factorial+1).minFac
  let axis := fun g : ℕ => g ∈ B.factorial.divisors ∧
    ∀ j : Fin (max L.length 23), (j.val ≠ L.length ∧ (j.val < L.length ∨ initVal j.val ≠ 0)) →
      let d := pos j.val - pos L.length
      ((d.1.natAbs + d.2.natAbs = 1) → (p*g).Coprime (val L j.val)) ∧
      (((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2)) → ¬ (p*g).Coprime (val L j.val))
  ∃ g, axis g

/-- The prime-factor sets in knight-move cells cannot block every member
of a nonempty family of axially compatible divisors at a live position. -/
def H2 : Prop := ∀ n : ℕ, 23 ≤ n → 0 < a n →
  let L := tab n
  let B := max 9 (L.toFinset.sup id)
  let p := (B.factorial+1).minFac
  let axis := fun g : ℕ => g ∈ B.factorial.divisors ∧
    ∀ j : Fin (max L.length 23), (j.val ≠ L.length ∧ (j.val < L.length ∨ initVal j.val ≠ 0)) →
      let d := pos j.val - pos L.length
      ((d.1.natAbs + d.2.natAbs = 1) → (p*g).Coprime (val L j.val)) ∧
      (((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2)) → ¬ (p*g).Coprime (val L j.val))
  (∃ g, axis g) → ¬ (∀ g, axis g → ∃ j : Fin (max L.length 23),
    (j.val ≠ L.length ∧ (j.val < L.length ∨ initVal j.val ≠ 0)) ∧
    (let d := pos j.val-pos L.length
     (d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1)) ∧
    1 < val L j.val ∧ (val L j.val).primeFactors ⊆ g.primeFactors)

theorem main : H1 → H2 → OMA.R_oeis_a255370_R1.H1 := by
  intro axes knights
  apply unbounded_iff_never_halts.mpr
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    rw [term_next,next,length_tab,if_pos (show initVal 22≠0 by decide)]
    decide
  | succ i bound positive =>
    have late : 23 ≤ i+1 := by omega
    classical
    let L := tab (i+1)
    have existsAxis := axes (i+1) late positive
    have escape := knights (i+1) late positive existsAxis
    change ¬ (∀ g : ℕ, (g ∈ (SpiralSupport.ceiling L).factorial.divisors ∧ axial L g) → killed L g) at escape
    push_neg at escape
    obtain ⟨g,⟨divs,ax⟩,good⟩ := escape
    exact positive_of_escape late (Finset.mem_filter.mpr ⟨divs,ax⟩) good
end OMA.R_oeis_a255370_R1_H1_R1

import OMAStatements.S_oeis_a294205

-- Credit: @i-qedaudit
/-!
# Finite cubes and the one-bit prime walk

Restrict the walk to the primes representable in B binary digits. Inside
that finite set, greedily choosing the least fresh one-bit neighbor always
agrees with the unrestricted rule until the first exit. Thus unbounded
growth has an equivalent formulation in terms of computations in finite
dyadic cubes. A maximal finite walk can exit only by setting a higher bit.

Every prime in an explicit arithmetic progression is isolated. There is
also a six-edge simple path from 2 to a vertex of degree one. The finite
path uses a nonminimal third prime. It shows why a general continuation
claim about every simple path from 2 would fail.

The first 63 actual greedy terms are certified by recursive Lucas proofs
and proper divisors of skipped candidates. At the last verified term,
every fresh flip in positions 0 through 605 is composite.

Sources: https://oeis.org/A294205 (including Robert G. Wilson v's b-file);
https://oeis.org/A094076 (Mishutka's 24-period cover);
https://www.primepuzzles.net/problems/prob_029.htm (Vantieghem's two covers);
https://cp4space.hatsya.com/2021/07/20/hamming-cube-of-primes/ (prime graph).
The Lucas certificate method follows the project's arxiv-1804.07104.R1.H2.
-/
namespace OMA.R_oeis_a294205_R1
open OMA.S_oeis_a294205

/-- Turning a single binary digit over is exactly catalogue distance one. -/
def H1 : Prop := ∀ x y : ℕ, OMA.S_oeis_a294205.hammingDist x y=1 ↔ ∃ k : ℕ, y=x ^^^ 2^k

/-- Every requested length beyond the certified prefix can be attained in a finite cube. -/
def H2 : Prop := ∀ m : ℕ, ∃ B : ℕ, 2 ≤ B ∧
  let step (B : ℕ) (s : List ℕ) : List ℕ :=
    let opts := ((List.range B).map fun k => s.headD 0 ^^^ 2^k).filter
      fun y => decide (y.Prime ∧ y ∉ s)
    match opts.min? with
    | none => s
    | some y => y::s
  ((step B)^[m+63] [2]).length=m+64

theorem difference_bound {x y i : ℕ} (h : x.testBit i ≠ y.testBit i) : i < x+y+1 := by
  have power : 2^i ≤ x ∨ 2^i ≤ y := by
    cases a : x.testBit i <;> cases b : y.testBit i <;> simp_all [Nat.ge_two_pow_of_testBit]
  have lt := Nat.lt_two_pow_self (n:=i)
  omega

theorem flip_bit (x k i : ℕ) : x.testBit i ≠ (x ^^^ 2^k).testBit i ↔ i=k := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=k
  · subst i; cases x.testBit k <;> simp
  · simp [h,Ne.symm h]

theorem flip_distance (x k : ℕ) : OMA.S_oeis_a294205.hammingDist x (x ^^^ 2^k)=1 := by
  have hk := difference_bound ((flip_bit x k k).mpr rfl)
  unfold OMA.S_oeis_a294205.hammingDist
  have filt : ((Finset.range (x+(x ^^^ 2^k)+1)).filter (fun i => x.testBit i ≠ (x ^^^ 2^k).testBit i)) = {k} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,flip_bit,Finset.mem_singleton]
    exact ⟨And.right,fun h => ⟨h ▸ hk,h⟩⟩
  rw [filt,Finset.card_singleton]

theorem single_flip (x y : ℕ) : OMA.S_oeis_a294205.hammingDist x y=1 ↔ ∃ k : ℕ, y=x ^^^ 2^k := by
  constructor
  · intro h
    unfold OMA.S_oeis_a294205.hammingDist at h
    obtain ⟨k, hs⟩ := Finset.card_eq_one.mp h
    have key (i : ℕ) : x.testBit i ≠ y.testBit i ↔ i=k := by
      constructor
      · intro diff
        have mem : i ∈ (Finset.range (x+y+1)).filter (fun j => x.testBit j ≠ y.testBit j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (difference_bound diff),diff⟩
        rw [hs,Finset.mem_singleton] at mem
        exact mem
      · intro e
        subst i
        have mem : k ∈ ({k}:Finset ℕ) := Finset.mem_singleton_self _
        rw [←hs] at mem
        exact (Finset.mem_filter.mp mem).2
    refine ⟨k,Nat.eq_of_testBit_eq (fun i => ?_)⟩
    have yh := key i
    have xh := flip_bit x k i
    cases a : x.testBit i <;> cases b : y.testBit i <;> cases c : (x ^^^ 2^k).testBit i <;>
      simp_all
  · rintro ⟨k,rfl⟩
    exact flip_distance x k

theorem flip_outside {x k B : ℕ} (hx : x < 2^B) (hk : B ≤ k) : x ^^^ 2^k = x+2^k := by
  have h : x < 2^k := hx.trans_le (Nat.pow_le_pow_right (by decide) hk)
  have decomp := Nat.mod_add_div (x ^^^ 2^k) (2^k)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,
    Nat.mod_self,Nat.xor_zero,Nat.div_self (Nat.two_pow_pos _),Nat.zero_xor,Nat.mul_one] at decomp
  exact decomp.symm

theorem flip_arithmetic (x k : ℕ) : (x ^^^ 2^k)=x+2^k ∨ x=(x ^^^ 2^k)+2^k := by
  have dec := Nat.mod_add_div (x ^^^ 2^k) (2^k)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mod_self,Nat.xor_zero,
    Nat.div_self (Nat.two_pow_pos _)] at dec
  have orig := Nat.mod_add_div x (2^k)
  rcases Nat.even_or_odd (x/2^k) with h|h
  · rw [Nat.xor_one_of_even h,Nat.mul_add,Nat.mul_one] at dec
    exact Or.inl (by omega)
  · have pos : 0 < x/2^k := by obtain ⟨t,ht⟩ := h; omega
    have add := congrArg (fun a => 2^k*a) (show x/2^k-1+1=x/2^k by omega)
    simp only [Nat.mul_add,Nat.mul_one] at add
    rw [Nat.xor_one_of_odd h] at dec
    exact Or.inr (by omega)

theorem inside_iff {x k B : ℕ} (hx : x < 2^B) : x ^^^ 2^k < 2^B ↔ k < B := by
  constructor
  · intro h
    by_contra! big
    rw [flip_outside hx big] at h
    have le := Nat.pow_le_pow_right (n:=2) (by decide) big
    omega
  · exact fun small => Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) small)

theorem entries (n p : ℕ) : p ∈ pre n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+1 ∧ p=a i := by
  induction n with
  | zero =>
    constructor
    · intro h
      have v : p=2 := by simpa [pre] using h
      exact ⟨1,le_rfl,le_rfl,v⟩
    · rintro ⟨i,l,r,eq⟩
      have : i=1 := by omega
      subst i
      simpa [a,pre] using eq
  | succ n ih =>
    have last : a (n+2)=OMA.S_oeis_a294205.next (pre n) := by simp [a,pre]
    change p ∈ OMA.S_oeis_a294205.next (pre n)::pre n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (r|⟨i,l,u,e⟩)
      · exact ⟨n+2,by omega,le_rfl,r.trans last.symm⟩
      · exact ⟨i,l,by omega,e⟩
    · rintro ⟨i,l,u,e⟩
      by_cases top : i=n+2
      · exact Or.inl (by simpa [top,last] using e)
      · exact Or.inr ⟨i,l,by omega,e⟩

theorem continuation_iff : (type_of% @OMA.S_oeis_a294205.main) ↔
    ∀ n : ℕ, ∃ p : ℕ, Cand (pre n) p := by
  constructor
  · intro h n
    obtain ⟨p,pr,fresh,dist⟩ := h (n+1) (by omega)
    refine ⟨p,pr,?_,by simpa [a] using dist⟩
    rintro mem
    obtain ⟨i,l,u,e⟩ := (entries n p).mp mem
    exact fresh i l u e
  · intro h n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    obtain ⟨p,pr,fresh,dist⟩ := h m
    exact ⟨p,pr,fun i l u e => fresh ((entries m p).mpr ⟨i,l,u,e⟩),by simpa [a] using dist⟩

theorem least_next {s : List ℕ} {p : ℕ} (hp : Cand s p) (le : ∀ y, Cand s y → p ≤ y) :
    OMA.S_oeis_a294205.next s=p := by
  classical
  have ex : ∃ y, Cand s y := ⟨p,hp⟩
  unfold OMA.S_oeis_a294205.next
  rw [dif_pos ex]
  exact Nat.le_antisymm (Nat.find_min' ex hp) (le _ (Nat.find_spec ex))

theorem chosen {s : List ℕ} (ex : ∃ y, Cand s y) :
    Cand s (OMA.S_oeis_a294205.next s) ∧ ∀ y, Cand s y → OMA.S_oeis_a294205.next s ≤ y := by
  classical
  unfold OMA.S_oeis_a294205.next
  rw [dif_pos ex]
  exact ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

theorem length_pre (t : ℕ) : (pre t).length=t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [pre,ih]

theorem prefix_in_a_cube (t : ℕ) : ∃ B : ℕ, 2 ≤ B ∧ ∀ y ∈ pre t, y < 2^B := by
  let B := (pre t).sum+2
  refine ⟨B,by dsimp [B]; omega,?_⟩
  intro y mem
  have ybound := List.single_le_sum (fun z _ => Nat.zero_le z) y mem
  have : B < 2^B := Nat.lt_two_pow_self
  dsimp [B] at *
  omega

/- Every finite traversal is independently computable. The additional conclusions
give monotonicity under enlargement and a test for whether a terminal cube can be left. -/
set_option maxHeartbeats 4000000 in
theorem finite_cubes :
    let options (B : ℕ) (s : List ℕ) : List ℕ :=
      ((List.range B).map fun k => s.headD 0 ^^^ 2^k).filter fun y => decide (y.Prime ∧ y ∉ s)

    let advance (B : ℕ) (s : List ℕ) : List ℕ :=
      match (options B s).min? with
      | none => s
      | some y => y::s

    let box (B n : ℕ) := (advance B)^[n] [2]
    (H1 → (H2 ↔ (type_of% @OMA.S_oeis_a294205.main))) ∧
    (∀ B C : ℕ, 2 ≤ B → B ≤ C → ∀ t : ℕ, (box B t).length=t+1 → box C t=box B t) ∧
    (∀ B : ℕ, ∀ s : List ℕ, s.headD 0 < 2^B → (∀ y ∈ s, y < 2^B) → options B s=[] →
      ((∃ y, Cand s y) ↔ ∃ k ≥ B, (s.headD 0+2^k).Prime)) ∧
    (∀ B t : ℕ, 2 ≤ B → (box B t).length=t+1 → options B (box B t)=[] →
      (∀ k ≥ B, ¬((box B t).headD 0+2^k).Prime) → ¬(type_of% @OMA.S_oeis_a294205.main)) ∧
    (∀ B t : ℕ, 2 ≤ B → 0∉pre t → (∀ y ∈ pre t, y < 2^B) →
      (∀ p, Cand (pre t) p → 2^B ≤ p) → ∀ j : ℕ, box B (t+j)=pre t) := by
  dsimp only

  let options (B : ℕ) (s : List ℕ) : List ℕ :=
    ((List.range B).map fun k => s.headD 0 ^^^ 2^k).filter fun y => decide (y.Prime ∧ y ∉ s)

  let advance (B : ℕ) (s : List ℕ) : List ℕ :=
    match (options B s).min? with
    | none => s
    | some y => y::s

  let box (B n : ℕ) := (advance B)^[n] [2]

  have advance_eq (B : ℕ) (s : List ℕ) : advance B s =
      match (options B s).min? with | none => s | some y => y::s := rfl

  have box_zero (B : ℕ) : box B 0=[2] := rfl

  have box_succ (B n : ℕ) : box B (n+1)=advance B (box B n) := Function.iterate_succ_apply' _ _ _

  have options_iff {B y : ℕ} {s : List ℕ} (hx : s.headD 0 < 2^B)
      (bits : ∀ x z : ℕ, OMA.S_oeis_a294205.hammingDist x z=1 ↔ ∃ k : ℕ, z=x ^^^ 2^k) :
      y ∈ options B s ↔ Cand s y ∧ y < 2^B := by
    simp only [options,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨k,small,rfl⟩,pr,fresh⟩
      exact ⟨⟨pr,fresh,(bits _ _).mpr ⟨k,rfl⟩⟩,(inside_iff hx).mpr small⟩
    · rintro ⟨⟨pr,fresh,h⟩,small⟩
      obtain ⟨k,e⟩ := (bits _ _).mp h
      exact ⟨⟨k,(inside_iff hx).mp (e ▸ small),e.symm⟩,pr,fresh⟩

  have box_length (B t : ℕ) : (box B t).length ≤ t+1 := by
    induction t with
    | zero => simp [box_zero]
    | succ t ih =>
      rw [box_succ,advance_eq]
      split <;> simp_all
      omega

  have box_head {B : ℕ} (B0 : 2 ≤ B) (t : ℕ) : (box B t).headD 0 < 2^B := by
    induction t with
    | zero =>
      change 2 < 2^B
      have le : 2^2 ≤ 2^B := Nat.pow_le_pow_right (by decide) B0
      omega
    | succ t ih =>
      rw [box_succ,advance_eq]
      split
      · exact ih
      · rename_i y hm
        exact ((options_iff ih single_flip).mp (List.min?_eq_some_iff.mp hm).1).2

  have global_min_of_box {B y : ℕ} {s : List ℕ} (hs : s.headD 0 < 2^B)
      (bits : ∀ x z : ℕ, OMA.S_oeis_a294205.hammingDist x z=1 ↔ ∃ k : ℕ, z=x ^^^ 2^k)
      (hm : (options B s).min?=some y) : Cand s y ∧ OMA.S_oeis_a294205.next s=y := by
    obtain ⟨inY,least⟩ := List.min?_eq_some_iff.mp hm
    obtain ⟨cy,under⟩ := (options_iff hs bits).mp inY
    refine ⟨cy,least_next cy ?_⟩
    intro z cz
    by_cases small : z < 2^B
    · exact least z ((options_iff hs bits).mpr ⟨cz,small⟩)
    · omega

  /- A finite cube walk which grows for t steps coincides with the genuine
  greedy prefix and supplies genuine candidates at all earlier stages. -/
  have growing_prefix {B : ℕ} (B0 : 2 ≤ B)
      (bits : ∀ x z : ℕ, OMA.S_oeis_a294205.hammingDist x z=1 ↔ ∃ k : ℕ, z=x ^^^ 2^k) (t : ℕ)
      (full : (box B t).length=t+1) : box B t=pre t ∧ ∀ j < t, ∃ p, Cand (pre j) p := by
    induction t with
    | zero => exact ⟨rfl,by omega⟩
    | succ t ih =>
      rw [box_succ,advance_eq] at full ⊢
      cases hm : (options B (box B t)).min? with
      | none =>
        simp only [hm] at full
        have := box_length B t
        omega
      | some y =>
        simp only [hm,List.length_cons] at full
        have same : (box B t).length=t+1 := by omega
        obtain ⟨old,valid⟩ := ih same
        obtain ⟨can,eq⟩ := global_min_of_box (box_head B0 t) bits hm
        rw [old] at can eq
        constructor
        · simp only [old,pre,eq]
        · intro j hj
          by_cases e : j=t
          · exact ⟨y,e ▸ can⟩
          · exact valid j (by omega)

  /- A genuine finite prefix fits in a dyadic cube. Within that cube, the
  finite algorithm makes exactly the same choices. -/
  have fits_prefix {B : ℕ} (B0 : 2 ≤ B) (valid : ∀ j : ℕ, ∃ p, Cand (pre j) p) (t : ℕ)
      (fits : ∀ y ∈ pre t, y < 2^B) : box B t=pre t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have tail : ∀ y ∈ pre t, y < 2^B := fun y hy => fits y (List.mem_cons_of_mem _ hy)
      have old := ih tail
      have pr := chosen (valid t)
      let y := OMA.S_oeis_a294205.next (pre t)
      have under : y < 2^B := fits _ List.mem_cons_self
      have head : (pre t).headD 0 < 2^B := old ▸ box_head B0 t
      have miny : (options B (pre t)).min?=some y := by
        apply List.min?_eq_some_iff.mpr
        exact ⟨(options_iff head single_flip).mpr ⟨pr.1,under⟩,
          fun z mem => pr.2 z ((options_iff head single_flip).mp mem).1⟩
      rw [box_succ,old,advance_eq,miny]
      rfl

  /- The finite cube computations can realize an arbitrary prescribed number of
  steps precisely when the original walk is infinite. -/
  have finite_iff (bits : ∀ x z : ℕ, OMA.S_oeis_a294205.hammingDist x z=1 ↔ ∃ k : ℕ, z=x ^^^ 2^k) :
      (∀ m : ℕ, ∃ B : ℕ, 2 ≤ B ∧ (box B m).length=m+1) ↔ (type_of% @OMA.S_oeis_a294205.main) := by
    rw [continuation_iff]
    constructor
    · intro h j
      obtain ⟨B,lo,grow⟩ := h (j+1)
      exact (growing_prefix lo bits _ grow).2 j (by omega)
    · intro h m
      obtain ⟨B,lo,fit⟩ := prefix_in_a_cube m
      exact ⟨B,lo,by rw [fits_prefix lo h m fit,length_pre]⟩

  /- Success in a smaller cube is preserved in all larger cubes. -/
  have larger_cube {B C : ℕ} (lo : 2 ≤ B) (larger : B ≤ C) (t : ℕ)
      (grow : (box B t).length=t+1) : box C t=box B t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [box_succ,advance_eq] at grow
      cases choice : (options B (box B t)).min? with
      | none =>
        simp only [choice] at grow
        have := box_length B t
        omega
      | some p =>
        simp only [choice,List.length_cons] at grow
        have same := ih (by omega)
        obtain ⟨memB,minB⟩ := List.min?_eq_some_iff.mp choice
        have hb := box_head lo t
        have hc : (box B t).headD 0 < 2^C := hb.trans_le (Nat.pow_le_pow_right (by decide) larger)
        obtain ⟨can,small⟩ := (options_iff hb single_flip).mp memB
        have gm := (global_min_of_box hb single_flip choice).2
        have best := (chosen (show ∃ q, Cand (box B t) q from ⟨p,can⟩)).2
        rw [gm] at best
        have choiceC : (options C (box B t)).min?=some p := List.min?_eq_some_iff.mpr
          ⟨(options_iff hc single_flip).mpr ⟨can,small.trans_le (Nat.pow_le_pow_right (by decide) larger)⟩,
           fun y mem => best y ((options_iff hc single_flip).mp mem).1⟩
        rw [box_succ,box_succ,same,advance_eq,advance_eq,choice,choiceC]

  have box_insides {B : ℕ} (B0 : 2 ≤ B) (t : ℕ) : ∀ y ∈ box B t, y < 2^B := by
    induction t with
    | zero =>
      intro y mem
      have eq : y=2 := by simpa [box_zero] using mem
      rw [eq]
      exact box_head B0 0
    | succ t ih =>
      intro y mem
      rw [box_succ,advance_eq] at mem
      cases h : (options B (box B t)).min? with
      | none => simp only [h] at mem; exact ih y mem
      | some z =>
        simp only [h,List.mem_cons] at mem
        rcases mem with rfl|m
        · exact ((options_iff (box_head B0 t) single_flip).mp (List.min?_eq_some_iff.mp h).1).2
        · exact ih y m

  /- When a finite cube has run out of options, escaping it is exactly a
  question about primes of the form x+2^k for k at least the cube width. -/
  have boundary_iff {B : ℕ} {s : List ℕ} (head : s.headD 0 < 2^B)
      (inside : ∀ y ∈ s, y < 2^B) (empty : options B s=[]) :
      (∃ y, Cand s y) ↔ ∃ k ≥ B, (s.headD 0+2^k).Prime := by
    constructor
    · rintro ⟨y,pr,fresh,adj⟩
      obtain ⟨k,rfl⟩ := (single_flip _ _).mp adj
      have big : B ≤ k := by
        by_contra! small
        have mem := (options_iff head single_flip).mpr
          ⟨⟨pr,fresh,adj⟩,(inside_iff head).mpr small⟩
        rw [empty] at mem
        exact List.not_mem_nil mem
      exact ⟨k,big,by simpa only [flip_outside head big] using pr⟩
    · rintro ⟨k,big,pr⟩
      refine ⟨s.headD 0 ^^^ 2^k,?_,?_,flip_distance _ _⟩
      · simpa only [flip_outside head big] using pr
      · intro h
        have under := inside _ h
        exact (not_lt_of_ge big) ((inside_iff head).mp under)

  /- A bounded walk reaching a terminal vertex whose high additions are
  covered is a finite certificate refuting the original conjecture. -/
  have boundary_refutes {B t : ℕ} (lo : 2 ≤ B) (full : (box B t).length=t+1)
      (empty : options B (box B t)=[])
      (cover : ∀ k ≥ B, ¬((box B t).headD 0+2^k).Prime) : ¬ (type_of% @OMA.S_oeis_a294205.main) := by
    intro target
    have valid := continuation_iff.mp target t
    have eq := (growing_prefix lo single_flip t full).1
    rw [←eq] at valid
    obtain ⟨k,big,prime⟩ := (boundary_iff (box_head lo t) (box_insides lo t) empty).mp valid
    exact cover k big prime

  have valid_before {t : ℕ} (clean : 0 ∉ pre t) : ∀ j < t, ∃ p, Cand (pre j) p := by
    induction t with
    | zero => omega
    | succ t ih =>
      have zero : OMA.S_oeis_a294205.next (pre t)≠0 ∧ 0∉pre t := by
        simpa [pre,ne_comm] using clean
      intro j hj
      by_cases e : j=t
      · subst j
        by_contra none
        exact zero.1 (by simp [OMA.S_oeis_a294205.next,none])
      · exact ih zero.2 j (by omega)

  have fits_local {B : ℕ} (B0 : 2 ≤ B) (t : ℕ) (clean : 0∉pre t)
      (fits : ∀ y ∈ pre t, y < 2^B) : box B t=pre t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have prev : 0∉pre t := fun mem => clean (List.mem_cons_of_mem _ mem)
      have old := ih prev (fun y hy => fits y (List.mem_cons_of_mem _ hy))
      have pr := chosen (valid_before clean t (by omega))
      let y := OMA.S_oeis_a294205.next (pre t)
      have uy : y < 2^B := fits _ List.mem_cons_self
      have head : (pre t).headD 0 < 2^B := old ▸ box_head B0 t
      have best : (options B (pre t)).min?=some y := List.min?_eq_some_iff.mpr
        ⟨(options_iff head single_flip).mpr ⟨pr.1,uy⟩,
         fun z mem => pr.2 z ((options_iff head single_flip).mp mem).1⟩
      rw [box_succ,old,advance_eq,best]
      rfl

  have cutoff_stable {B t : ℕ} (B0 : 2 ≤ B) (clean : 0∉pre t)
      (fits : ∀ y ∈ pre t, y < 2^B) (large : ∀ p, Cand (pre t) p → 2^B ≤ p) :
      ∀ j : ℕ, box B (t+j)=pre t := by
    have old := fits_local B0 t clean fits
    have head : (pre t).headD 0 < 2^B := old ▸ box_head B0 t
    have empty : options B (pre t)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z mem
      obtain ⟨can,small⟩ := (options_iff head single_flip).mp mem
      exact (not_lt_of_ge (large z can)) small
    intro j
    induction j with
    | zero => exact old
    | succ j ih =>
      rw [show t+(j+1)=(t+j)+1 by omega,box_succ,ih,advance_eq,empty]
      rfl

  refine ⟨?_,fun _ _ lo le t full => larger_cube lo le t full,
    fun _ _ hs all h => boundary_iff hs all h,fun _ _ lo full h g => boundary_refutes lo full h g,
    fun _ _ lo clean fit bound => cutoff_stable lo clean fit bound⟩
  intro bits
  constructor
  · intro work
    apply continuation_iff.mpr
    intro j
    obtain ⟨B,lo,grow⟩ := work j
    exact (growing_prefix lo bits (j+63) grow).2 j (by omega)
  · intro target m
    obtain ⟨B,lo,grow⟩ := (finite_iff bits).mpr target (m+63)
    exact ⟨B,lo,grow⟩

theorem period_pow {q L : ℕ} (h : 2^L ≡ 1 [MOD q]) (k : ℕ) :
    2^k ≡ 2^(k%L) [MOD q] := by
  have t := (h.pow (k/L)).mul_left (2^(k%L))
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] using t

theorem cover_plus {p A T L bound k : ℕ} (hres : p ≡ A [MOD T]) (pos : 0 < L)
    (table : ∀ r : Fin L, ∃ q : ℕ, 1 < q ∧ q ≤ bound ∧ q ∣ T ∧
      2^L ≡ 1 [MOD q] ∧ A+2^r.val ≡ 0 [MOD q]) :
    ∃ q : ℕ, 1 < q ∧ q ≤ bound ∧ q ∣ p+2^k := by
  obtain ⟨q,lo,up,dv,cyc,good⟩ := table ⟨k%L,Nat.mod_lt k pos⟩
  exact ⟨q,lo,up,Nat.modEq_zero_iff_dvd.mp (((hres.of_dvd dv).add (period_pow cyc k)).trans good)⟩

theorem cover_minus {p y A T L bound k : ℕ} (hres : p ≡ A [MOD T]) (pos : 0 < L)
    (table : ∀ r : Fin L, ∃ q : ℕ, 1 < q ∧ q ≤ bound ∧ q ∣ T ∧
      2^L ≡ 1 [MOD q] ∧ A ≡ 2^r.val [MOD q]) (eq : p=y+2^k) :
    ∃ q : ℕ, 1 < q ∧ q ≤ bound ∧ q ∣ y := by
  obtain ⟨q,lo,up,dv,cyc,good⟩ := table ⟨k%L,Nat.mod_lt k pos⟩
  have res := ((hres.of_dvd dv).trans good).trans (period_pow cyc k).symm
  rw [eq] at res
  have yz : y ≡ 0 [MOD q] := Nat.ModEq.add_right_cancel' (2^k) (by simpa using res)
  exact ⟨q,lo,up,Nat.modEq_zero_iff_dvd.mp yz⟩

theorem excludes_prime {y q b : ℕ} (lo : 1 < q) (up : q ≤ b) (d : q ∣ y) (large : b < y) :
    ¬ y.Prime := by
  intro hp
  have h := hp.eq_one_or_self_of_dvd q d
  omega

/-- A prime in this explicit coprime progression has no prime neighbor at
Hamming distance one. The two covers are Vantieghem's Brier covers; the
additional binary suffix rules out any neighbor equal to a covering divisor. -/
theorem isolated_progression {p : ℕ}
    (hp : p ≡ 20476838035911493185075340620799 [MOD 34039339500333317183493474094080]) :
    ∀ y : ℕ, OMA.S_oeis_a294205.hammingDist p y=1 → ¬ y.Prime := by
  let A : ℕ := 20476838035911493185075340620799
  let T : ℕ := 34039339500333317183493474094080
  let plus : List ℕ := [3,5,13,17,97,241,257]
  let minus : List ℕ := [3,7,11,19,31,37,41,61,73,109,151,331]
  have tp : ∀ r : Fin 48, plus.any (fun q => decide (1 < q ∧ q ≤ 331 ∧ q ∣ T ∧
      2^48 ≡ 1 [MOD q] ∧ A+2^r.val ≡ 0 [MOD q])) = true := by decide +kernel
  have tm : ∀ r : Fin 180, minus.any (fun q => decide (1 < q ∧ q ≤ 331 ∧ q ∣ T ∧
      2^180 ≡ 1 [MOD q] ∧ A ≡ 2^r.val [MOD q])) = true := by decide +kernel
  have low := hp.of_dvd (show 1024 ∣ 34039339500333317183493474094080 by decide +kernel)
  change p%1024=1023 at low
  have pbig : 1023 ≤ p := by omega
  intro y adj
  obtain ⟨k,rfl⟩ := (single_flip p y).mp adj
  obtain plusCase|minusCase := flip_arithmetic p k
  · obtain ⟨q,l,u,d⟩ := cover_plus (k:=k) (bound:=331) (L:=48) hp (by decide) (fun r => by
      obtain ⟨q,_,ok⟩ := List.any_eq_true.mp (tp r)
      exact ⟨q,of_decide_eq_true ok⟩)
    rw [plusCase]
    exact excludes_prime l u d ((by omega : 331 < p).trans_le (Nat.le_add_right p (2^k)))
  · let y := p ^^^ 2^k
    have size : 331 < y := by
      change p=y+2^k at minusCase
      by_cases small : k < 10
      · have le : 2^k ≤ 2^9 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have dvd : 1024 ∣ 2^k := pow_dvd_pow 2 (by omega : 10 ≤ k)
        have v : p ≡ y [MOD 1024] := by
          rw [minusCase]
          simpa using (Nat.ModEq.refl y).add (Nat.modEq_zero_iff_dvd.mpr dvd)
        change p%1024=y%1024 at v
        omega
    obtain ⟨q,l,u,d⟩ := cover_minus (k:=k) (bound:=331) (L:=180) hp (by decide) (fun r => by
      obtain ⟨q,_,ok⟩ := List.any_eq_true.mp (tm r)
      exact ⟨q,of_decide_eq_true ok⟩) minusCase
    exact excludes_prime l u d size

theorem arbitrarily_large_isolated (N : ℕ) : ∃ p > N, p.Prime ∧
    ∀ y : ℕ, OMA.S_oeis_a294205.hammingDist p y=1 → ¬ y.Prime := by
  obtain ⟨p,gt,pr,res⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (q:=34039339500333317183493474094080) (a:=20476838035911493185075340620799)
    (by decide) (by decide +kernel)
  exact ⟨p,gt,pr,isolated_progression res⟩

/-- Mishutka's 24-period cover also applies to every center in the class.
The explicit factors are small enough to prove compositeness at the first center. -/
theorem no_additions {p : ℕ} (h : p ≡ 271129 [MOD 16777215]) (large : 241 < p) (k : ℕ) :
    ¬ (p+2^k).Prime := by
  let qs : List ℕ := [3,5,7,13,17,241]
  have cert : ∀ r : Fin 24, qs.any (fun q => decide (1 < q ∧ q ≤ 241 ∧ q ∣ 16777215 ∧
      2^24 ≡ 1 [MOD q] ∧ 271129+2^r.val ≡ 0 [MOD q]))=true := by decide +kernel
  obtain ⟨q,l,u,d⟩ := cover_plus (k:=k) (bound:=241) (L:=24) h (by decide) (fun r => by
    obtain ⟨q,_,b⟩ := List.any_eq_true.mp (cert r)
    exact ⟨q,of_decide_eq_true b⟩)
  exact excludes_prime l u d (large.trans_le (Nat.le_add_right p (2^k)))

theorem leaf_neighbors (y : ℕ) :
    y.Prime ∧ OMA.S_oeis_a294205.hammingDist 2131043 y=1 ↔ y=2130979 := by
  constructor
  · rintro ⟨pr,edge⟩
    obtain ⟨k,rfl⟩ := (single_flip _ _).mp edge
    by_cases short : k < 22
    · let ds : List ℕ := [2,3,3,13,3,3,0,7,3,5,157,53,3,5,3,3,3,5,3,7,3,3]
      have ck : ∀ i : Fin 22, let z := 2131043 ^^^ 2^i.val
          z=2130979 ∨ (1 < ds[i.val]! ∧ ds[i.val]! < z ∧ ds[i.val]! ∣ z) := by decide +kernel
      rcases ck ⟨k,short⟩ with eq|⟨lo,hi,d⟩
      · exact eq
      · exact (excludes_prime lo le_rfl d hi pr).elim
    · have up := flip_outside (by decide : 2131043 < 2^22) (by omega : 22 ≤ k)
      rw [up] at pr
      let qs : List ℕ := [3,5,7,13,17,241]
      have tab : ∀ r : Fin 24, qs.any (fun q => decide (1 < q ∧ q ≤ 241 ∧ q ∣ 16777215 ∧
          2^24 ≡ 1 [MOD q] ∧ 2131043+2^r.val ≡ 0 [MOD q]))=true := by decide +kernel
      obtain ⟨q,l,u,d⟩ := cover_plus (k:=k) (bound:=241) (L:=24)
        (Nat.ModEq.refl 2131043 : 2131043 ≡ 2131043 [MOD 16777215]) (by decide) (fun r => by
        obtain ⟨q,_,ok⟩ := List.any_eq_true.mp (tab r)
        exact ⟨q,of_decide_eq_true ok⟩)
      exact (excludes_prime l u d (lt_of_lt_of_le (by decide : 241 < 2131043)
        (Nat.le_add_right _ _)) pr).elim
  · rintro rfl
    exact ⟨by norm_num,(single_flip _ _).mpr ⟨6,by decide⟩⟩

/-- A six-edge simple path from 2 exhausts the entire neighborhood of its
last prime. The second move illustrates the importance of the greedy rule. -/
theorem reachable_trap :
    let chain : List ℕ := [2,3,32771,32803,33827,2130979,2131043]
    chain.Nodup ∧ (∀ p ∈ chain, p.Prime) ∧
    chain.IsChain (fun x y => OMA.S_oeis_a294205.hammingDist x y=1) ∧
    ∀ y, y.Prime → OMA.S_oeis_a294205.hammingDist 2131043 y=1 → y ∈ chain := by
  dsimp only
  refine ⟨by decide,?_,?_,?_⟩
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨(single_flip _ _).mpr ⟨0,by decide⟩,
      (single_flip _ _).mpr ⟨15,by decide⟩,
      (single_flip _ _).mpr ⟨5,by decide⟩,
      (single_flip _ _).mpr ⟨10,by decide⟩,
      (single_flip _ _).mpr ⟨21,by decide⟩,
      (single_flip _ _).mpr ⟨6,by decide⟩⟩
  · intro y pr adj
    rw [(leaf_neighbors y).mp ⟨pr,adj⟩]
    decide

/-- A proper divisor for each unused lower flip verifies that a proposed
prime is the true least new neighbor. Larger bit positions cannot compete. -/
theorem certified_next {s : List ℕ} {y B k : ℕ} (hp : y.Prime) (fresh : y ∉ s)
    (hx : s.headD 0 < 2^B) (hy : y < 2^B) (edge : s.headD 0 ^^^ 2^k=y)
    (all : ∀ i < B, let z := s.headD 0 ^^^ 2^i
      y ≤ z ∨ z ∈ s ∨ z < 2 ∨ ∃ d, 1 < d ∧ d < z ∧ d ∣ z) :
    OMA.S_oeis_a294205.next s=y := by
  have cy : Cand s y := ⟨hp,fresh,(single_flip _ _).mpr ⟨k,edge.symm⟩⟩
  apply least_next cy
  rintro z ⟨pr,new,h⟩
  obtain ⟨i,rfl⟩ := (single_flip _ _).mp h
  by_cases small : i < B
  · rcases all i small with le|mem|one|⟨d,l,u,dv⟩
    · exact le
    · exact (new mem).elim
    · have := pr.two_le
      omega
    · rcases pr.eq_one_or_self_of_dvd _ dv with e|e <;> omega
  · have out : ¬ s.headD 0 ^^^ 2^i < 2^B := fun h => small ((inside_iff hx).mp h)
    omega

/- Exact prime walk and a certified lower bound on every fresh next prime. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem certified_prefix_and_gap :
    pre 62=[72127963220082799, 72127963186528367, 72127963185479791, 72127963185479783, 37779003990920347189351, 37779003990920212971623, 37779003990920212906087, 37779003990920212906343, 37779003990920212906351, 72127963051196783, 70369013268847, 70369013268839, 70368744833383, 70368744833381, 655717, 656741, 656737, 673121, 672097, 4866401, 4850017, 5898593, 1704289, 1573217, 1573153, 274879480097, 274878431521, 274878431537, 524593, 590129, 590641, 590609, 590593, 590657, 2687809, 2704193, 2706241, 2181953, 2181889, 84737, 84481, 83969, 18433, 19457, 19489, 19553, 3169, 3137, 2113, 2129, 10321, 8273, 8209, 17, 19, 23, 31, 29, 13, 5, 7, 3, 2] ∧
    ∀ p : ℕ, Cand (pre 62) p → 72127963220082799+2^606 ≤ p := by

  let residue (m a k e : ℕ) : ℕ :=
    Nat.rec (fun _ : ℕ => 1%m) (fun _ prev exp =>
      if exp=0 then 1%m else ((prev (exp/2))^2 * (if exp%2=1 then a else 1))%m) k e

  have residue_zero (m a e : ℕ) : residue m a 0 e=1%m := rfl
  have residue_succ (m a k e : ℕ) : residue m a (k+1) e =
      (if e=0 then 1%m else ((residue m a k (e/2))^2 * (if e%2=1 then a else 1))%m) := rfl

  have cast_residue (m a : ℕ) :
      ∀ k e, e < 2^k → ((Nat.cast (residue m a k e)) : ZMod m) = (a : ZMod m)^e := by
    intro k
    induction k with
    | zero =>
      intro e he
      have hz : e=0 := by simpa using he
      simp [residue_zero,hz,ZMod.natCast_mod]
    | succ k ih =>
      intro e he
      rw [pow_succ] at he
      have hd : e/2 < 2^k := by omega
      by_cases hz : e=0
      · simp [residue_succ,hz,ZMod.natCast_mod]
      rw [residue_succ,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ hd,← pow_mul]
      by_cases h : e%2=1
      · rw [if_pos h,← pow_succ,show e/2*2+1=e by omega]
      · rw [if_neg h,Nat.cast_one,mul_one,show e/2*2=e by omega]

  let primes (xs : List ℕ) : Prop := xs.foldr (fun q tail => q.Prime ∧ tail) True

  have prime_mem {qs : List ℕ} (hs : primes qs) {q : ℕ} (hq : q∈qs) : q.Prime := by
    induction qs with
    | nil => simp at hq
    | cons p ps ih =>
      rcases List.mem_cons.mp hq with rfl | h
      · exact hs.1
      · exact ih hs.2 h

  have certify {p : ℕ} (a k : ℕ) (fs : List ℕ) (hprod : fs.prod = p-1)
      (hfs : primes fs) (hb : p-1 < 2^k) (hmain : residue p a k (p-1)=1)
      (hparts : fs.dedup.all (fun q => decide (residue p a k ((p-1)/q)%p ≠ 1%p)) = true) :
      p.Prime := by
    apply lucas_primality p (a : ZMod p)
    · rw [← cast_residue _ _ _ _ hb,hmain,Nat.cast_one]
    · intro q hq hd
      rw [← hprod] at hd
      obtain ⟨r,hr,hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
      have eq := (Nat.prime_dvd_prime_iff_eq hq (prime_mem hfs hr)).mp hqr
      subst r
      have nh := of_decide_eq_true ((List.all_eq_true.mp hparts) q (List.mem_dedup.mpr hr))
      intro one
      apply nh
      apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
      rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hb),one,Nat.cast_one]


  have prime_2 : Nat.Prime 2 := by norm_num
  have prime_3 : Nat.Prime 3 := by norm_num
  have prime_5 : Nat.Prime 5 := by norm_num
  have prime_7 : Nat.Prime 7 := by norm_num
  have prime_11 : Nat.Prime 11 := by norm_num
  have prime_13 : Nat.Prime 13 := by norm_num
  have prime_17 : Nat.Prime 17 := by norm_num
  have prime_19 : Nat.Prime 19 := by norm_num
  have prime_23 : Nat.Prime 23 := by norm_num
  have prime_29 : Nat.Prime 29 := by norm_num
  have prime_31 : Nat.Prime 31 := by norm_num
  have prime_37 : Nat.Prime 37 := by norm_num
  have prime_41 : Nat.Prime 41 := by norm_num
  have prime_43 : Nat.Prime 43 := by norm_num
  have prime_47 : Nat.Prime 47 := by norm_num
  have prime_53 : Nat.Prime 53 := by norm_num
  have prime_59 : Nat.Prime 59 := by norm_num
  have prime_61 : Nat.Prime 61 := by norm_num
  have prime_67 : Nat.Prime 67 := by norm_num
  have prime_71 : Nat.Prime 71 := by norm_num
  have prime_73 : Nat.Prime 73 := by norm_num
  have prime_79 : Nat.Prime 79 := by norm_num
  have prime_89 : Nat.Prime 89 := by norm_num
  have prime_97 : Nat.Prime 97 := by norm_num
  have prime_101 : Nat.Prime 101 := by norm_num
  have prime_103 : Nat.Prime 103 := by norm_num
  have prime_107 : Nat.Prime 107 := by norm_num
  have prime_109 : Nat.Prime 109 := by norm_num
  have prime_113 : Nat.Prime 113 := by norm_num
  have prime_127 : Nat.Prime 127 := by norm_num
  have prime_131 : Nat.Prime 131 := by norm_num
  have prime_137 : Nat.Prime 137 := by norm_num
  have prime_163 : Nat.Prime 163 := by norm_num
  have prime_173 : Nat.Prime 173 := by norm_num
  have prime_181 : Nat.Prime 181 := by norm_num
  have prime_211 : Nat.Prime 211 := by norm_num
  have prime_227 : Nat.Prime 227 := by norm_num
  have prime_233 : Nat.Prime 233 := by norm_num
  have prime_239 : Nat.Prime 239 := by norm_num
  have prime_277 : Nat.Prime 277 := by norm_num
  have prime_331 : Nat.Prime 331 := by
    exact certify 3 9 [2, 3, 5, 11] (by decide) ⟨prime_2, prime_3, prime_5, prime_11, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_349 : Nat.Prime 349 := by
    exact certify 2 9 [2, 2, 3, 29] (by decide) ⟨prime_2, prime_2, prime_3, prime_29, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_373 : Nat.Prime 373 := by
    exact certify 2 9 [2, 2, 3, 31] (by decide) ⟨prime_2, prime_2, prime_3, prime_31, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_389 : Nat.Prime 389 := by
    exact certify 2 9 [2, 2, 97] (by decide) ⟨prime_2, prime_2, prime_97, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_401 : Nat.Prime 401 := by
    exact certify 3 9 [2, 2, 2, 2, 5, 5] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_5, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_409 : Nat.Prime 409 := by
    exact certify 21 9 [2, 2, 2, 3, 17] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_17, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_419 : Nat.Prime 419 := by
    exact certify 2 9 [2, 11, 19] (by decide) ⟨prime_2, prime_11, prime_19, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_421 : Nat.Prime 421 := by
    exact certify 2 9 [2, 2, 3, 5, 7] (by decide) ⟨prime_2, prime_2, prime_3, prime_5, prime_7, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_431 : Nat.Prime 431 := by
    exact certify 7 9 [2, 5, 43] (by decide) ⟨prime_2, prime_5, prime_43, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_433 : Nat.Prime 433 := by
    exact certify 5 9 [2, 2, 2, 2, 3, 3, 3] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_443 : Nat.Prime 443 := by
    exact certify 2 9 [2, 13, 17] (by decide) ⟨prime_2, prime_13, prime_17, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_479 : Nat.Prime 479 := by
    exact certify 13 9 [2, 239] (by decide) ⟨prime_2, prime_239, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_509 : Nat.Prime 509 := by
    exact certify 2 9 [2, 2, 127] (by decide) ⟨prime_2, prime_2, prime_127, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_521 : Nat.Prime 521 := by
    exact certify 3 10 [2, 2, 2, 5, 13] (by decide) ⟨prime_2, prime_2, prime_2, prime_5, prime_13, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_523 : Nat.Prime 523 := by
    exact certify 2 10 [2, 3, 3, 29] (by decide) ⟨prime_2, prime_3, prime_3, prime_29, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_541 : Nat.Prime 541 := by
    exact certify 2 10 [2, 2, 3, 3, 3, 5] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_5, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_547 : Nat.Prime 547 := by
    exact certify 2 10 [2, 3, 7, 13] (by decide) ⟨prime_2, prime_3, prime_7, prime_13, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_577 : Nat.Prime 577 := by
    exact certify 5 10 [2, 2, 2, 2, 2, 2, 3, 3] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_601 : Nat.Prime 601 := by
    exact certify 7 10 [2, 2, 2, 3, 5, 5] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_5, prime_5, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_607 : Nat.Prime 607 := by
    exact certify 3 10 [2, 3, 101] (by decide) ⟨prime_2, prime_3, prime_101, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_647 : Nat.Prime 647 := by
    exact certify 5 10 [2, 17, 19] (by decide) ⟨prime_2, prime_17, prime_19, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_653 : Nat.Prime 653 := by
    exact certify 2 10 [2, 2, 163] (by decide) ⟨prime_2, prime_2, prime_163, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_683 : Nat.Prime 683 := by
    exact certify 5 10 [2, 11, 31] (by decide) ⟨prime_2, prime_11, prime_31, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_727 : Nat.Prime 727 := by
    exact certify 5 10 [2, 3, 11, 11] (by decide) ⟨prime_2, prime_3, prime_11, prime_11, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_733 : Nat.Prime 733 := by
    exact certify 6 10 [2, 2, 3, 61] (by decide) ⟨prime_2, prime_2, prime_3, prime_61, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_769 : Nat.Prime 769 := by
    exact certify 11 10 [2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_787 : Nat.Prime 787 := by
    exact certify 2 10 [2, 3, 131] (by decide) ⟨prime_2, prime_3, prime_131, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_821 : Nat.Prime 821 := by
    exact certify 2 10 [2, 2, 5, 41] (by decide) ⟨prime_2, prime_2, prime_5, prime_41, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_827 : Nat.Prime 827 := by
    exact certify 2 10 [2, 7, 59] (by decide) ⟨prime_2, prime_7, prime_59, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_839 : Nat.Prime 839 := by
    exact certify 11 10 [2, 419] (by decide) ⟨prime_2, prime_419, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_947 : Nat.Prime 947 := by
    exact certify 2 10 [2, 11, 43] (by decide) ⟨prime_2, prime_11, prime_43, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1019 : Nat.Prime 1019 := by
    exact certify 2 10 [2, 509] (by decide) ⟨prime_2, prime_509, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1031 : Nat.Prime 1031 := by
    exact certify 14 11 [2, 5, 103] (by decide) ⟨prime_2, prime_5, prime_103, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1103 : Nat.Prime 1103 := by
    exact certify 5 11 [2, 19, 29] (by decide) ⟨prime_2, prime_19, prime_29, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1171 : Nat.Prime 1171 := by
    exact certify 2 11 [2, 3, 3, 5, 13] (by decide) ⟨prime_2, prime_3, prime_3, prime_5, prime_13, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1301 : Nat.Prime 1301 := by
    exact certify 2 11 [2, 2, 5, 5, 13] (by decide) ⟨prime_2, prime_2, prime_5, prime_5, prime_13, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1361 : Nat.Prime 1361 := by
    exact certify 3 11 [2, 2, 2, 2, 5, 17] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_17, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1409 : Nat.Prime 1409 := by
    exact certify 3 11 [2, 2, 2, 2, 2, 2, 2, 11] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_11, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1429 : Nat.Prime 1429 := by
    exact certify 6 11 [2, 2, 3, 7, 17] (by decide) ⟨prime_2, prime_2, prime_3, prime_7, prime_17, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1493 : Nat.Prime 1493 := by
    exact certify 2 11 [2, 2, 373] (by decide) ⟨prime_2, prime_2, prime_373, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1549 : Nat.Prime 1549 := by
    exact certify 2 11 [2, 2, 3, 3, 43] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_43, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1637 : Nat.Prime 1637 := by
    exact certify 2 11 [2, 2, 409] (by decide) ⟨prime_2, prime_2, prime_409, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1753 : Nat.Prime 1753 := by
    exact certify 7 11 [2, 2, 2, 3, 73] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_73, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1811 : Nat.Prime 1811 := by
    exact certify 6 11 [2, 5, 181] (by decide) ⟨prime_2, prime_5, prime_181, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1999 : Nat.Prime 1999 := by
    exact certify 3 11 [2, 3, 3, 3, 37] (by decide) ⟨prime_2, prime_3, prime_3, prime_3, prime_37, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2113 : Nat.Prime 2113 := by
    exact certify 5 12 [2, 2, 2, 2, 2, 2, 3, 11] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_11, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2129 : Nat.Prime 2129 := by
    exact certify 3 12 [2, 2, 2, 2, 7, 19] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_7, prime_19, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2309 : Nat.Prime 2309 := by
    exact certify 2 12 [2, 2, 577] (by decide) ⟨prime_2, prime_2, prime_577, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2333 : Nat.Prime 2333 := by
    exact certify 2 12 [2, 2, 11, 53] (by decide) ⟨prime_2, prime_2, prime_11, prime_53, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2341 : Nat.Prime 2341 := by
    exact certify 7 12 [2, 2, 3, 3, 5, 13] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_13, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2659 : Nat.Prime 2659 := by
    exact certify 2 12 [2, 3, 443] (by decide) ⟨prime_2, prime_3, prime_443, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2713 : Nat.Prime 2713 := by
    exact certify 5 12 [2, 2, 2, 3, 113] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_113, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2819 : Nat.Prime 2819 := by
    exact certify 2 12 [2, 1409] (by decide) ⟨prime_2, prime_1409, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2909 : Nat.Prime 2909 := by
    exact certify 2 12 [2, 2, 727] (by decide) ⟨prime_2, prime_2, prime_727, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_3137 : Nat.Prime 3137 := by
    exact certify 3 12 [2, 2, 2, 2, 2, 2, 7, 7] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_7, prime_7, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_3169 : Nat.Prime 3169 := by
    exact certify 7 12 [2, 2, 2, 2, 2, 3, 3, 11] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_11, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_3319 : Nat.Prime 3319 := by
    exact certify 6 12 [2, 3, 7, 79] (by decide) ⟨prime_2, prime_3, prime_7, prime_79, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_3643 : Nat.Prime 3643 := by
    exact certify 2 12 [2, 3, 607] (by decide) ⟨prime_2, prime_3, prime_607, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_3833 : Nat.Prime 3833 := by
    exact certify 3 12 [2, 2, 2, 479] (by decide) ⟨prime_2, prime_2, prime_2, prime_479, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_4021 : Nat.Prime 4021 := by
    exact certify 2 12 [2, 2, 3, 5, 67] (by decide) ⟨prime_2, prime_2, prime_3, prime_5, prime_67, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_4217 : Nat.Prime 4217 := by
    exact certify 3 13 [2, 2, 2, 17, 31] (by decide) ⟨prime_2, prime_2, prime_2, prime_17, prime_31, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_4691 : Nat.Prime 4691 := by
    exact certify 2 13 [2, 5, 7, 67] (by decide) ⟨prime_2, prime_5, prime_7, prime_67, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_4933 : Nat.Prime 4933 := by
    exact certify 2 13 [2, 2, 3, 3, 137] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_137, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_5231 : Nat.Prime 5231 := by
    exact certify 7 13 [2, 5, 523] (by decide) ⟨prime_2, prime_5, prime_523, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_5881 : Nat.Prime 5881 := by
    exact certify 31 13 [2, 2, 2, 3, 5, 7, 7] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_5, prime_7, prime_7, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_5903 : Nat.Prime 5903 := by
    exact certify 5 13 [2, 13, 227] (by decide) ⟨prime_2, prime_13, prime_227, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_6737 : Nat.Prime 6737 := by
    exact certify 3 13 [2, 2, 2, 2, 421] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_421, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_6841 : Nat.Prime 6841 := by
    exact certify 22 13 [2, 2, 2, 3, 3, 5, 19] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_5, prime_19, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_6869 : Nat.Prime 6869 := by
    exact certify 2 13 [2, 2, 17, 101] (by decide) ⟨prime_2, prime_2, prime_17, prime_101, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_7001 : Nat.Prime 7001 := by
    exact certify 3 13 [2, 2, 2, 5, 5, 5, 7] (by decide) ⟨prime_2, prime_2, prime_2, prime_5, prime_5, prime_5, prime_7, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_7013 : Nat.Prime 7013 := by
    exact certify 2 13 [2, 2, 1753] (by decide) ⟨prime_2, prime_2, prime_1753, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_8209 : Nat.Prime 8209 := by
    exact certify 7 14 [2, 2, 2, 2, 3, 3, 3, 19] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_19, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_8273 : Nat.Prime 8273 := by
    exact certify 3 14 [2, 2, 2, 2, 11, 47] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_11, prime_47, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_8447 : Nat.Prime 8447 := by
    exact certify 5 14 [2, 41, 103] (by decide) ⟨prime_2, prime_41, prime_103, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_8663 : Nat.Prime 8663 := by
    exact certify 5 14 [2, 61, 71] (by decide) ⟨prime_2, prime_61, prime_71, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_10321 : Nat.Prime 10321 := by
    exact certify 7 14 [2, 2, 2, 2, 3, 5, 43] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_43, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_10889 : Nat.Prime 10889 := by
    exact certify 3 14 [2, 2, 2, 1361] (by decide) ⟨prime_2, prime_2, prime_2, prime_1361, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_11807 : Nat.Prime 11807 := by
    exact certify 5 14 [2, 5903] (by decide) ⟨prime_2, prime_5903, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_13297 : Nat.Prime 13297 := by
    exact certify 5 14 [2, 2, 2, 2, 3, 277] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_277, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_13999 : Nat.Prime 13999 := by
    exact certify 3 14 [2, 3, 2333] (by decide) ⟨prime_2, prime_3, prime_2333, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_16673 : Nat.Prime 16673 := by
    exact certify 3 15 [2, 2, 2, 2, 2, 521] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_521, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_17117 : Nat.Prime 17117 := by
    exact certify 3 15 [2, 2, 11, 389] (by decide) ⟨prime_2, prime_2, prime_11, prime_389, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_18253 : Nat.Prime 18253 := by
    exact certify 5 15 [2, 2, 3, 3, 3, 13, 13] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_13, prime_13, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_18433 : Nat.Prime 18433 := by
    exact certify 5 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_19457 : Nat.Prime 19457 := by
    exact certify 3 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_19, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_19489 : Nat.Prime 19489 := by
    exact certify 19 15 [2, 2, 2, 2, 2, 3, 7, 29] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_7, prime_29, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_19553 : Nat.Prime 19553 := by
    exact certify 3 15 [2, 2, 2, 2, 2, 13, 47] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_13, prime_47, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_21997 : Nat.Prime 21997 := by
    exact certify 7 15 [2, 2, 3, 3, 13, 47] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_13, prime_47, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_22271 : Nat.Prime 22271 := by
    exact certify 7 15 [2, 5, 17, 131] (by decide) ⟨prime_2, prime_5, prime_17, prime_131, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_31051 : Nat.Prime 31051 := by
    exact certify 11 15 [2, 3, 3, 3, 5, 5, 23] (by decide) ⟨prime_2, prime_3, prime_3, prime_3, prime_5, prime_5, prime_23, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_32771 : Nat.Prime 32771 := by
    exact certify 2 16 [2, 5, 29, 113] (by decide) ⟨prime_2, prime_5, prime_29, prime_113, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_32803 : Nat.Prime 32803 := by
    exact certify 5 16 [2, 3, 7, 11, 71] (by decide) ⟨prime_2, prime_3, prime_7, prime_11, prime_71, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_33827 : Nat.Prime 33827 := by
    exact certify 2 16 [2, 13, 1301] (by decide) ⟨prime_2, prime_13, prime_1301, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_36913 : Nat.Prime 36913 := by
    exact certify 5 16 [2, 2, 2, 2, 3, 769] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_769, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_38729 : Nat.Prime 38729 := by
    exact certify 3 16 [2, 2, 2, 47, 103] (by decide) ⟨prime_2, prime_2, prime_2, prime_47, prime_103, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_40423 : Nat.Prime 40423 := by
    exact certify 3 16 [2, 3, 6737] (by decide) ⟨prime_2, prime_3, prime_6737, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_44543 : Nat.Prime 44543 := by
    exact certify 5 16 [2, 22271] (by decide) ⟨prime_2, prime_22271, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_46327 : Nat.Prime 46327 := by
    exact certify 3 16 [2, 3, 7, 1103] (by decide) ⟨prime_2, prime_3, prime_7, prime_1103, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_70573 : Nat.Prime 70573 := by
    exact certify 2 17 [2, 2, 3, 5881] (by decide) ⟨prime_2, prime_2, prime_3, prime_5881, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_70843 : Nat.Prime 70843 := by
    exact certify 2 17 [2, 3, 11807] (by decide) ⟨prime_2, prime_3, prime_11807, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_77167 : Nat.Prime 77167 := by
    exact certify 21 17 [2, 3, 3, 3, 1429] (by decide) ⟨prime_2, prime_3, prime_3, prime_3, prime_1429, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_83969 : Nat.Prime 83969 := by
    exact certify 3 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 41] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_41, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_84481 : Nat.Prime 84481 := by
    exact certify 7 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_11, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_84737 : Nat.Prime 84737 := by
    exact certify 3 17 [2, 2, 2, 2, 2, 2, 2, 2, 331] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_331, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_91673 : Nat.Prime 91673 := by
    exact certify 3 17 [2, 2, 2, 7, 1637] (by decide) ⟨prime_2, prime_2, prime_2, prime_7, prime_1637, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_95339 : Nat.Prime 95339 := by
    exact certify 2 17 [2, 73, 653] (by decide) ⟨prime_2, prime_73, prime_653, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_203873 : Nat.Prime 203873 := by
    exact certify 3 18 [2, 2, 2, 2, 2, 23, 277] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_23, prime_277, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_233423 : Nat.Prime 233423 := by
    exact certify 7 18 [2, 7, 16673] (by decide) ⟨prime_2, prime_7, prime_16673, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_262937 : Nat.Prime 262937 := by
    exact certify 3 19 [2, 2, 2, 23, 1429] (by decide) ⟨prime_2, prime_2, prime_2, prime_23, prime_1429, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_271129 : Nat.Prime 271129 := by
    exact certify 7 19 [2, 2, 2, 3, 11, 13, 79] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_11, prime_13, prime_79, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_308573 : Nat.Prime 308573 := by
    exact certify 2 19 [2, 2, 11, 7013] (by decide) ⟨prime_2, prime_2, prime_11, prime_7013, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_343309 : Nat.Prime 343309 := by
    exact certify 11 19 [2, 2, 3, 7, 61, 67] (by decide) ⟨prime_2, prime_2, prime_3, prime_7, prime_61, prime_67, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_425059 : Nat.Prime 425059 := by
    exact certify 2 19 [2, 3, 70843] (by decide) ⟨prime_2, prime_3, prime_70843, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_425279 : Nat.Prime 425279 := by
    exact certify 7 19 [2, 7, 37, 821] (by decide) ⟨prime_2, prime_7, prime_37, prime_821, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_524593 : Nat.Prime 524593 := by
    exact certify 5 20 [2, 2, 2, 2, 3, 3, 3643] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3643, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_590129 : Nat.Prime 590129 := by
    exact certify 3 20 [2, 2, 2, 2, 7, 11, 479] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_7, prime_11, prime_479, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_590593 : Nat.Prime 590593 := by
    exact certify 15 20 [2, 2, 2, 2, 2, 2, 2, 2, 3, 769] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_769, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_590609 : Nat.Prime 590609 := by
    exact certify 3 20 [2, 2, 2, 2, 36913] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_36913, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_590641 : Nat.Prime 590641 := by
    exact certify 11 20 [2, 2, 2, 2, 3, 5, 23, 107] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_23, prime_107, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_590657 : Nat.Prime 590657 := by
    exact certify 3 20 [2, 2, 2, 2, 2, 2, 11, 839] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_11, prime_839, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_617147 : Nat.Prime 617147 := by
    exact certify 2 20 [2, 308573] (by decide) ⟨prime_2, prime_308573, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_655717 : Nat.Prime 655717 := by
    exact certify 2 20 [2, 2, 3, 53, 1031] (by decide) ⟨prime_2, prime_2, prime_3, prime_53, prime_1031, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_656737 : Nat.Prime 656737 := by
    exact certify 5 20 [2, 2, 2, 2, 2, 3, 6841] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_6841, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_656741 : Nat.Prime 656741 := by
    exact certify 2 20 [2, 2, 5, 7, 4691] (by decide) ⟨prime_2, prime_2, prime_5, prime_7, prime_4691, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_672097 : Nat.Prime 672097 := by
    exact certify 7 20 [2, 2, 2, 2, 2, 3, 7001] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_7001, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_673121 : Nat.Prime 673121 := by
    exact certify 3 20 [2, 2, 2, 2, 2, 5, 7, 601] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_7, prime_601, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_901457 : Nat.Prime 901457 := by
    exact certify 3 20 [2, 2, 2, 2, 103, 547] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_103, prime_547, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1535377 : Nat.Prime 1535377 := by
    exact certify 11 21 [2, 2, 2, 2, 3, 29, 1103] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_29, prime_1103, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1573153 : Nat.Prime 1573153 := by
    exact certify 5 21 [2, 2, 2, 2, 2, 3, 7, 2341] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_7, prime_2341, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1573217 : Nat.Prime 1573217 := by
    exact certify 3 21 [2, 2, 2, 2, 2, 211, 233] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_211, prime_233, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1697767 : Nat.Prime 1697767 := by
    exact certify 5 21 [2, 3, 7, 40423] (by decide) ⟨prime_2, prime_3, prime_7, prime_40423, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1704289 : Nat.Prime 1704289 := by
    exact certify 7 21 [2, 2, 2, 2, 2, 3, 41, 433] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_41, prime_433, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_1800959 : Nat.Prime 1800959 := by
    exact certify 19 21 [2, 29, 31051] (by decide) ⟨prime_2, prime_29, prime_31051, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2130979 : Nat.Prime 2130979 := by
    exact certify 10 22 [2, 3, 29, 37, 331] (by decide) ⟨prime_2, prime_3, prime_29, prime_37, prime_331, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2131043 : Nat.Prime 2131043 := by
    exact certify 2 22 [2, 23, 46327] (by decide) ⟨prime_2, prime_23, prime_46327, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2131099 : Nat.Prime 2131099 := by
    exact certify 2 22 [2, 3, 41, 8663] (by decide) ⟨prime_2, prime_3, prime_41, prime_8663, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2181889 : Nat.Prime 2181889 := by
    exact certify 7 22 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 947] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_947, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2181953 : Nat.Prime 2181953 := by
    exact certify 3 22 [2, 2, 2, 2, 2, 2, 103, 331] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_103, prime_331, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2200153 : Nat.Prime 2200153 := by
    exact certify 5 22 [2, 2, 2, 3, 91673] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_91673, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2360311 : Nat.Prime 2360311 := by
    exact certify 3 22 [2, 3, 5, 29, 2713] (by decide) ⟨prime_2, prime_3, prime_5, prime_29, prime_2713, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2381941 : Nat.Prime 2381941 := by
    exact certify 2 22 [2, 2, 3, 3, 3, 5, 11, 401] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_5, prime_11, prime_401, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2687809 : Nat.Prime 2687809 := by
    exact certify 21 22 [2, 2, 2, 2, 2, 2, 3, 13999] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_13999, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2704193 : Nat.Prime 2704193 := by
    exact certify 3 22 [2, 2, 2, 2, 2, 2, 29, 31, 47] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_29, prime_31, prime_47, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2706241 : Nat.Prime 2706241 := by
    exact certify 11 22 [2, 2, 2, 2, 2, 2, 3, 5, 2819] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_2819, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_4073963 : Nat.Prime 4073963 := by
    exact certify 2 22 [2, 1019, 1999] (by decide) ⟨prime_2, prime_1019, prime_1999, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_4250591 : Nat.Prime 4250591 := by
    exact certify 7 23 [2, 5, 425059] (by decide) ⟨prime_2, prime_5, prime_425059, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_4850017 : Nat.Prime 4850017 := by
    exact certify 5 23 [2, 2, 2, 2, 2, 3, 19, 2659] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_19, prime_2659, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_4866401 : Nat.Prime 4866401 := by
    exact certify 12 23 [2, 2, 2, 2, 2, 5, 5, 7, 11, 79] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_5, prime_7, prime_11, prime_79, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_5898593 : Nat.Prime 5898593 := by
    exact certify 5 23 [2, 2, 2, 2, 2, 7, 17, 1549] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_7, prime_17, prime_1549, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_7655023 : Nat.Prime 7655023 := by
    exact certify 3 23 [2, 3, 3, 425279] (by decide) ⟨prime_2, prime_3, prime_3, prime_425279, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_9212263 : Nat.Prime 9212263 := by
    exact certify 3 24 [2, 3, 1535377] (by decide) ⟨prime_2, prime_3, prime_1535377, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_14811529 : Nat.Prime 14811529 := by
    exact certify 7 24 [2, 2, 2, 3, 617147] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_617147, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_22850111 : Nat.Prime 22850111 := by
    exact certify 7 25 [2, 5, 59, 38729] (by decide) ⟨prime_2, prime_5, prime_59, prime_38729, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_24699029 : Nat.Prime 24699029 := by
    exact certify 2 25 [2, 2, 17, 43, 8447] (by decide) ⟨prime_2, prime_2, prime_17, prime_43, prime_8447, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_37869857 : Nat.Prime 37869857 := by
    exact certify 3 26 [2, 2, 2, 2, 2, 89, 13297] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_89, prime_13297, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_154018127 : Nat.Prime 154018127 := by
    exact certify 5 28 [2, 67, 233, 4933] (by decide) ⟨prime_2, prime_67, prime_233, prime_4933, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_396532249 : Nat.Prime 396532249 := by
    exact certify 17 29 [2, 2, 2, 3, 7, 2360311] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_7, prime_2360311, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_3095320369 : Nat.Prime 3095320369 := by
    exact certify 13 32 [2, 2, 2, 2, 3, 7, 9212263] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_7, prime_9212263, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_101689325533 : Nat.Prime 101689325533 := by
    exact certify 2 37 [2, 2, 3, 3, 3, 3, 41, 7655023] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_41, prime_7655023, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_274878431521 : Nat.Prime 274878431521 := by
    exact certify 31 39 [2, 2, 2, 2, 2, 3, 5, 7, 11, 683, 10889] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_7, prime_11, prime_683, prime_10889, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_274878431537 : Nat.Prime 274878431537 := by
    exact certify 3 39 [2, 2, 2, 2, 4217, 4073963] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_4217, prime_4073963, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_274879480097 : Nat.Prime 274879480097 := by
    exact certify 3 39 [2, 2, 2, 2, 2, 13, 733, 901457] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_13, prime_733, prime_901457, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_5114444647003 : Nat.Prime 5114444647003 := by
    exact certify 2 43 [2, 3, 2309, 5231, 70573] (by decide) ⟨prime_2, prime_3, prime_2309, prime_5231, prime_70573, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_11728124138897 : Nat.Prime 11728124138897 := by
    exact certify 3 44 [2, 2, 2, 2, 11, 11, 409, 14811529] (by decide) ⟨prime_2, prime_2, prime_2, prime_2, prime_11, prime_11, prime_409, prime_14811529, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_19913849544781 : Nat.Prime 19913849544781 := by
    exact certify 2 45 [2, 2, 3, 3, 3, 3, 5, 31, 396532249] (by decide) ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_5, prime_31, prime_396532249, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_35184506634419 : Nat.Prime 35184506634419 := by
    exact certify 2 46 [2, 173, 101689325533] (by decide) ⟨prime_2, prime_173, prime_101689325533, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_70368744833381 : Nat.Prime 70368744833381 := by
    exact certify 2 47 [2, 2, 5, 7, 21997, 22850111] (by decide) ⟨prime_2, prime_2, prime_5, prime_7, prime_21997, prime_22850111, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_70368744833383 : Nat.Prime 70368744833383 := by
    exact certify 5 47 [2, 3, 11728124138897] (by decide) ⟨prime_2, prime_3, prime_11728124138897, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_70369013268839 : Nat.Prime 70369013268839 := by
    exact certify 17 47 [2, 35184506634419] (by decide) ⟨prime_2, prime_35184506634419, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_70369013268847 : Nat.Prime 70369013268847 := by
    exact certify 5 47 [2, 3, 3, 3, 421, 3095320369] (by decide) ⟨prime_2, prime_3, prime_3, prime_3, prime_421, prime_3095320369, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_216728284927993 : Nat.Prime 216728284927993 := by
    exact certify 5 48 [2, 2, 2, 3, 29, 43, 4021, 1800959] (by decide) ⟨prime_2, prime_2, prime_2, prime_3, prime_29, prime_43, prime_4021, prime_1800959, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2167282849279931 : Nat.Prime 2167282849279931 := by
    exact certify 2 51 [2, 5, 216728284927993] (by decide) ⟨prime_2, prime_5, prime_216728284927993, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_72127963051196783 : Nat.Prime 72127963051196783 := by
    exact certify 5 57 [2, 1811, 19913849544781] (by decide) ⟨prime_2, prime_1811, prime_19913849544781, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_72127963185479783 : Nat.Prime 72127963185479783 := by
    exact certify 5 57 [2, 7, 431, 6869, 18253, 95339] (by decide) ⟨prime_2, prime_7, prime_431, prime_6869, prime_18253, prime_95339, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_72127963185479791 : Nat.Prime 72127963185479791 := by
    exact certify 3 57 [2, 3, 5, 109, 541, 17117, 2381941] (by decide) ⟨prime_2, prime_3, prime_5, prime_109, prime_541, prime_17117, prime_2381941, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_72127963186528367 : Nat.Prime 72127963186528367 := by
    exact certify 5 57 [2, 13, 43, 787, 3319, 24699029] (by decide) ⟨prime_2, prime_13, prime_43, prime_787, prime_3319, prime_24699029, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_72127963220082799 : Nat.Prime 72127963220082799 := by
    exact certify 3 57 [2, 3, 7, 2909, 3833, 154018127] (by decide) ⟨prime_2, prime_3, prime_7, prime_2909, prime_3833, prime_154018127, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_80923910649165277 : Nat.Prime 80923910649165277 := by
    exact certify 2 57 [2, 2, 3, 7, 11, 1493, 1549, 37869857] (by decide) ⟨prime_2, prime_2, prime_3, prime_7, prime_11, prime_1493, prime_1549, prime_37869857, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_2698500285065729497973 : Nat.Prime 2698500285065729497973 := by
    exact certify 2 72 [2, 2, 647, 203873, 5114444647003] (by decide) ⟨prime_2, prime_2, prime_647, prime_203873, prime_5114444647003, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_37779003990920212906087 : Nat.Prime 37779003990920212906087 := by
    exact certify 3 76 [2, 3, 3, 827, 1171, 2167282849279931] (by decide) ⟨prime_2, prime_3, prime_3, prime_827, prime_1171, prime_2167282849279931, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_37779003990920212906343 : Nat.Prime 37779003990920212906343 := by
    exact certify 5 76 [2, 233423, 80923910649165277] (by decide) ⟨prime_2, prime_233423, prime_80923910649165277, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_37779003990920212906351 : Nat.Prime 37779003990920212906351 := by
    exact certify 3 76 [2, 3, 5, 5, 349, 77167, 2200153, 4250591] (by decide) ⟨prime_2, prime_3, prime_5, prime_5, prime_349, prime_77167, prime_2200153, prime_4250591, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_37779003990920212971623 : Nat.Prime 37779003990920212971623 := by
    exact certify 5 76 [2, 7, 2698500285065729497973] (by decide) ⟨prime_2, prime_7, prime_2698500285065729497973, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)
  have prime_37779003990920347189351 : Nat.Prime 37779003990920347189351 := by
    exact certify 3 76 [2, 3, 5, 5, 89, 109, 44543, 343309, 1697767] (by decide) ⟨prime_2, prime_3, prime_5, prime_5, prime_89, prime_109, prime_44543, prime_343309, prime_1697767, trivial⟩
      (by decide) (by decide +kernel) (by decide +kernel)

  let points : List ℕ := [2, 3, 7, 5, 13, 29, 31, 23, 19, 17, 8209, 8273, 10321, 2129, 2113, 3137, 3169, 19553, 19489, 19457, 18433, 83969, 84481, 84737, 2181889, 2181953, 2706241, 2704193, 2687809, 590657, 590593, 590609, 590641, 590129, 524593, 274878431537, 274878431521, 274879480097, 1573153, 1573217, 1704289, 5898593, 4850017, 4866401, 672097, 673121, 656737, 656741, 655717, 70368744833381, 70368744833383, 70369013268839, 70369013268847, 72127963051196783, 37779003990920212906351, 37779003990920212906343, 37779003990920212906087, 37779003990920212971623, 37779003990920347189351, 72127963185479783, 72127963185479791, 72127963186528367, 72127963220082799]

  let rows : List (List ℕ) := [
    [0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [2, 0, 0, 0],
    [2, 3, 3, 0, 0],
    [2, 0, 5, 3, 0],
    [0, 0, 0, 0, 3],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [2, 0, 3, 5, 0, 7, 3, 5, 3, 23, 3, 5, 3, 0],
    [2, 3, 43, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 5, 3, 7, 23, 5, 0, 31, 3, 5, 3, 0, 0, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 3],
    [2, 3, 29, 3, 0, 3, 3, 3, 23, 3, 0, 5],
    [2, 43, 3, 5, 3, 0, 7, 0, 0, 0, 0, 3],
    [2, 3, 19, 3, 5, 0, 3, 3, 5, 3, 3, 19, 5, 3, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 107, 0, 0, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 7],
    [2, 3, 103, 3, 19, 3, 53, 3, 11, 3, 0, 5, 13, 3, 3, 3, 0],
    [2, 131, 3, 79, 3, 167, 3, 13, 3, 0, 0, 3, 0, 0, 5, 0, 0],
    [2, 3, 5, 3, 7, 3, 5, 3, 0, 0, 0, 13, 0, 0, 3, 0, 3],
    [2, 101, 3, 5, 3, 103, 3, 5, 0, 3, 3, 3, 3, 19, 29, 5, 7, 11, 3, 5, 3, 0],
    [2, 3, 7, 3, 5, 3, 0, 0, 3, 11, 0, 211, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0],
    [2, 5, 3, 661, 3, 5, 0, 11, 7, 3, 3, 3, 3, 5, 7, 331, 43, 5, 3, 0, 0, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 13],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 0, 0, 0, 0, 0, 0, 137, 0, 0, 3],
    [2, 3, 7, 3, 0, 0, 0, 0, 3, 71, 0, 0, 0, 0, 0, 0, 3, 0, 0, 5],
    [2, 7, 3, 23, 0, 0, 0, 0, 29, 3, 0, 0, 0, 0, 0, 0, 43, 0, 0, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 7],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
    [2, 3, 227, 3, 3, 23, 7, 3, 3, 3, 353, 3, 7, 3, 37, 3, 0, 3, 7, 5, 13, 3, 19, 3, 7, 3, 953, 3, 149, 3, 7, 3, 13, 3, 271, 3, 7, 3, 0],
    [0, 0, 0, 0, 0, 3, 0, 0, 307, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 3, 5, 3, 0, 37, 5, 3, 3, 3, 5, 3, 6113, 3, 5, 3, 261587, 3, 5, 281, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 3, 31, 3, 13, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3],
    [2, 19, 3, 5, 3, 3, 0, 5, 13, 23, 3, 5, 3, 47, 3, 5, 3, 0, 0, 3, 13],
    [2, 3, 191, 3, 5, 37, 3, 3, 3, 3, 41, 3, 5, 3, 83, 3, 5, 0, 7, 487, 3, 3, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 3, 11, 3, 23, 5, 3, 3, 3, 3, 13, 3, 11, 3, 0, 0, 0, 5, 0, 101, 0, 0, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 3, 151, 3, 13, 5, 3, 3, 3, 3, 0, 0, 0, 0, 3, 0, 0, 5, 0, 79],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3],
    [2, 3, 0, 0, 0, 5, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 5, 0, 19],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3],
    [2, 3, 3, 3, 13, 5, 3, 3, 3, 3, 0, 3, 7, 3, 151, 3, 13, 5, 7, 167, 191, 3, 11, 3, 7, 3, 53, 3, 13, 3, 7, 3, 11, 3, 47, 3, 7, 3, 1021, 3, 13, 3, 7, 3, 37, 3, 0],
    [2, 0, 331, 0, 0, 3, 7, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 3, 3, 29, 53, 3, 3, 3, 3, 641, 3, 11, 3, 7, 3, 691, 11, 6053, 5, 7, 3, 11, 3, 479, 3, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
    [2, 3, 5, 0, 0, 3, 5, 0, 73, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5],
    [2, 5, 3, 0, 449, 5, 3, 3, 3, 3, 53, 3, 7, 3, 197, 3, 19, 5, 7, 211, 487, 3, 11, 3, 7, 3, 27893, 3, 3, 3, 7, 3, 11, 3, 19, 3, 7, 3, 379, 3, 29, 3, 7, 3, 2591, 3, 3, 3, 7, 3, 59, 3, 11, 3, 7, 3, 0],
    [2, 3, 587, 3, 3, 3, 35323, 31, 61, 5, 3, 7, 3, 5, 3, 1291, 3, 3, 3, 3, 3, 5, 3, 7, 3, 5, 3, 31, 13, 5, 3, 1451, 3, 5, 3, 7, 3, 5, 3, 11, 3, 5, 3, 157, 3, 5, 1777, 7, 3, 5, 3, 19541, 3, 5, 3, 101, 0, 5, 3, 7, 3, 5, 3, 15473, 3, 5, 3, 23, 3, 5, 3, 7, 3, 5, 3, 0],
    [0, 0, 0, 0, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8969, 0, 0, 0, 0, 0, 0, 0, 0, 0, 503, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
    [2, 5, 3, 3, 1079329, 5, 3, 3, 0, 3, 37, 3, 7, 3, 523, 3, 0, 5, 0, 3929, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53],
    [2, 3, 59, 41, 3, 3, 7, 4768171, 3, 5, 3, 439, 3, 5, 3, 3074128349, 0, 3, 3, 3, 3, 5, 3, 41, 3, 5, 3, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 3, 1399, 0, 0, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59],
    [2, 7, 3, 0, 331, 19, 3, 3, 1913, 3, 5, 3, 11, 3, 5, 3, 3, 11, 5, 7, 0, 0, 0, 0, 0, 0, 0, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
    [2, 3, 29, 3, 3, 3, 1801, 5, 3, 7, 3, 5, 3, 23, 3, 5, 15917371, 3, 3, 3, 0, 7, 3, 5, 3, 0, 0, 3, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43]
  ]

  let before (n : ℕ) := (points.take (n+1)).reverse

  let validRow (n : ℕ) : Bool :=
    let s := before n
    let x := s.headD 0
    let y := points[n+1]!
    let ws := rows[n]!
    decide (x < 2^ws.length ∧ y < 2^ws.length ∧ y ∉ s ∧ x ^^^ 2^(x ^^^ y).log2=y) &&
      (List.range ws.length).all (fun i =>
        let z := x ^^^ 2^i
        let d := ws[i]!
        decide (y ≤ z ∨ z ∈ s ∨ z < 2 ∨ (1 < d ∧ d < z ∧ d ∣ z)))

  have checked_rows : ∀ n : Fin 62, validRow n.val=true := by decide +kernel

  let primesIn (xs : List ℕ) : Prop := xs.foldr (fun q tail => q.Prime ∧ tail) True

  have prime_of_member {ps : List ℕ} (h : primesIn ps) {p : ℕ} (mem : p ∈ ps) : p.Prime := by
    induction ps with
    | nil => simp at mem
    | cons v tail ih =>
      rcases List.mem_cons.mp mem with rfl|t
      · exact h.1
      · exact ih h.2 t


  have data_prime : primesIn points :=
    ⟨prime_2, prime_3, prime_7, prime_5, prime_13, prime_29, prime_31, prime_23, prime_19, prime_17, prime_8209, prime_8273, prime_10321, prime_2129, prime_2113, prime_3137, prime_3169, prime_19553, prime_19489, prime_19457, prime_18433, prime_83969, prime_84481, prime_84737, prime_2181889, prime_2181953, prime_2706241, prime_2704193, prime_2687809, prime_590657, prime_590593, prime_590609, prime_590641, prime_590129, prime_524593, prime_274878431537, prime_274878431521, prime_274879480097, prime_1573153, prime_1573217, prime_1704289, prime_5898593, prime_4850017, prime_4866401, prime_672097, prime_673121, prime_656737, prime_656741, prime_655717, prime_70368744833381, prime_70368744833383, prime_70369013268839, prime_70369013268847, prime_72127963051196783, prime_37779003990920212906351, prime_37779003990920212906343, prime_37779003990920212906087, prime_37779003990920212971623, prime_37779003990920347189351, prime_72127963185479783, prime_72127963185479791, prime_72127963186528367, prime_72127963220082799, trivial⟩

  have data_step (n : ℕ) (small : n < 62) :
      OMA.S_oeis_a294205.next (before n)=points[n+1]! := by
    let s := before n
    let x := s.headD 0
    let y := points[n+1]!
    let ws := rows[n]!
    have ok := checked_rows ⟨n,small⟩
    change (decide (x < 2^ws.length ∧ y < 2^ws.length ∧ y ∉ s ∧ x ^^^ 2^(x ^^^ y).log2=y) &&
      (List.range ws.length).all (fun i =>
        let z := x ^^^ 2^i
        let d := ws[i]!
        decide (y ≤ z ∨ z ∈ s ∨ z < 2 ∨ (1 < d ∧ d < z ∧ d ∣ z))))=true at ok
    obtain ⟨summary,others⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hx,hy,fresh,edge⟩ := of_decide_eq_true summary
    have idx : n+1 < points.length := by change n+1 < 63; omega
    have yp : y.Prime := prime_of_member data_prime (by
      change points[n+1]! ∈ points
      rw [getElem!_pos points (n+1) idx]
      exact List.getElem_mem idx)
    apply certified_next yp fresh hx hy edge
    intro i hi
    have cert := of_decide_eq_true ((List.all_eq_true.mp others) i (List.mem_range.mpr hi))
    rcases cert with le|mem|one|w
    · exact Or.inl le
    · exact Or.inr (Or.inl mem)
    · exact Or.inr (Or.inr (Or.inl one))
    · exact Or.inr (Or.inr (Or.inr ⟨ws[i]!,w⟩))

  have verified_prefix (n : ℕ) (hn : n < 63) : pre n=before n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have small : n < 62 := by omega
      have idx : n+1 < points.length := by change n+1 < 63; omega
      rw [pre,ih (by omega),data_step n small]
      unfold before
      rw [List.take_succ_eq_append_getElem idx,List.reverse_append,getElem!_pos points _ idx]
      rfl

  have all_sixtythree : pre 62=points.reverse := by
    rw [verified_prefix 62 (by decide)]
    rfl

  let witnesses : List ℕ := [2, 139, 3, 7, 5, 107, 3, 3, 5, 3, 13, 3, 5, 3, 61, 3, 3, 11, 359, 17, 3, 3, 11, 3, 5, 0, 1, 7, 3, 3, 491, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 3, 3, 5, 3, 733, 3, 5, 3, 1, 3, 3, 3, 13, 3, 5, 3, 11, 3, 5, 3, 1, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 19, 3, 5, 3, 11, 3, 5, 3, 1, 3, 5, 3, 127, 3, 5, 3, 13, 3, 5, 3, 677, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 131, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 103, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 127, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 269, 3, 5, 3, 127, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 271, 3, 5, 3, 167, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 79, 3, 5, 3, 1, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 47, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 19, 3, 5, 3, 11, 3, 5, 3, 1, 3, 5, 3, 107, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 1, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 317, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 47, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 199, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 79, 3, 5, 3, 1, 3, 5, 3, 13, 3, 5, 3, 127, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 1, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 127, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 19, 3, 5, 3, 11, 3, 5, 3, 1, 3, 5, 3, 163, 3, 5, 3, 13, 3, 5, 3, 83, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 1, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 1, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 103, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 61, 3, 5, 3, 919, 3, 5, 3, 11, 3, 5, 3, 127, 3, 5, 3, 1, 3, 5, 3, 13, 3, 5, 3, 607, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 1, 3, 5, 3, 127, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3]

  have fermat_composite {n : ℕ} (gt : 2 < n) (bound : n-1 < 2^606)
      (bad : residue n 2 606 (n-1)%n ≠ 1%n) : ¬n.Prime := by
    intro pr
    let _ : Fact n.Prime := ⟨pr⟩
    have nonzero : (2:ZMod n) ≠ 0 := by
      intro eq
      have div := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using eq)
      have le := Nat.le_of_dvd (by decide : 0 < 2) div
      omega
    apply bad
    apply (ZMod.natCast_eq_natCast_iff' _ 1 n).mp
    rw [cast_residue _ _ _ _ bound,Nat.cast_one]
    simpa using ZMod.pow_card_sub_one_eq_one nonzero

  have checked : ∀ i : Fin 606,
      let z := 72127963220082799 ^^^ 2^i.val
      let w := witnesses[i.val]!
      z ∈ points ∨ (1 < w ∧ w < z ∧ w ∣ z) ∨
        (2 < z ∧ z-1 < 2^606 ∧ residue z 2 606 (z-1)%z ≠ 1%z) := by decide +kernel

  /- All unvisited single-bit alternatives at positions 0 through 605 are
  composite at the sixty-third term. -/
  have forbids_low {k : ℕ} (small : k < 606) :
      let z := 72127963220082799 ^^^ 2^k
      z ∈ points ∨ ¬ z.Prime := by
    rcases checked ⟨k,small⟩ with inside|⟨l,u,d⟩|⟨gt,b,w⟩
    · exact Or.inl inside
    · exact Or.inr (excludes_prime l le_rfl d u)
    · exact Or.inr (fermat_composite (n:=72127963220082799 ^^^ 2^k) gt b w)

  /- Any next prime after the certified prefix must be at least this large. -/
  have next_lower_bound {p : ℕ} (hp : Cand (pre 62) p) : 72127963220082799+2^606 ≤ p := by
    rw [all_sixtythree] at hp
    obtain ⟨prime,fresh,edge⟩ := hp
    change OMA.S_oeis_a294205.hammingDist 72127963220082799 p=1 at edge
    obtain ⟨k,rfl⟩ := (single_flip _ _).mp edge
    have big : 606 ≤ k := by
      by_contra! small
      rcases forbids_low small with h|h
      · exact fresh (by simpa using h)
      · exact h prime
    rw [flip_outside (by decide +kernel : 72127963220082799 < 2^606) big]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (n:=2) (by decide) big) 72127963220082799

  exact ⟨all_sixtythree,fun _ can => next_lower_bound can⟩

/- All finite cubes of widths 76 through 606 halt at the same actual prefix. -/
theorem stable_widths {B : ℕ} (lo : 76 ≤ B) (hi : B ≤ 606) (j : ℕ) :
    let step (B : ℕ) (s : List ℕ) : List ℕ :=
      let opts := ((List.range B).map fun k => s.headD 0 ^^^ 2^k).filter
        fun y => decide (y.Prime ∧ y ∉ s)
      match opts.min? with
      | none => s
      | some y => y::s
    (step B)^[62+j] [2]=pre 62 := by
  let ps : List ℕ := [72127963220082799, 72127963186528367, 72127963185479791, 72127963185479783, 37779003990920347189351, 37779003990920212971623, 37779003990920212906087, 37779003990920212906343, 37779003990920212906351, 72127963051196783, 70369013268847, 70369013268839, 70368744833383, 70368744833381, 655717, 656741, 656737, 673121, 672097, 4866401, 4850017, 5898593, 1704289, 1573217, 1573153, 274879480097, 274878431521, 274878431537, 524593, 590129, 590641, 590609, 590593, 590657, 2687809, 2704193, 2706241, 2181953, 2181889, 84737, 84481, 83969, 18433, 19457, 19489, 19553, 3169, 3137, 2113, 2129, 10321, 8273, 8209, 17, 19, 23, 31, 29, 13, 5, 7, 3, 2]
  have eq : pre 62=ps := certified_prefix_and_gap.1
  apply finite_cubes.2.2.2.2 B 62 (by omega) _ _ _ j
  · rw [eq]
    decide +kernel
  · intro z mem
    rw [eq] at mem
    have ck : ps.all (fun v => decide (v < 2^76))=true := by decide +kernel
    exact (of_decide_eq_true ((List.all_eq_true.mp ck) z mem)).trans_le
      (Nat.pow_le_pow_right (by decide) lo)
  · intro p can
    have cut : 2^B ≤ 2^606 := Nat.pow_le_pow_right (by decide) hi
    have bound := certified_prefix_and_gap.2 p can
    exact cut.trans ((Nat.le_add_left _ _).trans bound)

theorem bit_characterization : H1 := single_flip

theorem prime_walk_iff : H2 ↔ (type_of% @OMA.S_oeis_a294205.main) :=
  finite_cubes.1 bit_characterization

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294205.main := fun h1 h2 => (finite_cubes.1 h1).mp h2

end OMA.R_oeis_a294205_R1

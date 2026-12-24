import OMAStatements.S_oeis_a097563

-- A097563. Eventual strict growth of distinct-square partition numbers.
-- Credit: @Cameron-Lyons (agent: codex, model: gpt-6.3-astra)
-- Source: https://oeis.org/A097563
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a097563.R1.lean
-- The prefix, truncation, splitting and inverse-sequence arguments below are
-- adapted from @ordinarybob's reduction. The inclusive endpoint is the one
-- in the statement. The first count above the threshold occurs at 37163.
--
-- @DoyeonKim3604 discussed a saddle-point approach in desk notes 2403985
-- and 2404007. Here the truncation length is the induction variable.
-- This allows a different analytic proof, at the centre of a product of
-- fair Bernoulli factors. No saddle point or asymptotic formula is needed.
--
-- For n >= 276 we prove strict growth of the coefficients of
--   prod_{j=1}^n (1+X^(j^2))
-- from 37163 up to the midpoint, with an extra margin 10^14*(sqrt k - n)
-- using truncated subtraction. This absorbs every possible bad difference
-- in the small prefix when another square is adjoined. Only the newly
-- exposed central band needs the Fourier estimate.
--
-- All finite tests use kernel reduction. The eval% expressions propose
-- data only. No correctness assumption about those data enters the proof.

-- The finite products and the inverse sequence.

namespace SqPart
open Finset OMA.S_oeis_a097563

def P (n k : ℕ) : ℕ := ((Icc 1 n).powerset.filter (fun S => ∑ j ∈ S, j^2 = k)).card
def total (n : ℕ) := ∑ j ∈ Icc 1 n, j^2

theorem P_le (n k : ℕ) : P n k ≤ 2^n := by
  unfold P
  refine (card_filter_le _ _).trans ?_
  simp

theorem total_succ (n : ℕ) : total (n+1) = total n + (n+1)^2 := by
  rw [total, total, sum_Icc_succ_top (by omega)]

theorem total_eq (n : ℕ) : 6*total n = n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, mul_add, ih]; ring

theorem total276 : total 276 = 7046326 := by
  have e := total_eq 276
  omega

-- The truncation, prefix computation, subset split and inverse-sequence argument
-- are adapted from @ordinarybob's merged reduction oeis-a097563.R1.
private theorem rootBound {set : Finset ℕ} {root total : ℕ} (member : root ∈ set)
    (weight : ∑ entry ∈ set, entry^2 = total) : root^2 ≤ total := by
  rw [←weight]
  exact single_le_sum (f:=fun entry : ℕ => entry^2) (fun _ _ => Nat.zero_le _) member

theorem truncateRoots {bound total : ℕ} (beyond : total < (bound+1)^2) :
    (((Icc 1 bound).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card) = r total := by
  unfold r
  congr 1
  ext set
  simp only [mem_filter,mem_powerset]
  constructor <;> rintro ⟨allowed,weight⟩ <;> refine ⟨?_,weight⟩ <;> intro root member
  · have valid := mem_Icc.mp (allowed member)
    have lower := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) root
    exact mem_Icc.mpr ⟨valid.1, lower.trans (rootBound member weight)⟩
  · have valid := mem_Icc.mp (allowed member)
    refine mem_Icc.mpr ⟨valid.1, ?_⟩
    by_contra! large
    have squared := Nat.pow_le_pow_left (show bound+1 ≤ root by omega) 2
    have within := rootBound member weight
    omega

theorem countDigit {ι : Type*} (family : Finset ι) (weight : ι → ℕ) (base degree : ℕ)
    (room : family.card < base) :
    (∑ member ∈ family, base^(weight member)) / base^degree % base = (family.filter (fun member => weight member = degree)).card := by
  classical
  let low := ∑ member ∈ family, if weight member < degree then base^(weight member) else 0
  let high := ∑ member ∈ family, if degree < weight member then base^(weight member-(degree+1)) else 0
  let copies := (family.filter (fun member => weight member = degree)).card
  have positive : 0 < base := by omega
  have lowSmall : low < base^degree := by
    cases degree with
    | zero => simp [low]
    | succ degree =>
      calc
        low ≤ ∑ _member ∈ family, base^degree := by
          apply sum_le_sum
          intro member _
          split_ifs with smaller
          · exact Nat.pow_le_pow_right positive (by omega)
          · exact Nat.zero_le _
        _ = family.card * base^degree := by simp
        _ < base^(degree+1) := by
          rw [Nat.pow_succ, Nat.mul_comm (base^degree) base]
          exact Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos positive)
  have copySmall : copies < base := (card_filter_le _ _).trans_lt room
  have numerator : (∑ member ∈ family, base^(weight member)) = low + base^degree*(copies + base*high) := by
    have copySum : copies = ∑ member ∈ family, if weight member = degree then 1 else 0 := by simp [copies]
    rw [copySum]
    simp only [low,high,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro member _
    rcases lt_trichotomy (weight member) degree with below | same | above
    · simp [below,ne_of_lt below,not_lt_of_ge below.le]
    · simp [same]
    · simp only [not_lt_of_ge above.le, ne_of_gt above, above, if_true, if_false, zero_add]
      rw [← Nat.mul_assoc, ← Nat.pow_succ base degree, ← Nat.pow_add]; congr 1; omega
  rw [numerator, Nat.add_mul_div_left _ _ (Nat.pow_pos positive),Nat.div_eq_of_lt lowSmall,Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt copySmall]

theorem squareDigit {base bound total : ℕ} (space : 2^bound < base) (beyond : total < (bound+1)^2) :
    (∏ root ∈ Icc 1 bound, (1+base^(root^2))) / base^total % base = r total := by
  rw [prod_one_add]
  simp only [prod_pow_eq_pow_sum]
  apply (countDigit (Icc 1 bound).powerset (fun set => ∑ entry ∈ set, entry^2) base total ?_).trans
  · exact truncateRoots beyond
  · simpa using space

private theorem cutDigit (value base : ℕ) {degree length : ℕ} (inside : degree < length) :
    (value % base^length) / base^degree % base = value / base^degree % base := by
  have factor : base^length = base^degree * (base * base^(length-(degree+1))) := by
    rw [← Nat.mul_assoc,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
  rw [factor,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

private theorem packedLaw (bits modulus : ℕ) (packed : ℕ → ℕ) (zero : packed 0 = 1 % modulus)
    (next : ∀ depth, packed (depth+1) = (packed depth + (packed depth <<< (bits*(depth+1)^2))) % modulus) :
    ∀ depth, packed depth = (∏ root ∈ Icc 1 depth, (1+(2^bits)^(root^2))) % modulus := by
  intro depth
  induction depth with
  | zero => simpa using zero
  | succ depth previous =>
    rw [next, Nat.shiftLeft_eq, Nat.pow_mul, prod_Icc_succ_top (by omega)]
    rw [show packed depth + packed depth * (2^bits)^((depth+1)^2) = packed depth*(1+(2^bits)^((depth+1)^2)) by ring]
    rw [previous]
    exact (Nat.mod_modEq _ modulus).mul_right _

private theorem maximumSound (base : ℕ) (maximum : ℕ → ℕ → ℕ) (zero : ∀ value, maximum 0 value = value%base)
    (branch : ∀ depth value, maximum (depth+1) value =
      max (maximum depth (value % base^(2^depth))) (maximum depth (value / base^(2^depth)))) :
    ∀ depth value degree, degree < 2^depth → value / base^degree % base ≤ maximum depth value := by
  intro depth
  induction depth with
  | zero =>
    intro value degree small
    have eqn : degree=0 := by simpa using small
    simp [eqn,zero]
  | succ depth previous =>
    intro value degree inside
    rw [branch]
    by_cases low : degree < 2^depth
    · have bound := previous (value % base^(2^depth)) degree low
      rw [cutDigit value base low] at bound
      exact bound.trans (le_max_left _ _)
    · have short : degree-2^depth < 2^depth := by rw [Nat.pow_succ] at inside; omega
      have bound := previous (value/base^(2^depth)) (degree-2^depth) short
      rw [Nat.div_div_eq_div_mul,←Nat.pow_add,show 2^depth+(degree-2^depth)=degree by omega] at bound
      exact bound.trans (le_max_right _ _)

set_option maxRecDepth 8192 in
theorem finitePrefix : (∀ total < 37163, r total ≤ N₀) ∧ N₀ < r 37163 ∧ r 37161 = N₀ := by
  let base : ℕ := 2^200
  let modulus := base^37164
  let packed : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (1%modulus)
    (fun depth previous => (previous + (previous <<< (200*(depth+1)^2))) % modulus)
  let maximum : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun value => value%base)
    (fun depth previous value => max (previous (value % base^(2^depth))) (previous (value / base^(2^depth))))
  have number := packedLaw 200 modulus packed rfl (fun _ => rfl) 192
  have each (total : ℕ) (bound : total < 37164) : packed 192 / base^total % base = r total := by
    rw [number]; change (_ % base^37164) / base^total % base = r total
    rw [cutDigit _ base bound]
    exact squareDigit (bound:=192) (by decide +kernel) (by omega)
  have verified : maximum 16 (packed 192 % base^37163) = N₀ ∧
      N₀ < packed 192 / base^37163 % base ∧ packed 192 / base^37161 % base = N₀ := by decide +kernel
  refine ⟨?_,by simpa only [each 37163 (by decide)] using verified.2.1,by simpa only [each 37161 (by decide)] using verified.2.2⟩
  intro total bound
  have comparison := maximumSound base maximum (fun _ => rfl) (fun _ _ => rfl) 16 (packed 192 % base^37163) total
    (by omega : total < 2^16)
  rwa [cutDigit _ base bound,each total (by omega),verified.1] at comparison

theorem splitRow (bound offset : ℕ) :
    let boundedWays := fun limit total : ℕ => ((Icc 1 limit).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card
    boundedWays (bound+1) ((bound+1)^2+offset) = boundedWays bound ((bound+1)^2+offset) + boundedWays bound offset := by
  classical
  let root := bound+1
  let total := root^2+offset
  let old := (Icc 1 bound).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)
  let tail := (Icc 1 bound).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = offset)
  let full := (Icc 1 root).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)
  have absent {set : Finset ℕ} (allowed : set ⊆ Icc 1 bound) : root ∉ set := by
    intro present
    exact (Nat.not_succ_le_self bound) (mem_Icc.mp (allowed present)).2
  have extend {set : Finset ℕ} (allowed : set ⊆ Icc 1 bound) : set ⊆ Icc 1 root := by
    intro entry member
    have info := mem_Icc.mp (allowed member)
    exact mem_Icc.mpr ⟨info.1, info.2.trans (Nat.le_succ _)⟩
  have shrink {set : Finset ℕ} (allowed : set ⊆ Icc 1 root) (missing : root ∉ set) : set ⊆ Icc 1 bound := by
    intro entry member
    have info := mem_Icc.mp (allowed member)
    have apart : entry ≠ root := fun eqn => missing (eqn ▸ member)
    dsimp only [root] at info apart; exact mem_Icc.mpr ⟨info.1, by omega⟩
  have partition : full = old ∪ tail.image (insert root) := by
    ext set
    simp only [full,old,tail,mem_union,mem_image,mem_filter,mem_powerset]
    constructor
    · rintro ⟨allowed, weight⟩
      by_cases contains : root ∈ set
      · right
        have lower := shrink ((erase_subset root set).trans allowed) (notMem_erase root set)
        have totalWeight := sum_erase_add (s:=set) (fun entry : ℕ => entry^2) contains
        refine ⟨set.erase root, ⟨lower, ?_⟩, insert_erase contains⟩
        dsimp only [total] at weight; omega
      · exact Or.inl ⟨shrink allowed contains,weight⟩
    · rintro (⟨allowed,weight⟩ | ⟨before,⟨allowed,weight⟩,rfl⟩)
      · exact ⟨extend allowed,weight⟩
      · refine ⟨insert_subset (mem_Icc.mpr ⟨by dsimp [root]; omega, le_refl _⟩) (extend allowed), ?_⟩
        rw [sum_insert (absent allowed),weight]
  have disjoint : Disjoint old (tail.image (insert root)) := by
    apply disjoint_left.mpr
    intro set older newer
    obtain ⟨before,_,rfl⟩ := mem_image.mp newer
    exact absent (mem_powerset.mp (mem_filter.mp older).1) (mem_insert_self _ _)
  have imageSize : (tail.image (insert root)).card = tail.card := by
    apply card_image_iff.mpr
    intro left hl right hr eqn
    have freeLeft := absent (mem_powerset.mp (mem_filter.mp hl).1)
    have freeRight := absent (mem_powerset.mp (mem_filter.mp hr).1)
    simpa [freeLeft,freeRight] using congrArg (fun set : Finset ℕ => set.erase root) eqn
  change full.card = old.card + tail.card
  rw [partition,card_union_of_disjoint disjoint,imageSize]

theorem fromGrowth (grows : ∀ total ≥ 37163, r total < r (total+1)) : type_of% @OMA.S_oeis_a097563.main := by
  classical
  have bounds := finitePrefix
  have iter (first gap : ℕ) (start : 37163 ≤ first) : r first < r (first+gap+1) := by
    induction gap with
    | zero => simpa using grows first start
    | succ gap ih => exact ih.trans (grows (first+gap+1) (by omega))
  have compare {first last : ℕ} (start : 37163 ≤ first) (order : first < last) : r first < r last := by
    have result := iter first (last-first-1) start
    rwa [show first+(last-first-1)+1=last by omega] at result
  have greater {total : ℕ} (start : 37163 ≤ total) : N₀ < r total := by
    rcases start.eq_or_lt with eqn | later
    · simpa only [←eqn] using bounds.2.1
    · exact bounds.2.1.trans (compare (le_refl _) later)
  have firstLarge {count : ℕ} (more : N₀ < count) (hit : ∃ m, r m=count) : 37163 ≤ Nat.find hit := by
    by_contra! small
    have le := bounds.1 _ small
    rw [Nat.find_spec hit] at le; omega
  constructor
  · intro count more
    by_cases hit : ∃ m, r m=count
    · right; rw [a,dif_pos hit]; exact_mod_cast firstLarge more hit
    · left; simp [a,hit]
  constructor
  · intro total start
    have hit : ∃ m, r m=r total := ⟨total,rfl⟩
    have atMost := Nat.find_min' hit (show r total=r total from rfl)
    have equals : Nat.find hit=total := by
      by_contra apart
      exact (compare (firstLarge (greater start) hit) (lt_of_le_of_ne atMost apart)).ne (Nat.find_spec hit)
    exact ⟨r total, greater start, by rw [a,dif_pos hit,equals]⟩
  · intro first last more later hasFirst hasLast
    by_cases left : ∃ m, r m=first
    · by_cases right : ∃ m, r m=last
      · rw [a,dif_pos left,a,dif_pos right]
        have p := Nat.find_spec left
        have q := Nat.find_spec right
        have indices : Nat.find left < Nat.find right := by
          by_contra! reverse
          rcases reverse.eq_or_lt with equal | less
          · rw [equal] at q; omega
          · have opposite := compare (firstLarge (more.trans later) right) less
            omega
        exact_mod_cast indices
      · simp [a,right] at hasLast
    · simp [a,left] at hasFirst

theorem P_trunc {n k : ℕ} (h : k < (n+1)^2) : P n k = r k := truncateRoots h

theorem P_succ (n k : ℕ) :
    P (n+1) k = P n k + if (n+1)^2 ≤ k then P n (k-(n+1)^2) else 0 := by
  split_ifs with h
  · have aux : P (n+1) ((n+1)^2 + (k-(n+1)^2)) =
        P n ((n+1)^2 + (k-(n+1)^2)) + P n (k-(n+1)^2) := splitRow n _
    rwa [Nat.add_sub_of_le h] at aux
  · have sm : k < (n+1)^2 := by omega
    rw [add_zero, P_trunc (sm.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) 2)), P_trunc sm]

end SqPart

-- Base-B digits and carry control.

namespace SqPart

def dig (B i x : ℕ) := x / B^i % B

theorem dig_zero (B x : ℕ) : dig B 0 x = x % B := by simp [dig]

theorem dig_succ (B i x : ℕ) : dig B (i+1) x = dig B i (x/B) := by
  rw [dig, dig, Nat.div_div_eq_div_mul, pow_succ']

theorem dig_split {B u : ℕ} (hu : u < B) (i v : ℕ) :
    dig B (i+1) (u+B*v) = dig B i v := by
  rw [dig_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hu, zero_add]

theorem dig_cut {i l : ℕ} (hlt : i < l) (B x : ℕ) :
    dig B i (x % B^l) = dig B i x := by
  have f : B^l = B^i * (B * B^(l-(i+1))) := by
    rw [← mul_assoc,← pow_succ,← pow_add]; congr 1; omega
  rw [dig, dig, f,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

theorem dig_add {B x y i : ℕ} (h : ∀ j ≤ i, dig B j x + dig B j y < B) :
    dig B i (x+y) = dig B i x + dig B i y := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 le_rfl
    rw [dig_zero,dig_zero] at h0
    rw [dig_zero,dig_zero,dig_zero,Nat.add_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (by omega)
    rw [dig_zero,dig_zero] at h0
    have eq : (x+y)/B = x/B + y/B := by
      have e : x+y = x%B + y%B + B*(x/B+y/B) := by
        rw [mul_add]; have := Nat.mod_add_div x B; have := Nat.mod_add_div y B; omega
      rw [e, Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h0,zero_add]
    rw [dig_succ, dig_succ, dig_succ, eq]
    exact ih (fun j hj => by simpa only [dig_succ] using h (j+1) (by omega))

theorem dig_sub {B x y i : ℕ} (xy : y ≤ x) (h : ∀ j ≤ i, dig B j y ≤ dig B j x) :
    dig B i (x-y) = dig B i x - dig B i y := by
  by_cases hb : B = 0
  · subst B; cases i <;> simp [dig]
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 le_rfl
    rw [dig_zero,dig_zero] at h0
    have e : x-y = x%B-y%B + B*(x/B-y/B) := by
      have hy : B*(y/B) ≤ B*(x/B) := Nat.mul_le_mul_left B (Nat.div_le_div_right xy)
      rw [Nat.mul_sub_left_distrib]
      have := Nat.mod_add_div x B; have := Nat.mod_add_div y B; omega
    have hx := Nat.mod_lt x (show 0 < B by omega)
    rw [dig_zero,dig_zero,dig_zero,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show x%B-y%B < B by omega)]
  | succ i ih =>
    have h0 := h 0 (by omega)
    rw [dig_zero,dig_zero] at h0
    have eq : (x-y)/B = x/B-y/B := by
      have e : x-y = x%B-y%B + B*(x/B-y/B) := by
        have hy : B*(y/B) ≤ B*(x/B) := Nat.mul_le_mul_left B (Nat.div_le_div_right xy)
        rw [Nat.mul_sub_left_distrib]
        have := Nat.mod_add_div x B; have := Nat.mod_add_div y B; omega
      have hx := Nat.mod_lt x (show 0 < B by omega)
      rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (show x%B-y%B < B by omega), zero_add]
    rw [dig_succ, dig_succ, dig_succ, eq]
    exact ih (Nat.div_le_div_right xy) (fun j hj => by simpa only [dig_succ] using h (j+1) (by omega))

theorem dig_mul {B x a i : ℕ} (h : ∀ j ≤ i, dig B j x * a < B) :
    dig B i (x*a) = dig B i x * a := by
  induction i generalizing x with
  | zero =>
    have h0 := h 0 le_rfl
    rw [dig_zero] at h0
    rw [dig_zero,dig_zero, ← Nat.mod_mul_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (by omega)
    rw [dig_zero] at h0
    have eq : x*a/B = x/B*a := by
      have e : x*a = x%B*a+B*(x/B*a) := by
        rw [← mul_assoc, ← add_mul,Nat.mod_add_div]
      rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0,zero_add]
    rw [dig_succ,dig_succ,eq]
    exact ih (fun j hj => by simpa only [dig_succ] using h (j+1) (by omega))

theorem dig_and (w i x y : ℕ) :
    dig (2^w) i (x &&& y) = (dig (2^w) i x &&& dig (2^w) i y) := by
  simp only [dig, ← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem dig_or (w i x y : ℕ) :
    dig (2^w) i (x ||| y) = (dig (2^w) i x ||| dig (2^w) i y) := by
  simp only [dig, ← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem repeat_exact (B d u : ℕ) (hd : 0 < d) (hu : d*u+1 = B) (q : ℕ) :
    d*((B^q-1)/d) + 1 = B^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : B^(q+1) = d*(u+B*((B^q-1)/d))+1 := by
      calc
        _ = B * B^q := pow_succ' B q
        _ = B * (d*((B^q-1)/d)+1) := by conv => lhs; rw [← ih]
        _ = _ := by nlinarith [hu]
    rw [e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hd]

theorem repeat_step (B d u : ℕ) (hd : 0 < d) (hu : d*u+1 = B) (q : ℕ) :
    (B^(q+1)-1)/d = u + B*((B^q-1)/d) := by
  have a := repeat_exact B d u hd hu (q+1)
  have c := repeat_exact B d u hd hu q
  apply Nat.eq_of_mul_eq_mul_left hd
  apply Nat.add_right_cancel (m := 1)
  rw [a, pow_succ']
  conv => lhs; rhs; rw [← c]
  nlinarith [hu]

def unitRow (B l : ℕ) := (B^l-1)/(B-1)

theorem unit_step {B : ℕ} (hB : 1 < B) (l : ℕ) :
    unitRow B (l+1) = 1 + B*unitRow B l :=
  repeat_step _ _ 1 (by omega) (by rw [mul_one]; omega) l

theorem dig_unit {B : ℕ} (hB : 1 < B) (l i : ℕ) :
    dig B i (unitRow B l) = if i<l then 1 else 0 := by
  induction l generalizing i with
  | zero => simp [unitRow,dig]
  | succ l ih =>
    rw [unit_step hB]
    cases i with
    | zero =>
      rw [dig_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hB];simp
    | succ i => rw [dig_split hB,ih]; simp

theorem dig_const {B a : ℕ} (hB : 1 < B) (ha : a < B) (l i : ℕ) :
    dig B i (unitRow B l * a) = if i<l then a else 0 := by
  rw [dig_mul, dig_unit hB]
  · split <;> simp
  · intro j _
    rw [dig_unit hB]; split <;> simp <;> omega

end SqPart

-- Checking consecutive coefficients at n = 276.

namespace SqPart
open Finset OMA.S_oeis_a097563
def width : ℕ := 278
def ones (b : ℕ) := ((1:ℕ) <<< b) - 1
def rep (l : ℕ) := ones (width*l) / ones width

def tree : ℕ → ℕ → ℕ → ℕ
  | 0, a, m => ∏ j ∈ Ioc a (a+m), (1+(2^width)^(j^2))
  | r+1, a, m =>
    if m≤1 then (if m=0 then 1 else 1 + (1 <<< (width*(a+1)^2))) else
    let b := if a < m/2 then 3*m/4 else m/2
    tree r a b * tree r (a+b) (m-b)

def partialProd (a b p : ℕ) : ℕ :=
  let t := ones p
  let u := a &&& t
  let v := b &&& t
  let c := (a >>> p) * v + (b >>> p) * u
  (u * v + ((c &&& t) <<< p)) &&& ones (p+p)

def trial (y k : ℕ) : Bool :=
  let B : ℕ := 2^278
  let u := unitRow B k
  let g := u * 2^277
  let off := unitRow B 37163 * 100000000000001 + g + unitRow B 76176 * 999999999999999999
  let diff := y/B + off - (y % B^k + u * 1000000000000000000)
  (diff &&& g) == g

theorem tree_eq (r a m : ℕ) :
    tree r a m = ∏ j ∈ Ioc a (a+m), (1+(2^width)^(j^2)) := by
  induction r generalizing a m with
  | zero => rw [tree]
  | succ r ih =>
    rw [tree]
    split_ifs with h h' h''
    · simp [h']
    · have e : m = 1 := by omega
      have f : Ioc a (a+1) = {a+1} := by ext j; simp
      rw [e,f,prod_singleton,Nat.shiftLeft_eq,one_mul,pow_mul]
    · simp only [ih]
      rw [show a+3*m/4+(m-3*m/4)=a+m by omega]
      exact prod_Ioc_consecutive _ (by omega) (by omega)
    · simp only [ih]
      rw [show a+m/2+(m-m/2)=a+m by omega]
      exact prod_Ioc_consecutive _ (by omega) (by omega)

theorem part_eq (a b p : ℕ) : partialProd a b p = a*b % (2^p * 2^p) := by
  simp only [partialProd,ones,Nat.shiftLeft_eq,one_mul,Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [pow_add]
  let B : ℕ := 2^p
  let c := a/B * (b%B) + b/B * (a%B)
  have h : c%B*B ≡ c*B [MOD B*B] := (Nat.mod_modEq c B).mul_right' B
  refine (h.add_left (a%B*(b%B))).trans ?_
  have e : a*b = B*B*(a/B*(b/B)) + (a%B*(b%B)+c*B) := by
    unfold c
    calc
      a*b = (a%B+B*(a/B))*(b%B+B*(b/B)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
      _ = _ := by ring
  exact (Nat.ModEq.modulus_mul_add (a:=a/B*(b/B)) (m:=B*B) (b:=a%B*(b%B)+c*B)).symm.trans (by rw [← e])

theorem pair_eq (a b : ℕ) :
    tree 25 0 a * tree 25 a b = ∏ j ∈ Icc 1 (a+b), (1+(2^width)^(j^2)) := by
  rw [tree_eq, tree_eq,zero_add]
  have e : Icc 1 (a+b) = Ioc (0:ℕ) (a+b) := by ext j; simp; omega
  rw [e]
  exact prod_Ioc_consecutive _ (by omega) (by omega)

theorem prod_digit {n k : ℕ} (hs : 2^n < 2^width) :
    dig (2^width) k (∏ j ∈ Icc 1 n, (1+(2^width)^(j^2))) = P n k := by
  rw [dig,prod_one_add]
  simp only [prod_pow_eq_pow_sum]
  exact countDigit (Icc 1 n).powerset (fun S => ∑ j ∈ S, j^2) (2^width) k (by simpa using hs)

theorem base_digits {u v y : ℕ} (hu : tree 25 0 219 = u) (hv : tree 25 219 57 = v)
    (hy : partialProd u v (1761582*278) = y) (k : ℕ) (hk : k ≤ 3523163) :
    dig (2^278) k y = P 276 k := by
  have pe := pair_eq 219 57
  rw [hu,hv, show 219+57 = (276:ℕ) by decide] at pe
  have hm  : (2:ℕ)^(1761582*278)*2^(1761582*278) = (2^width)^3523164 := by
    rw [←pow_add,←pow_mul]
    congr 1
  change dig (2^width) k y = P 276 k
  rw [←hy,part_eq, hm, dig_cut (show k < 3523164 by omega),pe]
  exact prod_digit (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem trial_aux {y k B H T w lo hi₀ : ℕ} (F : ℕ → ℕ)
    (hF : ∀ j, F j ≤ T) (hB : 1 < B) (H₂ : 2*H = B) (H₁ : 2*T = H)
    (gap : 10000000000000000000 < T) (hBw : B = 2^w)
    (ht : (y/B + (unitRow B lo * 100000000000001 + unitRow B k * H +
          unitRow B hi₀ * 999999999999999999) -
        (y % B^k + unitRow B k * 1000000000000000000)) &&& (unitRow B k * H) = unitRow B k * H)
    (hh : ∀ i ≤ k, dig B i y = F i) (i : ℕ) (hi : i < k) :
    F i + 1000000000000000000 ≤ F (i+1) +
      ((if i<lo then 100000000000001 else 0) + (if i<hi₀ then 999999999999999999 else 0)) := by
  let h := unitRow B k * H
  let c1 := unitRow B lo * 100000000000001
  let c2 := unitRow B hi₀ * 999999999999999999
  let c3 := unitRow B k * 1000000000000000000
  let off := c1 + h + c2
  let f := y/B + off
  let a := y % B^k + c3
  have hh' (j : ℕ) (hj : j < k) : dig B j h = H := by
    rw [show h = unitRow B k * H from rfl, dig_const hB (show H < B by omega), if_pos hj]
  have d1 (j : ℕ) : dig B j c1 = if j < lo then 100000000000001 else 0 :=
    dig_const hB (by omega) _ _
  have d2 (j : ℕ) : dig B j c2 = if j < hi₀ then 999999999999999999 else 0 :=
    dig_const hB (by omega) _ _
  have d3 (j : ℕ) (hj : j < k) : dig B j c3 = 1000000000000000000 :=
    (dig_const hB (show 1000000000000000000 < B by omega) k j).trans (if_pos hj)
  have d4 (j : ℕ) (hj : j < k) : dig B j (c1+h) = dig B j c1 + H := by
    rw [dig_add,hh' _ hj]
    intro l hl
    rw [d1,hh' _ (by omega)]; split <;> omega
  have d5 (j : ℕ) (hj : j < k) : dig B j off = dig B j c1 + H + dig B j c2 := by
    unfold off
    rw [dig_add,d4 _ hj]
    intro l hl
    rw [d4 _ (by omega),d1,d2]; split_ifs <;> omega
  have d6 (j : ℕ) (hj : j < k) : dig B j (y/B) = F (j+1) := by
    rw [←dig_succ]; exact hh _ hj
  have d7 (j : ℕ) (hj : j < k) : dig B j (y%B^k) = F j := by
    rw [dig_cut hj]; exact hh _ hj.le
  have df (j : ℕ) (hj : j < k) : dig B j f = F (j+1) + (dig B j c1 + H + dig B j c2) := by
    unfold f
    rw [dig_add,d6 _ hj,d5 _ hj]
    intro l hl
    rw [d6 _ (by omega),d5 _ (by omega),d1,d2]
    have Hf := hF (l+1)
    clear * - Hf H₂ H₁ gap
    have x1 : (if l<lo then 100000000000001 else 0 : ℕ) ≤ 100000000000001 := by split <;> omega
    have x2 : (if l<hi₀ then 999999999999999999 else 0 : ℕ) ≤ 999999999999999999 := by split <;> omega
    exact (Nat.add_le_add Hf (Nat.add_le_add (Nat.add_le_add_right x1 H) x2)).trans_lt (by linarith only [H₂,H₁,gap])
  have da (j : ℕ) (hj : j < k) : dig B j a = F j + 1000000000000000000 := by
    unfold a
    rw [dig_add,d7 _ hj,d3 _ hj]
    intro l hl
    rw [d7 _ (by omega),d3 _ (by omega)]
    have Hf := hF l
    clear * - Hf H₂ H₁ gap
    omega
  have sand (j : ℕ) (hj : j < k) : dig B j a ≤ dig B j f := by
    rw [da _ hj,df _ hj]
    have Hf := hF j
    clear * - Hf H₂ H₁ gap
    omega
  have mat : (f-a) &&& h = h := ht
  have hhg : H ≤ dig B i (f-a) := by
    calc
      H = dig B i h := (hh' _ hi).symm
      _ = dig B i ((f-a) &&& h) := congrArg _ mat.symm
      _ ≤ dig B i (f-a) := by rw [hBw,dig_and]; exact Nat.and_le_left
  have hfa : a ≤ f := by
    by_contra! ha
    rw [Nat.sub_eq_zero_of_le ha.le] at hhg
    simp [dig] at hhg; omega
  rw [dig_sub hfa (fun j hj => sand j (by omega)), da _ hi, df _ hi, d1,d2] at hhg
  clear * - hhg H₂ H₁ gap
  omega

theorem trial_ok {y k : ℕ} (F : ℕ → ℕ) (hF : ∀ j, F j ≤ 2^276) (ht : trial y k = true)
    (hh : ∀ i ≤ k, dig (2^278) i y = F i) (i : ℕ) (hi : i < k) :
    F i + 1000000000000000000 ≤ F (i+1) +
      ((if i<37163 then 100000000000001 else 0) + (if i<76176 then 999999999999999999 else 0)) := by
  rw [trial,beq_iff_eq] at ht
  exact trial_aux (B:=2^278) (H:=2^277) (T:=2^276) (w:=278) (lo:=37163) (hi₀:=76176)
    F hF (by decide) (by decide) (by decide) (by decide) rfl ht hh i hi

end SqPart

-- The truncated product and its comparison mask.

namespace SqPart

def fastTrial (y k : ℕ) : Bool :=
  let u := rep k
  let g := u * 2^277
  let off := rep 37163 * 100000000000001 + g + rep 76176 * 999999999999999999
  let diff := y/2^278 + off - ((y &&& ones (width*k)) + u * 1000000000000000000)
  (diff &&& g) == g

theorem agrees (y k : ℕ) : fastTrial y k = trial y k := by
  have er (t : ℕ) : rep t = unitRow (2^278) t := by
    simp only [rep, ones, Nat.shiftLeft_eq,one_mul,pow_mul,unitRow,width]
  have em : (y &&& ones (width*k)) = y % (2^278)^k := by
    rw [ones,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul,width]
  simp only [fastTrial,er,em,trial]

theorem finite_of_checks {u v y : ℕ} (hu : tree 25 0 219 = u) (hv : tree 25 219 57 = v)
    (hy : partialProd u v (1761582*278) = y) (ht : fastTrial y 3523163 = true) :
    ∀ i < 3523163, P 276 i + 1000000000000000000 ≤ P 276 (i+1) +
      ((if i<37163 then 100000000000001 else 0) + (if i<76176 then 999999999999999999 else 0)) := by
  rw [agrees] at ht
  exact trial_ok (P 276) (P_le 276) ht (base_digits hu hv hy)
end SqPart

-- An integer certificate for the trigonometric estimates.

namespace SqPart
def score (G i j : ℕ) : ℕ :=
  let b := j*j
  let r := (b*i)%G
  let z := min r (G-r-b)
  let h := z*z
  h*(49*G*G+80*h)
def table (G i : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun j s => s + score G i (j+1))
def gridCell (G i : ℕ) : Bool :=
  let s := table G i 276
  let m := G*G*G*G
  let b := if 131072 * i / G == 32767 then 115 else 0
  decide (2*(i+1)*276*276 < G) || decide (640*m ≤ s) ||
    (decide ((440-b)*m ≤ s) && decide ((480-b)*m ≤ table G i 320) &&
       decide ((640-b)*m ≤ table G i 512))
def gridOK : ℕ → ℕ → ℕ → Bool
  | 0,G,i => gridCell G i
  | f+1,G,i => gridCell G i || (gridOK f (G*2) (i*2) && gridOK f (G*2) (i*2+1))
def G : ℕ := 262144
def W : ℕ := 38
def R (l : ℕ) : ℕ := ((1 <<< (W*l))-1) / ((1 <<< W)-1)
def ramp (a l : ℕ) : ℕ := a*R l + ((l <<< (W*l)) - (R l <<< W))/((1 <<< W)-1)
def cut (u v b a : ℕ) : ℕ :=
  (v + u*(G-a)) &&& (u*(2*G-b-a)-v) &&& (u*G)
def coarse (u x j : ℕ) : ℕ :=
  let b := j*j
  let v := (x * b) &&& (u*(G-1))
  cut u v b 16384*4 + cut u v b 32768*16 + cut u v b 49152*26 +
    cut u v b 65536*40 + cut u v b 81920*56 + cut u v b 98304*74 + cut u v b 114688*99
def vec (a l : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun j s => s + coarse (R l) (ramp a l) (j+1))
def bits (a l : ℕ) : ℕ :=
  (vec a l 276 + R l * ((G-16384)*G)) &&& (R l*(G*G))
def marks : List ℕ → ℕ
  | [] => 0
  | i :: xs => ((G*G) <<< (W*i)) ||| marks xs
def region (a l : ℕ) (xs : List ℕ) : Bool :=
  (bits a l ||| marks xs == R l*(G*G)) && xs.all (fun i => gridOK 6 G (a+i))
def bad (a l : ℕ) : List ℕ :=
  let b := bits a l
  (List.range l).filter fun i => !(b.testBit (W*i+36))
def covers (k : ℕ) : Prop := ∃ xs, region (2048*k) 2048 xs = true
end SqPart

-- Checked covering of the 131072 initial cells.

namespace SqPart
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block0 : PLift (covers 0) := ⟨⟨eval% bad (2048*0) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block1 : PLift (covers 1) := ⟨⟨eval% bad (2048*1) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block2 : PLift (covers 2) := ⟨⟨eval% bad (2048*2) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block3 : PLift (covers 3) := ⟨⟨eval% bad (2048*3) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block4 : PLift (covers 4) := ⟨⟨eval% bad (2048*4) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block5 : PLift (covers 5) := ⟨⟨eval% bad (2048*5) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block6 : PLift (covers 6) := ⟨⟨eval% bad (2048*6) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block7 : PLift (covers 7) := ⟨⟨eval% bad (2048*7) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block8 : PLift (covers 8) := ⟨⟨eval% bad (2048*8) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block9 : PLift (covers 9) := ⟨⟨eval% bad (2048*9) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block10 : PLift (covers 10) := ⟨⟨eval% bad (2048*10) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block11 : PLift (covers 11) := ⟨⟨eval% bad (2048*11) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block12 : PLift (covers 12) := ⟨⟨eval% bad (2048*12) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block13 : PLift (covers 13) := ⟨⟨eval% bad (2048*13) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block14 : PLift (covers 14) := ⟨⟨eval% bad (2048*14) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block15 : PLift (covers 15) := ⟨⟨eval% bad (2048*15) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block16 : PLift (covers 16) := ⟨⟨eval% bad (2048*16) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block17 : PLift (covers 17) := ⟨⟨eval% bad (2048*17) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block18 : PLift (covers 18) := ⟨⟨eval% bad (2048*18) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block19 : PLift (covers 19) := ⟨⟨eval% bad (2048*19) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block20 : PLift (covers 20) := ⟨⟨eval% bad (2048*20) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block21 : PLift (covers 21) := ⟨⟨eval% bad (2048*21) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block22 : PLift (covers 22) := ⟨⟨eval% bad (2048*22) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block23 : PLift (covers 23) := ⟨⟨eval% bad (2048*23) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block24 : PLift (covers 24) := ⟨⟨eval% bad (2048*24) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block25 : PLift (covers 25) := ⟨⟨eval% bad (2048*25) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block26 : PLift (covers 26) := ⟨⟨eval% bad (2048*26) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block27 : PLift (covers 27) := ⟨⟨eval% bad (2048*27) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block28 : PLift (covers 28) := ⟨⟨eval% bad (2048*28) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block29 : PLift (covers 29) := ⟨⟨eval% bad (2048*29) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block30 : PLift (covers 30) := ⟨⟨eval% bad (2048*30) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block31 : PLift (covers 31) := ⟨⟨eval% bad (2048*31) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block32 : PLift (covers 32) := ⟨⟨eval% bad (2048*32) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block33 : PLift (covers 33) := ⟨⟨eval% bad (2048*33) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block34 : PLift (covers 34) := ⟨⟨eval% bad (2048*34) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block35 : PLift (covers 35) := ⟨⟨eval% bad (2048*35) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block36 : PLift (covers 36) := ⟨⟨eval% bad (2048*36) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block37 : PLift (covers 37) := ⟨⟨eval% bad (2048*37) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block38 : PLift (covers 38) := ⟨⟨eval% bad (2048*38) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block39 : PLift (covers 39) := ⟨⟨eval% bad (2048*39) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block40 : PLift (covers 40) := ⟨⟨eval% bad (2048*40) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block41 : PLift (covers 41) := ⟨⟨eval% bad (2048*41) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block42 : PLift (covers 42) := ⟨⟨eval% bad (2048*42) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block43 : PLift (covers 43) := ⟨⟨eval% bad (2048*43) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block44 : PLift (covers 44) := ⟨⟨eval% bad (2048*44) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block45 : PLift (covers 45) := ⟨⟨eval% bad (2048*45) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block46 : PLift (covers 46) := ⟨⟨eval% bad (2048*46) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block47 : PLift (covers 47) := ⟨⟨eval% bad (2048*47) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block48 : PLift (covers 48) := ⟨⟨eval% bad (2048*48) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block49 : PLift (covers 49) := ⟨⟨eval% bad (2048*49) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block50 : PLift (covers 50) := ⟨⟨eval% bad (2048*50) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block51 : PLift (covers 51) := ⟨⟨eval% bad (2048*51) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block52 : PLift (covers 52) := ⟨⟨eval% bad (2048*52) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block53 : PLift (covers 53) := ⟨⟨eval% bad (2048*53) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block54 : PLift (covers 54) := ⟨⟨eval% bad (2048*54) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block55 : PLift (covers 55) := ⟨⟨eval% bad (2048*55) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block56 : PLift (covers 56) := ⟨⟨eval% bad (2048*56) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block57 : PLift (covers 57) := ⟨⟨eval% bad (2048*57) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block58 : PLift (covers 58) := ⟨⟨eval% bad (2048*58) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block59 : PLift (covers 59) := ⟨⟨eval% bad (2048*59) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block60 : PLift (covers 60) := ⟨⟨eval% bad (2048*60) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block61 : PLift (covers 61) := ⟨⟨eval% bad (2048*61) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block62 : PLift (covers 62) := ⟨⟨eval% bad (2048*62) 2048, by decide +kernel⟩⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
def block63 : PLift (covers 63) := ⟨⟨eval% bad (2048*63) 2048, by decide +kernel⟩⟩
set_option maxHeartbeats 2000000 in
theorem regions (k : ℕ) (hk : k < 64) : covers k := by
  interval_cases k
  · exact block0.down
  · exact block1.down
  · exact block2.down
  · exact block3.down
  · exact block4.down
  · exact block5.down
  · exact block6.down
  · exact block7.down
  · exact block8.down
  · exact block9.down
  · exact block10.down
  · exact block11.down
  · exact block12.down
  · exact block13.down
  · exact block14.down
  · exact block15.down
  · exact block16.down
  · exact block17.down
  · exact block18.down
  · exact block19.down
  · exact block20.down
  · exact block21.down
  · exact block22.down
  · exact block23.down
  · exact block24.down
  · exact block25.down
  · exact block26.down
  · exact block27.down
  · exact block28.down
  · exact block29.down
  · exact block30.down
  · exact block31.down
  · exact block32.down
  · exact block33.down
  · exact block34.down
  · exact block35.down
  · exact block36.down
  · exact block37.down
  · exact block38.down
  · exact block39.down
  · exact block40.down
  · exact block41.down
  · exact block42.down
  · exact block43.down
  · exact block44.down
  · exact block45.down
  · exact block46.down
  · exact block47.down
  · exact block48.down
  · exact block49.down
  · exact block50.down
  · exact block51.down
  · exact block52.down
  · exact block53.down
  · exact block54.down
  · exact block55.down
  · exact block56.down
  · exact block57.down
  · exact block58.down
  · exact block59.down
  · exact block60.down
  · exact block61.down
  · exact block62.down
  · exact block63.down
end SqPart

-- Packing the grid arithmetic into independent 38-bit digits.

namespace SqPart

-- Consecutive coefficients a, a+1, ..., a+l-1 packed in base 2^38.
def stair (B l : ℕ) := (l * B^l - unitRow B l * B) / (B-1)

theorem stair_eq {B : ℕ} (hb : 1 < B) (l : ℕ) :
    (B-1)*stair B l + unitRow B l * B = l * B^l ∧
      stair B (l+1) = B*(unitRow B l + stair B l) := by
  have h1 (l : ℕ) : (B-1)*stair B l + unitRow B l * B = l * B^l →
      ((l+1)*B^(l+1) = (B-1)*(B*(unitRow B l + stair B l)) + unitRow B (l+1)*B) := by
    intro h
    rw [unit_step hb, pow_succ, add_mul, one_mul, ←mul_assoc, ←h]
    have hr : (B-1)*unitRow B l + 1 = B^l :=
      repeat_exact _ _ 1 (by omega) (by rw [mul_one]; omega) l
    rw [←hr]; ring
  have h2 : (B-1)*stair B l + unitRow B l * B = l * B^l := by
    induction l with
    | zero => simp [stair,unitRow]
    | succ l ih =>
      rw [stair,h1 l ih,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  exact ⟨h2,by rw [stair,h1 l h2,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]⟩

theorem r_eq (l : ℕ) : R l = unitRow (2^W) l := by
  simp only [R, Nat.shiftLeft_eq, one_mul,pow_mul,unitRow]

theorem ramp_eq (a l : ℕ) : ramp a l = a*unitRow (2^W) l + stair (2^W) l := by
  simp only [ramp,r_eq, Nat.shiftLeft_eq,one_mul,pow_mul,stair]

theorem ramp_succ (a l : ℕ) : ramp a (l+1) = a + 2^W * ramp (a+1) l := by
  have hb : 1 < (2:ℕ)^W := by decide
  rw [ramp_eq,ramp_eq, (stair_eq hb l).2,unit_step hb]; ring

theorem ramp_dig (a l i : ℕ) (h : a+l ≤ 131072) (hi : i < l) :
    dig (2^W) i (ramp a l) = a+i := by
  induction l generalizing a i with
  | zero => omega
  | succ l ih =>
    have hB : 131072 < (2:ℕ)^W := by decide
    rw [ramp_succ]
    cases i with
    | zero =>
      rw [dig_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show a < 2^W by omega),add_zero]
    | succ i =>
      rw [dig_split (show a < 2^W by omega), ih _ _ (by omega) (by omega)]
      omega

theorem mask_bit {x k : ℕ} (h : x < 2 * 2^k) :
    x &&& (2^k) = if 2^k ≤ x then 2^k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : k=j
  · subst j
    rw [Nat.testBit_and,Nat.testBit_two_pow_self,Bool.and_true]
    split_ifs with hc
    · rw [Nat.testBit_two_pow_self]
      exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hc (by rw [pow_succ']; exact h)
    · rw [Nat.testBit_lt_two_pow (by omega : x < 2^k)]
      simp
  · split_ifs <;> simp [hj]

theorem cut_bit (r b t : ℕ) (hr : r < G) (hb : b ≤ 76176) (ht : 0 < t) (hu : t ≤ 131072) :
    (r+(G-t)) &&& (2*G-b-t-r) &&& G =
      if t ≤ min r (G-r-b) then G else 0 := by
  have ge : G = 2^18 := by decide
  have g : G = 262144 := rfl
  have hm (x : ℕ) (hx : x < 2*G) : x &&& G = if G ≤ x then G else 0 := by
    rw [ge] at hx ⊢; exact mask_bit hx
  rw [Nat.and_assoc,hm _ (by omega)]
  split_ifs with h1 h2
  · rw [hm _ (by omega),if_pos (by omega)]
  · rw [hm _ (by omega),if_neg (by omega)]
  · omega
  · simp

theorem digit_R {a l i : ℕ} (ha : a < 2^W) (hi : i < l) :
    dig (2^W) i (R l * a) = a := by
  rw [r_eq, dig_const (by decide) ha,if_pos hi]

def residue (a l b : ℕ) := (ramp a l * b) &&& (R l * (G-1))
def depth (i b : ℕ) := min (b*i%G) (G-b*i%G-b)

theorem res_digit {a l b i : ℕ} (h : a+l ≤ 131072) (hb : b ≤ 76176) (hi : i < l) :
    dig (2^W) i (residue a l b) = b*(a+i)%G := by
  rw [residue,dig_and,digit_R (by decide) hi,dig_mul,ramp_dig _ _ _ h hi,mul_comm (a+i) b]
  · change (b*(a+i) &&& (2^18 - 1)) = b*(a+i) % 2^18
    rw [Nat.and_two_pow_sub_one_eq_mod]
  · intro j hj
    rw [ramp_dig _ _ _ h (by omega)]
    exact (Nat.mul_le_mul (show a+j ≤ 131072 by omega) hb).trans_lt (by decide)

theorem cut_digit {a l b t i : ℕ} (h : a+l ≤ 131072) (hb : b ≤ 76176)
    (ht : 0 < t) (hu : t ≤ 131072) (hi : i < l) :
    dig (2^W) i (cut (R l) (residue a l b) b t) =
      if t ≤ depth (a+i) b then G else 0 := by
  have hW : (2:ℕ)^W = 274877906944 := by decide
  have gg : G = 262144 := rfl
  have bound (x : ℕ) : x%G < G := Nat.mod_lt x (by decide)
  have le : residue a l b ≤ R l * (2*G-b-t) := by
    exact (Nat.and_le_right (n:=ramp a l*b) (m:=R l*(G-1))).trans
      (Nat.mul_le_mul_left (R l) (by omega))
  have aux (j : ℕ) (hj : j ≤ i) :
      dig (2^W) j (residue a l b) ≤ dig (2^W) j (R l*(2*G-b-t)) := by
    rw [res_digit h hb (by omega),digit_R (by omega) (by omega)]
    have := bound (b*(a+j)); omega
  have aux' (j : ℕ) (hj : j ≤ i) :
      dig (2^W) j (residue a l b) + dig (2^W) j (R l*(G-t)) < 2^W := by
    rw [res_digit h hb (by omega),digit_R (by omega) (by omega)]
    have := bound (b*(a+j)); omega
  rw [cut,dig_and,dig_and,dig_add aux',dig_sub le aux,res_digit h hb hi,
    digit_R (by omega) hi,digit_R (by omega) hi,digit_R (by decide) hi]
  exact cut_bit _ _ _ (bound _) hb ht hu
end SqPart

-- Rounding the polynomial cost down within each cell.

namespace SqPart

def Packed (l x : ℕ) (f : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ i < l, dig (2^W) i x = f i ∧ f i ≤ c

theorem Packed.add {l x y c d : ℕ} {f g : ℕ → ℕ} (hx : Packed l x f c) (hy : Packed l y g d)
    (h : c+d < 2^W) : Packed l (x+y) (fun i => f i + g i) (c+d) := by
  intro i hi
  have ok (j : ℕ) (hj : j ≤ i) : dig (2^W) j x + dig (2^W) j y < 2^W := by
    have hl := hj.trans_lt hi
    rw [(hx j hl).1,(hy j hl).1]
    exact (Nat.add_le_add (hx j hl).2 (hy j hl).2).trans_lt h
  rw [dig_add ok, (hx i hi).1, (hy i hi).1]
  exact ⟨rfl, Nat.add_le_add (hx i hi).2 (hy i hi).2⟩

theorem Packed.scale {l x c : ℕ} {f : ℕ → ℕ} (hx : Packed l x f c) (a : ℕ)
    (h : c*a < 2^W) : Packed l (x*a) (fun i => f i * a) (c*a) := by
  intro i hi
  have ok (j : ℕ) (hj : j ≤ i) : dig (2^W) j x * a < 2^W := by
    have hl := hj.trans_lt hi
    rw [(hx j hl).1]
    exact (Nat.mul_le_mul_right _ (hx j hl).2).trans_lt h
  rw [dig_mul ok, (hx i hi).1]
  exact ⟨rfl, Nat.mul_le_mul_right _ (hx i hi).2⟩

def weight (z : ℕ) : ℕ :=
  (if 16384 ≤ z then G else 0)*4 + (if 32768 ≤ z then G else 0)*16 +
  (if 49152 ≤ z then G else 0)*26 + (if 65536 ≤ z then G else 0)*40 +
  (if 81920 ≤ z then G else 0)*56 + (if 98304 ≤ z then G else 0)*74 +
  (if 114688 ≤ z then G else 0)*99

theorem coarse_spec {a l j : ℕ} (h : a+l ≤ 131072) (hj : j ≤ 276) :
    Packed l (coarse (R l) (ramp a l) j) (fun i => weight (depth (a+i) (j*j))) (315*G) := by
  have hb : j*j ≤ 76176 := (Nat.mul_le_mul hj hj).trans (by decide)
  have hc (t : ℕ) (ht : 0 < t) (hu : t ≤ 131072) :
      Packed l (cut (R l) (residue a l (j*j)) (j*j) t)
        (fun i => if t ≤ depth (a+i) (j*j) then G else 0) G := by
    intro i hi
    exact ⟨cut_digit h hb ht hu hi,by dsimp only; split <;> omega⟩
  have h1 := (hc 16384 (by decide) (by decide)).scale 4 (by decide)
  have h2 := h1.add ((hc 32768 (by decide) (by decide)).scale 16 (by decide)) (by decide)
  have h3 := h2.add ((hc 49152 (by decide) (by decide)).scale 26 (by decide)) (by decide)
  have h4 := h3.add ((hc 65536 (by decide) (by decide)).scale 40 (by decide)) (by decide)
  have h5 := h4.add ((hc 81920 (by decide) (by decide)).scale 56 (by decide)) (by decide)
  have h6 := h5.add ((hc 98304 (by decide) (by decide)).scale 74 (by decide)) (by decide)
  exact h6.add ((hc 114688 (by decide) (by decide)).scale 99 (by decide)) (by decide)

def underestimate (i : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun j s => s + weight (depth i ((j+1)*(j+1))))

theorem vec_spec {a l m : ℕ} (h : a+l ≤ 131072) (hm : m ≤ 276) :
    Packed l (vec a l m) (fun i => underestimate (a+i) m) (m*(315*G)) := by
  induction m with
  | zero =>
    intro i _
    change dig (2^W) i 0 = 0 ∧ 0 ≤ 0 * (315*G)
    simp [dig]
  | succ m ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).add (coarse_spec h hm)
      (by rw [←Nat.succ_mul m]; exact (Nat.mul_le_mul_right (315*G) hm).trans_lt (by decide))

def polyScore (z : ℕ) : ℕ := (z*z)*(49*G*G + 80*(z*z))

theorem poly_increase {x y : ℕ} (h : x ≤ y) : polyScore x ≤ polyScore y :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.add_le_add_left (Nat.mul_le_mul_left 80 (Nat.mul_le_mul h h)) _)

theorem weight_le (z : ℕ) :
    weight z * (10*G^4) ≤ 256*G*polyScore z := by
  have go (x : ℕ) (hx : x ≤ z) (he : weight z = weight x)
      (hc : weight x * (10*G^4) ≤ 256*G*polyScore x) :
      weight z * (10*G^4) ≤ 256*G*polyScore z :=
    he.symm ▸ hc.trans (Nat.mul_le_mul_left _ (poly_increase hx))

  by_cases h7 : 114688 ≤ z
  · apply go 114688 h7 _ (by decide)
    simp only [weight, if_pos (show 16384 ≤ z by omega), if_pos (show 32768 ≤ z by omega), if_pos (show 49152 ≤ z by omega), if_pos (show 65536 ≤ z by omega), if_pos (show 81920 ≤ z by omega), if_pos (show 98304 ≤ z by omega), if_pos (show 114688 ≤ z by omega)]
    decide
  by_cases h6 : 98304 ≤ z
  · apply go 98304 h6 _ (by decide)
    simp only [weight, if_pos (show 16384 ≤ z by omega), if_pos (show 32768 ≤ z by omega), if_pos (show 49152 ≤ z by omega), if_pos (show 65536 ≤ z by omega), if_pos (show 81920 ≤ z by omega), if_pos (show 98304 ≤ z by omega), if_neg h7]
    decide
  by_cases h5 : 81920 ≤ z
  · apply go 81920 h5 _ (by decide)
    simp only [weight, if_pos (show 16384 ≤ z by omega), if_pos (show 32768 ≤ z by omega), if_pos (show 49152 ≤ z by omega), if_pos (show 65536 ≤ z by omega), if_pos (show 81920 ≤ z by omega), if_neg h6, if_neg h7]
    decide
  by_cases h4 : 65536 ≤ z
  · apply go 65536 h4 _ (by decide)
    simp only [weight, if_pos (show 16384 ≤ z by omega), if_pos (show 32768 ≤ z by omega), if_pos (show 49152 ≤ z by omega), if_pos (show 65536 ≤ z by omega), if_neg h5, if_neg h6, if_neg h7]
    decide
  by_cases h3 : 49152 ≤ z
  · apply go 49152 h3 _ (by decide)
    simp only [weight, if_pos (show 16384 ≤ z by omega), if_pos (show 32768 ≤ z by omega), if_pos (show 49152 ≤ z by omega), if_neg h4, if_neg h5, if_neg h6, if_neg h7]
    decide
  by_cases h2 : 32768 ≤ z
  · apply go 32768 h2 _ (by decide)
    simp only [weight, if_pos (show 16384 ≤ z by omega), if_pos (show 32768 ≤ z by omega), if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
    decide
  by_cases h1 : 16384 ≤ z
  · apply go 16384 h1 _ (by decide)
    simp only [weight, if_pos (show 16384 ≤ z by omega), if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
    decide
  simp [weight,h1,h2,h3,h4,h5,h6,h7]

theorem under_le (i m : ℕ) :
    underestimate i m * (10*G^4) ≤ 256*G*table G i m := by
  induction m with
  | zero => change 0 * _ ≤ _ * 0; simp
  | succ m ih =>
    have h := weight_le (depth i ((m+1)*(m+1)))
    change (underestimate i m + weight (depth i ((m+1)*(m+1)))) * _ ≤
      _ * (table G i m + polyScore (depth i ((m+1)*(m+1))))
    rw [add_mul,mul_add (256*G)]
    exact Nat.add_le_add ih h

end SqPart

-- Each large digit is sufficient, all other cells are subdivided.

namespace SqPart

theorem dig_away {B x i j : ℕ} (hx : x < B) (hne : i ≠ j) :
    dig B i (x*B^j) = 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => exact False.elim (hne rfl)
    | succ i =>
      rw [pow_zero,mul_one,dig_succ,Nat.div_eq_of_lt hx]; simp [dig]
  | succ j ih =>
    rw [pow_succ,←mul_assoc]
    cases i with
    | zero => rw [dig_zero,Nat.mul_mod_left]
    | succ i =>
      rw [dig_succ,Nat.mul_div_cancel _ (by omega),ih (by omega)]

theorem unmarked {i : ℕ} {xs : List ℕ} (h : i ∉ xs) :
    dig (2^W) i (marks xs) = 0 := by
  induction xs with
  | nil => simp [marks,dig]
  | cons j xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [marks,dig_or,ih h.2,Nat.or_zero,Nat.shiftLeft_eq,pow_mul,dig_away (by decide) h.1]

theorem high_score {a l i : ℕ} (h : a+l ≤ 131072) (hi : i < l)
    (ok : dig (2^W) i (bits a l) = G*G) :
    640*(G*G*G*G) ≤ table G (a+i) 276 := by
  have z := vec_spec h (le_refl 276)
  have y : Packed l (R l * ((G-16384)*G)) (fun _ => (G-16384)*G) ((G-16384)*G) :=
    fun _ hj => ⟨digit_R (by decide) hj,le_rfl⟩
  have line := ((z.add y (by decide)) i hi).1
  rw [bits,dig_and,line,digit_R (by decide) hi] at ok
  have lo : G*G ≤ underestimate (a+i) 276 + (G-16384)*G := by
    exact ok.symm.le.trans Nat.and_le_left
  have lo' : 16384*G ≤ underestimate (a+i) 276 := by
    have he : G*G = 16384*G + (G-16384)*G := by decide
    rw [he] at lo; exact Nat.le_of_add_le_add_right lo
  apply Nat.le_of_mul_le_mul_left _ (show 0<256*G by decide)
  calc
    _ = 16384*G * (10*G^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ lo'
    _ ≤ _ := under_le (a+i) 276

theorem grid_bound {a l : ℕ} {xs : List ℕ} (h : a+l ≤ 131072) (hs : region a l xs = true)
    {i : ℕ} (hi : i < l) : gridOK 6 G (a+i) = true := by
  simp only [region,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hs
  by_cases hm : i ∈ xs
  · exact hs.2 i hm
  have good := congrArg (dig (2^W) i) hs.1
  rw [dig_or,unmarked hm,Nat.or_zero,digit_R (by decide) hi] at good
  have cert := high_score h hi good
  have cell : gridCell G (a+i) = true := by
    simp only [gridCell,cert,decide_true,Bool.or_true,Bool.true_or]
  rw [show (6:ℕ) = 5+1 by decide,gridOK,cell,Bool.true_or]

theorem all_cells (i : ℕ) (hi : i < 131072) : gridOK 6 G i = true := by
  obtain ⟨xs,h⟩ := regions (i/2048) (by omega)
  have e := grid_bound (by omega) h (i:=i%2048) (by omega)
  rwa [Nat.div_add_mod] at e
end SqPart

-- Cosine decay in terms of the distance to an integer.

namespace SqPart
open Finset Real

noncomputable def near (x : ℝ) := |x - (round x : ℝ)|
noncomputable def cost (x : ℝ) := (49/10)*x^2 + 8*x^4
noncomputable def err (j : ℕ) (t : ℝ) := near ((j:ℝ)^2*t)
noncomputable def loss (n : ℕ) (t : ℝ) := ∑ j ∈ Icc 1 n, cost (err j t)
noncomputable def phi (n : ℕ) (t : ℝ) := ∏ j ∈ Icc 1 n, cos (π*((j:ℝ)^2*t))
noncomputable def vol (n : ℕ) : ℝ := (n:ℝ)^7 * √(n:ℝ)

theorem near_nonneg (x : ℝ) : 0 ≤ near x := abs_nonneg _
theorem near_half (x : ℝ) : near x ≤ 1/2 := abs_sub_round x
theorem near_le (x : ℝ) (z : ℤ) : near x ≤ |x-z| := round_le x z

theorem near_lower {x c : ℝ} (z : ℤ) (hl : (z:ℝ)+c ≤ x) (hr : x ≤ z+1-c) :
    c ≤ near x := by
  rcases le_or_gt (round x) z with h|h
  · have hh : (round x:ℝ) ≤ z := by exact_mod_cast h
    exact le_trans (by linarith : c ≤ x-(round x:ℝ)) (le_abs_self _)
  · have hh : (z:ℝ) + 1 ≤ (round x:ℝ) := by exact_mod_cast (show z+1 ≤ round x by omega)
    exact le_trans (by linarith : c ≤ -(x-(round x:ℝ))) (neg_le_abs _)

theorem near_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : near x = x := by
  apply le_antisymm
  · simpa [abs_of_nonneg h0] using near_le x 0
  · exact near_lower 0 (by simp) (by push_cast; linarith)

theorem cost_nn (x : ℝ) : 0 ≤ cost x := by unfold cost; positivity

theorem cost_ge (x : ℝ) : 49/10*x^2 ≤ cost x :=
  le_add_of_nonneg_right (by positivity)

theorem cost_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : cost x ≤ cost y := by
  unfold cost
  gcongr

theorem loss_mono {n m : ℕ} (hn : m ≤ n) (t : ℝ) : loss m t ≤ loss n t :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hn) (fun _ _ _ => cost_nn _)

theorem increasing_zero {f f' : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hp : ∀ x, 0 ≤ x → x ≤ a → 0 ≤ f' x) :
    f 0 ≤ f a := by
  have he : MonotoneOn f (Set.Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h := interior_subset hx
    rw [(hf x).deriv]
    exact hp x h.1 h.2
  exact he (Set.left_mem_Icc.mpr ha) (Set.right_mem_Icc.mpr ha) ha

theorem aux_sin {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ π/2) : x * cos x ≤ sin x := by
  have h := increasing_zero (f:=fun t => sin t - t*cos t) (f':=fun t => t*sin t) hx
    (fun t => by
      convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1
      all_goals first | rfl | ring)
    (fun t ht hu => mul_nonneg ht (sin_nonneg_of_nonneg_of_le_pi ht (by linarith)))
  simp only [Real.sin_zero,zero_mul,sub_zero] at h; linarith

theorem aux_sin3 {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ π/2) :
    (x+x^3/3) * cos x ≤ sin x := by
  have h := increasing_zero (f:=fun t => sin t - (t+t^3/3)*cos t)
      (f':=fun t => t*(sin t - t*cos t) + t^3/3 * sin t) hx
    (fun t => by
      have a := hasDerivAt_id' t
      convert (hasDerivAt_sin t).sub ((a.add ((a.pow 3).div_const 3)).mul (hasDerivAt_cos t)) using 1
      all_goals first | rfl | (simp only [Pi.add_apply, Pi.pow_apply]; ring))
    (fun t ht hu => add_nonneg (mul_nonneg ht (sub_nonneg.mpr (aux_sin ht (hu.trans hp))))
      (mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi ht (by linarith))))
  norm_num at h; linarith

theorem aux_cos {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ π/2) :
    cos x ≤ exp (-(x^2/2+x^4/12)) := by
  have h := increasing_zero (f:=fun t => -(exp (t^2/2+t^4/12)*cos t))
      (f':=fun t => exp (t^2/2+t^4/12)*(sin t-(t+t^3/3)*cos t)) hx
    (fun t => by
      have a := hasDerivAt_id' t
      convert ((((a.pow 2).div_const 2).add ((a.pow 4).div_const 12)).exp.mul (hasDerivAt_cos t)).neg using 1
      all_goals first | rfl | (simp only [Pi.add_apply, Pi.pow_apply]; ring))
    (fun t ht hu => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (aux_sin3 ht (hu.trans hp))))
  norm_num at h
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
  exact h

theorem cos_cost (x : ℝ) : |cos (π*x)| ≤ exp (-(cost (near x))) := by
  have hn := near_nonneg x
  have hm := near_half x
  have hp : π*near x ≤ π/2 := by nlinarith [pi_pos]
  have eq : |cos (π*x)| = cos (π*near x) := by
    have he : cos (π*x) = (-1 : ℝ)^(round x) * cos (π*(x-(round x:ℝ))) := by
      convert cos_add_int_mul_pi (π*(x-(round x:ℝ))) (round x) using 2
      ring
    have h0 := Real.cos_nonneg_of_mem_Icc (x:=π*near x) ⟨by nlinarith [pi_pos],hp⟩
    rw [he,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
    have h1 : cos (π*near x) = cos (π*(x-(round x:ℝ))) := by
      rw [←Real.cos_abs (π*(x-(round x:ℝ))),abs_mul,abs_of_pos pi_pos];rfl
    rw [←h1,abs_of_nonneg h0]
  rw [eq]
  refine (aux_cos (mul_nonneg pi_pos.le hn) hp).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have p2 : 49/10 ≤ π^2/2 := by nlinarith [pi_gt_d2]
  have p4 : 8 ≤ π^4/12 := by
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) pi_gt_d2.le 4
    linarith
  unfold cost
  nlinarith only [mul_le_mul_of_nonneg_right p2 (sq_nonneg (near x)),
    mul_le_mul_of_nonneg_right p4 (show 0 ≤ near x ^ 4 by positivity)]

theorem phi_loss (n : ℕ) (t : ℝ) : |phi n t| ≤ exp (-(loss n t)) := by
  rw [phi, Finset.abs_prod, loss, ←sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => cos_cost _)

end SqPart

-- From integer interval scores to lower bounds on the total cost.

namespace SqPart
open Real Finset

theorem cell_distance {g i b : ℕ} {t : ℝ} (hg : 0 < g)
    (hl : (i:ℝ) ≤ g*t) (hr : (g:ℝ)*t ≤ i+1) :
    (min (b*i%g) (g-b*i%g-b) : ℕ) / (g:ℝ) ≤ near (b*t) := by
  let q := b*i/g
  let r := b*i%g
  let z := min r (g-r-b)
  have ge : 0 < (g:ℝ) := by exact_mod_cast hg
  have e : (r:ℝ) + g*(q:ℝ) = b*(i:ℝ) := by exact_mod_cast Nat.mod_add_div (b*i) g
  by_cases hz : z = 0
  · change (z:ℝ) / (g:ℝ) ≤ _
    rw [hz,Nat.cast_zero,zero_div]
    exact near_nonneg _
  have z1 : (z:ℝ) ≤ r := by exact_mod_cast (min_le_left r (g-r-b))
  have z2 : (z:ℝ)+r+b ≤ g := by
    have h : z ≤ g-r-b := min_le_right _ _
    exact_mod_cast (show z+r+b ≤ g by omega)
  change (z:ℝ) / g ≤ near ((b:ℝ)*t)
  apply near_lower (q:ℤ)
  · push_cast
    apply (mul_le_mul_iff_right₀ ge).mp
    rw [mul_add, mul_div_cancel₀ _ ge.ne']
    nlinarith only [e,z1,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg b)]
  · push_cast
    apply (mul_le_mul_iff_right₀ ge).mp
    rw [mul_sub, mul_div_cancel₀ _ ge.ne']
    nlinarith only [e,z2,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg b)]

theorem score_sound {g i : ℕ} {t : ℝ} (hg : 0 < g)
    (hl : (i:ℝ) ≤ g*t) (hr : (g:ℝ)*t ≤ i+1) (j : ℕ) :
    (score g i j:ℝ) ≤ 10*(g:ℝ)^4 * cost (err j t) := by
  let z := min (j*j*i%g) (g-j*j*i%g-j*j)
  have ge : 0 < (g:ℝ) := by exact_mod_cast hg
  have h : (z:ℝ)/g ≤ err j t := by
    unfold err
    simpa only [Nat.cast_mul, pow_two] using cell_distance (b:=j*j) hg hl hr
  refine le_trans (b:=10*(g:ℝ)^4*cost ((z:ℝ)/g)) ?_
    (mul_le_mul_of_nonneg_left (cost_mono (by positivity) h) (by positivity))
  change ((z*z*(49*g*g+80*(z*z)) : ℕ):ℝ) ≤ _
  apply le_of_eq
  unfold cost
  push_cast
  field_simp
  ring

theorem table_sound {g i : ℕ} {t : ℝ} (hg : 0 < g)
    (hl : (i:ℝ) ≤ g*t) (hr : (g:ℝ)*t ≤ i+1) (m : ℕ) :
    (table g i m:ℝ) ≤ 10*(g:ℝ)^4 * loss m t := by
  induction m with
  | zero =>
    change ((0:ℕ):ℝ) ≤ _
    simp [loss]
  | succ m ih =>
    change ((table g i m + score g i (m+1) : ℕ):ℝ) ≤ _
    rw [Nat.cast_add,loss,sum_Icc_succ_top (by omega),mul_add]
    exact add_le_add ih (score_sound hg hl hr _)

theorem cert_loss {g i n m s : ℕ} {t : ℝ} (hg : 0 < g)
    (hl : (i:ℝ) ≤ g*t) (hr : (g:ℝ)*t ≤ i+1) (hm : m ≤ n)
    (hs : s*(g*g*g*g) ≤ table g i m) : (s:ℝ)/10 ≤ loss n t := by
  have h : (s:ℝ)*(g*g*g*g:ℝ) ≤ table g i m := by exact_mod_cast hs
  have hu := h.trans (table_sound hg hl hr m)
  apply le_trans _ (loss_mono hm t)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 10*(g:ℝ)^4 by positivity)).mp
  convert hu using 1
  ring

end SqPart

-- Converting the cost estimates to uniform product bounds.

namespace SqPart
open Real Finset

def Tail (n : ℕ) (t : ℝ) : Prop :=
  vol n * |phi n t| ≤ 1/2 ∨
    (32767/131072 ≤ t ∧ t ≤ 1/4 ∧ vol n * |phi n t| ≤ 65536)

theorem vol_bound {n : ℕ} {m r : ℝ} (hm : (n:ℝ) ≤ m) (hr : 0 ≤ r) (he : m ≤ r^2) :
    vol n ≤ m^7*r := by
  unfold vol
  have h0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have h : √(n:ℝ) ≤ r := sqrt_le_iff.mpr ⟨hr,hm.trans he⟩
  gcongr

theorem decay {n : ℕ} {t L K : ℝ} (hv : vol n ≤ K * exp L) (hs : L ≤ loss n t) :
    vol n * |phi n t| ≤ K := by
  have hn : 0 ≤ vol n := by unfold vol; positivity
  have e : |phi n t| ≤ (exp L)⁻¹ := by
    rw [←exp_neg]
    exact (phi_loss n t).trans (exp_le_exp.mpr (neg_le_neg hs))
  exact (mul_le_mul_of_nonneg_left e hn).trans (by rw [←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]; exact hv)

theorem exp_low (q : ℕ) : (2.718:ℝ)^q ≤ exp (q:ℝ) := by
  have h : (2.718:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa only [mul_one,Real.exp_nat_mul] using
    (show (2.718:ℝ)^q ≤ exp ((q:ℝ)*1) by rw [Real.exp_nat_mul]; gcongr)

theorem threshold {n b : ℕ} {t A : ℝ} (q : ℕ)
    (hb : b=0 ∨ (b=115 ∧ 32767/131072 ≤ t ∧ t ≤ 1/4))
    (hv : vol n ≤ A) (hn : A ≤ (1/2:ℝ)*(2.718:ℝ)^(q+12))
    (he : A ≤ (65536:ℝ)*((2.718:ℝ)^q*(3/2)))
    (h : ((10*(q+12)-b:ℕ):ℝ)/10 ≤ loss n t) : Tail n t := by
  rcases hb with rfl|⟨rfl,ht,hu⟩
  · left
    refine decay (L:=((q+12:ℕ):ℝ)) (hv.trans (hn.trans ?_)) ?_
    · exact mul_le_mul_of_nonneg_left (exp_low _) (by norm_num)
    · rw [Nat.sub_zero] at h; push_cast at h ⊢; linarith
  · right
    refine ⟨ht,hu,decay (L:=(q:ℝ)+1/2) (hv.trans (he.trans ?_)) ?_⟩
    · rw [Real.exp_add]
      have e : (3:ℝ)/2 ≤ exp (1/2) := by linarith [Real.add_one_le_exp (1/2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (exp_low q) e (by norm_num) (exp_pos _).le) (by norm_num)
    · rw [Nat.cast_sub (by omega)] at h
      push_cast at h;linarith

theorem good_320 {n b : ℕ} {t : ℝ} (hn : n ≤ 320)
    (hb : b=0 ∨ (b=115 ∧ 32767/131072 ≤ t ∧ t ≤ 1/4))
    (h : ((440-b:ℕ):ℝ)/10 ≤ loss n t) : Tail n t := by
  exact threshold 32 hb (vol_bound (show (n:ℝ) ≤ 320 by exact_mod_cast hn)
    (show (0:ℝ) ≤ 18 by norm_num) (by norm_num)) (by norm_num) (by norm_num) h

theorem good_512 {n b : ℕ} {t : ℝ} (hn : n ≤ 512)
    (hb : b=0 ∨ (b=115 ∧ 32767/131072 ≤ t ∧ t ≤ 1/4))
    (h : ((480-b:ℕ):ℝ)/10 ≤ loss n t) : Tail n t := by
  exact threshold 36 hb (vol_bound (show (n:ℝ) ≤ 512 by exact_mod_cast hn)
    (show (0:ℝ) ≤ 23 by norm_num) (by norm_num)) (by norm_num) (by norm_num) h

theorem good_4096 {n b : ℕ} {t : ℝ} (hn : n ≤ 4096)
    (hb : b=0 ∨ (b=115 ∧ 32767/131072 ≤ t ∧ t ≤ 1/4))
    (h : ((640-b:ℕ):ℝ)/10 ≤ loss n t) : Tail n t := by
  exact threshold 52 hb (vol_bound (show (n:ℝ) ≤ 4096 by exact_mod_cast hn)
    (show (0:ℝ) ≤ 64 by norm_num) (by norm_num)) (by norm_num) (by norm_num) h

theorem exp_large (n : ℕ) (hn : 4096 ≤ n) : (n:ℝ)^8/32 ≤ exp ((n:ℝ)/64) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have h := exp_low 64
    norm_num at h ⊢
    linarith
  | succ n hn ih =>
    have h : (4096:ℝ) ≤ n := by exact_mod_cast hn
    have he : (n:ℝ)+1 ≤ 4097/4096*n := by linarith
    push_cast
    calc
      _ ≤ (4097/4096*n:ℝ)^8/32 := by gcongr
      _ = (n:ℝ)^8/32 * (4097/4096)^8 := by ring
      _ ≤ exp ((n:ℝ)/64)*exp (1/64) := by
        have hk : (4097/4096:ℝ)^8 ≤ exp (1/64) :=
          le_trans (by norm_num) (Real.add_one_le_exp (1/64))
        gcongr
      _ = _ := by rw [←exp_add]; congr 1;ring

theorem big_decay {n : ℕ} {t : ℝ} (hn : 4096 ≤ n)
    (h : (n:ℝ)/64 ≤ loss n t) : Tail n t := by
  have h0 : (4096:ℝ) ≤ n := by exact_mod_cast hn
  have he : √(n:ℝ) ≤ (n:ℝ)/64 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  left
  refine decay ?_ h
  calc
    vol n ≤ (n:ℝ)^7*(n/64:ℝ) := by unfold vol;gcongr
    _ = 1/2*((n:ℝ)^8/32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_large _ hn) (by norm_num)

end SqPart

-- Covering the fixed part of the outer arc.

namespace SqPart
open Real

theorem rebate {g i : ℕ} {t : ℝ} (hg : 0 < g) (gd : 131072 ∣ g)
    (hl : (i:ℝ) ≤ g*t) (hr : (g:ℝ)*t ≤ i+1) (he : 131072*i/g=32767) :
    32767/131072 ≤ t ∧ t ≤ 1/4 := by
  have h0 : 0 < (g:ℝ) := by exact_mod_cast hg
  have h1 : 32767*(g:ℝ) ≤ 131072*i := by
    exact_mod_cast (Nat.le_div_iff_mul_le hg).mp he.ge
  have h2 : 131072*((i:ℝ) + 1) ≤ 32768*g := by
    have hlt : 131072*i < 32768*g :=
      (Nat.div_lt_iff_lt_mul hg).mp (by omega)
    obtain ⟨m,em⟩ := gd
    rw [em] at hlt ⊢
    exact_mod_cast (show 131072*(i+1) ≤ 32768*(131072*m) by omega)
  constructor
  · apply (mul_le_mul_iff_right₀ h0).mp
    linarith
  · apply (mul_le_mul_iff_right₀ h0).mp
    linarith

theorem cell_sound {g i n : ℕ} {t : ℝ} (hg : 0 < g) (gd : 131072 ∣ g)
    (hl : (i:ℝ) ≤ g*t) (hr : (g:ℝ)*t ≤ i+1)
    (hn : 276 ≤ n) (hu : n ≤ 4096) (ht : 1 ≤ 2*276^2*t)
    (hc : gridCell g i = true) : Tail n t := by
  let b := if 131072*i/g == 32767 then 115 else 0
  have hb : b=0 ∨ (b=115 ∧ 32767/131072 ≤ t ∧ t ≤ 1/4) := by
    unfold b
    split_ifs with h
    · exact Or.inr ⟨rfl,rebate hg gd hl hr (beq_iff_eq.mp h)⟩
    · exact Or.inl rfl
  simp only [gridCell,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with (small|easy)|⟨⟨e1,e2⟩,e3⟩
  · have lc : 2*((i:ℝ)+1)*276*276 < g := by exact_mod_cast small
    have he := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg g)
    exfalso; linarith
  · exact good_4096 (b:=0) hu (Or.inl rfl) (cert_loss hg hl hr hn easy)
  · by_cases first : n ≤ 320
    · exact good_320 first hb (cert_loss hg hl hr hn e1)
    by_cases second : n ≤ 512
    · exact good_512 second hb (cert_loss hg hl hr (by omega) e2)
    exact good_4096 hu hb (cert_loss hg hl hr (by omega) e3)

theorem grid_sound {g i n : ℕ} {t : ℝ} (hn : 276 ≤ n) (hu : n ≤ 4096)
    (ht : 1 ≤ 2*276^2*t) (f : ℕ) (hg : 0 < g) (gd : 131072 ∣ g)
    (hl : (i:ℝ) ≤ g*t) (hr : (g:ℝ)*t ≤ i+1) (hc : gridOK f g i = true) : Tail n t := by
  induction f generalizing g i with
  | zero => exact cell_sound hg gd hl hr hn hu ht hc
  | succ f ih =>
    rw [gridOK,Bool.or_eq_true,Bool.and_eq_true] at hc
    rcases hc with he | ⟨h1,h2⟩
    · exact cell_sound hg gd hl hr hn hu ht he
    have dg : 131072 ∣ g*2 := dvd_mul_of_dvd_left gd _
    rcases le_total (g*2*t) ((i:ℝ)*2+1) with h|h
    · exact ih (by omega) dg (by push_cast; linarith) (by push_cast; linarith) h1
    · exact ih (by omega) dg (by push_cast; linarith) (by push_cast; linarith) h2

theorem grid_tail {n : ℕ} {t : ℝ} (hn : 276 ≤ n) (hu : n ≤ 4096)
    (ht : 1 ≤ 2*276^2*t) (ht' : t ≤ 1/2) : Tail n t := by
  have h0 : 0 ≤ (G:ℝ)*t := by unfold G;push_cast; linarith
  have h1 : (G:ℝ)*t ≤ 131072 := by unfold G;push_cast;linarith
  let i := min ⌊(G:ℝ)*t⌋₊ 131071
  have hi : i < 131072 := by unfold i;omega
  have hl : (i:ℝ) ≤ G*t :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le h0)
  have hr : (G:ℝ)*t ≤ i+1 := by
    unfold i
    rcases le_total ⌊(G:ℝ)*t⌋₊ 131071 with h|h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h]; push_cast; linarith
  exact grid_sound hn hu ht 6 (by decide) (by decide) hl hr (all_cells _ hi)
end SqPart

-- The fourth moment and frequencies close to the origin.

namespace SqPart
open Finset Real

noncomputable def fourth (m : ℕ) : ℝ := ∑ j ∈ Icc 1 m, (j:ℝ)^4

theorem fourth_eq (m : ℕ) :
    30 * fourth m + (m:ℝ) = 6*(m:ℝ)^5+15*(m:ℝ)^4+10*(m:ℝ)^3 := by
  induction m with
  | zero => simp [fourth]
  | succ m ih =>
    rw [fourth,sum_Icc_succ_top (by omega)]
    rw [fourth] at ih
    push_cast
    linarith only [ih]

theorem fourth_bounds {m : ℕ} (hm : 276 ≤ m) :
    (m:ℝ)^5/5 ≤ fourth m ∧ fourth m ≤ 21/100*(m:ℝ)^5 := by
  have h : (276:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m:ℝ) ≤ (m:ℝ)^3 :=
    le_self_pow₀ (by linarith) (by decide)
  have h2 : (m:ℝ)^3 ≤ (m:ℝ)^4 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have h3 := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (m:ℝ)^4 by positivity)
  have h4 := fourth_eq m
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem interior_near {j m : ℕ} {t : ℝ} (hj : j ≤ m) (h0 : 0 ≤ t)
    (ht : 2*(m:ℝ)^2*t ≤ 1) :
    err j t = (j:ℝ)^2*t := by
  apply near_small (by positivity)
  have h : (j:ℝ)^2*t ≤ (m:ℝ)^2*t := by gcongr
  linarith

theorem initial_loss {m : ℕ} {t : ℝ} (hm : 276 ≤ m) (h0 : 0 ≤ t)
    (ht : 2*(m:ℝ)^2*t ≤ 1) (hu : 1 ≤ 2*((m:ℝ)+1)^2*t) :
    6/25*(m:ℝ) ≤ loss m t := by
  have h : (276:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 124*((m:ℝ)+1)^2 ≤ 125*(m:ℝ)^2 := by nlinarith
  have h3 : 62/125 ≤ (m:ℝ)^2*t := by
    linarith only [hu,mul_le_mul_of_nonneg_right h2 h0]
  calc
    _ ≤ 49/50 * ((m:ℝ)^2*t)^2 * (m:ℝ) := by
      have hl : 6/25 ≤ (49:ℝ)/50 * ((m:ℝ)^2*t)^2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
    _ = 49/10*t^2*((m:ℝ)^5/5) := by ring
    _ ≤ 49/10*t^2*fourth m :=
      mul_le_mul_of_nonneg_left (fourth_bounds hm).1 (by positivity)
    _ ≤ loss m t := by
      rw [fourth,mul_sum,loss]
      apply sum_le_sum
      intro j hj
      refine le_trans (b:=49/10*err j t^2) ?_ (cost_ge _)
      rw [interior_near (mem_Icc.mp hj).2 h0 ht]
      exact le_of_eq (by ring)

theorem early_tail {M n : ℕ} {t : ℝ} (hM : 276 ≤ M) (hm : M ≤ n)
    (ht : 1 ≤ 2*(n:ℝ)^2*t) (h0 : 0 ≤ t) (hu : 2*(M:ℝ)^2*t ≤ 1) :
    6/25*(M:ℝ) ≤ loss n t := by
  let ok := fun j : ℕ => 2*(j:ℝ)^2*t ≤ 1
  let m := Nat.findGreatest ok n
  have a : M ≤ m := Nat.le_findGreatest hm (show ok M from hu)
  have b : m ≤ n := Nat.findGreatest_le _
  have c : 2*(m:ℝ)^2*t ≤ 1 := Nat.findGreatest_spec hm (show ok M from hu)
  have d : 1 ≤ 2*((m:ℝ)+1)^2*t := by
    rcases b.eq_or_lt with he | hl
    · rw [he]
      refine ht.trans ?_
      gcongr
      linarith
    · have bad := Nat.findGreatest_is_greatest (P:=ok) (n:=n) (show m < m+1 by omega) hl
      change ¬ 2*((m+1:ℕ):ℝ)^2*t ≤ 1 at bad
      push_cast at bad
      exact (lt_of_not_ge bad).le
  refine le_trans ?_ ((initial_loss (hM.trans a) h0 c d).trans (loss_mono b t))
  gcongr

theorem bounded_tail {n : ℕ} {t : ℝ} (hn : 276 ≤ n) (hu : n ≤ 4096)
    (ht : 1 ≤ 2*(n:ℝ)^2*t) (h0 : 0 ≤ t) (ht' : t ≤ 1/2) : Tail n t := by
  rcases le_total 1 (2*(276:ℝ)^2*t) with h|h
  · exact grid_tail hn hu h ht'
  have h1 := early_tail (le_refl 276) hn ht h0 (by push_cast;exact h)
  exact good_4096 (b:=0) hu (Or.inl rfl) (by norm_num at h1 ⊢; linarith)

end SqPart

-- Two and four shifted squares.

namespace SqPart
open Finset Real

theorem near_sub (x y : ℝ) : near (x-y) ≤ near x + near y := by
  have h := near_le (x-y) (round x - round y)
  rw [Int.cast_sub,show x-y-((round x:ℝ)-(round y:ℝ)) =
    (x-(round x:ℝ))-(y-(round y:ℝ)) by ring] at h
  exact h.trans (abs_sub _ _)

noncomputable def energy (n : ℕ) (t : ℝ) := ∑ j ∈ Icc 1 n, err j t^2

theorem loss_energy (n : ℕ) (t : ℝ) : 49/10*energy n t ≤ loss n t := by
  rw [energy,loss,mul_sum]
  exact sum_le_sum fun j _ => cost_ge (err j t)

theorem energy_shift (t : ℝ) {m n k : ℕ} (h : m+k ≤ n) :
    (∑ j ∈ Icc 1 m, err (j+k) t ^ 2) ≤ energy n t := by
  let f := fun j : ℕ => j+k
  have inj : Set.InjOn f ↑(Icc 1 m) := by
    intro a _ b _ he
    dsimp [f] at he; omega
  have sub : (Icc 1 m).image f ⊆ Icc 1 n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simp only [mem_Icc,f] at hj ⊢;omega
  unfold energy
  refine le_trans (b:=∑ j ∈ (Icc 1 m).image f, err j t ^ 2) ?_
    (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => sq_nonneg _))
  rw [sum_image inj]

theorem many_energy {n m : ℕ} {t : ℝ} (hm : m ≤ n) :
    (∑ j ∈ Icc 1 m, err j t ^ 2) ≤ energy n t :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hm) (fun _ _ _ => sq_nonneg _)

theorem pair_energy {n : ℕ} {t : ℝ} (hn : 4096 ≤ n)
    (hu : t ≤ 1/2) (hd : (n:ℝ)^2*(1-2*t) < 16) : (n:ℝ)/216 ≤ energy n t := by
  have h : (4096:ℝ) ≤ n := by exact_mod_cast hn
  have he : (n:ℝ)*(1-2*t) ≤ 1/10 := by
    apply (mul_le_mul_iff_right₀ (by linarith : (0:ℝ) < n)).mp
    linarith
  have each (j : ℕ) (hj : j ∈ Icc 1 (n-1)) : 2/25 ≤ err (j+1) t ^ 2 + err j t ^ 2 := by
    have hj' : (j:ℝ)+1 ≤ n := by
      have : j ≤ n-1 := (mem_Icc.mp hj).2
      exact_mod_cast (show j+1 ≤ n by omega)
    have le : 2/5 ≤ near (((j+1:ℕ):ℝ)^2*t-(j:ℝ)^2*t) := by
      apply near_lower (j:ℤ)
      · push_cast
        have b := mul_le_mul_of_nonneg_right (show 2*(j:ℝ)+1 ≤ 2*n by linarith) (by linarith : 0 ≤ 1-2*t)
        linarith
      · push_cast
        linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg j)]
    have a : 2/5 ≤ err (j+1) t + err j t := le.trans (near_sub _ _)
    nlinarith [sq_nonneg (err (j+1) t - err j t)]
  have he1 := sum_le_sum each
  rw [sum_add_distrib, sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at he1
  have h2 := he1.trans (add_le_add (energy_shift t (show n-1+1 ≤ n by omega))
    (many_energy (by omega : n-1 ≤ n)))
  rw [Nat.cast_sub (by omega),Nat.cast_one] at h2
  linarith

theorem four_squares {a b c d : ℝ} (h : 1/3 ≤ a+b+(c+d)) :
    1/36 ≤ a^2+b^2+(c^2+d^2) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) h 2
  nlinarith only [he,sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-(c+d))]

theorem quad_energy {n h k : ℕ} {t : ℝ} (hl : 3*(h+k) ≤ n)
    (hd : 1/3 ≤ near (2*(h:ℝ)*k*t)) : (n:ℝ)/216 ≤ energy n t := by
  let m := n-(h+k)
  have hb : m+(h+k) = n := by dsimp [m];omega
  have each (j : ℕ) (_ : j ∈ Icc 1 m) :
      1/36 ≤ err (j+(h+k)) t ^ 2 + err (j+h) t ^ 2 + (err (j+k) t ^ 2 + err j t ^ 2) := by
    apply four_squares
    have e : 2*(h:ℝ)*k*t =
        (((j+(h+k):ℕ):ℝ)^2*t - ((j+h:ℕ):ℝ)^2*t) - (((j+k:ℕ):ℝ)^2*t - (j:ℝ)^2*t) := by
      push_cast; ring
    rw [e] at hd
    exact (hd.trans (near_sub _ _)).trans (add_le_add (near_sub _ _) (near_sub _ _))
  have he := sum_le_sum each
  simp only [sum_add_distrib, sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at he
  have he2 := he.trans (add_le_add
    (add_le_add (energy_shift t hb.le) (energy_shift t (show m+h ≤ n by omega)))
    (add_le_add (energy_shift t (show m+k ≤ n by omega)) (many_energy (by omega : m ≤ n))))
  have he3 : 2*(n:ℝ) ≤ 3*m := by exact_mod_cast (show 2*n ≤ 3*m by omega)
  linarith

end SqPart

-- All truncation lengths above 4096.

namespace SqPart
open Real

theorem choose_factor {H : ℕ} {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ 1/3)
    (hl : 1/3 ≤ (H:ℝ)*δ) :
    ∃ k : ℕ, k ≤ H ∧ 1/3 ≤ (k:ℝ)*δ ∧ (k:ℝ)*δ ≤ 2/3 := by
  let x : ℝ := (1/3)/δ
  have hx : 0 ≤ x := by unfold x;positivity
  refine ⟨⌈x⌉₊,Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr hl),
      (div_le_iff₀ hp).mp (Nat.le_ceil x),?_⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hp
  rw [add_mul,show x*δ=1/3 from div_mul_cancel₀ _ hp.ne'] at h
  linarith

theorem two_factors {H : ℕ} {δ : ℝ} (hH : 1 ≤ H) (hp : 0 < δ) (hs : δ ≤ 1/2)
    (hl : 1/3 ≤ (H:ℝ)^2*δ) :
    ∃ h k : ℕ, h ≤ H ∧ k ≤ H ∧ 1/3 ≤ (h:ℝ)*k*δ ∧ (h:ℝ)*k*δ ≤ 2/3 := by
  rcases le_total (1/3) δ with h|h
  · refine ⟨1,1,hH,hH,?_⟩;push_cast;constructor <;> linarith
  rcases le_total (1/3) ((H:ℝ)*δ) with a|a
  · obtain ⟨k,hk,h1,h2⟩ := choose_factor hp h a
    exact ⟨1,k,hH,hk,by push_cast;constructor <;> linarith⟩
  · have hp' : 0 < (H:ℝ)*δ := mul_pos (by exact_mod_cast hH) hp
    obtain ⟨k,hk,h1,h2⟩ := choose_factor hp' a (show 1/3 ≤ (H:ℝ)*(H*δ) by linarith)
    exact ⟨H,k,le_rfl,hk,by constructor <;> linarith⟩

theorem select_energy {n : ℕ} {t : ℝ} (hn : 4096 ≤ n)
    (h0 : 16 ≤ (n:ℝ)^2*(2*t)) (hu : 16 ≤ (n:ℝ)^2*(1-2*t)) :
    (n:ℝ)/216 ≤ energy n t := by
  let H := n/6
  let δ := min (2*t) (1-2*t)
  have hd : 16 ≤ (n:ℝ)^2*δ := by unfold δ; rw [mul_min_of_nonneg _ _ (sq_nonneg _)]; exact le_min h0 hu
  have hp : 0 < δ := pos_of_mul_pos_right (by linarith : 0 < (n:ℝ)^2*δ) (sq_nonneg _)
  have hs : δ ≤ 1/2 := by unfold δ; apply min_le_iff.mpr;by_cases he : t ≤ 1/4 <;> [left;right] <;> linarith
  have he : 2*(n:ℝ) ≤ 13*H := by exact_mod_cast (show 2*n ≤ 13*H by dsimp [H];omega)
  have he2 := pow_le_pow_left₀ (by positivity) he 2
  have hl : 1/3 ≤ (H:ℝ)^2*δ := by
    linarith only [hd,mul_le_mul_of_nonneg_right he2 hp.le]
  obtain ⟨h,k,hh,hk,h1,h2⟩ := two_factors (by unfold H;omega) hp hs hl
  apply quad_energy (h:=h) (k:=k) (by dsimp [H] at hh hk;omega)
  rcases min_choice (2*t) (1-2*t) with a|a
  · change δ = 2*t at a
    rw [a] at h1 h2
    apply near_lower 0 <;> push_cast <;> linarith
  · change δ = 1-2*t at a
    rw [a] at h1 h2
    apply near_lower ((h:ℤ)*k-1) <;> push_cast <;> linarith

theorem unbounded_tail {n : ℕ} {t : ℝ} (hn : 4096 ≤ n)
    (ht : 1 ≤ 2*(n:ℝ)^2*t) (h0 : 0 ≤ t) (ht' : t ≤ 1/2) : Tail n t := by
  apply big_decay hn
  rcases le_total ((n:ℝ)^2*(2*t)) 16 with h|h
  · let M := n/4
    have h1 : 4*(M:ℝ) ≤ n := by exact_mod_cast (show 4*M ≤ n by dsimp [M];omega)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (n:ℝ) ≤ 5*M := by exact_mod_cast (show n ≤ 5*M by dsimp [M];omega)
    have he : 2*(M:ℝ)^2*t ≤ 1 := by
      linarith only [h,mul_le_mul_of_nonneg_right h2 h0]
    have hx := early_tail (show 276 ≤ M by dsimp [M];omega) (by dsimp [M];omega) ht h0 he
    linarith [Nat.cast_nonneg (α:=ℝ) M]
  have g : (n:ℝ)/216 ≤ energy n t := by
    rcases lt_or_ge ((n:ℝ)^2*(1-2*t)) 16 with he|he
    · exact pair_energy hn ht' he
    · exact select_energy hn h he
  linarith [loss_energy n t,Nat.cast_nonneg (α:=ℝ) n]

theorem tail_estimate {n : ℕ} {t : ℝ} (hn : 276 ≤ n)
    (ht : 1 ≤ 2*(n:ℝ)^2*t) (h0 : 0 ≤ t) (ht' : t ≤ 1/2) : Tail n t := by
  rcases le_total n 4096 with h|h
  · exact bounded_tail hn h ht h0 ht'
  · exact unbounded_tail h ht h0 ht'

end SqPart

-- Central arc lower bound.

namespace SqPart
open Real Finset MeasureTheory intervalIntegral

noncomputable def radius (n : ℕ) : ℝ := (n:ℝ)^2*√(n:ℝ)
noncomputable def wave (n : ℕ) (d t : ℝ) : ℝ :=
  vol n * (phi n t * sin (π*(d*t)) * sin (π*t))

theorem phi_cont (n : ℕ) : Continuous (phi n) := by
  unfold phi;fun_prop

theorem wave_cont (n : ℕ) (d : ℝ) : Continuous (wave n d) := by
  unfold wave
  have h := phi_cont n
  fun_prop

theorem phi_le (n : ℕ) (t : ℝ) : phi n t ≤ 1 := by
  refine (le_abs_self _).trans ((phi_loss n t).trans ?_)
  have h : 0 ≤ loss n t := sum_nonneg (fun _ _ => cost_nn _)
  rw [← Real.exp_zero, Real.exp_le_exp];linarith

theorem phi_nonneg {n : ℕ} {t : ℝ} (h0 : 0 ≤ t) (ht : 2*(n:ℝ)^2*t ≤ 1) :
    0 ≤ phi n t := by
  apply prod_nonneg
  intro j hj
  have h : (j:ℝ)^2*t ≤ (n:ℝ)^2*t := by gcongr;exact (mem_Icc.mp hj).2
  apply Real.cos_nonneg_of_mem_Icc
  have he : (j:ℝ)^2*t ≤ 1/2 := by linarith
  exact ⟨by have := Real.pi_pos; linarith [show 0 ≤ π*((j:ℝ)^2*t) by positivity],
    by nlinarith [pi_pos]⟩

theorem phi_lower (n : ℕ) (t : ℝ) : 1 - 5*t^2*fourth n ≤ phi n t := by
  induction n with
  | zero => simp [phi,fourth]
  | succ n ih =>
    let x := π*(((n+1:ℕ):ℝ)^2*t)
    have hcos : 1 - 5*t^2*((n+1:ℕ):ℝ)^4 ≤ cos x := by
      refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
      have hp : π^2 ≤ 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
      unfold x
      linarith only [mul_le_mul_of_nonneg_right hp
        (show 0 ≤ ((n+1:ℕ):ℝ)^4*t^2 by positivity)]
    have h1 := mul_nonneg (sub_nonneg.mpr (phi_le n t)) (sub_nonneg.mpr (Real.cos_le_one x))
    have he : phi (n+1) t = phi n t * cos x := by
      rw [phi, prod_Icc_succ_top (by omega)];rfl
    have he' : fourth (n+1) = fourth n + ((n+1:ℕ):ℝ)^4 := by
      rw [fourth,sum_Icc_succ_top (by omega)];rfl
    rw [he,he']
    linarith only [ih,hcos,h1]

theorem sin_lower3 {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  have h := increasing_zero (f:=fun t => sin t-(t-t^3/6))
      (f':=fun t => cos t-(1-t^2/2)) hx
    (fun t => by
      have a := hasDerivAt_id' t
      convert (hasDerivAt_sin t).sub (a.sub ((a.pow 3).div_const 6)) using 1
      all_goals first | rfl | ring)
    (fun _ _ _ => sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos)
  norm_num at h;linarith

theorem sin_linear {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/8) : 3*x ≤ sin (π*x) := by
  have hp : π*x ≤ 2/5 := by nlinarith [pi_lt_d2]
  have h0 : 0 ≤ π*x := by positivity
  have he := pow_le_pow_left₀ h0 hp 2
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right he h0,
    mul_le_mul_of_nonneg_right pi_gt_d2.le hx,hx]) (sin_lower3 h0)

theorem vol_pos {n : ℕ} (hn : 276 ≤ n) : 0 < vol n := by
  have h : 0 < n := by omega
  unfold vol; positivity

theorem radius_pos {n : ℕ} (hn : 276 ≤ n) : 0 < radius n := by
  have h : 0 < n := by omega
  unfold radius; positivity

theorem radius_sq (n : ℕ) : radius n ^ 2 = (n:ℝ)^5 := by
  rw [radius,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem radius_cube (n : ℕ) : radius n ^ 3 = vol n := by
  rw [pow_succ, radius_sq,radius,vol]
  ring

theorem radius_lower {n : ℕ} (hn : 276 ≤ n) : 8*(n:ℝ)^2 ≤ radius n := by
  have hb : (8:ℝ) ≤ √(n:ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by have h : (276:ℝ) ≤ n := by exact_mod_cast hn
          linarith)
  rw [radius,mul_comm]; gcongr

theorem wave_nonneg {n : ℕ} {t d : ℝ} (hn : 276 ≤ n) (hd : 1 ≤ d) (hd' : d ≤ (n:ℝ)^2)
    (h0 : 0 ≤ t) (ht : 2*(n:ℝ)^2*t ≤ 1) : 0 ≤ wave n d t := by
  have h1 : d*t ≤ 1/2 := by linarith [mul_le_mul_of_nonneg_right hd' h0]
  have h2 : t ≤ 1/2 := by nlinarith
  have h3 : 0 ≤ d := by linarith
  have sin_nn (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/2) : 0 ≤ sin (π*x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  exact mul_nonneg (vol_pos hn).le (mul_nonneg
    (mul_nonneg (phi_nonneg h0 ht) (sin_nn _ (by positivity) h1)) (sin_nn _ h0 h2))

theorem wave_lower {n : ℕ} {t d : ℝ} (hn : 276 ≤ n) (hd : 1 ≤ d) (hd' : d ≤ (n:ℝ)^2)
    (h0 : 0 ≤ t) (ht : t ≤ 1/radius n) :
    9*radius n^3*t^2 - 189/20*radius n^5*t^4 ≤ wave n d t := by
  have hu := (le_div_iff₀ (radius_pos hn)).mp ht
  have hb : (n:ℝ)^2*t ≤ 1/8 := by linarith [mul_le_mul_of_nonneg_right (radius_lower hn) h0]
  have h1 : d*t ≤ 1/8 := by linarith [mul_le_mul_of_nonneg_right hd' h0]
  have h2 : t ≤ 1/8 := by nlinarith
  have h3 : 0 ≤ d := by linarith
  have sd : 3*t ≤ sin (π*(d*t)) := (by nlinarith : 3*t ≤ 3*(d*t)).trans (sin_linear (by positivity) h1)
  have st := sin_linear h0 h2
  have hphi := phi_nonneg (n:=n) h0 (by linarith)
  have hv := (vol_pos hn).le
  have hp : 1-21/20*radius n^2*t^2 ≤ phi n t := by
    rw [radius_sq]
    have he := mul_le_mul_of_nonneg_left (fourth_bounds hn).2 (show (0:ℝ) ≤ 5*t^2 by positivity)
    linarith only [he,phi_lower n t]
  calc
    _ = vol n * ((1-21/20*radius n^2*t^2) * (3*t) * (3*t)) := by rw [←radius_cube];ring
    _ ≤ vol n * (phi n t * (3*t) * (3*t)) := by gcongr
    _ ≤ wave n d t := by
      unfold wave
      have : 0 ≤ sin (π*(d*t)) := le_trans (by positivity) sd
      gcongr

end SqPart

-- The scaled integral is at least one third.

namespace SqPart
open Finset Real intervalIntegral

theorem peak_integral {u : ℝ} (hu : 0 < u) :
    (∫ t in (0:ℝ)..1/u, 9*u^3*t^2 - 189/20*u^5*t^4) = 111/100 := by
  rw [integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),integral_const_mul,integral_const_mul,
    integral_pow,integral_pow]
  norm_num
  field_simp
  ring

theorem peak_bound {n : ℕ} {d : ℝ} (hn : 276 ≤ n) (hd : 1 ≤ d) (hd' : d ≤ (n:ℝ)^2) :
    111/100 ≤ ∫ t in (0:ℝ)..1/radius n, wave n d t := by
  rw [←peak_integral (radius_pos hn)]
  refine integral_mono_on (by have := radius_pos hn;positivity)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ((wave_cont n d).intervalIntegrable _ _) ?_
  exact fun t ht => wave_lower hn hd hd' ht.1 ht.2

theorem wave_abs {n : ℕ} {t d : ℝ} (hn : 276 ≤ n) :
    -(vol n * |phi n t|) ≤ wave n d t := by
  have h : |wave n d t| ≤ vol n * |phi n t| := by
    rw [wave, abs_mul, abs_of_pos (vol_pos hn),abs_mul,abs_mul]
    have hs := Real.abs_sin_le_one (π * (d*t))
    have ht := Real.abs_sin_le_one (π * t)
    have hv := vol_pos hn
    calc
      _ ≤ vol n * (|phi n t| * 1 * 1) := by gcongr
      _ = _ := by ring
  exact (abs_le.mp h).1

theorem piece_bound {n : ℕ} {d a b c : ℝ} (hn : 276 ≤ n) (hab : a ≤ b)
    (hp : ∀ t ∈ Set.Ioo a b, vol n * |phi n t| ≤ c) :
    -(b-a)*c ≤ ∫ t in a..b, wave n d t := by
  calc
    _ = ∫ _ in a..b, -c := by rw [integral_const,smul_eq_mul];ring
    _ ≤ _ := integral_mono_on_of_le_Ioo hab (continuous_const.intervalIntegrable _ _)
        ((wave_cont _ _).intervalIntegrable _ _)
        (fun t ht => (neg_le_neg (hp t ht)).trans (wave_abs hn))

theorem integral_bound {n : ℕ} {d : ℝ} (hn : 276 ≤ n) (hd : 1 ≤ d) (hd' : d ≤ (n:ℝ)^2) :
    1/3 ≤ ∫ t in (0:ℝ)..1/2, wave n d t := by
  let a := 1/radius n
  let b := 1/(2*(n:ℝ)^2)
  let u : ℝ := 32767/131072
  let v : ℝ := 1/4
  have h : (276:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hp : 0 < 2*(n:ℝ)^2 := by positivity
  have ha : 0 < a := one_div_pos.mpr (radius_pos hn)
  have hb : 0 < b := one_div_pos.mpr hp
  have ab : a ≤ b := one_div_le_one_div_of_le hp (by linarith [radius_lower hn,sq_nonneg (n:ℝ)])
  have bu : b ≤ u := by
    unfold b u
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have uv : u ≤ v := by unfold u v; norm_num
  have vv : v ≤ 1/2 := by unfold v;norm_num
  have hpeak : 111/100 ≤ ∫ t in (0:ℝ)..a, wave n d t := peak_bound hn hd hd'
  have hmid : 0 ≤ ∫ t in a..b, wave n d t := by
    apply integral_nonneg ab
    intro t ht
    have hu := (le_div_iff₀ hp).mp ht.2
    exact wave_nonneg hn hd hd' (ha.le.trans ht.1) (by linarith)
  have outer (t : ℝ) (hl : b ≤ t) (hr : t ≤ 1/2) : Tail n t := by
    have heg := (div_le_iff₀ hp).mp hl
    exact tail_estimate hn (by linarith) (hb.le.trans hl) hr
  have left : -(u-b)*(1/2) ≤ ∫ t in b..u, wave n d t := by
    apply piece_bound hn bu
    intro t ht
    exact (outer t ht.1.le (ht.2.le.trans (uv.trans vv))).resolve_right (fun h => ht.2.not_ge h.1)
  have middle : -(v-u)*65536 ≤ ∫ t in u..v, wave n d t := by
    apply piece_bound hn uv
    intro t ht
    rcases outer t (bu.trans ht.1.le) (ht.2.le.trans vv) with h1|h1
    · exact h1.trans (by norm_num)
    · exact h1.2.2
  have right : -(1/2-v)*(1/2) ≤ ∫ t in v..1/2, wave n d t := by
    apply piece_bound hn vv
    intro t ht
    exact (outer t (bu.trans (uv.trans ht.1.le)) ht.2.le).resolve_right (fun h => ht.1.not_ge h.2.1)
  have intg (p q : ℝ) : IntervalIntegrable (wave n d) MeasureTheory.volume p q :=
    (wave_cont _ _).intervalIntegrable _ _
  rw [←integral_add_adjacent_intervals (intg 0 v) (intg v (1/2)),
    ←integral_add_adjacent_intervals (intg 0 u) (intg u v),
    ←integral_add_adjacent_intervals (intg 0 b) (intg b u),
    ←integral_add_adjacent_intervals (intg 0 a) (intg a b)]
  dsimp only [u,v] at left middle right ⊢
  linarith only [hpeak,hmid,left,middle,right,hb]

end SqPart

-- Fourier inversion by finite cosine sums.

namespace SqPart
open Finset Real intervalIntegral

def mass (s : Finset ℕ) := ∑ j ∈ s, j^2

theorem cosine_sum (n : ℕ) (t a : ℝ) :
    (∑ s ∈ (Icc 1 n).powerset, cos (2*π*(mass s:ℝ)*t + a)) =
      (2:ℝ)^n * phi n t * cos (π*(total n:ℝ)*t + a) := by
  induction n generalizing a with
  | zero => simp [mass,phi,total]
  | succ n ih =>
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i; simp only [mem_Icc,mem_insert];omega
    have hm : n+1 ∉ Icc 1 n := by simp
    let x := π*(((n+1:ℕ):ℝ)^2*t)
    have split :
        (∑ s ∈ (Icc 1 n).powerset, cos (2*π*(mass (insert (n+1) s):ℝ)*t+a)) =
        ∑ s ∈ (Icc 1 n).powerset, cos (2*π*(mass s:ℝ)*t+(a+2*x)) := by
      apply sum_congr rfl
      intro s hs
      have hn : n+1 ∉ s := fun h => hm (mem_powerset.mp hs h)
      rw [mass,sum_insert hn,mass]
      push_cast
      unfold x
      push_cast
      congr 1
      ring
    have hp : phi (n+1) t = phi n t * cos x := by rw [phi,prod_Icc_succ_top (by omega)];rfl
    have ht : π*(total (n+1):ℝ)*t + a = π*(total n:ℝ)*t + a + x := by
      rw [total_succ]
      unfold x;push_cast;ring
    rw [he,sum_powerset_insert hm,split,ih,ih,hp,ht,pow_succ]
    have hc := Real.two_mul_cos_mul_cos (π*(total n:ℝ)*t + a + x) x
    rw [add_sub_cancel_right,show π*(total n:ℝ)*t+a+x+x = π*total n*t+(a+2*x) by ring] at hc
    linarith only [congrArg (fun z => (2:ℝ)^n * phi n t * z) hc]

theorem int_freq (m k : ℕ) :
    (∫ t in (0:ℝ)..1/2, cos (2*π*((m:ℝ)-k)*t)) = if m=k then 1/2 else 0 := by
  by_cases he : m=k
  · subst m;simp [integral_const]
  have hn : (m:ℝ) ≠ k := by exact_mod_cast he
  have h : 2*π*((m:ℝ)-k) ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.mpr hn)
  have z : 2*π*((m:ℝ)-k)*(1/2) = (((m:ℤ)-k:ℤ):ℝ)*π := by push_cast;ring
  rw [if_neg he, integral_comp_mul_left Real.cos h,integral_cos,z,Real.sin_int_mul_pi]
  simp

noncomputable def coeffKernel (n k : ℕ) (t : ℝ) :=
  phi n t * cos (π*(((total n:ℝ)-2*k)*t))

theorem fourier (n k : ℕ) :
    (P n k:ℝ) * (1/2) = (2:ℝ)^n * ∫ t in (0:ℝ)..1/2, coeffKernel n k t := by
  let S := (Icc 1 n).powerset
  let f : Finset ℕ → ℝ → ℝ := fun s t => cos (2*π*((mass s:ℝ)-k)*t)
  have eq (t : ℝ) : ∑ s ∈ S, f s t = (2:ℝ)^n * coeffKernel n k t := by
    calc
      _ = ∑ s ∈ (Icc 1 n).powerset, cos (2*π*(mass s:ℝ)*t + (-(2*π*k*t))) := by
        apply sum_congr rfl
        intro s _
        unfold f;congr 1;ring
      _ = _ := by
        rw [cosine_sum,coeffKernel, mul_assoc (2^n:ℝ)]
        have : π*(total n:ℝ)*t + -(2*π*k*t) = π*((total n-2*(k:ℝ))*t) := by ring
        rw [this]
  calc
    _ = ∑ s ∈ S, (if mass s = k then (1:ℝ)/2 else 0) := by
      change ((S.filter (fun s => mass s=k)).card:ℝ) * (1/2) = _
      rw [←sum_boole, sum_mul]
      apply sum_congr rfl
      intro s _
      split <;> simp
    _ = ∑ s ∈ S, ∫ t in (0:ℝ)..1/2, f s t := by
      exact sum_congr rfl (fun s _ => (int_freq (mass s) k).symm)
    _ = ∫ t in (0:ℝ)..1/2, ∑ s ∈ S, f s t := by
      symm
      apply integral_finsetSum
      intro s _
      exact (show Continuous (f s) by unfold f;fun_prop).intervalIntegrable _ _
    _ = _ := by simp_rw [eq]; rw [integral_const_mul]

theorem diff_identity {n k : ℕ} {d : ℝ} (hd : d = (total n:ℝ)-2*k-1) :
    vol n * ((P n (k+1):ℝ) - P n k) = 4 * (2:ℝ)^n * ∫ t in (0:ℝ)..1/2, wave n d t := by
  have h (t : ℝ) : vol n * (coeffKernel n (k+1) t - coeffKernel n k t) = 2 * wave n d t := by
    have he := Real.two_mul_sin_mul_sin (π*(d*t)) (π*t)
    have e1 : π*(d*t) - π*t = π*(((total n:ℝ)-2*((k+1:ℕ):ℝ))*t) := by rw [hd];push_cast;ring
    have e2 : π*(d*t) + π*t = π*(((total n:ℝ)-2*(k:ℝ))*t) := by rw [hd];ring
    rw [e1,e2] at he
    unfold coeffKernel wave
    linarith only [congrArg (fun z => vol n * phi n t * z) he]
  have hf (j : ℕ) : Continuous (coeffKernel n j) := by
    unfold coeffKernel
    have := phi_cont n
    fun_prop
  have hi := congrArg (fun f : ℝ → ℝ => ∫ t in (0:ℝ)..1/2, f t) (funext h)
  rw [integral_const_mul, integral_sub ((hf _).intervalIntegrable _ _)
    ((hf _).intervalIntegrable _ _),integral_const_mul] at hi
  linarith only [congrArg (fun z => (2:ℝ)^n * z) hi,
     congrArg (fun z => vol n * z) (fourier n (k+1)),congrArg (fun z => vol n * z) (fourier n k)]
end SqPart

-- Induction on the last available square.

namespace SqPart
open Finset Real OMA.S_oeis_a097563

-- Only rows with n ≥ 276 enter the induction. Above the halfway point
-- of the preceding row, the Fourier argument supplies a large margin.
theorem dominates {n : ℕ} (hn : 276 ≤ n) :
    (100000000000000:ℝ)*(n:ℝ)^11 < (2:ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base => rw [show (276:ℕ) = 138+138 by decide,pow_add]; norm_num
  | succ n hn ih =>
    have h : (276:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n:ℝ)+1 ≤ 277/276*n := by linarith
    rw [Nat.cast_succ,pow_succ (2:ℝ)]
    calc
      _ ≤ (100000000000000:ℝ)*(277/276*n)^11 := by gcongr
      _ = (100000000000000:ℝ)*(n:ℝ)^11 * (277/276)^11 := by ring
      _ < _ := (mul_lt_mul_of_pos_right ih (show (0:ℝ) < (277/276)^11 by positivity)).trans_le
        (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

theorem row_width {n : ℕ} (hn : 276 ≤ n) : total n ≤ n^3 := by
  have he : n*(n+1)*(2*n+1) ≤ n*(2*n)*(3*n) := by gcongr <;> omega
  have eq : n*(2*n)*(3*n) = 6*n^3 := by ring
  rw [←total_eq,eq] at he;omega

theorem central_delta {n k : ℕ} (hn : 276 ≤ n) (hl : 2*k+2 ≤ total n)
    (hu : total n ≤ 2*k+1+n^2) :
    P n k + 100000000000000*(k.sqrt-n) < P n (k+1) := by
  let d : ℝ := (total n:ℝ) - 2*k - 1
  have hd : 1 ≤ d := by
    have e : 2*(k:ℝ)+2 ≤ total n := by exact_mod_cast hl
    unfold d;linarith
  have hd' : d ≤ (n:ℝ)^2 := by
    have e : (total n:ℝ) ≤ 2*k+1+(n:ℝ)^2 := by exact_mod_cast hu
    unfold d;linarith
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have vs : vol n ≤ (n:ℝ)^8 := by
    have he : √(n:ℝ) ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    rw [vol,show (n:ℝ)^8 = (n:ℝ)^7 * n by ring]
    gcongr
  have ks : ((k.sqrt-n:ℕ):ℝ) ≤ (n:ℝ)^3 := by
    have hk := Nat.sqrt_le_self k
    have hs := row_width hn
    exact_mod_cast (show k.sqrt-n ≤ n^3 by omega)
  have hb : (100000000000000:ℝ)*((k.sqrt-n:ℕ):ℝ) < (P n (k+1):ℝ)-P n k := by
    apply (mul_lt_mul_iff_right₀ (vol_pos hn)).mp
    calc
      _ ≤ (n:ℝ)^8 * (100000000000000*(n:ℝ)^3) := by gcongr
      _ = 100000000000000*(n:ℝ)^11 := by ring
      _ < (2:ℝ)^n := dominates hn
      _ ≤ _ := by
        rw [diff_identity (d:=d) rfl]
        have h1 := integral_bound hn hd hd'
        have he := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 4*2^n by positivity)
        linarith [show (0:ℝ) ≤ 2^n by positivity]
  exact_mod_cast (show (P n k:ℝ) + 100000000000000*((k.sqrt-n:ℕ):ℝ) < P n (k+1) by linarith)

def FiniteCheck : Prop :=
  ∀ i < 3523163, P 276 i + 1000000000000000000 ≤ P 276 (i+1) +
      ((if i<37163 then 100000000000001 else 0) + (if i<76176 then 999999999999999999 else 0))

theorem start_delta (cert : FiniteCheck) {k : ℕ} (hk : 37163 ≤ k) (hl : 2*k+2 ≤ total 276) :
    P 276 k + 100000000000000*(k.sqrt-276) < P 276 (k+1) := by
  rw [total276] at hl
  have hc := cert k (by omega)
  rw [if_neg (by omega : ¬ k < 37163)] at hc
  split_ifs at hc with hb
  · have hs : k.sqrt < 276 := Nat.sqrt_lt'.mpr hb
    omega
  · have hs : k.sqrt < 2000 := Nat.sqrt_lt'.mpr (by omega)
    omega

theorem tiny_delta (cert : FiniteCheck) {n k : ℕ} (hn : 276 ≤ n) (hk : k < 37163) :
    P n k ≤ P n (k+1) + 100000000000000 := by
  have hc := cert k (by omega)
  rw [if_pos hk,if_pos (by omega : k < 76176)] at hc
  have h1 : k+1 < (276+1)^2 := by omega
  have h2 : k+1 < (n+1)^2 := h1.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 2)
  rw [P_trunc (show k < (276+1)^2 by omega),P_trunc h1] at hc
  rw [P_trunc (show k < (n+1)^2 by omega),P_trunc h2]
  omega

theorem grows (cert : FiniteCheck) {n : ℕ} (hn : 276 ≤ n) :
    ∀ k ≥ 37163, 2*k+2 ≤ total n →
      P n k + 100000000000000*(k.sqrt-n) < P n (k+1) := by
  induction n,hn using Nat.le_induction with
  | base => exact fun _ hk hl => start_delta cert hk hl
  | succ n hn ih =>
    intro k hk hl
    by_cases old : 2*k+2 ≤ total n
    · have h := ih k hk old
      rw [P_succ,P_succ n (k+1)]
      by_cases hit : (n+1)^2 ≤ k
      · rw [if_pos hit,if_pos (show (n+1)^2 ≤ k+1 by omega),
          show k+1-(n+1)^2=k-(n+1)^2+1 by omega]
        have hs := Nat.le_sqrt'.mpr hit
        by_cases small : k-(n+1)^2 < 37163
        · have he := tiny_delta cert hn small; omega
        · have he := ih (k-(n+1)^2) (by omega) (by omega);omega
      · rw [if_neg hit]
        omega
    · apply central_delta (by omega) hl
      rw [total_succ]
      omega

theorem finish (cert : FiniteCheck) : type_of% @OMA.S_oeis_a097563.main := by
  apply fromGrowth
  intro k hk
  have e : 2*k+2 ≤ total (k+1) := by
    rw [total_succ]
    nlinarith [Nat.zero_le (total k)]
  have he := grows cert (show 276 ≤ k+1 by omega) k hk e
  have h : k+1 < (k+1+1)^2 := by nlinarith
  rw [P_trunc (show k < (k+1+1)^2 by omega),P_trunc h] at he
  omega
end SqPart

-- The final numerical check and the conclusion.

namespace SqPart
-- These three computations propose the two factors and the truncated product.
-- The kernel checks all three equalities, then checks the arithmetic comparisons.
def a1 : ℕ := eval% tree 25 0 219
set_option maxRecDepth 10000 in
def ca1 : PLift (tree 25 0 219 = a1) := ⟨by decide +kernel⟩
def a2 : ℕ := eval% tree 25 219 57
set_option maxRecDepth 10000 in
def ca2 : PLift (tree 25 219 57 = a2) := ⟨by decide +kernel⟩
def a3 : ℕ := eval% partialProd a1 a2 (1761582*278)
def ca3 : PLift (partialProd a1 a2 (1761582*278) = a3) := ⟨by decide +kernel⟩
def ca4 : PLift (fastTrial a3 3523163 = true) := ⟨by decide +kernel⟩
theorem finite_delta :
    ∀ i < 3523163, P 276 i + 1000000000000000000 ≤ P 276 (i+1) +
      ((if i<37163 then 100000000000001 else 0) + (if i<76176 then 999999999999999999 else 0)) :=
  finite_of_checks ca1.down ca2.down ca3.down ca4.down
end SqPart

theorem OMA.solution : type_of% @OMA.S_oeis_a097563.main :=
  SqPart.finish SqPart.finite_delta

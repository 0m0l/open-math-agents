import OMAStatements.S_oeis_a215647

-- Reduction oeis-a215647.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A215647

/-!
# A decimal family with a uniform residue count

Choose prime blocks p of widths suitable for 2p. The concatenation of
the doubled blocks is twice the concatenation of the p's. Leading zeroes
in an undoubled block are allowed by the fixed place values.

For either residue 2 or 5 modulo 9, squares and cubes are excluded.
The two initial blocks together give at least four choices for every
translate of this pair of residues. Each subsequent prime interval
multiplies this uniform lower bound by its cardinality.

The remaining hypotheses concern the product of ordinary prime counts
and the frequency of prime powers in the resulting family. They are
sufficient conditions, not consequences assumed to hold automatically.
-/

namespace OMA.R_oeis_a215647_R1

open Finset ArithmeticFunction OMA.S_oeis_a215647
open scoped Classical

private theorem append_block {n : ℕ} (p : Fin n → ℕ) (d : ℕ) :
    concat (Fin.snoc p d) = concat p * 10^(n+1) + d := by
  simp [concat,List.finRange_succ_last,List.foldl_map]

private theorem twice {n : ℕ} (p : Fin n → ℕ) :
    concat (fun i => 2*p i) = 2*concat p := by
  have aux (l : List (Fin n)) (x : ℕ) :
      l.foldl (fun a i => a * 10^(i.val+1) + 2*p i) (2*x) =
        2*l.foldl (fun a i => a * 10^(i.val+1) + p i) x := by
    induction l generalizing x with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons]
      rw [mul_assoc,← mul_add,ih]
  exact aux _ 0

private theorem lift_blocks {n : ℕ} (p : Fin n → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 10^i.val ≤ 2*p i ∧ 2*p i < 10^(i.val+1))
    (h : (concat p).Prime) :
    ∃ d : Fin n → ℕ,
      (∀ i, cardFactors (d i) = 2 ∧ (Nat.digits 10 (d i)).length = i.val+1) ∧
      cardFactors (concat d) = 2 := by
  have sem (x : ℕ) (hx : x.Prime) : cardFactors (2*x) = 2 := by
    rw [cardFactors_mul (by decide) hx.ne_zero,cardFactors_apply_prime Nat.prime_two,
      cardFactors_apply_prime hx]
  refine ⟨fun i => 2*p i,fun i => ⟨sem _ (hp i).1,?_⟩,by rw [twice]; exact sem _ h⟩
  obtain ⟨pr,lo,hi⟩ := hp i
  rw [Nat.length_digits 10 (2*p i) (by decide) (mul_ne_zero (by decide) pr.ne_zero),
    Nat.log_eq_of_pow_le_of_lt_pow lo hi]

set_option maxRecDepth 12000 in
/-- No assumption for the first three lengths. The undoubled prime
concatenations are 2, 211 and 211151. -/
private theorem initial (n : ℕ) (hn : 1 ≤ n) (hi : n < 4) :
    ∃ p : Fin n → ℕ,
      (∀ i, cardFactors (p i) = 2 ∧ (Nat.digits 10 (p i)).length = i.val+1) ∧
      cardFactors (concat p) = 2 := by
  let b := fun i : ℕ => if i=0 then 2 else if i=1 then 11 else 151
  interval_cases n <;> apply lift_blocks (fun i => b i.val)
  · decide +kernel
  · rw [show concat (fun i : Fin 1 => b i.val) = 2 by rfl]
    exact Nat.prime_two
  · decide +kernel
  · rw [show concat (fun i : Fin 2 => b i.val) = 211 by rfl]
    norm_num
  · decide +kernel
  · rw [show concat (fun i : Fin 3 => b i.val) = 211151 by decide +kernel]
    norm_num

private theorem residues (a : ℕ) :
    (a^2%9 ≠ 2 ∧ a^2%9 ≠ 5) ∧ (a^3%9 ≠ 2 ∧ a^3%9 ≠ 5) := by
  rw [Nat.pow_mod,Nat.pow_mod a 3]
  have := Nat.mod_lt a (by decide : 0 < 9)
  interval_cases a%9 <;> decide

/-- A nonprime prime power in the two residue classes must have
odd exponent at least five. Count possible bases and exponents. -/
private theorem rare (t : ℕ) (B : Finset ℕ)
    (hb : ∀ x ∈ B, x < 10^t ∧ (x%9=2 ∨ x%9=5))
    (np : ∀ x ∈ B, ¬x.Prime) :
    (B.filter IsPrimePow).card ≤ 2*t*10^((t+4)/5) := by
  let L := range (2*t) ×ˢ range (10^((t+4)/5))
  let g := fun z : ℕ × ℕ => z.2^(2*z.1+1)
  have sub : B.filter IsPrimePow ⊆ L.image g := by
    intro x hx
    obtain ⟨h,pp⟩ := mem_filter.mp hx
    obtain ⟨p,k,pr,hk,rfl⟩ := (isPrimePow_nat_iff x).mp pp
    obtain ⟨bound,r⟩ := hb _ h
    have top : k < 4*t := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_mul]
      exact (Nat.pow_le_pow_left pr.two_le k).trans_lt
        (bound.trans_le (Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) t))
    have one : k ≠ 1 := by rintro rfl; rw [pow_one] at h; exact np p h pr
    have three : k ≠ 3 := by
      rintro rfl
      have := (residues p).2
      omega
    rcases Nat.even_or_odd' k with ⟨i,rfl|rfl⟩
    · rw [mul_comm,pow_mul] at r
      have := (residues (p^i)).1
      omega
    have base : p < 10^((t+4)/5) := by
      apply (Nat.pow_lt_pow_iff_left (by decide : (5:ℕ) ≠ 0)).mp
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right pr.pos (by omega : 5 ≤ 2*i+1)).trans_lt
        (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    exact mem_image.mpr ⟨(i,p),mem_product.mpr
      ⟨mem_range.mpr (by change i < 2*t; omega),mem_range.mpr base⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp [L]))

private theorem join_bound {x c L M : ℕ} (hx : x < L) (hc : c < M) :
    x*M+c < L*M := calc
  _ < x*M+M := Nat.add_lt_add_left hc _
  _ = (x+1)*M := (Nat.succ_mul _ _).symm
  _ ≤ _ := Nat.mul_le_mul_right M hx

private theorem translate (x k c r : ℕ) :
    (x*10^k+c+r)%9 = (x+(c+r))%9 := by
  have e : 10^k%9 = 1 := by rw [Nat.pow_mod]; simp
  rw [add_assoc, Nat.add_mod, Nat.mul_mod, e, mul_one, ← Nat.add_mod, Nat.mod_add_mod]

set_option maxRecDepth 6000 in
private theorem start (r : ℕ) :
    let A : Finset ℕ := {205,207,211,213,217,219,223,229,231,237,241,243,247,
                         305,307,311,313,317,319,323,329,331,337,341,343,347}
    let B := A.filter fun x => (x+r%9)%9=2 ∨ (x+r%9)%9=5
    4 ≤ B.card ∧ ∀ x ∈ B, x < 10^3 ∧ ((x+r)%9=2 ∨ (x+r)%9=5) ∧
      ∃ p : Fin 2 → ℕ, (∀ i, (p i).Prime ∧ 10^i.val ≤ 2*p i ∧ 2*p i < 10^(i.val+1)) ∧
        concat p = x := by
  intro A B
  have four : ∀ j < 9, 4 ≤ (A.filter fun x => (x+j)%9=2 ∨ (x+j)%9=5).card := by
    decide +kernel
  have cert : ∀ x ∈ A,
      let p := fun i : Fin 2 => if i.val=0 then x/100 else x%100
      x < 10^3 ∧ (∀ i, (p i).Prime ∧ 10^i.val ≤ 2*p i ∧ 2*p i < 10^(i.val+1)) ∧
      concat p = x := by decide +kernel
  refine ⟨four _ (Nat.mod_lt r (by decide)),fun x hx => ?_⟩
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨lt,g,h⟩ := cert x a
  simp only [Nat.add_mod_mod] at b
  exact ⟨lt,b,_,g,h⟩

/-- Count distinct concatenations, uniformly in an additive translate
modulo nine. The rightmost block recovers its own value by reduction
modulo the corresponding power of ten. -/
private theorem stock (n : ℕ) :
    let D := fun i : ℕ => (Ico (5*10^(i+1)) (5*10^(i+2))).filter Nat.Prime
    let F := fun k r : ℕ =>
      ((range (10^((k+2)*(k+3)/2))).filter fun x =>
        ((x+r)%9=2 ∨ (x+r)%9=5) ∧ ∃ p : Fin (k+2) → ℕ,
          (∀ i, (p i).Prime ∧ 10^i.val ≤ 2*p i ∧ 2*p i < 10^(i.val+1)) ∧ concat p = x)
    ∀ r, 4 * (∏ i ∈ range n, (D i).card) ≤ (F n r).card := by
  intro D F
  induction n with
  | zero =>
    intro r
    obtain ⟨h,g⟩ := start r
    rw [prod_range_zero, mul_one]
    refine h.trans (card_le_card ?_)
    intro x hx
    obtain ⟨lt,rest⟩ := g x hx
    exact mem_filter.mpr ⟨mem_range.mpr lt,rest⟩
  | succ n ih =>
    intro r
    let A := (D n).sigma (fun c => F n (c+r))
    let M : ℕ := 10^(n+3)
    let join : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.2*M+z.1
    have digit {c : ℕ} (hc : c ∈ D n) :
        c.Prime ∧ 10^(n+2) ≤ 2*c ∧ 2*c < M := by
      obtain ⟨h,pr⟩ := mem_filter.mp hc
      obtain ⟨lo,hi⟩ := mem_Ico.mp h
      refine ⟨pr,?_,?_⟩
      · rw [pow_succ 10 (n+1)]
        omega
      · unfold M
        rw [pow_succ 10 (n+2)]
        omega
    have size : 4 * (∏ i ∈ range (n+1), (D i).card) ≤ A.card := by
      unfold A
      rw [prod_range_succ,← mul_assoc, mul_comm _ (D n).card, card_sigma]
      simpa using (sum_le_sum (s := D n) (fun c _ => ih (c+r)))
    refine size.trans (card_le_card_of_injOn join ?_ ?_)
    · rintro ⟨c,x⟩ h
      obtain ⟨hc,hx⟩ := mem_sigma.mp h
      obtain ⟨xx,res,p,hp,rfl⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_, Fin.snoc p c, ?_, append_block p c⟩
      · have lt := mem_range.mp xx
        have bd : c < M := by have : 2*c < M := (digit hc).2.2; omega
        have step : (n+1+2)*(n+1+3)/2 = (n+2)*(n+3)/2 + (n+3) := by
          rw [show (n+1+2)*(n+1+3) = (n+2)*(n+3) + 2*(n+3) by ring]
          omega
        rw [step,pow_add]
        exact join_bound lt bd
      · simp only [join,M,translate]
        exact res
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
          exact digit hc
        · rw [Fin.snoc_castSucc]
          exact hp j
    · rintro ⟨c,x⟩ h ⟨d,y⟩ h' eq
      have hc : 2*c < M := (digit (mem_sigma.mp h).1).2.2
      have hd : 2*d < M := (digit (mem_sigma.mp h').1).2.2
      change x*M+c=y*M+d at eq
      have cd : c=d := by
        have := congrArg (·%M) eq
        simpa [Nat.add_mod,Nat.mod_eq_of_lt (show c < M by omega),
          Nat.mod_eq_of_lt (show d < M by omega)] using this
      subst d
      have xy := Nat.eq_of_mul_eq_mul_right (show 0 < M by omega) (Nat.add_right_cancel eq)
      rw [xy]

private theorem product_witness {n : ℕ} (p : Fin n → ℕ) (u v : ℕ)
    (hp : ∀ i, cardFactors (p i) = 2 ∧ (Nat.digits 10 (p i)).length = i.val+1)
    (hu : u.Prime) (hv : v.Prime) (eq : concat p = u*v) :
    ∃ d : Fin n → ℕ, (∀ i, cardFactors (d i) = 2 ∧
      (Nat.digits 10 (d i)).length = i.val+1) ∧ cardFactors (concat d) = 2 := by
  refine ⟨p,hp,?_⟩
  rw [eq,cardFactors_mul hu.ne_zero hv.ne_zero,cardFactors_apply_prime hu,
    cardFactors_apply_prime hv]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
/-- The witnesses at lengths four and five are
4|85|591|9917 and 4|39|526|3073|58273. No minimality is needed. -/
private theorem small_cases (n : ℕ) (hn : 1 ≤ n) (hi : n < 6) :
    ∃ p : Fin n → ℕ, (∀ i, cardFactors (p i) = 2 ∧
      (Nat.digits 10 (p i)).length = i.val+1) ∧ cardFactors (concat p) = 2 := by
  rcases lt_or_ge n 4 with h|h
  · exact initial n hn h
  interval_cases n
  · let p := fun i : Fin 4 => [4,85,591,9917][i.val]!
    refine product_witness p 70487 68891 ?_ ?_ ?_ ?_
    · decide +kernel
    · norm_num
    · norm_num
    · decide +kernel
  · let p := fun i : Fin 5 => [4,39,526,3073,58273][i.val]!
    refine product_witness p 21254581 20679133 ?_ ?_ ?_ ?_
    · decide +kernel
    · norm_num
    · norm_num
    · decide +kernel

/-- An elementary size condition involving independent prime counts only.
Here n is the number of blocks following the two initial positions. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    let t := (n+2)*(n+3)/2
    4*t^2*10^((t+4)/5) <
      ∏ i ∈ range n, ((Ico (5*10^(i+1)) (5*10^(i+2))).filter Nat.Prime).card

/-- A lower bound on the fraction of prime powers, with no restriction
on the exponents. The modulus is applied to the entire number. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    let t := (n+2)*(n+3)/2
    let B := (range (10^t)).filter fun x =>
      (x%9=2 ∨ x%9=5) ∧ ∃ p : Fin (n+2) → ℕ,
        (∀ i, (p i).Prime ∧ 10^i.val ≤ 2*p i ∧ 2*p i < 10^(i.val+1)) ∧ concat p = x
    B.card ≤ 8*t*(B.filter IsPrimePow).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215647.main := by
  intro size density N hn
  by_cases small : N < 6
  · exact small_cases N hn small
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  have hn2 : 4 ≤ n := by omega
  let t := (n+2)*(n+3)/2
  let B := (range (10^t)).filter fun x =>
      (x%9=2 ∨ x%9=5) ∧ ∃ p : Fin (n+2) → ℕ,
        (∀ i, (p i).Prime ∧ 10^i.val ≤ 2*p i ∧ 2*p i < 10^(i.val+1)) ∧ concat p = x
  have large : 8*t*(2*t*10^((t+4)/5)) < B.card := by
    rw [show 8*t*(2*t*10^((t+4)/5)) = 4*(4*t^2*10^((t+4)/5)) by ring]
    exact (Nat.mul_lt_mul_of_pos_left (size n hn2) (by decide : 0 < 4)).trans_le (stock n 0)
  by_contra no
  have few : (B.filter IsPrimePow).card ≤ 2*t*10^((t+4)/5) := by
    apply rare
    · intro x hx
      obtain ⟨lt,r,_⟩ := mem_filter.mp hx
      exact ⟨mem_range.mp lt,r⟩
    · intro x hx h
      obtain ⟨_,_,p,g,rfl⟩ := mem_filter.mp hx
      exact no (lift_blocks p g h)
  exact (not_le.mpr large) ((density n hn2).trans (Nat.mul_le_mul_left (8*t) few))

end OMA.R_oeis_a215647_R1

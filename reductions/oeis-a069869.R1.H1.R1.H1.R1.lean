import OMAReductions.R_oeis_a069869_R1_H1_R1

-- The split uses the adjustable decimal blocks of the parent reduction by
-- @nixhound. Powers of two fix their sizes. The finite proofs cover the
-- composite inputs below 16384 with 23 certified prime strings.

namespace OMA.R_oeis_a069869_R1_H1_R1_H1_R1
open OMA.S_oeis_a069869

private theorem complete_cons (b : List ℕ × ℕ) (bs : List (List ℕ × ℕ))
    (head : b.2 ≤ (bs.map Prod.snd).sum + 1)
    (tail : ∀ u c v, bs=u ++ c::v → c.2 ≤ (v.map Prod.snd).sum + 1) :
    ∀ u c v, b::bs=u ++ c::v → c.2 ≤ (v.map Prod.snd).sum + 1 := by
  intro u c v h
  cases u with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact head
  | cons x u =>
    exact tail u c v (List.cons.inj h).2

private theorem from_index (bs : List (List ℕ × ℕ))
    (indexed : ∀ i : Fin bs.length, bs[i].2 ≤ ((bs.drop (i.val+1)).map Prod.snd).sum+1) :
    ∀ u b v, bs=u ++ b :: v → b.2 ≤ (v.map Prod.snd).sum+1 := by
  rintro u b v rfl
  have h := indexed ⟨u.length,by simp⟩
  simpa using h

private theorem fixed_prefix (k : ℕ) :
    let blocks := (List.range k).reverse.map (fun i => (([] : List ℕ),2^i))
    let pref := (List.range k).reverse.flatMap (fun i => [2^i,1])
    (blocks.map Prod.snd).sum+1=2^k ∧ pref.sum+1=2^k+k ∧
    (∀ x∈pref,0<x) ∧
    (∀ u b v, blocks=u ++ b::v → b.2 ≤ (v.map Prod.snd).sum+1) ∧
    blocks.flatMap (fun b => b.1 ++ [b.2,1])=pref := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨sw,sp,pos,full,flat⟩ := ih
    simp only [List.range_succ,List.reverse_append,List.reverse_singleton,
      List.map_cons,List.flatMap_cons,List.nil_append,List.cons_append,List.sum_cons]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | h
      · positivity
      · decide
      · exact pos _ h
    · exact complete_cons _ _ (by simpa using sw.ge) full
    · rw [flat]

private theorem mod_nine (ls : List ℕ) : concat10 ls % 9 = ls.sum % 9 := by
  induction ls with
  | nil => rfl
  | cons a t ih =>
    rw [OMA.R_oeis_a069869_R1.concat_cons,List.sum_cons]
    have tens (j : ℕ) : 10^j%9=1 := by rw [Nat.pow_mod]; simp
    rw [Nat.add_mod,Nat.mul_mod,tens,one_mul,ih,Nat.add_mod a t.sum,Nat.mod_mod]
    omega

private theorem small_window (bs : List (List ℕ × ℕ)) (tail : List ℕ) (p a b n : ℕ)
    (cert : let ls := bs.flatMap (fun t => t.1 ++ [t.2,1]) ++ tail
            let w := (bs.map Prod.snd).sum
            (∀ x∈ls, 0<x) ∧ concat10 ls=p ∧ 0<w ∧ ls.sum=a ∧ ls.sum+9*w=b ∧
            ∀ i : Fin bs.length, bs[i].2 ≤ ((bs.drop (i.val+1)).map Prod.snd).sum+1)
    (prime : p.Prime) (interval : a≤n ∧ n≤b ∧ n%9=a%9) : ∃ (blocks : List (List ℕ × ℕ)) (tail : List ℕ),
    let parts := blocks.flatMap (fun b => b.1 ++ [b.2,1]) ++ tail
    let total := (blocks.map Prod.snd).sum
    (∀ x ∈ parts, 0 < x) ∧ (concat10 parts).Prime ∧ 0 < total ∧
    parts.sum ≤ n ∧ n ≤ parts.sum+9*total ∧ n%9=parts.sum%9 ∧
    ∀ u b v, blocks=u ++ b::v → b.2 ≤ (v.map Prod.snd).sum+1 := by
  obtain ⟨pos,eq,wp,lo,hi,complete⟩ := cert
  refine ⟨bs,tail,pos,eq.symm ▸ prime,wp,?_,?_,?_,from_index bs complete⟩ <;> omega

private theorem scale_window (k n : ℕ) (tail : List ℕ) (hk : 2≤k)
    (span : 4*2^k≤n ∧ n<8*2^k) (valid : ∀ x∈tail, 0<x) (budget : tail.sum≤2^k)
    (prime : (concat10 ((List.range k).reverse.flatMap (fun i => [2^i,1]) ++ tail)).Prime)
    (residue : concat10 ((List.range k).reverse.flatMap (fun i => [2^i,1]) ++ tail) %9=n%9) :
    ∃ (blocks : List (List ℕ × ℕ)) (tail : List ℕ),
    let parts := blocks.flatMap (fun b => b.1 ++ [b.2,1]) ++ tail
    let total := (blocks.map Prod.snd).sum
    (∀ x ∈ parts, 0 < x) ∧ (concat10 parts).Prime ∧ 0 < total ∧
    parts.sum ≤ n ∧ n ≤ parts.sum+9*total ∧ n%9=parts.sum%9 ∧
    ∀ u b v, blocks=u ++ b::v → b.2 ≤ (v.map Prod.snd).sum+1 := by
  let bs := (List.range k).reverse.map (fun i => (([] : List ℕ),2^i))
  let pref := (List.range k).reverse.flatMap (fun i => [2^i,1])
  obtain ⟨weight,base,pos,complete,flat⟩ := fixed_prefix k
  change (bs.map Prod.snd).sum+1=2^k at weight
  change pref.sum+1=2^k+k at base
  change bs.flatMap (fun b => b.1 ++ [b.2,1])=pref at flat
  have kbound : k < 2^k := k.lt_two_pow_self
  have pbound : 4 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
  refine ⟨bs,tail,?_⟩
  dsimp only
  rw [flat]
  refine ⟨?_,prime,by omega,?_,?_,?_,complete⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact pos _ h
    · exact valid _ h
  · rw [List.sum_append_nat]; omega
  · rw [List.sum_append_nat]; omega
  · exact residue.symm.trans (mod_nine _)

private theorem select_scale (n : ℕ) (hn : 512≤n) :
    ∃ k : ℕ, 7≤k ∧ 4*2^k≤n ∧ n<8*2^k := by
  have large : 9≤Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  let k := Nat.log 2 n - 2
  have e : Nat.log 2 n=k+2 := by dsimp [k]; omega
  have lo := Nat.pow_log_le_self 2 (show n≠0 by omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  rw [e,pow_add] at lo
  rw [e,show (k+2).succ=k+3 by omega,pow_add] at hi
  refine ⟨k,by omega,?_,?_⟩ <;> omega

-- Each row certifies its prime by Lucas's criterion. The modular power equalities
-- are checked by repeated squaring in ZMod p.
private theorem lucas_row (p a : ℕ) (fs qs : List ℕ) (factor : fs.prod=p-1)
    (all : ∀ q∈fs, q∈qs) (primes : ∀ q∈qs, q.Prime) (full : (a:ZMod p)^(p-1)=1)
    (proper : ∀ q∈qs, (a:ZMod p)^((p-1)/q)≠1) : p.Prime := by
  apply lucas_primality p (a:ZMod p) full
  intro q hq hd
  apply proper q
  apply all q
  apply mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
  · exact fun z hz => Nat.prime_iff.mp (primes z (all z hz))
  · rwa [factor]

set_option maxRecDepth 4096 in
private theorem prime_21499 : Nat.Prime 21499 := by
  refine lucas_row _ 3 [2, 3, 3583] [2, 3, 3583] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_25657 : Nat.Prime 25657 := by
  refine lucas_row _ 5 [2, 2, 2, 3, 1069] [2, 3, 1069] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_35999 : Nat.Prime 35999 := by
  refine lucas_row _ 13 [2, 41, 439] [2, 41, 439] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_39371 : Nat.Prime 39371 := by
  refine lucas_row _ 2 [2, 5, 31, 127] [2, 5, 31, 127] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_45329 : Nat.Prime 45329 := by
  refine lucas_row _ 3 [2, 2, 2, 2, 2833] [2, 2833] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_50683 : Nat.Prime 50683 := by
  refine lucas_row _ 2 [2, 3, 8447] [2, 3, 8447] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_53653 : Nat.Prime 53653 := by
  refine lucas_row _ 2 [2, 2, 3, 17, 263] [2, 3, 17, 263] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_68737 : Nat.Prime 68737 := by
  refine lucas_row _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 179] [2, 3, 179] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_78367 : Nat.Prime 78367 := by
  refine lucas_row _ 5 [2, 3, 37, 353] [2, 3, 37, 353] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_84163 : Nat.Prime 84163 := by
  refine lucas_row _ 2 [2, 3, 13, 13, 83] [2, 3, 13, 83] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_92801 : Nat.Prime 92801 := by
  refine lucas_row _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 29] [2, 5, 29] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_99089 : Nat.Prime 99089 := by
  refine lucas_row _ 3 [2, 2, 2, 2, 11, 563] [2, 11, 563] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_105971 : Nat.Prime 105971 := by
  refine lucas_row _ 2 [2, 5, 10597] [2, 5, 10597] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_115399 : Nat.Prime 115399 := by
  refine lucas_row _ 3 [2, 3, 3, 3, 2137] [2, 3, 2137] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_119033 : Nat.Prime 119033 := by
  refine lucas_row _ 3 [2, 2, 2, 14879] [2, 14879] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_137191 : Nat.Prime 137191 := by
  refine lucas_row _ 12 [2, 3, 5, 17, 269] [2, 3, 5, 17, 269] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_157831 : Nat.Prime 157831 := by
  refine lucas_row _ 15 [2, 3, 5, 5261] [2, 3, 5, 5261] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_211943 : Nat.Prime 211943 := by
  refine lucas_row _ 5 [2, 105971] [2, 105971] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · exact prime_105971
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_214091 : Nat.Prime 214091 := by
  refine lucas_row _ 2 [2, 5, 79, 271] [2, 5, 79, 271] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_220529 : Nat.Prime 220529 := by
  refine lucas_row _ 6 [2, 2, 2, 2, 7, 11, 179] [2, 7, 11, 179] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_300331 : Nat.Prime 300331 := by
  refine lucas_row _ 3 [2, 3, 3, 5, 47, 71] [2, 3, 5, 47, 71] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_303007 : Nat.Prime 303007 := by
  refine lucas_row _ 3 [2, 3, 11, 4591] [2, 3, 11, 4591] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_303013 : Nat.Prime 303013 := by
  refine lucas_row _ 2 [2, 2, 3, 3, 19, 443] [2, 3, 19, 443] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_377633 : Nat.Prime 377633 := by
  refine lucas_row _ 3 [2, 2, 2, 2, 2, 11801] [2, 11801] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_430979 : Nat.Prime 430979 := by
  refine lucas_row _ 2 [2, 229, 941] [2, 229, 941] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_435577 : Nat.Prime 435577 := by
  refine lucas_row _ 5 [2, 2, 2, 3, 18149] [2, 3, 18149] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_731729 : Nat.Prime 731729 := by
  refine lucas_row _ 3 [2, 2, 2, 2, 19, 29, 83] [2, 19, 29, 83] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_879713 : Nat.Prime 879713 := by
  refine lucas_row _ 3 [2, 2, 2, 2, 2, 37, 743] [2, 37, 743] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1073983 : Nat.Prime 1073983 := by
  refine lucas_row _ 3 [2, 3, 7, 7, 13, 281] [2, 3, 7, 13, 281] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1185997 : Nat.Prime 1185997 := by
  refine lucas_row _ 5 [2, 2, 3, 7, 7, 2017] [2, 3, 7, 2017] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1237349 : Nat.Prime 1237349 := by
  refine lucas_row _ 2 [2, 2, 7, 7, 59, 107] [2, 7, 59, 107] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1463459 : Nat.Prime 1463459 := by
  refine lucas_row _ 2 [2, 731729] [2, 731729] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · exact prime_731729
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1653583 : Nat.Prime 1653583 := by
  refine lucas_row _ 6 [2, 3, 7, 39371] [2, 3, 7, 39371] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_39371
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1759427 : Nat.Prime 1759427 := by
  refine lucas_row _ 2 [2, 879713] [2, 879713] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · exact prime_879713
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1849357 : Nat.Prime 1849357 := by
  refine lucas_row _ 2 [2, 2, 3, 3, 47, 1093] [2, 3, 47, 1093] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1854491 : Nat.Prime 1854491 := by
  refine lucas_row _ 2 [2, 5, 11, 23, 733] [2, 5, 11, 23, 733] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_3765383 : Nat.Prime 3765383 := by
  refine lucas_row _ 5 [2, 19, 99089] [2, 19, 99089] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_99089
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_3889777 : Nat.Prime 3889777 := by
  refine lucas_row _ 5 [2, 2, 2, 2, 3, 11, 53, 139] [2, 3, 11, 53, 139] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_4904351 : Nat.Prime 4904351 := by
  refine lucas_row _ 11 [2, 5, 5, 11, 37, 241] [2, 5, 11, 37, 241] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_6761311 : Nat.Prime 6761311 := by
  refine lucas_row _ 3 [2, 3, 5, 23, 41, 239] [2, 3, 5, 23, 41, 239] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_9898793 : Nat.Prime 9898793 := by
  refine lucas_row _ 3 [2, 2, 2, 1237349] [2, 1237349] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · exact prime_1237349
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_12613903 : Nat.Prime 12613903 := by
  refine lucas_row _ 6 [2, 3, 7, 300331] [2, 3, 7, 300331] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_300331
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_22592299 : Nat.Prime 22592299 := by
  refine lucas_row _ 3 [2, 3, 3765383] [2, 3, 3765383] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_3765383
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_24631979 : Nat.Prime 24631979 := by
  refine lucas_row _ 2 [2, 7, 1759427] [2, 7, 1759427] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1759427
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_42948629 : Nat.Prime 42948629 := by
  refine lucas_row _ 2 [2, 2, 151, 211, 337] [2, 151, 211, 337] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_57995083 : Nat.Prime 57995083 := by
  refine lucas_row _ 2 [2, 3, 3, 3, 1073983] [2, 3, 1073983] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1073983
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_67477807 : Nat.Prime 67477807 := by
  refine lucas_row _ 3 [2, 3, 3, 3, 11, 47, 2417] [2, 3, 11, 47, 2417] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_97445287 : Nat.Prime 97445287 := by
  refine lucas_row _ 6 [2, 3, 3, 211, 25657] [2, 3, 211, 25657] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_25657
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_118294123 : Nat.Prime 118294123 := by
  refine lucas_row _ 5 [2, 3, 389, 50683] [2, 3, 389, 50683] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_50683
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_141211141 : Nat.Prime 141211141 := by
  refine lucas_row _ 6 [2, 2, 3, 5, 7, 7, 43, 1117] [2, 3, 5, 7, 43, 1117] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_204836789 : Nat.Prime 204836789 := by
  refine lucas_row _ 2 [2, 2, 13, 13, 303013] [2, 13, 303013] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_303013
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_343589033 : Nat.Prime 343589033 := by
  refine lucas_row _ 3 [2, 2, 2, 42948629] [2, 42948629] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · exact prime_42948629
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_368056067 : Nat.Prime 368056067 := by
  refine lucas_row _ 2 [2, 7, 61, 430979] [2, 7, 61, 430979] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_430979
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_381412111 : Nat.Prime 381412111 := by
  refine lucas_row _ 12 [2, 3, 5, 137, 92801] [2, 3, 5, 137, 92801] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_92801
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_626360453 : Nat.Prime 626360453 := by
  refine lucas_row _ 2 [2, 2, 107, 1463459] [2, 107, 1463459] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1463459
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_687178067 : Nat.Prime 687178067 := by
  refine lucas_row _ 2 [2, 343589033] [2, 343589033] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num1
    · exact prime_343589033
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_843571489 : Nat.Prime 843571489 := by
  refine lucas_row _ 17 [2, 2, 2, 2, 2, 3, 29, 303007] [2, 3, 29, 303007] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_303007
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1267233719 : Nat.Prime 1267233719 := by
  refine lucas_row _ 11 [2, 73, 1867, 4649] [2, 73, 1867, 4649] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1469291687 : Nat.Prime 1469291687 := by
  refine lucas_row _ 5 [2, 31, 107, 241, 919] [2, 31, 107, 241, 919] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_2232635597 : Nat.Prime 2232635597 := by
  refine lucas_row _ 2 [2, 2, 2531, 220529] [2, 2531, 220529] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_220529
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_2814121117 : Nat.Prime 2814121117 := by
  refine lucas_row _ 5 [2, 2, 3, 3, 3, 3, 23, 377633] [2, 3, 23, 377633] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_377633
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_12135920219 : Nat.Prime 12135920219 := by
  refine lucas_row _ 2 [2, 613, 9898793] [2, 613, 9898793] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_9898793
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_20570083619 : Nat.Prime 20570083619 := by
  refine lucas_row _ 2 [2, 7, 1469291687] [2, 7, 1469291687] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1469291687
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_32192052001 : Nat.Prime 32192052001 := by
  refine lucas_row _ 17 [2, 2, 2, 2, 2, 3, 5, 5, 5, 41, 59, 1109] [2, 3, 5, 41, 59, 1109] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_72512223307 : Nat.Prime 72512223307 := by
  refine lucas_row _ 2 [2, 3, 59, 204836789] [2, 3, 59, 204836789] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_204836789
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_117978772361 : Nat.Prime 117978772361 := by
  refine lucas_row _ 3 [2, 2, 2, 5, 21499, 137191] [2, 5, 21499, 137191] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_21499
    · exact prime_137191
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_170061050441 : Nat.Prime 170061050441 := by
  refine lucas_row _ 3 [2, 2, 2, 5, 1093, 3889777] [2, 5, 1093, 3889777] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_3889777
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_526266288407 : Nat.Prime 526266288407 := by
  refine lucas_row _ 5 [2, 53653, 4904351] [2, 53653, 4904351] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · exact prime_53653
    · exact prime_4904351
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_726001421009 : Nat.Prime 726001421009 := by
  refine lucas_row _ 3 [2, 2, 2, 2, 211943, 214091] [2, 211943, 214091] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · exact prime_211943
    · exact prime_214091
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1337248518383 : Nat.Prime 1337248518383 := by
  refine lucas_row _ 7 [2, 7, 139, 687178067] [2, 7, 139, 687178067] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_687178067
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_2737195179611 : Nat.Prime 2737195179611 := by
  refine lucas_row _ 2 [2, 5, 19, 23, 626360453] [2, 5, 19, 23, 626360453] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_626360453
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_4182589145389 : Nat.Prime 4182589145389 := by
  refine lucas_row _ 2 [2, 2, 3, 947, 368056067] [2, 3, 947, 368056067] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_368056067
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_11560587121267 : Nat.Prime 11560587121267 := by
  refine lucas_row _ 2 [2, 3, 863, 2232635597] [2, 3, 863, 2232635597] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_2232635597
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_12630390921769 : Nat.Prime 12630390921769 := by
  refine lucas_row _ 7 [2, 2, 2, 3, 526266288407] [2, 3, 526266288407] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_526266288407
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_18349469640571 : Nat.Prime 18349469640571 := by
  refine lucas_row _ 3 [2, 3, 5, 19, 32192052001] [2, 3, 5, 19, 32192052001] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_32192052001
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_30545979225317 : Nat.Prime 30545979225317 := by
  refine lucas_row _ 2 [2, 2, 78367, 97445287] [2, 78367, 97445287] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · exact prime_78367
    · exact prime_97445287
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_54743903592221 : Nat.Prime 54743903592221 := by
  refine lucas_row _ 3 [2, 2, 5, 2737195179611] [2, 5, 2737195179611] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_2737195179611
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_127373490613219 : Nat.Prime 127373490613219 := by
  refine lucas_row _ 2 [2, 3, 167, 68737, 1849357] [2, 3, 167, 68737, 1849357] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_68737
    · exact prime_1849357
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_431447728676651 : Nat.Prime 431447728676651 := by
  refine lucas_row _ 2 [2, 5, 5, 7, 17, 72512223307] [2, 5, 7, 17, 72512223307] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_72512223307
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_442108518461371 : Nat.Prime 442108518461371 := by
  refine lucas_row _ 2 [2, 3, 3, 5, 43, 1693, 67477807] [2, 3, 5, 43, 1693, 67477807] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_67477807
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1160747210562047 : Nat.Prime 1160747210562047 := by
  refine lucas_row _ 5 [2, 19, 30545979225317] [2, 19, 30545979225317] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_30545979225317
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1321161814121113 : Nat.Prime 1321161814121113 := by
  refine lucas_row _ 5 [2, 2, 2, 3, 3, 18349469640571] [2, 3, 18349469640571] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_18349469640571
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1391099392607381 : Nat.Prime 1391099392607381 := by
  refine lucas_row _ 2 [2, 2, 5, 409, 170061050441] [2, 5, 409, 170061050441] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_170061050441
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_3211618141211143 : Nat.Prime 3211618141211143 := by
  refine lucas_row _ 3 [2, 3, 13, 349, 117978772361] [2, 3, 13, 349, 117978772361] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_117978772361
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_9321161814121111 : Nat.Prime 9321161814121111 := by
  refine lucas_row _ 13 [2, 3, 5, 12613903, 24631979] [2, 3, 5, 12613903, 24631979] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_12613903
    · exact prime_24631979
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_23974518347221231 : Nat.Prime 23974518347221231 := by
  refine lucas_row _ 3 [2, 3, 3, 5, 59, 127, 613, 57995083] [2, 3, 5, 59, 127, 613, 57995083] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_57995083
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_310702981260245131 : Nat.Prime 310702981260245131 := by
  refine lucas_row _ 2 [2, 3, 3, 5, 67, 435577, 118294123] [2, 3, 5, 67, 435577, 118294123] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_435577
    · exact prime_118294123
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_938038643112793597 : Nat.Prime 938038643112793597 := by
  refine lucas_row _ 2 [2, 2, 3, 11, 73, 115399, 843571489] [2, 3, 11, 73, 115399, 843571489] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_115399
    · exact prime_843571489
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1339882390544942597 : Nat.Prime 1339882390544942597 := by
  refine lucas_row _ 2 [2, 2, 11, 2411, 12630390921769] [2, 11, 2411, 12630390921769] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_12630390921769
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_2157706651249910791 : Nat.Prime 2157706651249910791 := by
  refine lucas_row _ 3 [2, 3, 3, 5, 23974518347221231] [2, 3, 5, 23974518347221231] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_23974518347221231
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_2604114121647426781 : Nat.Prime 2604114121647426781 := by
  refine lucas_row _ 2 [2, 2, 3, 5, 7, 31, 157831, 1267233719] [2, 3, 5, 7, 31, 157831, 1267233719] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_157831
    · exact prime_1267233719
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_3562895343411783959 : Nat.Prime 3562895343411783959 := by
  refine lucas_row _ 13 [2, 4129, 431447728676651] [2, 4129, 431447728676651] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_431447728676651
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_27696507366535860277 : Nat.Prime 27696507366535860277 := by
  refine lucas_row _ 2 [2, 2, 3, 3, 3, 587, 35999, 12135920219] [2, 3, 587, 35999, 12135920219] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_35999
    · exact prime_12135920219
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_64132116181412111179 : Nat.Prime 64132116181412111179 := by
  refine lucas_row _ 2 [2, 3, 23, 22592299, 20570083619] [2, 3, 23, 22592299, 20570083619] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_22592299
    · exact prime_20570083619
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_64132116181412111263 : Nat.Prime 64132116181412111263 := by
  refine lucas_row _ 5 [2, 3, 3, 3562895343411783959] [2, 3, 3562895343411783959] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_3562895343411783959
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_64132116181412111347 : Nat.Prime 64132116181412111347 := by
  refine lucas_row _ 3 [2, 3, 19, 19, 7079, 4182589145389] [2, 3, 19, 7079, 4182589145389] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_4182589145389
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_92872559504479284139 : Nat.Prime 92872559504479284139 := by
  refine lucas_row _ 3 [2, 3, 7, 1653583, 1337248518383] [2, 3, 7, 1653583, 1337248518383] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1653583
    · exact prime_1337248518383
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_723536490894269002381 : Nat.Prime 723536490894269002381 := by
  refine lucas_row _ 10 [2, 2, 3, 3, 3, 5, 1339882390544942597] [2, 3, 5, 1339882390544942597] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1339882390544942597
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_873297449844040556827 : Nat.Prime 873297449844040556827 := by
  refine lucas_row _ 3 [2, 3, 37, 3389, 1160747210562047] [2, 3, 37, 3389, 1160747210562047] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1160747210562047
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_12816413211618141211183 : Nat.Prime 12816413211618141211183 := by
  refine lucas_row _ 6 [2, 3, 23, 92872559504479284139] [2, 3, 23, 92872559504479284139] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_92872559504479284139
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_128164132116181412111239 : Nat.Prime 128164132116181412111239 := by
  refine lucas_row _ 3 [2, 3, 7, 47, 1185997, 54743903592221] [2, 3, 7, 47, 1185997, 54743903592221] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1185997
    · exact prime_54743903592221
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_128164132116181412111503 : Nat.Prime 128164132116181412111503 := by
  refine lucas_row _ 3 [2, 3, 3, 43, 119033, 1391099392607381] [2, 3, 43, 119033, 1391099392607381] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_119033
    · exact prime_1391099392607381
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1140217104206165530772984431 : Nat.Prime 1140217104206165530772984431 := by
  refine lucas_row _ 3 [2, 3, 5, 97, 617, 677, 938038643112793597] [2, 3, 5, 97, 617, 677, 938038643112793597] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_938038643112793597
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_2561128164132116181412111171 : Nat.Prime 2561128164132116181412111171 := by
  refine lucas_row _ 2 [2, 3, 5, 11, 8887, 873297449844040556827] [2, 3, 5, 11, 8887, 873297449844040556827] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_873297449844040556827
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_2561128164132116181412111321 : Nat.Prime 2561128164132116181412111321 := by
  refine lucas_row _ 7 [2, 2, 2, 3, 5, 17, 45329, 27696507366535860277] [2, 3, 5, 17, 45329, 27696507366535860277] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_45329
    · exact prime_27696507366535860277
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_2561128164132116181412111417 : Nat.Prime 2561128164132116181412111417 := by
  refine lucas_row _ 5 [2, 2, 2, 3, 3, 211, 233, 723536490894269002381] [2, 3, 211, 233, 723536490894269002381] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_723536490894269002381
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_9062386848039204646372361159 : Nat.Prime 9062386848039204646372361159 := by
  refine lucas_row _ 7 [2, 7, 7, 726001421009, 127373490613219] [2, 7, 726001421009, 127373490613219] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_726001421009
    · exact prime_127373490613219
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_7829902236705872814465720041377 : Nat.Prime 7829902236705872814465720041377 := by
  refine lucas_row _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 9062386848039204646372361159] [2, 3, 9062386848039204646372361159] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_9062386848039204646372361159
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_51212561128164132116181412111141 : Nat.Prime 51212561128164132116181412111141 := by
  refine lucas_row _ 10 [2, 2, 3, 5, 167, 11560587121267, 442108518461371] [2, 3, 5, 167, 11560587121267, 442108518461371] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_11560587121267
    · exact prime_442108518461371
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_51212561128164132116181412111399 : Nat.Prime 51212561128164132116181412111399 := by
  refine lucas_row _ 3 [2, 3, 3, 7, 84163, 1854491, 2604114121647426781] [2, 3, 7, 84163, 1854491, 2604114121647426781] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_84163
    · exact prime_1854491
    · exact prime_2604114121647426781
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_51212561128164132116181412111603 : Nat.Prime 51212561128164132116181412111603 := by
  refine lucas_row _ 3 [2, 3, 19, 101, 607, 1621, 14549, 310702981260245131] [2, 3, 19, 101, 607, 1621, 14549, 310702981260245131] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_310702981260245131
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_129312021788021232844964164319711 : Nat.Prime 129312021788021232844964164319711 := by
  refine lucas_row _ 11 [2, 5, 11, 1031, 1140217104206165530772984431] [2, 5, 11, 1031, 1140217104206165530772984431] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1140217104206165530772984431
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_102415121256112816413211618141211113 : Nat.Prime 102415121256112816413211618141211113 := by
  refine lucas_row _ 10 [2, 2, 2, 3, 3, 11, 129312021788021232844964164319711] [2, 3, 11, 129312021788021232844964164319711] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_129312021788021232844964164319711
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_102415121256112816413211618141211161 : Nat.Prime 102415121256112816413211618141211161 := by
  refine lucas_row _ 14 [2, 2, 2, 3, 5, 109, 7829902236705872814465720041377] [2, 3, 5, 109, 7829902236705872814465720041377] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_7829902236705872814465720041377
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

set_option maxRecDepth 4096 in
private theorem prime_1024151212561128164132116181412111361 : Nat.Prime 1024151212561128164132116181412111361 := by
  refine lucas_row _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 37, 101, 1223, 6761311, 2157706651249910791] [2, 3, 5, 37, 101, 1223, 6761311, 2157706651249910791] (by decide) (by decide) ?_ ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_6761311
    · exact prime_2157706651249910791
  · simp only [Nat.reduceSub,Nat.cast_ofNat]
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,Nat.reduceDiv,Nat.cast_ofNat] <;> (reduce_mod_char; decide)

private theorem listed_prime : ∀ p ∈ ([211, 811, 141211141, 381412111, 2814121117, 9321161814121111, 3211618141211143, 1321161814121113, 64132116181412111179, 64132116181412111263, 64132116181412111347, 12816413211618141211183, 128164132116181412111239, 128164132116181412111503, 2561128164132116181412111171, 2561128164132116181412111321, 2561128164132116181412111417, 51212561128164132116181412111141, 51212561128164132116181412111399, 51212561128164132116181412111603, 102415121256112816413211618141211113, 102415121256112816413211618141211161, 1024151212561128164132116181412111361] : List ℕ), p.Prime := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact prime_141211141
  · exact prime_381412111
  · exact prime_2814121117
  · exact prime_9321161814121111
  · exact prime_3211618141211143
  · exact prime_1321161814121113
  · exact prime_64132116181412111179
  · exact prime_64132116181412111263
  · exact prime_64132116181412111347
  · exact prime_12816413211618141211183
  · exact prime_128164132116181412111239
  · exact prime_128164132116181412111503
  · exact prime_2561128164132116181412111171
  · exact prime_2561128164132116181412111321
  · exact prime_2561128164132116181412111417
  · exact prime_51212561128164132116181412111141
  · exact prime_51212561128164132116181412111399
  · exact prime_51212561128164132116181412111603
  · exact prime_102415121256112816413211618141211113
  · exact prime_102415121256112816413211618141211161
  · exact prime_1024151212561128164132116181412111361

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem small_cases (n : ℕ) (hn : n<512) (lo : 1<n)
    (comp : ¬ n.Prime) (r : n%3=1) : ∃ (blocks : List (List ℕ × ℕ)) (tail : List ℕ),
    let parts := blocks.flatMap (fun b => b.1 ++ [b.2,1]) ++ tail
    let total := (blocks.map Prod.snd).sum
    (∀ x ∈ parts, 0 < x) ∧ (concat10 parts).Prime ∧ 0 < total ∧
    parts.sum ≤ n ∧ n ≤ parts.sum+9*total ∧ n%9=parts.sum%9 ∧
    ∀ u b v, blocks=u ++ b::v → b.2 ≤ (v.map Prod.snd).sum+1 := by
  have covered : ∀ i : Fin 512, 1 < i.val → ¬ i.val.Prime → i.val%3=1 →
    (4 ≤ i.val ∧ i.val ≤ 13 ∧ i.val%9=4%9) ∨
    (10 ≤ i.val ∧ i.val ≤ 19 ∧ i.val%9=10%9) ∨
    (16 ≤ i.val ∧ i.val ≤ 79 ∧ i.val%9=16%9) ∨
    (22 ≤ i.val ∧ i.val ≤ 157 ∧ i.val%9=22%9) ∨
    (28 ≤ i.val ∧ i.val ≤ 163 ∧ i.val%9=28%9) ∨
    (79 ≤ i.val ∧ i.val ≤ 646 ∧ i.val%9=79%9) ∨
    (76 ≤ i.val ∧ i.val ≤ 643 ∧ i.val%9=76%9) ∨
    (73 ≤ i.val ∧ i.val ≤ 640 ∧ i.val%9=73%9) := by decide +kernel
  rcases covered ⟨n,hn⟩ lo comp r with win | win | win | win | win | win | win | win
  · exact small_window [([2],1)] [] 211 4 13 n (by decide +kernel)
      (listed_prime _ (by decide +kernel)) win
  · exact small_window [([8],1)] [] 811 10 19 n (by decide +kernel)
      (listed_prime _ (by decide +kernel)) win
  · exact small_window [([1],4),([],2),([],1)] [4, 1] 141211141 16 79 n (by decide +kernel)
      (listed_prime _ (by decide +kernel)) win
  · exact small_window [([3],8),([],4),([],2),([],1)] [] 381412111 22 157 n (by decide +kernel)
      (listed_prime _ (by decide +kernel)) win
  · exact small_window [([2],8),([],4),([],2),([],1)] [7] 2814121117 28 163 n (by decide +kernel)
      (listed_prime _ (by decide +kernel)) win
  · exact small_window [([9],32),([],16),([],8),([],4),([],2),([],1)] [1] 9321161814121111 79 646 n (by decide +kernel)
      (listed_prime _ (by decide +kernel)) win
  · exact small_window [([],32),([],16),([],8),([],4),([],2),([],1)] [4, 3] 3211618141211143 76 643 n (by decide +kernel)
      (listed_prime _ (by decide +kernel)) win
  · exact small_window [([1],32),([],16),([],8),([],4),([],2),([],1)] [3] 1321161814121113 73 640 n (by decide +kernel)
      (listed_prime _ (by decide +kernel)) win

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem middle_cases (k : ℕ) (lo : 7≤k) (hi : k<12) (r : ℕ)
    (hr : r∈([1,4,7] : List ℕ)) :
    ∃ tail : List ℕ, (∀ z∈tail,0<z) ∧ tail.sum≤2^k ∧
    (concat10 ((List.range k).reverse.flatMap (fun i => [2^i,1]) ++ tail)).Prime ∧
    concat10 ((List.range k).reverse.flatMap (fun i => [2^i,1]) ++ tail)%9=r := by
  have ks : k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases ks with rfl | rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
  · refine ⟨[2, 6, 3],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 7).reverse.flatMap (fun i => [2^i,1]) ++ [2, 6, 3]) = 64132116181412111263 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[3, 4, 7],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 7).reverse.flatMap (fun i => [2^i,1]) ++ [3, 4, 7]) = 64132116181412111347 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[1, 7, 9],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 7).reverse.flatMap (fun i => [2^i,1]) ++ [1, 7, 9]) = 64132116181412111179 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[50, 3],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 8).reverse.flatMap (fun i => [2^i,1]) ++ [50, 3]) = 128164132116181412111503 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[8, 3],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 8).reverse.flatMap (fun i => [2^i,1]) ++ [8, 3]) = 12816413211618141211183 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[2, 3, 9],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 8).reverse.flatMap (fun i => [2^i,1]) ++ [2, 3, 9]) = 128164132116181412111239 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[4, 1, 7],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 9).reverse.flatMap (fun i => [2^i,1]) ++ [4, 1, 7]) = 2561128164132116181412111417 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[3, 2, 1],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 9).reverse.flatMap (fun i => [2^i,1]) ++ [3, 2, 1]) = 2561128164132116181412111321 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[1, 7, 1],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 9).reverse.flatMap (fun i => [2^i,1]) ++ [1, 7, 1]) = 2561128164132116181412111171 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[3, 9, 9],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 10).reverse.flatMap (fun i => [2^i,1]) ++ [3, 9, 9]) = 51212561128164132116181412111399 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[1, 4, 1],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 10).reverse.flatMap (fun i => [2^i,1]) ++ [1, 4, 1]) = 51212561128164132116181412111141 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[60, 3],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 10).reverse.flatMap (fun i => [2^i,1]) ++ [60, 3]) = 51212561128164132116181412111603 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[1, 3],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 11).reverse.flatMap (fun i => [2^i,1]) ++ [1, 3]) = 102415121256112816413211618141211113 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[6, 1],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 11).reverse.flatMap (fun i => [2^i,1]) ++ [6, 1]) = 102415121256112816413211618141211161 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)
  · refine ⟨[3, 6, 1],by decide,by decide,?_,by decide +kernel⟩
    have value : concat10 ((List.range 11).reverse.flatMap (fun i => [2^i,1]) ++ [3, 6, 1]) = 1024151212561128164132116181412111361 := by decide +kernel
    rw [value]
    exact listed_prime _ (by decide +kernel)

private theorem append_value (pref tail : List ℕ) :
    concat10 (pref++tail) = concat10 pref *
      10^(tail.flatMap (fun x => (Nat.digits 10 x).reverse)).length + concat10 tail := by
  simp only [concat10,List.flatMap_append,List.reverse_append,Nat.ofDigits_append,List.length_reverse]
  ring

/-- In the decimal interval with the specified prefix there are enough primes
in residue r to outnumber suffixes containing b consecutive zeros. -/
def H1 : Prop := ∀ k : ℕ, 12 ≤ k → ∀ r : ℕ, r ∈ ([1,4,7] : List ℕ) →
  let pref := (List.range k).reverse.flatMap (fun i => [2^i,1])
  ∃ L b : ℕ, 0 < b ∧ b ≤ L ∧ min (10^L-1) (9*L*10^(b-1)) ≤ 2^k ∧
    (L-b)*10^(L-b) <
      ((Finset.Ico (10^(L-1)) (10^L)).filter (fun t =>
        (concat10 pref*10^L+t).Prime ∧ (concat10 pref*10^L+t)%9=r)).card

/-- Any set larger than the zero-run union bound contains a decimal word
splittable into positive parts at the given cost. The statement is independent
of primes and of the preceding prefix. -/
def H2 : Prop := ∀ L b : ℕ, 0 < b → b ≤ L → ∀ S : Finset ℕ,
  (∀ t∈S, 10^(L-1) ≤ t ∧ t < 10^L) → (L-b)*10^(L-b) < S.card →
  ∃ t∈S, ∃ tail : List ℕ,
    (∀ x∈tail, 0<x) ∧ tail.sum ≤ min (10^L-1) (9*L*10^(b-1)) ∧
    (tail.flatMap (fun x => (Nat.digits 10 x).reverse)).length=L ∧ concat10 tail=t

theorem main : H1 → H2 → OMA.R_oeis_a069869_R1_H1_R1.H1 := by
  intro primes words n hn comp rem3
  by_cases initial : n<512
  · exact small_cases n initial hn comp rem3
  obtain ⟨k,hk,lo,hi⟩ := select_scale n (by omega)
  have resid : n%9 ∈ ([1,4,7] : List ℕ) := by simp; omega
  by_cases mid : k<12
  · obtain ⟨tail,pos,budget,hp,hr⟩ := middle_cases k hk mid (n%9) resid
    exact scale_window k n tail (by omega) ⟨lo,hi⟩ pos budget hp hr
  let pref := (List.range k).reverse.flatMap (fun i => [2^i,1])
  obtain ⟨L,b,hb,hL,budget,many⟩ := primes k (by omega) (n%9) resid
  let S := (Finset.Ico (10^(L-1)) (10^L)).filter (fun t =>
      (concat10 pref*10^L+t).Prime ∧ (concat10 pref*10^L+t)%9=n%9)
  have interval : ∀ t∈S, 10^(L-1) ≤ t ∧ t<10^L := by
    intro t ht
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
  obtain ⟨t,ht,tail,pos,cost,len,eq⟩ := words L b hb hL S interval many
  have prime := (Finset.mem_filter.mp ht).2
  have concat : concat10 (pref++tail)=concat10 pref*10^L+t := by rw [append_value,len,eq]
  apply scale_window k n tail (by omega) ⟨lo,hi⟩ pos (cost.trans budget)
  · change (concat10 (pref++tail)).Prime
    rw [concat]; exact prime.1
  · change concat10 (pref++tail)%9=n%9
    rw [concat]; exact prime.2

end OMA.R_oeis_a069869_R1_H1_R1_H1_R1

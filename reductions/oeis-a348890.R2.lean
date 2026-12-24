import OMAStatements.S_oeis_a348890

-- Reduction oeis-a348890.R2 of Sun's conjecture for 5w⁴ + x⁴ + y² + z²
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A348890
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352100
-- Source: reductions/oeis-a349945.R2.lean (power residues modulo 16)

/- The finite bit computation checks every admissible n through 1000015.
For every larger input a choice of two quartic terms leaves a sum-of-two-
squares factor times m ≡ 1 mod 4, free of primes 3 mod 4 through 43.
Continue this sieve only to the cube root. Above that bound the remaining
obstruction is exactly two distinct large primes 3 mod 4 times a norm. -/

namespace OMA.R_oeis_a348890_R2
open OMA.S_oeis_a348890 Finset

theorem positive (n : ℕ) :
    0 < a n ↔ ∃ w x y z : ℕ, n = 5*w^4 + x^4 + y^2 + z^2 := by
  unfold a
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨w,x,y,z⟩,h⟩
    exact ⟨w,x,y,z,(mem_filter.mp h).2.2.symm⟩
  · have ordered (w x y z : ℕ) (le : y ≤ z) (eq : n = 5*w^4+x^4+y^2+z^2) :
        ∃ w' x' y' z' : ℕ, w' < (n/5).sqrt.sqrt+1 ∧ x' < n.sqrt.sqrt+1 ∧
          y' < n.sqrt+1 ∧ z' < n.sqrt+1 ∧ y' ≤ z' ∧ 5*w'^4+x'^4+y'^2+z'^2 = n := by
      refine ⟨w,x,y,z,?_,?_,?_,?_,le,eq.symm⟩
      · rw [Nat.lt_succ_iff,Nat.le_sqrt',Nat.le_sqrt',← pow_mul]
        change w^4 ≤ n/5
        omega
      · rw [Nat.lt_succ_iff,Nat.le_sqrt',Nat.le_sqrt',← pow_mul]
        change x^4 ≤ n
        omega
      · rw [Nat.lt_succ_iff,Nat.le_sqrt']; omega
      · rw [Nat.lt_succ_iff,Nat.le_sqrt']; omega
    rintro ⟨w,x,y,z,h⟩
    obtain ⟨i,j,k,l,hi,hj,hk,hl,le,e⟩ :=
      (le_total y z).elim (fun le => ordered w x y z le h) (fun le => ordered w x z y le (by omega))
    exact ⟨(i,j,k,l),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,
      mem_product.mpr ⟨mem_range.mpr hj,mem_product.mpr ⟨mem_range.mpr hk,mem_range.mpr hl⟩⟩⟩,le,e⟩⟩

private theorem fourthMod (x : ℕ) : Nat.ModEq 16 ((x % 4) ^ 4) (x ^ 4) := by
  change (x % 4) ^ 4 % 16 = x ^ 4 % 16
  have split : x = x % 4 + 4 * (x / 4) := by omega
  conv_rhs => rw [split]
  ring_nf
  omega

private theorem squareMod (y : ℕ) : Nat.ModEq 16 ((y % 8) ^ 2) (y ^ 2) := by
  change (y % 8) ^ 2 % 16 = y ^ 2 % 16
  have split : y = y % 8 + 8 * (y / 8) := by omega
  conv_rhs => rw [split]
  ring_nf
  omega



theorem excluded (n : ℕ) (res : n % 16 = 12) : a n = 0 := by
  by_contra! h
  obtain ⟨w,x,y,z,eq⟩ := (positive n).mp (by omega)
  have tab : ∀ (i j : Fin 4) (k l : Fin 8),
      (5*i.val^4+j.val^4+k.val^2+l.val^2) % 16 ≠ 12 := by decide +kernel
  have c := ((((fourthMod w).mul_left 5).add (fourthMod x)).add
    (squareMod y)).add (squareMod z)
  change (5*(w%4)^4+(x%4)^4+(y%8)^2+(z%8)^2) % 16 =
    (5*w^4+x^4+y^2+z^2) % 16 at c
  rw [← eq,res] at c
  exact tab ⟨w%4,by omega⟩ ⟨x%4,by omega⟩ ⟨y%8,by omega⟩ ⟨z%8,by omega⟩ c

private theorem stripe {d k i : ℕ} (hd : 0 < d) (hi : i < k) :
    Nat.testBit ((2^(d*k)-1)/(2^d-1)) (d*i) = true := by
  let w := 2^d - 1
  let F := fun j : ℕ => (2^(d*j)-1)/w
  have ht : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  have hw : 0 < w := by dsimp [w]; omega
  have ht' : 2^d = w+1 := by dsimp [w]; omega
  have step (j : ℕ) (ih : 2^(d*j) = w*F j + 1) : F (j+1) = 2^d * F j + 1 := by
    apply Nat.div_eq_of_eq_mul_right hw
    apply Nat.sub_eq_of_eq_add
    rw [Nat.mul_succ, pow_add, ih, ht']
    ring
  have eq (j : ℕ) : 2^(d*j) = w * F j + 1 := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      rw [step j ih, Nat.mul_succ, pow_add, ih, ht']
      ring
  change (F k).testBit (d*i) = true
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.mul_zero, Nat.testBit_two_pow_mul_add _ ht, if_pos hd]
      decide
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.testBit_two_pow_mul_add _ ht, Nat.mul_succ,
        if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨t,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,hh⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩



private theorem take_shift (m n b : ℕ) (f : ℕ → ℕ)
    (h : ((List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0).testBit n = true) :
    ∃ j t : ℕ, n = f j+t ∧ m.testBit t = true := by
  obtain ⟨j,_,hit⟩ := (bit_union (List.range b) (fun i => m <<< f i) n).mp h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨j,n-f j,by omega,hit.2⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem checked (n : ℕ) (hn : n ≤ 1000015) : a n = 0 ↔ n % 16 = 12 := by
  refine ⟨fun zero => ?_,excluded n⟩
  by_contra bad
  let add := fun (m : ℕ) (f : ℕ → ℕ) (b : ℕ) =>
    (List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0
  let Z := add 1 (fun z => z^2) 1001
  let Y := add Z (fun y => y^2) 1001
  let X := add Y (fun x => x^4) 32
  let W := add X (fun w => 5*w^4) 22
  let block : ℕ := (2^(16*62501)-1)/(2^16-1)
  let row := fun i : ℕ => if i = 12 then 0 else block <<< i
  let want := (List.range 16).foldr (fun i acc => row i ||| acc) 0
  have cert : want &&& W = want := by decide +kernel
  have goal : want.testBit n = true := by
    apply (bit_union (List.range 16) row n).mpr
    refine ⟨n%16,mem_range.mpr (by omega),?_⟩
    change ((if n%16 = 12 then 0 else block <<< (n%16)) : ℕ).testBit n = true
    rw [if_neg bad,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      show n - n%16 = 16*(n/16) by omega]
    exact ⟨by omega,stripe (d:=16) (k:=62501) (by decide) (by omega)⟩
  have hit := congrArg (fun t : ℕ => t.testBit n) cert
  change (want &&& W).testBit n = want.testBit n at hit
  rw [Nat.testBit_and,goal,Bool.true_and] at hit
  obtain ⟨w,r,e₁,h₁⟩ := take_shift X n 22 (fun w => 5*w^4) hit
  obtain ⟨x,s,e₂,h₂⟩ := take_shift Y r 32 (fun x => x^4) h₁
  obtain ⟨y,t,e₃,h₃⟩ := take_shift Z s 1001 (fun y => y^2) h₂
  obtain ⟨z,u,e₄,h₄⟩ := take_shift 1 t 1001 (fun z => z^2) h₃
  change (2^0 : ℕ).testBit u = true at h₄
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h₄
  exact (Nat.ne_of_gt ((positive n).mpr ⟨w,x,y,z,by omega⟩)) zero

-- Each row encodes seven (w,x) pairs in successive ten-bit fields.
-- Their shifts are distinct modulo each of 7, 11, 19, 23, 31 and 43.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem table (a : ℕ) (ha : a < 48) (ok : a%16 ≠ 12) :
    ∃ u v : ℕ → ℕ, (∀ j < 7, let s := 5*(u j)^4+(v j)^4;
                             let r := a+999984-s;
                             s ≤ 900000 ∧ r%3 ≠ 0 ∧ (r%4 = 1 ∨ r%8 = 2 ∨ r%16 = 4)) ∧
      ∀ j < 7, ∀ i < j,
        ((5*(u j)^4+(v j)^4) - (5*(u i)^4+(v i)^4)).Coprime 44854117 := by
  let rows : List ℕ := [
      859188969104003337313,
      892444844837170055168,
      604494537419007229952,
      406087368489102836768,
      892444844837170055168,
      639056325342262231040,
      634503186189893239840,
      243490497155285681153,
      421151136353629539361,
      95189423336598800385,
      446222422418585027584,
      703462370684539274272,
      0,
      892444844837170055168,
      531506950160001336352,
      268746927924917142529,
      413942977813317518369,
      1035546514222802337792,
      555825263314087183392,
      45146511592349796385,
      1035546514222802337792,
      556034680696759975968,
      572333451737922864129,
      711646572326209782817,
      859188969104003337313,
      232172949126974014464,
      517773257111401168896,
      406087368489102836768,
      0,
      1035546514222802337792,
      634503186189893239840,
      243490497155285681153,
      421151136353629539361,
      1111425553352844380224,
      232172949126974014464,
      703462370684539274272,
      1111425553352844380224,
      336768171895251011584,
      531506950160001336352,
      268746927924917142529,
      413942977813317518369,
      372681879800206393344,
      555712776676422190112,
      45146511592349796385,
      0,
      1111425553352844380224,
      572333451737922864129,
      711646572326209782817]
  let u := fun a j : ℕ => (rows[a]! >>> (10*j)) % 32
  let v := fun a j : ℕ => (rows[a]! >>> (10*j+5)) % 32
  let S := fun a j : ℕ => 5*(u a j)^4+(v a j)^4
  let row := fun a : ℕ => (List.range 7).all fun j =>
    (let r := a+999984-S a j
     decide (S a j ≤ 900000 ∧ r%3 ≠ 0 ∧ (r%4 = 1 ∨ r%8 = 2 ∨ r%16 = 4))) &&
      ((List.range j).all fun i => decide ((S a j-S a i).Coprime 44854117))
  have cert : ((List.range 48).all fun a =>
      decide (a%16 ≠ 12 → row a = true)) = true := by decide +kernel
  have g := List.all_eq_true.mp cert a (List.mem_range.mpr ha)
  rw [decide_eq_true_eq] at g
  specialize g ok
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at g
  exact ⟨u a,v a,fun j hj => (g j hj).1, fun j hj => (g j hj).2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sieve43 (n : ℕ) (big : 1000015 < n) (ok : n%16 ≠ 12) :
    ∃ w x r : ℕ, n = 5*w^4+x^4+r ∧ (r%4 = 1 ∨ r%8 = 2 ∨ r%16 = 4) ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p ≤ 43 → ¬ p ∣ r := by
  have ha : (n%48)%16 ≠ 12 := by
    rw [Nat.mod_mod_of_dvd n (show 16 ∣ 48 by decide)]
    exact ok
  obtain ⟨u,v,hu,hpair⟩ := table (n%48) (by omega) ha
  let S := fun j : ℕ => 5*(u j)^4+(v j)^4
  have wheel (j : Fin 7) : S j.val ≤ 900000 ∧ (n-S j.val)%3 ≠ 0 ∧
      ((n-S j.val)%4 = 1 ∨ (n-S j.val)%8 = 2 ∨ (n-S j.val)%16 = 4) := by
    have h := hu j.val j.isLt
    let r := n%48+999984-S j.val
    change S j.val ≤ 900000 ∧ r%3 ≠ 0 ∧ (r%4 = 1 ∨ r%8 = 2 ∨ r%16 = 4) at h
    have eq (d : ℕ) (hd : d ∣ 48) : (n-S j.val)%d = r%d := by
      have e : n-S j.val = r + 48*(n/48-20833) := by dsimp [r]; omega
      rw [← Nat.mod_mod_of_dvd (n-S j.val) hd,e,Nat.add_mul_mod_self_left,
        Nat.mod_mod_of_dvd _ hd]
    rw [eq 3 (by decide),eq 4 (by decide),eq 8 (by decide),eq 16 (by decide)]
    exact h
  let T := (range 44).filter fun q => q.Prime ∧ q%4 = 3 ∧ q ≠ 3
  have size : T.card < 7 := by decide +kernel
  have dvd : ∀ q ∈ T, q ∣ 44854117 := by decide +kernel
  by_contra! fail
  have blocked (j : Fin 7) : ∃ q : ↥T, q.val ∣ n-S j.val := by
    obtain ⟨le,no3,res⟩ := wheel j
    obtain ⟨q,hq,hres,bnd,hdiv⟩ := fail (u j.val) (v j.val) (n-S j.val)
      (show n = S j.val+(n-S j.val) by omega) res
    have ne : q ≠ 3 := by
      rintro rfl
      exact no3 (Nat.mod_eq_zero_of_dvd hdiv)
    exact ⟨⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),hq,hres,ne⟩⟩,hdiv⟩
  choose f hf using blocked
  have clash (i j : Fin 7) (hij : i < j) (he : f i = f j) : False := by
    have di := hf i
    rw [he] at di
    have dd := Nat.dvd_sub di (hf j)
    have bi := (wheel i).1
    have bj := (wheel j).1
    rw [show n-S i.val-(n-S j.val) = S j.val-S i.val by omega] at dd
    have hq := (mem_filter.mp (f j).property).2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨(f j).val,hq,dd,dvd _ (f j).property⟩) (hpair j.val j.isLt i.val hij)
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_coe, Fintype.card_fin] using size)
  exact (lt_or_gt_of_ne hne).elim (fun h => clash i j h he) (fun h => clash j i h he.symm)

private theorem norm_of_clear (m : ℕ)
    (clear : ∀ p : ℕ, p.Prime → p%4 = 3 → ¬ p ∣ m) : ∃ y z : ℕ, m = y^2+z^2 :=
  Nat.eq_sq_add_sq_iff.mpr fun p hp h3 =>
    False.elim (clear p (Nat.prime_of_mem_primeFactors hp) h3 (Nat.dvd_of_mem_primeFactors hp))

private theorem badfactor (l : ℕ) (res : l%4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q%4 = 3 ∧ q ∣ l := by
  by_contra! no
  obtain ⟨a,b,eq⟩ := norm_of_clear l no
  have tab : ∀ i j : Fin 4, (i.val^2+j.val^2)%4 ≠ 3 := by decide
  have e := ((Nat.mod_modEq a 4).pow 2).add ((Nat.mod_modEq b 4).pow 2)
  change ((a%4)^2+(b%4)^2)%4 = (a^2+b^2)%4 at e
  rw [← eq,res] at e
  exact tab ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ e

/-- Remove the least remaining obstructing prime at or below the cube root. -/
def H1 : Prop := ∀ n p : ℕ, 1000015 < n → n%16 ≠ 12 →
  p.Prime → p%4 = 3 → 43 < p → p^3 ≤ n →
  (∃ w x y z m : ℕ, n = 5*w^4+x^4+(y^2+z^2)*m ∧ m%4 = 1 ∧ p ∣ m ∧
    ∀ t : ℕ, t.Prime → t%4 = 3 → t < p → ¬ t ∣ m) →
  ∃ w x y z m : ℕ, n = 5*w^4+x^4+(y^2+z^2)*m ∧ m%4 = 1 ∧
    ∀ t : ℕ, t.Prime → t%4 = 3 → t ≤ p → ¬ t ∣ m

/-- Above the cube root, only a product of two distinct such primes needs treatment. -/
def H2 : Prop := ∀ n p q w x y z : ℕ, 1000015 < n → n%16 ≠ 12 →
  p.Prime → q.Prime → p%4 = 3 → q%4 = 3 → 43 < p → p < q → n < p^3 →
  n = 5*w^4+x^4+(y^2+z^2)*(p*q) →
  ∃ i j k l m : ℕ, n = 5*i^4+j^4+(k^2+l^2)*m ∧ m%4 = 1 ∧
    ∀ t : ℕ, t.Prime → t%4 = 3 → t ≤ p → ¬ t ∣ m

theorem necessary (h : type_of% @OMA.S_oeis_a348890.main) : H1 ∧ H2 := by
  have finish (n p : ℕ) (bad : n%16 ≠ 12) :
      ∃ w x y z m : ℕ, n = 5*w^4+x^4+(y^2+z^2)*m ∧ m%4 = 1 ∧
        ∀ t : ℕ, t.Prime → t%4 = 3 → t ≤ p → ¬ t ∣ m := by
    have nz : a n ≠ 0 := fun zero => bad (h n zero)
    obtain ⟨w,x,y,z,e⟩ := (positive n).mp (by omega)
    exact ⟨w,x,y,z,1,by rw [mul_one]; omega,by decide,fun _ ht _ _ => ht.not_dvd_one⟩
  constructor
  · intro n p _ bad
    intros
    exact finish n p bad
  · intro n p q w x y z _ bad
    intros
    exact finish n p bad

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348890.main := by
  intro step pair n zero
  by_cases small : n ≤ 1000015
  · exact (checked n small).mp zero
  have big : 1000015 < n := by omega
  by_contra bad
  have no (w x y z : ℕ) (e : n = 5*w^4+x^4+(y^2+z^2)) : False :=
    (Nat.ne_of_gt ((positive n).mpr ⟨w,x,y,z,by omega⟩)) zero
  have bound (w x y z m : ℕ) (e : n = 5*w^4+x^4+(y^2+z^2)*m) : m ≤ n := by
    by_cases hz : y^2+z^2 = 0
    · rw [hz,zero_mul] at e
      exact (no w x 0 0 (by simpa using e)).elim
    have le := Nat.mul_le_mul_right m (show 1 ≤ y^2+z^2 by omega)
    rw [one_mul] at le
    omega
  let S := fun b : ℕ => ∃ w x y z m : ℕ, n = 5*w^4+x^4+(y^2+z^2)*m ∧ m%4 = 1 ∧
    ∀ t : ℕ, t.Prime → t%4 = 3 → t ≤ b → ¬ t ∣ m
  have init : S 43 := by
    obtain ⟨w,x,r,he,res,clear⟩ := sieve43 n big bad
    have lift (u v m : ℕ) (eq : r = (u^2+v^2)*m) (hm : m%4 = 1) : S 43 := by
      refine ⟨w,x,u,v,m,by rw [← eq]; exact he,hm,?_⟩
      intro t ht h4 le hd
      apply clear t ht h4 le
      rw [eq]
      exact dvd_mul_of_dvd_right hd _
    rcases res with h|h|h
    · exact lift 1 0 r (by simp) h
    · exact lift 1 1 (r/2) (by norm_num; omega) (by omega)
    · exact lift 2 0 (r/4) (by norm_num; omega) (by omega)
  have climb (b : ℕ) : S (43+b) := by
    induction b with
    | zero => exact init
    | succ b ih =>
      obtain ⟨w,x,y,z,m,he,hm,clear⟩ := ih
      let p := 43+b.succ
      have gt : 43 < p := by dsimp [p]; omega
      have prev (t : ℕ) (ht : t.Prime) (h4 : t%4 = 3) (lt : t < p) : ¬ t ∣ m :=
        clear t ht h4 (by dsimp [p] at lt; omega)
      by_cases hit : p.Prime ∧ p%4 = 3 ∧ p ∣ m
      · obtain ⟨hp,h4,div⟩ := hit
        by_cases lo : p^3 ≤ n
        · exact step n p big bad hp h4 gt lo ⟨w,x,y,z,m,he,hm,div,prev⟩
        have mn := bound w x y z m he
        obtain ⟨l,em⟩ := div
        have res : l%4 = 3 := by
          rw [em,Nat.mul_mod,h4] at hm
          omega
        obtain ⟨q,hq,hq4,u,el⟩ := badfactor l res
        have eqm : m = p*(q*u) := by rw [em,el]
        have pq : p ≤ q := by
          by_contra! lt
          apply prev q hq hq4 lt
          rw [eqm]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        have up : u < p := by
          by_contra! ge
          apply lo
          calc
            p^3 = p*(p*p) := by ring
            _ ≤ p*(q*u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pq ge)
            _ = m := eqm.symm
            _ ≤ n := mn
        have pos : u ≠ 0 := by
          intro h
          simp [eqm,h] at hm
        obtain ⟨a,b,hu⟩ := norm_of_clear u (by
          intro t ht ht4 hd
          apply prev t ht ht4 (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) up)
          rw [eqm]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
        obtain ⟨i,j,hij⟩ := Nat.sq_add_sq_mul (show y^2+z^2 = y^2+z^2 from rfl) hu
        have e : n = 5*w^4+x^4+(i^2+j^2)*(p*q) := by rw [he,eqm,← hij]; ring
        rcases pq.eq_or_lt with same|lt
        · rw [← same] at e
          obtain ⟨c,d,hh⟩ := Nat.sq_add_sq_mul (show i^2+j^2 = i^2+j^2 from rfl)
            (show p*p = p^2+0^2 by ring)
          rw [hh] at e
          exact (no w x c d e).elim
        · exact pair n p q w x i j big bad hp hq h4 hq4 gt lt (by omega) e
      · refine ⟨w,x,y,z,m,he,hm,?_⟩
        intro t ht ht4 le hd
        by_cases eq : t = p
        · subst t
          exact hit ⟨ht,ht4,hd⟩
        exact prev t ht ht4 (by dsimp [p] at *; omega) hd
  obtain ⟨w,x,y,z,m,he,hm,clear⟩ := climb n
  have mn := bound w x y z m he
  obtain ⟨u,v,h⟩ := norm_of_clear m (fun t ht h4 hd =>
    clear t ht h4 (by have := Nat.le_of_dvd (show 0 < m by omega) hd; omega) hd)
  obtain ⟨i,j,e⟩ := Nat.sq_add_sq_mul (show y^2+z^2 = y^2+z^2 from rfl) h
  rw [e] at he
  exact no w x i j he

end OMA.R_oeis_a348890_R2

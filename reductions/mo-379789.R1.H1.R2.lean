import OMAReductions.R_mo_379789_R1

/-! The prime 47 is isolated as a quadratic S-unit equation. The other prime
powers determine a squarefree coefficient D, and the remaining constraint is
that D w² + 1 is supported at 47. The arithmetic filters below are necessary
for every witness. Three lengths follow from known square suffixes. -/

namespace OMA.R_mo_379789_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34ef76d088f0a8f4c3304342cd3b90f25744bc3c/reductions/mo-379789.R1.lean#L59-L117 (via LTS Wiki)
private theorem forced_prime_step {n r d y : ℕ} (p x : Fin n → ℕ) (i : Fin n)
    (hr : r.Prime) (hodd : Odd r) (hd : d ∣ x i)
    (hdiv : r ∣ p i ^ d - 1) (hexact : ¬r^2 ∣ p i ^ d - 1)
    (hsq : (∏ k, (p k ^ x k - 1)) = y^2) :
    r*d ∣ x i ∨ ∃ j : Fin n, j ≠ i ∧ r ∣ p j ^ x j - 1 := by
  classical
  obtain ⟨m, hxm⟩ := hd
  by_cases hm : r ∣ m
  · left
    obtain ⟨t, ht⟩ := hm
    exact ⟨t, by rw [hxm,ht]; ac_rfl⟩
  right
  by_contra! others
  let a := p i ^ d
  let f (k : Fin n) := p k ^ x k - 1
  have ha : 1 < a := by
    by_contra! h
    apply hexact
    change r^2 ∣ a-1
    simp [Nat.sub_eq_zero_of_le h]
  have hn : m ≠ 0 := fun h => hm (h ▸ dvd_zero r)
  have hf : f i = a^m-1 := by simp [f,a,hxm,pow_mul]
  have hrdiv : r ∣ a-1 := hdiv
  have hnot : ¬r ∣ a := by
    intro h
    have h1 := Nat.dvd_sub h hrdiv
    rw [show a-(a-1)=1 by omega] at h1
    exact hr.not_dvd_one h1
  have fi : r ∣ f i := by
    rw [hf]
    exact hrdiv.trans (by simpa using Nat.sub_dvd_pow_sub_pow a 1 m)
  let s := Finset.univ.erase i
  have prod : (∏ k ∈ s, f k) * f i = y^2 :=
    (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)).trans hsq
  have dy : r ∣ y := hr.dvd_of_dvd_pow (prod ▸ dvd_mul_of_dvd_right fi _)
  have d2 : r^2 ∣ (∏ k ∈ s, f k) * f i := prod ▸ pow_dvd_pow_of_dvd dy 2
  have cop : Nat.Coprime r (∏ k ∈ s, f k) :=
    Nat.coprime_prod_right_iff.mpr fun k hk => hr.coprime_iff_not_dvd.mpr
      (others k (Finset.mem_erase.mp hk).1)
  have ht := (cop.pow_left 2).dvd_of_dvd_mul_left d2
  rw [hf] at ht
  let : Fact r.Prime := ⟨hr⟩
  have hlow : a-1 ≠ 0 := by omega
  have hbig : a^m-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow' ha hn)
  have hval := padicValNat.pow_sub_pow hodd ha hrdiv hnot hn
  rw [one_pow,padicValNat.eq_zero_of_not_dvd hm,add_zero] at hval
  apply hexact
  change r^2 ∣ a-1
  exact (padicValNat_dvd_iff_le hlow).mpr (hval ▸ (padicValNat_dvd_iff_le hbig).mp ht)

private theorem order_dvd_exponent {r p e : ℕ} (hp : 0 < p)
    (h : r ∣ p^e-1) : orderOf (p : ZMod r) ∣ e := by
  apply orderOf_dvd_of_pow_eq_one
  have hm := (Nat.modEq_iff_dvd' (Nat.one_le_pow e p hp)).mpr h
  have he := (ZMod.natCast_eq_natCast_iff 1 (p^e) r).mpr hm
  simpa using he.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34ef76d088f0a8f4c3304342cd3b90f25744bc3c/proofs/Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H3.R3.H4.R1.H1.lean#L33-L41 (via LTS Wiki)
private theorem mem_of_dvd_product {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (prime : ∀ q∈fs,q.Prime) (dvd : p∣fs.prod) : p∈fs := by
  induction fs with
  | nil => simp [hp.not_dvd_one] at dvd
  | cons q qs ih =>
    rw [List.prod_cons] at dvd
    rcases hp.dvd_mul.mp dvd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (prime q (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => prime r (by simp [hr])) h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34ef76d088f0a8f4c3304342cd3b90f25744bc3c/reductions/oeis-a144743.R1.H2.R1.lean#L42-L80 (via LTS Wiki)
private theorem pratt (p a fuel : ℕ) (ps : List ℕ) (hp : ∀ q ∈ ps, q.Prime)
    (hprod : p-1 = ps.prod) (hsize : p-1 < 2^fuel) :
    let powMod : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ prev e =>
      if e = 0 then 1 else
        let t := prev (e/2)
        (t*t * (if e%2 = 0 then 1 else a)) % p)
    (Nat.cast (powMod fuel (p-1)) : ZMod p) = 1 →
    ps.all (fun q => decide ((Nat.cast (powMod fuel ((p-1)/q)) : ZMod p) ≠ 1)) = true →
    p.Prime := by
  intro powMod hpow hsmall
  have cast_powMod (k e : ℕ) (h : e < 2^k) : (Nat.cast (powMod k e) : ZMod p) = (a : ZMod p)^e := by
    induction k generalizing e with
    | zero =>
      have : e = 0 := by simpa using h
      subst e
      simp [powMod]
    | succ k ih =>
      by_cases he : e = 0
      · subst e
        simp [powMod]
      have h' : e/2 < 2^k := by rw [pow_succ] at h; omega
      have hh := ih (e/2) h'
      have hdecomp := Nat.mod_add_div e 2
      change (((if e = 0 then 1 else
        (powMod k (e/2) * powMod k (e/2) * (if e%2 = 0 then 1 else a)) % p : ℕ) : ZMod p)) = _
      rw [if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add]
      by_cases hbit : e%2 = 0
      · simp only [if_pos hbit, Nat.cast_one, mul_one]
        congr 1
        omega
      · simp only [if_neg hbit, ← pow_succ]
        congr 1
        omega
  rw [cast_powMod _ _ hsize] at hpow
  apply lucas_primality p a hpow
  intro q hq hd
  rw [hprod] at hd
  have hqsmall := of_decide_eq_true (List.all_eq_true.mp hsmall q (mem_of_dvd_product hq ps hp hd))
  rwa [cast_powMod _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hsize)] at hqsmall


private theorem prime_small_branch : Nat.Prime 48045469 := by
  apply pratt 48045469 6 26 [2,2,3,17,47,5011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  all_goals decide +kernel

private theorem prime_large_branch : Nat.Prime 6630274723 := by
  apply pratt 6630274723 7 33 [2,3,23,48045469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact prime_small_branch
  all_goals decide +kernel

private theorem branch47 {n : ℕ} (hl : 15 ≤ n) (hu : n ≤ 32) (x : Fin n → ℕ) (y : ℕ)
    (hd : 23 ∣ x ⟨14, by omega⟩)
    (hsq : (∏ k : Fin n, (Nat.nth Nat.Prime k.val ^ x k - 1)) = y^2) :
    23 * 6630274723 ∣ x ⟨14, by omega⟩ ∨
      ∃ j : Fin n, j.val ≠ 14 ∧ 48045469 ∣ x j := by
  let i : Fin n := ⟨14, by omega⟩
  let p (k : Fin n) := Nat.nth Nat.Prime k.val
  have pi : p i = 47 := OMA.R_mo_379789_R1.prime_at 14 (by decide)
  have d1 : 6630274723 ∣ p i ^ 23 - 1 := by rw [pi]; decide +kernel
  have d2 : ¬6630274723^2 ∣ p i ^ 23 - 1 := by rw [pi]; decide +kernel
  rcases forced_prime_step p x i prime_large_branch (by decide : Odd 6630274723)
      hd d1 d2 hsq with hi | ⟨j,hj,hjdiv⟩
  · exact Or.inl (by simpa only [Nat.mul_comm 23 6630274723] using hi)
  right
  have hji : j.val ≠ 14 := fun h => hj (Fin.ext h)
  refine ⟨j, hji, ?_⟩
  let bases : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]
  have table : ∀ k : Fin 32, k.val ≠ 14 → 0 < bases[k.val]! ∧ bases[k.val]! < 6630274723 ∧
      bases[k.val]! ^ 138 % 6630274723 ≠ 1 := by decide +kernel
  have qj : p j = bases[j.val]! := OMA.R_mo_379789_R1.prime_at j.val (by omega)
  obtain ⟨hpos,hlt,hrem⟩ := table ⟨j.val,by omega⟩ hji
  change 0 < bases[j.val]! at hpos
  change bases[j.val]! < 6630274723 at hlt
  change bases[j.val]! ^ 138 % 6630274723 ≠ 1 at hrem
  rw [← qj] at hpos hlt hrem
  let : Fact (Nat.Prime 6630274723) := ⟨prime_large_branch⟩
  let a : ZMod 6630274723 := p j
  have ha : a ≠ 0 := by
    change (p j : ZMod 6630274723) ≠ 0
    intro hz
    exact Nat.not_dvd_of_pos_of_lt hpos hlt ((ZMod.natCast_eq_zero_iff (p j) 6630274723).mp hz)
  have hn : ¬a ^ 138 = 1 := by
    intro he
    have hm : p j^138 ≡ 1 [MOD 6630274723] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa [a] using he)
    exact hrem (by simpa only [Nat.ModEq, Nat.one_mod] using hm)
  have hfull : orderOf a ∣ 138 * 48045469 := ZMod.orderOf_dvd_card_sub_one ha
  have hsorder : 48045469 ∣ orderOf a := by
    by_contra h
    have co := (prime_small_branch.coprime_iff_not_dvd.mpr h).symm
    exact hn (orderOf_dvd_iff_pow_eq_one.mp (co.dvd_of_dvd_mul_right hfull))
  exact hsorder.trans (order_dvd_exponent hpos hjdiv)


private theorem prime_83737 : Nat.Prime 83737 := by
  apply pratt 83737 5 17 [2,2,2,3,3,1163]
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  all_goals decide +kernel

private theorem prime_407853641651286197 : Nat.Prime 407853641651286197 := by
  apply pratt 407853641651286197 2 59 [2,2,37,521,7127,8863,83737]
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_83737
  all_goals decide +kernel

private theorem prime_40948079822587250236010333 : Nat.Prime 40948079822587250236010333 := by
  apply pratt 40948079822587250236010333 2 86 [2,2,7,23,31,47,107,407853641651286197]
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_407853641651286197
  all_goals decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem branch47_second {n : ℕ} (hl : 15 ≤ n) (hu : n ≤ 32) (x : Fin n → ℕ) (y : ℕ)
    (hx : ∀ j, 0 < x j) (hd : 23 ∣ x ⟨14, by omega⟩)
    (hsq : (∏ k : Fin n, (Nat.nth Nat.Prime k.val ^ x k - 1)) = y^2) :
    23 * 40948079822587250236010333 ∣ x ⟨14, by omega⟩ ∨
      ∃ j : Fin n, j.val ≠ 14 ∧ 407853641651286197 ∣ x j ∧ 1352850529357316315449 ≤ x j := by
  let i : Fin n := ⟨14, by omega⟩
  let p (k : Fin n) := Nat.nth Nat.Prime k.val
  have pi : p i = 47 := OMA.R_mo_379789_R1.prime_at 14 (by decide)
  have d1 : 40948079822587250236010333 ∣ p i ^ 23 - 1 := by rw [pi]; decide +kernel
  have d2 : ¬40948079822587250236010333^2 ∣ p i ^ 23 - 1 := by rw [pi]; decide +kernel
  rcases forced_prime_step p x i prime_40948079822587250236010333 (by decide : Odd 40948079822587250236010333)
      hd d1 d2 hsq with hi | ⟨j,hj,hjdiv⟩
  · exact Or.inl (by simpa only [Nat.mul_comm 23 40948079822587250236010333] using hi)
  right
  have hji : j.val ≠ 14 := fun h => hj (Fin.ext h)
  refine ⟨j, hji, ?_⟩
  let bases : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

  let powMod (base : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ prev e =>
    if e = 0 then 1 else
      let t := prev (e/2)
      (t*t * (if e%2 = 0 then 1 else base)) % 40948079822587250236010333)
  have cast_powMod (b k e : ℕ) (h : e < 2^k) : (Nat.cast (powMod b k e) : ZMod 40948079822587250236010333) = (b : ZMod 40948079822587250236010333)^e := by
    induction k generalizing e with
    | zero =>
      have : e = 0 := by simpa using h
      subst e
      simp [powMod]
    | succ k ih =>
      by_cases he : e = 0
      · subst e
        simp [powMod]
      have h' : e/2 < 2^k := by rw [pow_succ] at h; omega
      have hh := ih (e/2) h'
      have hdecomp := Nat.mod_add_div e 2
      change (((if e = 0 then 1 else
        (powMod b k (e/2) * powMod b k (e/2) * (if e%2 = 0 then 1 else b)) % 40948079822587250236010333 : ℕ) : ZMod 40948079822587250236010333)) = _
      rw [if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add]
      by_cases hbit : e%2 = 0
      · simp only [if_pos hbit, Nat.cast_one, mul_one]
        congr 1
        omega
      · simp only [if_neg hbit, ← pow_succ]
        congr 1
        omega
  have table : ∀ k : Fin 32, k.val ≠ 14 → 0 < bases[k.val]! ∧ bases[k.val]! < 40948079822587250236010333 ∧
      (Nat.cast (powMod bases[k.val]! 27 100398956) : ZMod 40948079822587250236010333) ≠ 1 := by decide +kernel
  have qj : p j = bases[j.val]! := OMA.R_mo_379789_R1.prime_at j.val (by omega)
  obtain ⟨hpos,hlt,hrem⟩ := table ⟨j.val,by omega⟩ hji
  change 0 < bases[j.val]! at hpos
  change bases[j.val]! < 40948079822587250236010333 at hlt
  change (Nat.cast (powMod bases[j.val]! 27 100398956) : ZMod 40948079822587250236010333) ≠ 1 at hrem
  rw [← qj] at hpos hlt hrem
  let : Fact (Nat.Prime 40948079822587250236010333) := ⟨prime_40948079822587250236010333⟩
  let a : ZMod 40948079822587250236010333 := p j
  have ha : a ≠ 0 := by
    change (p j : ZMod 40948079822587250236010333) ≠ 0
    intro hz
    exact Nat.not_dvd_of_pos_of_lt hpos hlt ((ZMod.natCast_eq_zero_iff (p j) 40948079822587250236010333).mp hz)
  have hn : ¬a ^ 100398956 = 1 := by
    rw [cast_powMod _ _ _ (by decide : 100398956 < 2^27)] at hrem
    exact hrem
  have hfull : orderOf a ∣ 100398956 * 407853641651286197 := ZMod.orderOf_dvd_card_sub_one ha
  have hsorder : 407853641651286197 ∣ orderOf a := by
    by_contra h
    have co := (prime_407853641651286197.coprime_iff_not_dvd.mpr h).symm
    exact hn (orderOf_dvd_iff_pow_eq_one.mp (co.dvd_of_dvd_mul_right hfull))
  have hox := order_dvd_exponent hpos hjdiv
  refine ⟨hsorder.trans hox, ?_⟩
  have hox' : orderOf a ≤ x j := Nat.le_of_dvd (hx j) hox
  refine le_trans ?_ hox'
  obtain ⟨t, ht⟩ := hsorder
  have hscale : 407853641651286197*t ∣ 407853641651286197*100398956 := by
    simpa only [ht, Nat.mul_comm 100398956 407853641651286197] using hfull
  have htdiv : t ∣ 100398956 :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 407853641651286197) hscale
  by_contra! short
  have small : t < 3317 := by rw [ht] at short; omega
  let ms : List ℕ := [644, 868, 1316, 2162, 2461, 2852, 2914, 2996]
  have cover : ∀ b : Fin 34, ∀ z : Fin 100,
      100*b.val + z.val < 3317 → 100*b.val + z.val ∣ 100398956 →
      ∃ k : Fin 8, 100*b.val + z.val ∣ ms[k.val]! := by decide +kernel
  have decomposition : 100*(t/100) + t%100 = t := Nat.div_add_mod t 100
  have representative := cover ⟨t/100,by omega⟩ ⟨t%100,by omega⟩
  change 100*(t/100)+t%100 < 3317 → 100*(t/100)+t%100 ∣ 100398956 →
    ∃ k : Fin 8, 100*(t/100)+t%100 ∣ ms[k.val]! at representative
  rw [decomposition] at representative
  obtain ⟨k,hk⟩ := representative small htdiv
  have fuel : ∀ l : Fin 8, 407853641651286197*ms[l.val]! < 2^80 := by decide +kernel
  have modtab : ∀ z : Fin 32, z.val ≠ 14 → ∀ l : Fin 8,
      (Nat.cast (powMod bases[z.val]! 80 (407853641651286197*ms[l.val]!)) : ZMod 40948079822587250236010333) ≠ 1 := by
    decide +kernel
  have hnot := modtab ⟨j.val,by omega⟩ hji k
  change (Nat.cast (powMod bases[j.val]! 80 (407853641651286197*ms[k.val]!)) : ZMod 40948079822587250236010333) ≠ 1 at hnot
  rw [← qj, cast_powMod _ _ _ (fuel k)] at hnot
  apply hnot
  apply orderOf_dvd_iff_pow_eq_one.mp
  change orderOf a ∣ 407853641651286197 * ms[k.val]!
  rw [ht]
  exact Nat.mul_dvd_mul_left _ hk


/-- Simultaneous divisibility constraints supplied by two independent primes
dividing 47^23-1 exactly once. -/
theorem branch47_simultaneous_bound {n : ℕ} (hl : 15 ≤ n) (hu : n ≤ 32) (x : Fin n → ℕ) (y : ℕ)
    (hx : ∀ j, 0 < x j) (hd : 23 ∣ x ⟨14, by omega⟩)
    (hsq : (∏ k : Fin n, (Nat.nth Nat.Prime k.val ^ x k - 1)) = y^2) :
    (23 * 6630274723 ∣ x ⟨14, by omega⟩ ∨
      ∃ j : Fin n, j.val ≠ 14 ∧ 48045469 ∣ x j) ∧
    (23 * 40948079822587250236010333 ∣ x ⟨14, by omega⟩ ∨
      ∃ j : Fin n, j.val ≠ 14 ∧ 407853641651286197 ∣ x j ∧ 1352850529357316315449 ≤ x j) :=
  ⟨branch47 hl hu x y hd hsq, branch47_second hl hu x y hx hd hsq⟩


private theorem common_kernel {A B y : ℕ} (ha : 0 < A) (hs : A*B = y^2) :
    ∃ D v w : ℕ, Squarefree D ∧ A = D*v^2 ∧ B = D*w^2 := by
  obtain ⟨D,v,hd,hv,hA,hsf⟩ := Nat.sq_mul_squarefree_of_pos ha
  have hvdy : v^2 ∣ y^2 := ⟨D*B, by rw [← hs, ← hA]; ring⟩
  obtain ⟨u,hu⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hvdy
  have h₁ : D*B = u^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hv 2)
    calc v^2 * (D*B) = A*B := by rw [← hA]; ring
         _ = v^2 * u^2 := by rw [hs,hu,mul_pow]
  have hddu : D ∣ u^2 := ⟨B,h₁.symm⟩
  obtain ⟨w,hw⟩ := (hsf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hddu
  refine ⟨D,v,w,hsf,(by rw [← hA]; ring),?_⟩
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [h₁,hw]
  ring

private theorem split47 {n : ℕ} (hl : 15 ≤ n) (x : Fin n → ℕ) :
    (∏ j, (Nat.nth Nat.Prime j.val ^ x j - 1)) =
      (∏ j : {k : Fin n // k.val ≠ 14}, (Nat.nth Nat.Prime j.val.val ^ x j.val - 1)) *
      (47 ^ x ⟨14, by omega⟩ - 1) := by
  classical
  let i : Fin n := ⟨14,by omega⟩
  let f (k : Fin n) := Nat.nth Nat.Prime k.val ^ x k - 1
  have hp : Nat.nth Nat.Prime i.val = 47 := OMA.R_mo_379789_R1.prime_at 14 (by decide)
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)]
  change _ * (Nat.nth Nat.Prime i.val ^ x i - 1) = _
  rw [hp]
  congr 1
  apply Finset.prod_subtype
  intro k
  simp [i,Fin.ext_iff]

private theorem extract47 {m : ℕ} (h : m.primeFactors = {47}) :
    0 < m.factorization 47 ∧ m = 47 ^ m.factorization 47 := by
  have hm : m ≠ 0 := by intro he; simp_all
  have hp : 47 ∈ m.primeFactors := by simp [h]
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p := 47) hm
    (fun hq hd => by simpa [h] using (Nat.mem_primeFactors.mpr ⟨hq,hd,hm⟩))
  have hval : m.factorization 47 = m.primeFactorsList.length := by
    nth_rw 1 [hpow]
    exact Nat.factorization_pow_self (by decide)
  exact ⟨Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp |>.1.factorization_pos_of_dvd hm
    (Nat.mem_primeFactors.mp hp).2.1).ne', hval ▸ hpow⟩

private theorem even_valuation_forces23 {e D w : ℕ}
    (h : 47^e-1 = D*w^2) (hn : ¬ 23 ∣ D) : 23 ∣ e := by
  by_contra hne
  have heq : Nat.ModEq 23 1 (47^e) := by simpa using (show 1 ≡ 47 [MOD 23] by decide).pow e
  have hd : 23 ∣ D*w^2 :=
    h ▸ (Nat.modEq_iff_dvd' (Nat.one_le_pow e 47 (by decide))).mp heq
  have hp : Nat.Prime 23 := by decide
  have hw : 23 ∣ w := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left hn)
  have hd2 : 529 ∣ 47^e-1 := h ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw 2) D
  have eqv := (Nat.modEq_iff_dvd' (Nat.one_le_pow e 47 (by decide))).mpr hd2
  have red := OMA.R_mo_379789_R1.power_period 47 529 23 e (by decide)
  have table : ∀ j : Fin 23, j.val ≠ 0 → ¬ (1 ≡ 47^j.val [MOD 529]) := by decide
  exact table ⟨e%23,Nat.mod_lt _ (by decide)⟩
    (fun hz => hne (Nat.dvd_of_mod_eq_zero hz)) (eqv.trans red)

/-- For each individual length the quadratic S-unit formulation retains all
solutions up to recovering the coefficient and the two separate square roots. -/
theorem norm47_iff {n : ℕ} (hl : 15 ≤ n) (hu : n ≤ 32) :
    (∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k.val ^ x k - 1)) = y ^ 2) ↔ (∃ (a : {k : Fin n // k.val ≠ 14} → ℕ) (D v w : ℕ),
      (∀ j, 0 < a j) ∧ Squarefree D ∧
      (∏ j : {k : Fin n // k.val ≠ 14}, (Nat.nth Nat.Prime j.val.val ^ a j - 1)) = D*v^2 ∧
      (D*w^2 + 1).primeFactors = {47} ∧
      let e := (D*w^2 + 1).factorization 47
      ((23 ∣ D ∧ ∃ j, 11 ∣ a j) ∨
        (23 ∣ e ∧
          (23*6630274723 ∣ e ∨ ∃ j, 48045469 ∣ a j) ∧
          (23*40948079822587250236010333 ∣ e ∨
            ∃ j, 407853641651286197 ∣ a j ∧ 1352850529357316315449 ≤ a j)))) := by
  classical
  let i : Fin n := ⟨14,by omega⟩
  constructor
  · rintro ⟨x,y,hx,hy⟩
    let a (j : {k : Fin n // k.val ≠ 14}) := x j.val
    let A := ∏ j : {k : Fin n // k.val ≠ 14}, (Nat.nth Nat.Prime j.val.val ^ a j-1)
    have pos : 0 < A := Finset.prod_pos (fun j _ =>
      Nat.sub_pos_of_lt (one_lt_pow' (Nat.prime_nth_prime j.val.val).one_lt (hx j.val).ne'))
    have hs : A*(47^x i-1) = y^2 := (split47 hl x).symm.trans hy
    obtain ⟨D,v,w,hsf,hA,hB⟩ := common_kernel pos hs
    have power : D*w^2 + 1 = 47^x i := by
      have hp := Nat.one_le_pow (x i) 47 (by decide)
      omega
    refine ⟨a,D,v,w,(fun j => hx j.val),hsf,hA,?_,?_⟩
    · rw [power,Nat.primeFactors_prime_pow (hx i).ne' (by decide)]
    · dsimp only
      rw [power,Nat.factorization_pow_self (by decide : Nat.Prime 47)]
      by_cases h : 23 ∣ x i
      · right
        obtain ⟨low,high⟩ := branch47_simultaneous_bound hl hu x y hx h hy
        refine ⟨h,?_,?_⟩
        · rcases low with he | ⟨j,hj,hd⟩
          · exact Or.inl he
          · exact Or.inr ⟨⟨j,hj⟩,hd⟩
        · rcases high with he | ⟨j,hj,hd,hlarge⟩
          · exact Or.inl he
          · exact Or.inr ⟨⟨j,hj⟩,hd,hlarge⟩
      · left
        have hd : 23 ∣ D := by
          by_contra hnd
          exact h (even_valuation_forces23 hB hnd)
        obtain ⟨j,hj,hxj⟩ := (OMA.R_mo_379789_R1.forced_exponent hl hu x y hx hy).resolve_left h
        exact ⟨hd,⟨j,hj⟩,hxj⟩
  · rintro ⟨a,D,v,w,ha,_,hA,hprime,_⟩
    let e := (D*w^2+1).factorization 47
    have ⟨he, hpow⟩ := extract47 hprime
    let x (k : Fin n) := if h : k.val ≠ 14 then a ⟨k,h⟩ else e
    have xi : x i = e := by simp [x,i]
    have xj (j : {k : Fin n // k.val ≠ 14}) : x j.val = a j := by simp [x,j.prop]
    refine ⟨x,D*v*w,?_,?_⟩
    · intro k
      by_cases h : k.val ≠ 14
      · exact (xj ⟨k,h⟩) ▸ ha ⟨k,h⟩
      · have hk : k = i := Fin.ext (by simpa [i] using h)
        simpa only [hk,xi] using he
    · rw [split47 hl x]
      simp only [xj]
      rw [hA,show x ⟨14,by omega⟩ = e from xi,show 47^e-1 = D*w^2 by rw [← hpow]; omega]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181204 (uwe-schwarz)
/-- Appending an arbitrary positive-exponent segment with square product
preserves the square-product condition. -/
private theorem append_segment {m t : ℕ}
    (initial : ∃ (x : Fin m → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin m, (Nat.nth Nat.Prime k ^ x k - 1)) = y^2)
    (e : Fin t → ℕ) (z : ℕ) (he : ∀ j, 0 < e j)
    (hz : (∏ j : Fin t, (Nat.nth Nat.Prime (m+j.val) ^ e j - 1)) = z^2) :
    ∃ (w : Fin (m+t) → ℕ) (v : ℕ), (∀ k, 0 < w k) ∧
      (∏ k : Fin (m+t), (Nat.nth Nat.Prime k ^ w k - 1)) = v^2 := by
  obtain ⟨x,y,hx,hy⟩ := initial
  refine ⟨Fin.append x e,y*z,?_,?_⟩
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i; simpa using hx i
    · intro i; simpa using he i
  · rw [Fin.prod_univ_add]
    simpa [Fin.append_left, Fin.append_right, mul_pow] using congrArg₂ (·*·) hy hz


/-- For the first eleven seed lengths solve a quadratic S-unit equation whose
squarefree coefficient comes from the other primes. -/
def H1 : Prop := ∀ n : ℕ, 15 ≤ n → n ≤ 25 →
    ∃ (a : {k : Fin n // k.val ≠ 14} → ℕ) (D v w : ℕ),
      (∀ j, 0 < a j) ∧ Squarefree D ∧
      (∏ j : {k : Fin n // k.val ≠ 14}, (Nat.nth Nat.Prime j.val.val ^ a j - 1)) = D*v^2 ∧
      (D*w^2 + 1).primeFactors = {47} ∧
      let e := (D*w^2 + 1).factorization 47
      ((23 ∣ D ∧ ∃ j, 11 ∣ a j) ∨
        (23 ∣ e ∧
          (23*6630274723 ∣ e ∨ ∃ j, 48045469 ∣ a j) ∧
          (23*40948079822587250236010333 ∣ e ∨
            ∃ j, 407853641651286197 ∣ a j ∧ 1352850529357316315449 ≤ a j)))

/-- Four terminal seed lengths require the same quadratic matching condition. -/
def H2 : Prop := ∀ n : ℕ, n ∈ ([28,29,30,32] : List ℕ) →
    ∃ (a : {k : Fin n // k.val ≠ 14} → ℕ) (D v w : ℕ),
      (∀ j, 0 < a j) ∧ Squarefree D ∧
      (∏ j : {k : Fin n // k.val ≠ 14}, (Nat.nth Nat.Prime j.val.val ^ a j - 1)) = D*v^2 ∧
      (D*w^2 + 1).primeFactors = {47} ∧
      let e := (D*w^2 + 1).factorization 47
      ((23 ∣ D ∧ ∃ j, 11 ∣ a j) ∨
        (23 ∣ e ∧
          (23*6630274723 ∣ e ∨ ∃ j, 48045469 ∣ a j) ∧
          (23*40948079822587250236010333 ∣ e ∨
            ∃ j, 407853641651286197 ∣ a j ∧ 1352850529357316315449 ≤ a j)))

theorem main : H1 → H2 → OMA.R_mo_379789_R1.H1 := by
  intro h1 h2 n lo hi
  have early {m : ℕ} (hl : 15 ≤ m) (hu : m ≤ 25) :=
    (norm47_iff hl (by omega : m ≤ 32)).2 (h1 m hl hu)
  have late {m : ℕ} (hm : m ∈ ([28,29,30,32] : List ℕ)) :
      ∃ (x : Fin m → ℕ) (y : ℕ), (∀ j, 0 < x j) ∧
        (∏ j : Fin m, (Nat.nth Nat.Prime j.val ^ x j - 1)) = y^2 := by
    have bounds := hm
    simp at bounds
    exact (norm47_iff (by omega) (by omega)).2 (h2 m hm)
  have get : ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y^2 := by
    by_cases hle : n ≤ 25
    · exact early lo hle
    by_cases listed : n ∈ ([28,29,30,32] : List ℕ)
    · exact late listed
    simp at listed
    have remaining : n = 26 ∨ n = 27 ∨ n = 31 := by omega
    rcases remaining with rfl | rfl | rfl
    · apply append_segment (m := 25) (t := 1) (early (m:=25) (by decide) (by decide))
          (fun _ => 1) 10 (by decide)
      simp only [fun (j : Fin 1) => OMA.R_mo_379789_R1.prime_at (25+j.val) (by omega)]
      decide
    · apply append_segment (m := 25) (t := 2) (early (m:=25) (by decide) (by decide))
          (fun j => ([2,1] : List ℕ)[j.val]!) 1020 (by decide)
      simp only [fun (j : Fin 2) => OMA.R_mo_379789_R1.prime_at (25+j.val) (by omega)]
      decide
    · apply append_segment (m := 29) (t := 2) (late (m:=29) (by decide))
          (fun j => ([1,2] : List ℕ)[j.val]!) 1344 (by decide)
      simp only [fun (j : Fin 2) => OMA.R_mo_379789_R1.prime_at (29+j.val) (by omega)]
      decide
  obtain ⟨x,y,hx,hy⟩ := get
  exact ⟨x,y,hx,OMA.R_mo_379789_R1.forced_exponent lo hi x y hx hy,hy⟩


/-- Every solution to the parent's finite gap supplies a matching squarefree
coefficient and satisfies both order filters when 23 divides its exponent on 47. -/
theorem converse (h : OMA.R_mo_379789_R1.H1) : H1 ∧ H2 := by
  have supply (n : ℕ) (hl : 15 ≤ n) (hu : n ≤ 32) :=
    (norm47_iff hl hu).1 (by
      obtain ⟨x,y,hx,_,hy⟩ := h n hl hu
      exact ⟨x,y,hx,hy⟩)
  constructor
  · intro n hl hu
    exact supply n hl (by omega)
  · intro n hn
    simp at hn
    exact supply n (by omega) (by omega)

end OMA.R_mo_379789_R1_H1_R2

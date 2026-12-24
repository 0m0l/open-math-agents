import OMAReductions.R_oeis_a231557_R1_H2_R1_H2_R1

-- Credit: @vavo

private theorem factor_mem (ds : List ℕ) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ ds.prod) (hp : ∀ d ∈ ds, Nat.Prime d) : q ∈ ds := by
  induction ds with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp a (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih h fun d hm => hp d (by simp [hm])))

private def power {p : ℕ} (g : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | k+1, e => power g k (e/2) ^ 2 * g ^ (e%2)

private theorem power_eq {p : ℕ} (g : ZMod p) (k e : ℕ) (h : e < 2^k) :
    power g k e = g ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,power]
  | succ k ih =>
    rw [pow_succ] at h
    rw [power, ih _ (by omega), ← pow_mul, ← pow_add]
    congr 1
    omega


private def test (p g k : ℕ) (ds : List ℕ) : Bool :=
  decide (ds.prod = p-1 ∧ p < 2^k ∧ power (g : ZMod p) k (p-1) = 1) &&
    ds.all (fun d => decide (power (g : ZMod p) k ((p-1)/d) ≠ 1))

private theorem certify {p : ℕ} (g k : ℕ) (ds : List ℕ) (h : test p g k ds = true)
    (hp : ∀ d ∈ ds, Nat.Prime d) : p.Prime := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hl,ha⟩,hd⟩ := h
  apply lucas_primality p g
  · rw [← power_eq _ k _ (by omega)]
    exact ha
  intro q hq hdiv
  rw [← power_eq _ k _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  exact hd q (factor_mem ds q hq (he.symm ▸ hdiv) hp)

private theorem prime0 : Nat.Prime 25703 := by
  apply certify 5 15 [2, 71, 181] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime1 : Nat.Prime 39791 := by
  apply certify 11 16 [2, 5, 23, 173] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime2 : Nat.Prime 56105311 := by
  apply certify 3 26 [2, 3, 5, 47, 39791] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime1]
  decide +kernel

private theorem prime3 : Nat.Prime 467245030009 := by
  apply certify 11 39 [2, 2, 2, 3, 347, 56105311] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime2]
  decide +kernel

private theorem prime4 : Nat.Prime 288230376151711849 := by
  apply certify 13 59 [2, 2, 2, 3, 25703, 467245030009] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime0, prime3]
  decide +kernel

private theorem prime5 : Nat.Prime 9233929 := by
  apply certify 7 24 [2, 2, 2, 3, 3, 11, 89, 131] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime6 : Nat.Prime 4398046511269 := by
  apply certify 2 43 [2, 2, 3, 19, 2089, 9233929] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime5]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime7 : Nat.Prime 16603 := by
  apply certify 2 15 [2, 3, 2767] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime8 : Nat.Prime 65761 := by
  apply certify 7 17 [2, 2, 2, 2, 2, 3, 5, 137] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime9 : Nat.Prime 5647 := by
  apply certify 3 13 [2, 3, 941] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime10 : Nat.Prime 7643 := by
  apply certify 2 13 [2, 3821] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime11 : Nat.Prime 15287 := by
  apply certify 5 14 [2, 7643] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime10]
  decide +kernel

private theorem prime12 : Nat.Prime 78361163 := by
  apply certify 2 27 [2, 11, 233, 15287] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime11]
  decide +kernel

private theorem prime13 : Nat.Prime 156722327 := by
  apply certify 5 28 [2, 78361163] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime12]
  decide +kernel

private theorem prime14 : Nat.Prime 24019198012642661 := by
  apply certify 3 55 [2, 2, 5, 23, 59, 5647, 156722327] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime9, prime13]
  decide +kernel

private theorem prime15 : Nat.Prime 288230376151711933 := by
  apply certify 5 59 [2, 2, 3, 24019198012642661] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime14]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime16 : Nat.Prime 8747 := by
  apply certify 2 14 [2, 4373] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime17 : Nat.Prime 262411 := by
  apply certify 7 19 [2, 3, 5, 8747] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime16]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime18 : Nat.Prime 941879 := by
  apply certify 7 20 [2, 7, 7, 7, 1373] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime19 : Nat.Prime 35791403 := by
  apply certify 2 26 [2, 19, 941879] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime18]
  decide +kernel

private theorem prime20 : Nat.Prime 1073742091 := by
  apply certify 2 31 [2, 3, 5, 35791403] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime19]
  decide +kernel

private theorem prime21 : Nat.Prime 16673 := by
  apply certify 3 15 [2, 2, 2, 2, 2, 521] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime22 : Nat.Prime 65837 := by
  apply certify 2 17 [2, 2, 109, 151] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime23 : Nat.Prime 291689 := by
  apply certify 3 19 [2, 2, 2, 19, 19, 101] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime24 : Nat.Prime 2548778483 := by
  apply certify 2 32 [2, 17, 257, 291689] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime23]
  decide +kernel

private theorem prime25 : Nat.Prime 1289681912399 := by
  apply certify 11 41 [2, 11, 23, 2548778483] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime24]
  decide +kernel

private theorem prime26 : Nat.Prime 2579363824799 := by
  apply certify 11 42 [2, 1289681912399] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime25]
  decide +kernel

private theorem prime27 : Nat.Prime 4722366482869645213951 := by
  apply certify 6 73 [2, 3, 5, 5, 17, 43, 59, 283, 2579363824799] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime26]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime28 : Nat.Prime 16703 := by
  apply certify 5 15 [2, 7, 1193] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime29 : Nat.Prime 155581 := by
  apply certify 6 18 [2, 2, 3, 5, 2593] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime30 : Nat.Prime 413141 := by
  apply certify 3 19 [2, 2, 5, 7, 13, 227] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime31 : Nat.Prime 148730761 := by
  apply certify 31 28 [2, 2, 2, 3, 3, 5, 413141] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime30]
  decide +kernel

private theorem prime32 : Nat.Prime 6246691963 := by
  apply certify 7 33 [2, 3, 7, 148730761] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime31]
  decide +kernel

private theorem prime33 : Nat.Prime 264957899748706583 := by
  apply certify 5 58 [2, 11, 17, 19, 47, 127, 6246691963] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime32]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime34 : Nat.Prime 785865130654663725179 := by
  apply certify 2 70 [2, 1483, 264957899748706583] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime33]
  decide +kernel

private theorem prime35 : Nat.Prime 19807040628566084398385987839 := by
  apply certify 3 95 [2, 3, 3, 3, 3, 155581, 785865130654663725179] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime29, prime34]
  decide +kernel

private theorem prime36 : Nat.Prime 65921 := by
  apply certify 3 17 [2, 2, 2, 2, 2, 2, 2, 5, 103] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime37 : Nat.Prime 26849 := by
  apply certify 3 15 [2, 2, 2, 2, 2, 839] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime38 : Nat.Prime 17179869631 := by
  apply certify 13 35 [2, 3, 5, 7, 11, 277, 26849] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime37]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime39 : Nat.Prime 3031319 := by
  apply certify 7 22 [2, 307, 4937] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime40 : Nat.Prime 90939571 := by
  apply certify 2 27 [2, 3, 5, 3031319] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime39]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime41 : Nat.Prime 237069541 := by
  apply certify 13 28 [2, 2, 3, 3, 5, 593, 2221] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime42 : Nat.Prime 884738338673500213619 := by
  apply certify 2 70 [2, 17, 17, 71, 90939571, 237069541] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime40, prime41]
  decide +kernel

private theorem prime43 : Nat.Prime 644089510554308155514633 := by
  apply certify 3 80 [2, 2, 2, 7, 13, 884738338673500213619] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime42]
  decide +kernel

private theorem prime44 : Nat.Prime 1237940039285380274899124627 := by
  apply certify 2 91 [2, 31, 31, 644089510554308155514633] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime43]
  decide +kernel

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 71^2 ∧ Nat.gcd v (Nat.factorial 71) = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl,hu,hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 71 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 71 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hb)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private def big : List ℕ :=
  [16603, 16673, 16703, 65761, 65837, 65921, 262411, 1073742091, 17179869631, 4398046511269, 288230376151711849, 288230376151711933, 4722366482869645213951, 1237940039285380274899124627, 19807040628566084398385987839]

private theorem big_prime : ∀ p ∈ big, Nat.Prime p := by
  simp only [big,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    prime7, prime21, prime28, prime8, prime22, prime36, prime17, prime20, prime38, prime6, prime4, prime15, prime27, prime44, prime35]

private def witnesses : List ℕ :=
  [ 28, 0, 0, 0, 0, 3, 2, 0, 0, 0, 2, 0,
    0, 0, 0, 2, 0, 0, 0, 3, 4, 2, 20, 0,
    0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 6,
    2, 0, 0, 7, 3, 0, 28, 0, 0, 2, 0, 0,
    0, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 0,
    4, 8, 4, 2, 0, 3, 0, 14, 0, 0, 6, 0,
    4, 0, 0, 4, 0, 7, 0, 2, 3, 0, 35, 0,
    2, 6, 0, 0, 2, 0, 2, 0, 0, 46, 0, 3,
    0, 0, 3, 0, 2, 0, 0, 3, 0, 2, 2, 0,
    5, 0, 3, 0, 0, 0, 2, 3, 0, 0, 0, 7,
    2, 2, 0, 0, 3, 3, 4, 0, 0, 0, 5, 3,
    0, 0, 0, 2, 3, 0, 4, 0, 3, 0, 0, 0,
    0, 3, 0, 4, 0, 0, 2, 0, 0, 4, 3, 4,
    0, 0, 0, 16, 2, 0, 0, 0, 0, 44, 3, 0 ]

private def valid (i : ℕ) : Bool :=
  let m := 165+2*i
  let j := witnesses.getD i 0
  let p := m + 2 * (2 * 4 ^ j - (j + 2))
  decide (m.Prime ∨ (m+10).Prime ∨ (2 ≤ j ∧ 2*j+4 < m ∧ (p ∈ big ∨ primeCheck p = true)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 168).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a231557_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi odd h₁ h₂
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 168 ∧ m = 165+2*i :=
    ⟨(m-165)/2,by omega,by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  simp only [valid,decide_eq_true_eq,h₁,h₂,false_or] at h
  exact ⟨_,h.1,h.2.1,h.2.2.elim (big_prime _) sound⟩

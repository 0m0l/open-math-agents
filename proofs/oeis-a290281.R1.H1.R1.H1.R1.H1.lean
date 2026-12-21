import OMAReductions.R_oeis_a290281_R1_H1_R1_H1_R1

-- Credit: @Deldor14
-- Source: https://oeis.org/A290281 (Eldar and Ordowski, 2019)
/- Restrict to five distinct Korselt primes. The ratio comparison adapts the
four-factor argument of @i-kacba in oeis-a290281.R1.H1.R1. The factor-list
unpacking follows the six-factor case in the parent reduction.
The large-factor bounds force 3, 5, c, d, p with c in {17,23,29}, d < 512.
For each remaining d we test the complementary divisor z of m-1, not p.
Since p > d and p ≠ m, we have 2 ≤ z < 15c. The finite check uses only
three Korselt conditions on the candidate (m-1)/z + 1. -/

private def sieveCell (c d z : ℕ) : Bool :=
  let m := 15 * c * d
  let p := (m - 1) / z + 1
  decide (2 ≤ z → z ∣ m - 1 → 4 ∣ m*p-1 → c-1 ∣ m*p-1 → d-1 ∣ m*p-1 →
    m*p ≤ 16*(c-1)*(d-1)*(p-1))

private def checkC (c : ℕ) : Bool :=
  (List.range 512).all fun d =>
    if d % 3 = 2 ∧ d % 2 = 1 ∧ c < d ∧ ¬ 5 ∣ d-1 then
      (List.range (15*c)).all (sieveCell c d)
    else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem verified : checkC 17 = true ∧ checkC 23 = true ∧ checkC 29 = true := by
  decide +kernel


private theorem scale {x y : ℕ} (h : x ≤ y) : (x-1)*y ≤ x*(y-1) := by
  rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one, Nat.mul_comm x y]
  omega

private theorem bound {a b c d p i j k l t : ℕ}
    (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) (hl : l ≤ d) (ht : t ≤ p)
    (pos : 0 < i*j*k*l*t)
    (low : i*j*k*l*t ≤ 2*((i-1)*(j-1)*(k-1)*(l-1)*(t-1))) :
    a*b*c*d*p ≤ 2*((a-1)*(b-1)*(c-1)*(d-1)*(p-1)) := by
  have cmp : (i-1)*(j-1)*(k-1)*(l-1)*(t-1)*(a*b*c*d*p) ≤
      i*j*k*l*t*((a-1)*(b-1)*(c-1)*(d-1)*(p-1)) := by
    convert Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (scale hi) (scale hj))
      (Nat.mul_le_mul (scale hk) (scale hl))) (scale ht) using 1 <;> ring
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 2*((i-1)*(j-1)*(k-1)*(l-1)*(t-1))*(a*b*c*d*p) := Nat.mul_le_mul_right _ low
    _ = 2*((i-1)*(j-1)*(k-1)*(l-1)*(t-1)*(a*b*c*d*p)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 2 cmp).trans_eq (by ring)

private theorem narrow {c d p : ℕ} (cc : c = 17 ∨ c = 23 ∨ c = 29)
    (cd : c < d) (dp : d < p) (ds : d < 512)
    (hd : d.Prime) (hp : p.Prime) (nd3 : ¬ 3 ∣ d-1) (nd5 : ¬ 5 ∣ d-1)
    (h : p-1 ∣ 15*c*d-1) (h4 : 4 ∣ 15*c*d*p-1)
    (hc : c-1 ∣ 15*c*d*p-1) (k : d-1 ∣ 15*c*d*p-1) :
    15*c*d*p ≤ 16*(c-1)*(d-1)*(p-1) := by
  have cpos : 17 ≤ c := by omega
  have d2 := hd.eq_two_or_odd.resolve_left (by omega)
  have d3 : d % 3 = 2 := by
    have nd : ¬ 3 ∣ d := fun hn => by
      have := hd.eq_one_or_self_of_dvd _ hn
      omega
    omega
  have mpos : 1 < 15*c*d :=
    lt_of_lt_of_le (by decide : 1 < 15*17*18)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 15 cpos) (by omega))
  obtain ⟨z, hz⟩ := h
  have zlo : 2 ≤ z := by
    by_contra! hsmall
    interval_cases z
    · simp at hz; omega
    · simp only [mul_one] at hz
      have he : p = 15*c*d := by omega
      have dv : 3 ∣ p := he.symm ▸ dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 15) c) d
      have := hp.eq_one_or_self_of_dvd _ dv
      omega
  have zhi : z < 15*c := by
    by_contra! hm
    have := Nat.mul_le_mul (by omega : d ≤ p-1) hm
    rw [Nat.mul_comm d] at this
    omega
  have test : checkC c = true := by
    rcases cc with rfl | rfl | rfl
    · exact verified.1
    · exact verified.2.1
    · exact verified.2.2
  unfold checkC at test
  have row := List.all_eq_true.mp test d (List.mem_range.mpr ds)
  rw [if_pos ⟨d3,d2,cd,nd5⟩] at row
  have cell := List.all_eq_true.mp row z (List.mem_range.mpr zhi)
  have e : (15*c*d-1) / z + 1 = p := by
    rw [hz, Nat.mul_div_cancel _ (by omega : 0 < z)]
    omega
  unfold sieveCell at cell
  dsimp only at cell
  rw [e, decide_eq_true_eq] at cell
  exact cell zlo ⟨p-1,hz.trans (Nat.mul_comm _ _)⟩ h4 hc k

private theorem ordered {a b c d p : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hp : p.Prime) (ab : a < b) (bc : b < c) (cd : c < d) (dp : d < p)
    (nab : ¬ a ∣ b-1) (nac : ¬ a ∣ c-1) (nad : ¬ a ∣ d-1)
    (nbc : ¬ b ∣ c-1) (nbd : ¬ b ∣ d-1)
    (h : p-1 ∣ a*b*c*d-1) (kb : b-1 ∣ a*b*c*d*p-1)
    (kc : c-1 ∣ a*b*c*d*p-1) (kd : d-1 ∣ a*b*c*d*p-1) :
    a*b*c*d*p ≤ 2*((a-1)*(b-1)*(c-1)*(d-1)*(p-1)) := by
  have a2 := ha.two_le
  have ob := hb.eq_two_or_odd.resolve_left (by omega)
  have oc := hc.eq_two_or_odd.resolve_left (by omega)
  have od := hd.eq_two_or_odd.resolve_left (by omega)
  have op := hp.eq_two_or_odd.resolve_left (by omega)
  by_cases a5 : 5 ≤ a
  · exact bound (i:=5) (j:=7) (k:=9) (l:=11) (t:=13) a5 (by omega) (by omega)
      (by omega) (by omega) (by decide) (by decide)
  have ea : a = 3 := by
    have := ha.eq_two_or_odd
    have ne : a ≠ 2 := by rintro rfl; exact nab (by omega)
    omega
  subst a
  by_cases b11 : 11 ≤ b
  · have c17 : 17 ≤ c := by
      have ne : c ≠ 15 := by rintro rfl; exact (by decide : ¬ Nat.Prime 15) hc
      omega
    exact bound (i:=3) (j:=11) (k:=17) (l:=18) (t:=19) le_rfl b11 c17
      (by omega) (by omega) (by decide) (by decide)
  have eb : b = 5 := by
    have ne : b ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hb
    omega
  subst b
  by_cases c47 : 47 ≤ c
  · exact bound (i:=3) (j:=5) (k:=47) (l:=47) (t:=47) le_rfl le_rfl c47
      (by omega) (by omega) (by decide) (by decide)
  have cc : c = 17 ∨ c = 23 ∨ c = 29 := by
    have tab : ∀ x : Fin 47, 5 < x.val → x.val.Prime → ¬ 3 ∣ x.val-1 →
        ¬ 5 ∣ x.val-1 → x.val = 17 ∨ x.val = 23 ∨ x.val = 29 := by decide
    exact tab ⟨c, by omega⟩ bc hc nac nbc
  by_cases d512 : 512 ≤ d
  · exact bound (i:=3) (j:=5) (k:=17) (l:=512) (t:=512) le_rfl le_rfl (by omega)
      d512 (by omega) (by decide) (by decide)
  have res := narrow cc cd dp (by omega) hd hp nad nbd h kb kc kd
  change 15*c*d*p ≤ 2*(2*4*(c-1)*(d-1)*(p-1))
  exact res.trans_eq (by ring)

theorem OMA.solution : OMA.R_oeis_a290281_R1_H1_R1_H1_R1.H1 := by
  intro m p sf count hp last h K
  have mn := sf.ne_zero
  have nodup := sf.nodup_primeFactorsList
  have len : m.primeFactorsList.length = 4 := by
    rwa [← List.toFinset_card_of_nodup nodup, Nat.toFinset_factors]
  obtain ⟨a,b,c,d,ls⟩ := List.length_eq_four.mp len
  have inside {z : ℕ} (hz : z ∈ [a,b,c,d]) : z ∈ m.primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (ls.symm ▸ hz)
  have pr {z : ℕ} (hz : z ∈ [a,b,c,d]) := Nat.prime_of_mem_primeFactors (inside hz)
  have sorted : m.primeFactorsList.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨(Nat.primeFactorsList_sorted m).pairwise,
      List.nodup_iff_pairwise_ne.mp nodup⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)
  rw [ls] at sorted
  obtain ⟨A,st⟩ := List.pairwise_cons.mp sorted
  obtain ⟨B,st⟩ := List.pairwise_cons.mp st
  obtain ⟨C,_⟩ := List.pairwise_cons.mp st
  have prod : m = a*b*c*d := by simpa [ls,mul_assoc] using (Nat.prod_primeFactorsList mn).symm
  have phi : m.totient = (a-1)*(b-1)*(c-1)*(d-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sf,
      Nat.div_self mn.bot_lt, one_mul, ← Nat.toFinset_factors, List.prod_toFinset _ nodup, ls]
    simp [mul_assoc]
  have dvd {z : ℕ} (hz : z ∈ [a,b,c,d]) : z-1 ∣ m*p-1 :=
    Finset.lcm_dvd_iff.mp K z (inside hz)
  have nd {x y : ℕ} (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) : ¬ x ∣ y-1 := by
    intro hxy
    have h1 := hxy.trans (dvd hy)
    have h2 := dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (inside hx)) p
    have hh := Nat.dvd_sub h2 h1
    rw [Nat.sub_sub_self (Nat.mul_pos (Nat.pos_of_ne_zero mn) hp.pos)] at hh
    exact (pr hx).ne_one (Nat.eq_one_of_dvd_one hh)
  rw [phi, prod, mul_assoc 2]
  apply ordered (pr (by simp)) (pr (by simp)) (pr (by simp)) (pr (by simp)) hp
    (A b (by simp)) (B c (by simp)) (C d (by simp)) (last d (inside (by simp)))
    (nd (by simp) (by simp)) (nd (by simp) (by simp)) (nd (by simp) (by simp))
    (nd (by simp) (by simp)) (nd (by simp) (by simp))
  · rwa [← prod]
  all_goals rw [← prod]; exact dvd (by simp)

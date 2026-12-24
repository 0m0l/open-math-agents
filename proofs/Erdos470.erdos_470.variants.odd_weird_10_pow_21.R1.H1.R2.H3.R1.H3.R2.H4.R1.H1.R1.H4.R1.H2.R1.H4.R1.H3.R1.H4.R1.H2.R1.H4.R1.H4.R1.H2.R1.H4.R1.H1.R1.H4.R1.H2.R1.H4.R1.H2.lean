import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2
-- Wenjie Fang, Searching on the boundary of abundance for odd weird numbers,
-- arXiv:2207.12906. Here a direct divisor-sum argument works for all five
-- primes above 579, without a primitivity assumption. The only positive
-- even excess missed by the base divisor sums is 2, excluded modulo 3.

open Nat Finset ArithmeticFunction

private def Represents (S : Finset ℕ) (x : ℕ) := ∃ T ⊆ S, ∑ d ∈ T, d = x

private lemma Represents.mono {S T : Finset ℕ} {x : ℕ} (h : Represents S x) (sub : S ⊆ T) :
    Represents T x := by
  obtain ⟨U, hU, eq⟩ := h
  exact ⟨U, hU.trans sub, eq⟩

private def Covers (n U : ℕ) := ∀ x, 12 ≤ x → x ≤ U → Represents n.properDivisors x

-- Split x as a + p*b. For x > U, dividing x - 12 gives a small remainder
-- in the covered interval, and the width guarantees a quotient at least 12.
private lemma Covers.mul {n U p : ℕ} (h : Covers n U) (hp : p.Prime)
    (hc : n.Coprime p) (hw : 12*p+11 ≤ U) : Covers (n*p) (U*p) := by
  have sub : n.properDivisors ⊆ (n*p).properDivisors := by
    intro d hd
    obtain ⟨hdn, hdlt⟩ := mem_properDivisors.mp hd
    exact mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdn p,
      hdlt.trans_le (Nat.le_mul_of_pos_right n hp.pos)⟩
  intro x hx hxu
  by_cases hsmall : x ≤ U
  · exact (h x hx hsmall).mono sub
  have hp0 := hp.pos
  have rem := Nat.mod_lt (x-12) hp0
  have hlo : 12 ≤ (x-12)/p := (Nat.le_div_iff_mul_le hp0).mpr (by omega)
  have hhi : (x-12)/p ≤ U := Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
  obtain ⟨A, hA, eqA⟩ := h (12 + (x-12)%p) (by omega) (by omega)
  obtain ⟨B, hB, eqB⟩ := h _ hlo hhi
  have disj : Disjoint A (B.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := mem_image.mp hd'
    exact (hp.coprime_iff_not_dvd.mp hc.symm)
      ((dvd_mul_left p b).trans (mem_properDivisors.mp (hA hd)).1)
  refine ⟨A ∪ B.image (· * p), union_subset (hA.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    obtain ⟨hbn, hblt⟩ := mem_properDivisors.mp (hB hb)
    exact mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hbn (dvd_refl p), Nat.mul_lt_mul_of_pos_right hblt hp0⟩
  · rw [sum_union disj, sum_image, ← sum_mul, eqA, eqB, mul_comm _ p]
    · have := Nat.mod_add_div (x-12) p
      omega
    · intro i _ j _ hij
      exact mul_right_cancel₀ hp.ne_zero hij

private def seed : Finset ℕ := {1,3,5,9,13,15,25}
private def extras : List ℕ :=
  [27,39,45,65,75,81,117,135,195,225,325,351,405,585,675,975,1053,1755,2025,2925,5265,8775]

private lemma seed_sum (x : ℕ) (hx : x ≤ 59)
    (hx' : 12 ≤ x ∨ (4 ≤ x ∧ x % 2 = 0)) : Represents seed x := by
  have checked : ∀ i : Fin 60, 12 ≤ i.val ∨ (4 ≤ i.val ∧ i.val % 2 = 0) →
      ∃ t ∈ seed.powerset, ∑ d ∈ t, d = i.val := by decide +kernel
  obtain ⟨s, hs, he⟩ := checked ⟨x, by omega⟩ hx'
  exact ⟨s, mem_powerset.mp hs, he⟩

private def fits (U : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d + 11 ≤ U) && fits (U+d) ds

private lemma fill (ds : List ℕ) (S : Finset ℕ) (U : ℕ)
    (avail : ∀ x, 12 ≤ x → x ≤ U → Represents S x)
    (hf : fits U ds) (hd : ds.Nodup) (disj : ∀ d ∈ ds, d ∉ S) :
    ∀ x, 12 ≤ x → x ≤ U + ds.sum → Represents (S ∪ ds.toFinset) x := by
  induction ds generalizing S U with
  | nil => simpa using avail
  | cons d ds ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    have grow : ∀ x, 12 ≤ x → x ≤ U+d → Represents (insert d S) x := by
      intro x hx hu
      by_cases h : x ≤ U
      · exact (avail x hx h).mono (subset_insert _ _)
      obtain ⟨s, hs, he⟩ := avail (x-d) (by omega) (by omega)
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [sum_insert (fun hds => disj d List.mem_cons_self (hs hds)), he]
      omega
    have rest : ∀ b ∈ ds, b ∉ insert d S := by
      intro b hb h
      rcases mem_insert.mp h with rfl | h'
      · exact hn hb
      · exact disj b (List.mem_cons_of_mem _ hb) h'
    simpa [add_assoc] using ih (insert d S) (U+d) grow hf.2 hd rest

private lemma seed_subset : seed ∪ extras.toFinset ⊆ properDivisors 26325 := by
  intro d hd
  apply mem_properDivisors.mpr
  exact (show ∀ a ∈ seed ∪ extras.toFinset, a ∣ 26325 ∧ a < 26325 from by decide) d hd

private lemma base : Covers 26325 26177 := by
  intro x h l
  exact (fill extras seed 59 (fun t hi hu => seed_sum t hu (.inl hi))
    (by decide) (by decide) (by decide) x h (by exact l)).mono seed_subset

private lemma sigma_mul {n p : ℕ} (hp : p.Prime) (hc : n.Coprime p) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply p, hp.divisors]
  simp [hp.ne_one.symm, add_comm]

private lemma sigma_base : sigma 1 26325 = 52514 := by
  rw [show (26325 : ℕ) = 3^4 * 5^2 * 13 by decide,
      sigma_mul (by decide : Nat.Prime 13) (by decide : Coprime (3^4 * 5^2) 13),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Coprime (3^4) (5^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  decide

private lemma step_mod {x y p : ℕ} (h : x%3 = 0 ∨ x%3 = y) (hp : p.Prime) (h3 : 3 < p) :
    (x*(p+1))%3 = 0 ∨ (x*(p+1))%3 = (y*2)%3 := by
  have hn : ¬ 3 ∣ p := by
    have hco := (coprime_primes (by decide : Nat.Prime 3) hp).mpr h3.ne
    exact (show Nat.Prime 3 from by decide).coprime_iff_not_dvd.mp hco
  have h' : (p+1)%3 = 0 ∨ (p+1)%3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases h with h | h <;> rcases h' with h' | h' <;> simp [h, h']

private lemma size {p q r s t a b c d e : ℕ} (P : 580 ≤ p)
    (Q : p < q) (R : q < r) (S : r < s) (T : s < t)
    (A : 0 < a) (B : 0 < b) (C : 0 < c) (D : 0 < d) (E : 0 < e)
    (hn : 26325 * p^a * q^b * r^c * s^d * t^e < 10^21) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ p ≤ 2070 ∧ t ≤ 340000 := by
  have hexp : a+b+c+d+e < 6 := by
    by_contra! he
    have h : 26325 * 580^6 ≤ 26325 * p^a * q^b * r^c * s^d * t^e := by
      apply le_trans (Nat.mul_le_mul_left 26325 (Nat.pow_le_pow_right (by decide : 0 < 580) he))
      simp only [pow_add, ← mul_assoc]
      gcongr <;> omega
    exact (by decide : ¬ (26325 * 580^6 < 10^21)) (h.trans_lt hn)
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
  simp only [pow_one] at hn
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · by_contra! hp
    have h : 26325*2071*2071*2071*2071*2071 ≤ 26325*p*q*r*s*t := by gcongr <;> omega
    omega
  · have h : 26325*580*580*580*580*t ≤ 26325*p*q*r*s*t := by gcongr <;> omega
    omega

private lemma base_cop {p : ℕ} (hp : p.Prime) (h : 13 < p) : Coprime 26325 p := by
  change Coprime (3^4 * 5^2 * 13) p
  rw [coprime_mul_iff_left, coprime_mul_iff_left]
  exact ⟨⟨Coprime.pow_left _ ((coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)),
    Coprime.pow_left _ ((coprime_primes (by decide : Nat.Prime 5) hp).mpr (by omega))⟩,
    (coprime_primes (by decide : Nat.Prime 13) hp).mpr h.ne⟩

private lemma finish {n U : ℕ} (hn : n.Weird) (hcov : Covers n U)
    (hbase : 26325 ∣ n) (heven : 2 ∣ sigma 1 n)
    (hmod : sigma 1 n % 3 = 0 ∨ sigma 1 n % 3 = 1)
    (hupper : sigma 1 n ≤ 2*n + U) : False := by
  have hpos := hn.pos
  have hab : n < ∑ i ∈ n.properDivisors, i := hn.1
  have hsum : sigma 1 n = (∑ i ∈ n.properDivisors, i) + n := by
    rw [sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self]
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 26325) hbase
  let x := sigma 1 n - 2*n
  have heq : x + 2*n = sigma 1 n := by unfold x; omega
  have hx : 4 ≤ x ∧ x % 2 = 0 := by omega
  have rep : Represents n.properDivisors x := by
    by_cases h : 12 ≤ x
    · exact hcov x h (by omega)
    apply (seed_sum x (by omega) (.inr hx)).mono
    intro d hd
    have hd' := mem_properDivisors.mp (seed_subset (mem_union_left _ hd))
    exact mem_properDivisors.mpr ⟨hd'.1.trans hbase, hd'.2.trans_le (Nat.le_of_dvd hpos hbase)⟩
  obtain ⟨A, sub, eq⟩ := rep
  have := sum_sdiff (f := fun i : ℕ => i) sub
  exact hn.2 ⟨hpos, n.properDivisors \ A, sdiff_subset, by omega⟩

-- Since each new prime is large, the covered interval already contains the
-- whole possible excess, even without assuming all proper divisors deficient.
private lemma excess_bound {p q r s t : ℕ} (hp : 20 ≤ p) (hq : 20 ≤ q)
    (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : 20 ≤ t) :
    52514*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) ≤
      2*(26325*p*q*r*s*t) + 26177*p*q*r*s*t := by
  apply Nat.le_of_mul_le_mul_left (c := 20^5) _ (by decide)
  calc
    _ = 52514*(20*(p+1))*(20*(q+1))*(20*(r+1))*(20*(s+1))*(20*(t+1)) := by ring
    _ ≤ 52514*(21*p)*(21*q)*(21*r)*(21*s)*(21*t) := by
      gcongr 52514 * ?_ * ?_ * ?_ * ?_ * ?_ <;> omega
    _ = (52514*21^5)*p*q*r*s*t := by ring
    _ ≤ (78827*20^5)*p*q*r*s*t := by gcongr ?_ * p * q * r * s * t; decide
    _ = _ := by ring

private lemma five {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (P : 580 ≤ p) (Q : p < q) (R : q < r) (S : r < s) (T : s < t)
    (pmax : p ≤ 2070) (tmax : t ≤ 340000)
    (hn : (26325*p*q*r*s*t).Weird) : False := by
  have cp := base_cop hp (by omega)
  have cq : Coprime (26325*p) q := by
    rw [coprime_mul_iff_left]
    exact ⟨base_cop hq (by omega), (coprime_primes hp hq).mpr Q.ne⟩
  have cr : Coprime (26325*p*q) r := by
    simp only [coprime_mul_iff_left, coprime_primes hp hr, coprime_primes hq hr]
    exact ⟨⟨base_cop hr (by omega), by omega⟩, R.ne⟩
  have cs : Coprime (26325*p*q*r) s := by
    simp only [coprime_mul_iff_left, coprime_primes hp hs, coprime_primes hq hs, coprime_primes hr hs]
    exact ⟨⟨⟨base_cop hs (by omega), by omega⟩, by omega⟩, S.ne⟩
  have ct : Coprime (26325*p*q*r*s) t := by
    simp only [coprime_mul_iff_left, coprime_primes hp ht, coprime_primes hq ht,
      coprime_primes hr ht, coprime_primes hs ht]
    exact ⟨⟨⟨⟨base_cop ht (by omega), by omega⟩, by omega⟩, by omega⟩, T.ne⟩
  have lq := Nat.le_mul_of_pos_right (26177*p) hq.pos
  have lr := Nat.le_mul_of_pos_right (26177*p*q) hr.pos
  have ls := Nat.le_mul_of_pos_right (26177*p*q*r) hs.pos
  have hp' := base.mul hp cp (by omega)
  have hq' := hp'.mul hq cq (by omega)
  have hr' := hq'.mul hr cr (by omega)
  have hs' := hr'.mul hs cs (by omega)
  have ht' := hs'.mul ht ct (by omega)
  have hσ : sigma 1 (26325*p*q*r*s*t) = 52514*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
    rw [sigma_mul ht ct, sigma_mul hs cs, sigma_mul hr cr, sigma_mul hq cq, sigma_mul hp cp, sigma_base]
  apply finish hn ht'
  · simp only [mul_assoc]
    exact dvd_mul_right _ _
  · rw [hσ]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 2 ∣ 52514) _
  · rw [hσ]
    have mp := step_mod (by decide : 52514 % 3 = 0 ∨ 52514 % 3 = 2) hp (by omega)
    have mq := step_mod mp hq (by omega)
    have mr := step_mod mq hr (by omega)
    have ms := step_mod mr hs (by omega)
    exact step_mod ms ht (by omega)
  · rw [hσ]
    apply excess_bound <;> omega

private lemma tail (k : ℕ) (lower : 580 ≤ k) :
    let slots : List (ℕ × ℕ × Bool) := [(3,4,true), (5,2,true), (13,1,true)]
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) k) ∧ ys.length = 5 →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → ¬ n.Weird := by
  intro slots xs ys h
  obtain ⟨hx, hy, hl⟩ := h
  simp only [slots, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hx
  obtain ⟨⟨u,i⟩, _, hu, ⟨⟨v,j⟩, _, hv, ⟨⟨w,l⟩, _, hw, rfl, rfl⟩, rfl⟩, rfl⟩ := hx
  obtain ⟨⟨p,a⟩, ys, rfl, hl'⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨⟨q,b⟩, ⟨r,c⟩, ⟨s,d⟩, ⟨t,e⟩, rfl⟩ := List.length_eq_four.mp hl'
  simp only [List.foldr] at hy
  obtain ⟨kp, _, hp, _, A, pq, _, hq, _, B, qr, _, hr, _, C,
    rs, _, hs, _, D, st, _, ht, _, E, _⟩ := hy
  have P : 580 ≤ p := lower.trans kp
  have Q : p < q := by omega
  have R : q < r := by omega
  have S : r < s := by omega
  have T : s < t := by omega
  intro n hn hw'
  dsimp only at hu hv hw
  have eq : n = 26325 * p^a * q^b * r^c * s^d * t^e := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← hu.2.1, ← hv.2.1, ← hw.2.1,
      ← hu.2.2.2 trivial, ← hv.2.2.2 trivial, ← hw.2.2.2 trivial, ← mul_assoc]
    rfl
  rw [eq] at hn hw'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hpu, htu⟩ := size P Q R S T A B C D E hn
  simp only [pow_one] at hw'
  exact five hp hq hr hs ht P Q R S T hpu htu hw'

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro xs ys h _ n hn hw _
  exact tail 1305 (by decide) xs ys h hn hw

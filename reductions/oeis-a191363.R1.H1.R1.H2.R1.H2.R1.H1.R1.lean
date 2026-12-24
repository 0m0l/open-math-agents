import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H1.R1.H2.R1.H2.R1.H1.R1: a one-variable test

For the special exponent one in the Euler form of @josephabickel, write
W = w², T = σ(W), D = 2W − T. Then (p+1)D = 2(W+1).
For p = 3, each divisor of T supports the residue 3u² = 1 and hence is
±1 modulo 12. This also forces 25 | w if 5 | w. The Euler bounds below
exclude three or fewer primes of w, including the tight 5, 7, q case.
For p > 3 the special prime is reconstructed rather than quantified:
p = 4s − 1 with s = (W+1)/(2D). Descent on divisors of W+1, followed
by reduction modulo 3, forces s ≡ 5 (mod 12), thus p ≡ 19 (mod 48).
Both residual problems concern w alone; neither assumes the OEIS conjecture.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

private theorem right_odd {d k : ℕ} (h : (d*k)%2 = 1) : Odd k := by
  apply Nat.odd_iff.mpr
  rw [Nat.mul_mod] at h
  by_contra! e
  rw [show k%2=0 by omega,mul_zero] at h
  omega

private theorem tiny {v : ℕ} :
    v^2%8 = 0 ∨ v^2%8 = 1 ∨ v^2%8 = 4 := by
  have hs : ∀ t : Fin 8, t.val^2%8 = 0 ∨ t.val^2%8 = 1 ∨ t.val^2%8 = 4 := by
    decide +kernel
  rw [Nat.pow_mod]
  exact hs ⟨_,Nat.mod_lt v (by decide)⟩

private theorem nearest {d : ℕ} (hd : 1 < d) (u : ℕ) :
    ∃ v : ℕ, 4*v^2 ≤ d*d ∧ v^2%d = u^2%d := by
  let x := u%d
  have he : x^2%d = u^2%d := (Nat.pow_mod _ _ _).symm
  obtain ⟨v,hv,hc⟩ : ∃ v : ℕ, 2*v ≤ d ∧ v^2%d = u^2%d := by
    by_cases ht : 2*x ≤ d
    · exact ⟨x,ht,he⟩
    let v := d-x
    have hl : x < d := Nat.mod_lt _ (by omega)
    have hb : v+x=d := Nat.sub_add_cancel hl.le
    refine ⟨v,by omega,?_⟩
    have eq : v^2+d*(2*x)=x^2+d*d := by rw [←hb];ring
    calc
      _ = (v^2+d*(2*x))%d := (Nat.add_mul_mod_self_left _ _ _).symm
      _ = _ := by rw [eq,Nat.add_mul_mod_self_left,he]
  exact ⟨v,by rw [show 4*v^2=2*v*(2*v) by ring]; exact Nat.mul_le_mul hv hv,hc⟩

private theorem plus_descent {d u : ℕ} (ho : Odd d) (h : d ∣ u^2+1) :
    d%4=1 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · rw [hb]
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hdiv : d ∣ v^2+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hc,←Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h
    obtain ⟨k,hk⟩ := hdiv
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left
      (show d*k < d*d by have := Nat.mul_le_mul hd hd; omega)
    have hz : (d*k)%4=1 ∨ (d*k)%8=2 := by
      have := tiny (v:=v)
      omega
    rcases Nat.even_or_odd k with ⟨r,hr⟩|hr
    · rw [hr,mul_add] at hz hk
      have he : (d*r)%4=1 := by omega
      have ht := ih r (by omega) (right_odd (d:=d) (by omega)) (u:=v)
        (hk ▸ dvd_add (dvd_mul_left r d) (dvd_mul_left r d))
      rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
      exact he
    have he : (d*k)%4=1 := by
      have := Nat.odd_iff.mp (ho.mul hr)
      omega
    have ht := ih k hkl hr (u:=v) (hk ▸ dvd_mul_left k d)
    rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
    exact he

private theorem minus_descent {d u : ℕ} (ho : Odd d) (h : (3*u^2)%d=1%d) :
    d%12=1 ∨ d%12=11 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · exact Or.inl (by rw [hb])
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hr : (3*v^2)%d=1 := by
      rw [← Nat.mul_mod_mod,hc,Nat.mul_mod_mod,h,Nat.mod_eq_of_lt hd]
    let k := 3*v^2/d
    have hk : 1+d*k=3*v^2 := by
      rw [←hr]; exact Nat.mod_add_div _ _
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left (show d*k < d*d by omega)
    have hz : (d*k)%12=11 ∨ (d*k)%24=2 := by
      have := tiny (v:=v)
      omega
    have combine : ∀ r : ℕ, ((d*r)%12=1 ∨ (d*r)%12=11) →
        (r%12=1 ∨ r%12=11) → d%12=1 ∨ d%12=11 := by
      intro r he ht
      rw [Nat.mul_mod] at he
      rcases ht with ht|ht <;> rw [ht] at he <;> omega
    rcases Nat.even_or_odd k with ⟨r,hr⟩|hr
    · rw [hr,mul_add] at hz hk
      have he : (d*r)%12=1 := by omega
      apply combine r (Or.inl he)
      apply ih r (by omega) (right_odd (d:=d) (by omega)) (u:=v)
      rw [←hk,←add_assoc,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
    have he : (d*k)%12=11 := by
      have := Nat.odd_iff.mp (ho.mul hr)
      omega
    apply combine k (Or.inr he)
    apply ih k hkl hr (u:=v)
    rw [←hk,Nat.add_mul_mod_self_right]

private theorem euler {n A B : ℕ} (hn : n ≠ 0)
    (ha : A*n < B*sigma 1 n) :
    A * (∏ p∈n.primeFactors,(p-1)) < B * ∏ p∈n.primeFactors,p := by
  have hd : 0 < ∏ p∈n.primeFactors,(p-1) := prod_pos
    (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  suffices (A*(∏ p∈n.primeFactors,(p-1)))*n < (B*∏ p∈n.primeFactors,p)*n from
    Nat.lt_of_mul_lt_mul_right this
  calc
    _ = A*n*(∏ p∈n.primeFactors,(p-1)) := by ring
    _ < B*sigma 1 n*(∏ p∈n.primeFactors,(p-1)) := Nat.mul_lt_mul_of_pos_right ha hd
    _ ≤ _ := by
      rw [sigma_one_apply,mul_assoc,mul_assoc B]
      apply Nat.mul_le_mul_left
      rw [Nat.sum_divisors hn]
      have ht : ∀ p ∈ n.primeFactors,
          (∑ i∈range (n.factorization p+1),p^i)*(p-1) ≤ p*p^(n.factorization p) := by
        intro p hp
        have hl := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        have hh := geom_sum_mul_add (p-1) (n.factorization p+1)
        rw [Nat.sub_add_cancel hl,pow_succ'] at hh
        omega
      have hz := prod_le_prod (f:=fun p => (∑ i∈range (n.factorization p+1), p^i)*(p-1))
        (fun _ _ => Nat.zero_le _) ht
      rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at hz
      exact hz

private theorem compare_short {P : ℕ → Prop} {lo : ℕ} {ps qs : List ℕ}
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀k : Fin q, Nat.Prime k.val → P k.val → k.val ≤ p)
      (lo::ps))
    (hs : List.Pairwise (· < ·) qs) (hp : ∀ q∈qs, lo < q ∧ q.Prime ∧ P q)
    (hl : qs.length ≤ ps.length) :
    qs.prod*(ps.map (·-1)).prod ≤ ps.prod*(qs.map (·-1)).prod := by
  induction ps generalizing lo qs with
  | nil =>
    have he : qs=[] := by simpa using hl
    simp [he]
  | cons p ps ih =>
    obtain ⟨⟨hp',hc'⟩,ht⟩ := List.isChain_cons_cons.mp hc
    cases qs with
    | nil =>
      have it := ih ht (qs:=[]) (by simp) (by simp) (by simp)
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one] at it ⊢
      exact Nat.mul_le_mul (Nat.sub_le _ _) it
    | cons q qs =>
      obtain ⟨hq,hq'⟩ := hp q (by simp)
      have he : p ≤ q := le_of_not_gt fun h => (not_le_of_gt hq) (hc' ⟨q,h⟩ hq'.1 hq'.2)
      obtain ⟨hs',ht'⟩ := List.pairwise_cons.mp hs
      have it := ih ht ht' (fun b hb =>
        ⟨lt_of_le_of_lt he (hs' b hb),(hp b (List.mem_cons_of_mem q hb)).2⟩)
        (Nat.le_of_succ_le_succ hl)
      have hm : q*(p-1) ≤ p*(q-1) := by
        have hu := Nat.sub_add_cancel hp'.le
        have hv := Nat.sub_add_cancel (hp'.le.trans he)
        linarith only [congrArg (q*·) hu,congrArg (p*·) hv, he]
      simp only [List.prod_cons,List.map_cons]
      calc
        _ = q*(p-1)*(qs.prod*(ps.map (·-1)).prod) := by ring
        _ ≤ p*(q-1)*(ps.prod*(qs.map (·-1)).prod) := Nat.mul_le_mul hm it
        _ = _ := by ring

private theorem rank_bound {w A B : ℕ} (P : ℕ → Prop) (ps : List ℕ)
    (hp : 0 < w) (ha : A*w^2 < B*sigma 1 (w^2))
    (hm : ∀ q, q.Prime → q ∣ w → P q)
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀k : Fin q,
      Nat.Prime k.val → P k.val → k.val ≤ p) (1::ps))
    (hd : 0 < (ps.map (·-1)).prod)
    (hl : B*ps.prod ≤ A*(ps.map (·-1)).prod) :
    ps.length < w.primeFactors.card := by
  let qs := w.primeFactors.sort (· ≤ ·)
  have nd : qs.Nodup := Finset.sort_nodup _ _
  have h₁ : qs.toFinset = w.primeFactors := by simp [qs]
  have h₂ : (∏ p∈w.primeFactors,p) = qs.prod := by
    simpa only [h₁,List.map_id,id_eq] using List.prod_toFinset id nd
  have h₄ := List.prod_toFinset (fun p => p-1) nd
  rw [h₁] at h₄
  have he := euler (pow_pos hp 2).ne' ha
  rw [Nat.primeFactors_pow w (by decide),h₂,h₄] at he
  by_contra! h
  have hlen : qs.length ≤ ps.length := by simpa [qs] using h
  have ht : ∀ q∈qs, 1 < q ∧ q.Prime ∧ P q := by
    intro q hq
    have hh : q∈w.primeFactors := by simpa [qs] using hq
    have hq' := Nat.prime_of_mem_primeFactors hh
    exact ⟨hq'.one_lt,hq',hm _ hq' (Nat.dvd_of_mem_primeFactors hh)⟩
  have hh := compare_short (qs:=qs) hc (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)) ht hlen
  linarith only [Nat.mul_lt_mul_of_pos_right he hd, Nat.mul_le_mul_left B hh,
    Nat.mul_le_mul_right (qs.map (·-1)).prod hl]

private theorem index_le {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    n*sigma 1 m ≤ m*sigma 1 n := by
  obtain ⟨t,rfl⟩ := hd
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hs : m.divisors.image (t*·) ⊆ (m*t).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [mul_comm m t]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left t (Nat.mem_divisors.mp hd).1,
      by rw [mul_comm]; exact hn.ne'⟩
  have hz := sum_le_sum_of_subset (f:=fun x:ℕ => x) hs
  rw [sum_image (by intro a _ b _ hab; exact Nat.mul_left_cancel ht hab),
    ← Finset.mul_sum] at hz
  rw [sigma_one_apply,sigma_one_apply,mul_assoc]
  exact Nat.mul_le_mul_left m hz

private theorem no_two {w : ℕ} (ho : Odd w) : ¬2 ∣ w := by
  rw [Nat.odd_iff] at ho
  exact fun h => by have := Nat.mod_eq_zero_of_dvd h; omega

private theorem residue_three {w : ℕ} (ho : Odd w)
    (he : 2*sigma 1 (w^2)+1=3*w^2) :
    ∀ d, d ∣ sigma 1 (w^2) → d%12=1 ∨ d%12=11 := by
  have hw := Nat.odd_iff.mp (ho.pow : Odd (w^2))
  have hs : Odd (sigma 1 (w^2)) := by
    have := tiny (v:=w)
    exact Nat.odd_iff.mpr (by omega)
  rintro d ⟨c,hc⟩
  rw [hc] at hs he
  apply minus_descent (Nat.odd_mul.mp hs).1 (u:=w)
  rw [← he, show 2*(d*c)+1=1+d*(2*c) by ring,Nat.add_mul_mod_self_left]

private theorem five_square {w : ℕ}
    (hs : ∀ d, d ∣ sigma 1 (w^2) → d%12=1 ∨ d%12=11)
    (hf : 5 ∣ w) : 25 ∣ w := by
  obtain ⟨v,rfl⟩ := hf
  by_cases hv : 5 ∣ v
  · exact Nat.mul_dvd_mul_left 5 hv
  have hc := Nat.prime_five.coprime_iff_not_dvd.mpr hv
  have ht : sigma 1 (5^2)=31 := by
    rw [sigma_one_apply_prime_pow Nat.prime_five]; decide
  have hh : 31 ∣ sigma 1 ((5*v)^2) := by
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2).gcd_eq_one,ht]
    exact dvd_mul_right _ _
  have := hs 31 hh
  omega

private theorem no_medium {w : ℕ} (hw : 0 < w)
    (he : 2*sigma 1 (w^2)+1=3*w^2) (hf : 25 ∣ w) (hg : 7 ∣ w)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ w) (hm : 7 < q) : 31 < q := by
  by_contra! ht
  have hc : Nat.Coprime (5^4 * 7^2) q := by
    have h₁ : Nat.Coprime q 5 := hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have h₂ : Nat.Coprime q 7 := hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hm)
    exact ((h₁.pow_right 4).mul_right (h₂.pow_right 2)).symm
  have hs : sigma 1 (5^4*7^2*q) = 44517*(q+1) := by
    have ht₅ : sigma 1 (5^4) = 781 := by
      rw [sigma_one_apply_prime_pow Nat.prime_five];decide
    have ht₇ : sigma 1 (7^2) = 57 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)];decide
    have htq : sigma 1 q = q+1 := by
      simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hq
    rw [isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (5^4) (7^2)=1),
      ht₅,ht₇,htq]
    rfl
  have hd' : 5^4*7^2*q ∣ w^2 := by
    apply hc.mul_dvd_of_dvd_of_dvd
    · have hp := (show Nat.Coprime 25 7 by decide).mul_dvd_of_dvd_of_dvd hf hg
      exact pow_dvd_pow_of_dvd hp 2
    · rw [pow_two]; exact hd.trans (dvd_mul_right _ _)
  have hn := index_le (pow_pos hw 2) hd'
  rw [hs] at hn
  have hl : 3*(5^4*7^2*q) < 2*(44517*(q+1)) := by omega
  linarith only [hn,Nat.mul_lt_mul_of_pos_right hl (pow_pos hw 2),
    congrArg (fun t => (5^4*7^2*q)*t) he, Nat.zero_le (5^4*7^2*q)]

private theorem small_rank {w : ℕ} (hw : 1 < w) (ho : Odd w) (hn : ¬3 ∣ w)
    (he : 2*sigma 1 (w^2)+1=3*w^2)
    (hs : ∀ d, d ∣ sigma 1 (w^2) → d%12=1 ∨ d%12=11) :
    4 ≤ w.primeFactors.card ∧ (¬5 ∣ w → 5 ≤ w.primeFactors.card) := by
  have hw' : 5 ≤ w := by
    have := Nat.odd_iff.mp ho
    omega
  have ha : 1479*w^2 < 1000*sigma 1 (w^2) := by
    have hh : 25 ≤ w^2 := by rw [pow_two]; exact Nat.mul_le_mul hw' hw'
    omega
  have hm : ∀ q, q ∣ w → q ≠ 2 ∧ q ≠ 3 := fun _ hq =>
    ⟨fun e => no_two ho (e ▸ hq),fun e => hn (e ▸ hq)⟩
  have hmore : ¬5 ∣ w → 5 ≤ w.primeFactors.card := by
    intro hf
    exact rank_bound (fun q => q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5) [7,11,13,17] ho.pos ha
      (fun q _ hq => ⟨(hm q hq).1,(hm q hq).2,fun e => hf (e ▸ hq)⟩)
      (by decide +kernel) (by decide) (by decide)
  refine ⟨?_,hmore⟩
  by_cases hf : 5 ∣ w
  · have hh := five_square hs hf
    have hu := Nat.le_of_dvd ho.pos hh
    have ht : 1499*w^2 < 1000*sigma 1 (w^2) := by
      have hh' : 625 ≤ w^2 := by rw [pow_two]; exact Nat.mul_le_mul hu hu
      omega
    by_cases hg : 7 ∣ w
    · exact rank_bound (fun q => q ≠ 2 ∧ q ≠ 3 ∧ (7 < q → 31 < q)) [5,7,37] ho.pos ht
        (fun q hq h => ⟨(hm q h).1,(hm q h).2,no_medium ho.pos he hh hg hq h⟩)
        (by decide +kernel) (by decide) (by decide)
    · exact rank_bound (fun q => q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7) [5,11,13] ho.pos ht
        (fun q _ hq => ⟨(hm q hq).1,(hm q hq).2,fun e => hg (e ▸ hq)⟩)
        (by decide +kernel) (by decide) (by decide)
  · exact le_trans (by decide) (hmore hf)

private theorem quotient {p w : ℕ} (hp : p.Prime) (hb : p%8=3) (ho : Odd w)
    (hn : p ≠ 3) (he : (p+1)*sigma 1 (w^2)+2=2*(p*w^2)) :
    let D := 2*w^2 - sigma 1 (w^2)
    let s := (w^2+1)/(2*D)
    0 < D ∧ 2*D ∣ w^2+1 ∧ 2*D*s = w^2+1 ∧ s%12=5 ∧ 4*s-1=p ∧
      (∀ d, d ∣ (w^2+1)/2 → d%4=1) := by
  intro D s
  have hlt : sigma 1 (w^2) < 2*w^2 := by
    by_contra! h
    linarith only [Nat.mul_le_mul_left (p+1) h,he,Nat.zero_le (w^2)]
  have hd : 0 < D := Nat.sub_pos_of_lt hlt
  have hsum : D+sigma 1 (w^2)=2*w^2 := Nat.sub_add_cancel hlt.le
  let c := (p+1)/4
  have hc : 4*c=p+1 := by dsimp [c]; omega
  have hmul : 2*D*c=w^2+1 := by
    linarith only [congrArg (·*D) hc, congrArg ((p+1)*·) hsum,he]
  have hsc : s=c := Nat.div_eq_of_eq_mul_right (by omega) hmul.symm
  rw [hsc]
  have hsq := Nat.odd_iff.mp (ho.pow : Odd (w^2))
  have ht : 2*((w^2+1)/2) = w^2+1 := by omega
  have hall : ∀ d, d ∣ (w^2+1)/2 → d%4=1 := by
    intro d hh
    have hz : Odd ((w^2+1)/2) := Nat.odd_iff.mpr (by have := tiny (v:=w); omega)
    obtain ⟨v,hv⟩ := hh
    rw [hv] at hz ht
    exact plus_descent (Nat.odd_mul.mp hz).1 (u:=w)
      ⟨2*v,by rw [← ht]; ring⟩
  have hc4 := hall c ⟨D,by rw [← hmul,mul_assoc,Nat.mul_div_cancel_left _ (by decide),mul_comm]⟩
  have hc3 : c%3 ≠ 0 := by
    intro h
    have hj : (w^2+1)%3=0 := by rw [←hmul,Nat.mul_mod,h,mul_zero];decide
    rw [Nat.add_mod,Nat.pow_mod] at hj
    have hbad : ∀ a:Fin 3, (a.val^2%3 + 1%3)%3 ≠ 0 := by decide
    exact hbad ⟨_,Nat.mod_lt w (by decide)⟩ hj
  have hc3' : c%3 ≠ 1 := by
    intro h
    have ht' := hp.eq_one_or_self_of_dvd 3 (by omega)
    omega
  exact ⟨hd,⟨c,hmul.symm⟩,hmul,by omega,by omega,hall⟩

private theorem other_rank {w D s : ℕ} (hw : 1 < w) (ho : Odd w)
    (hd : D=2*w^2-sigma 1 (w^2)) (hpos : 0 < D) (hs : s%12=5)
    (he : 2*D*s=w^2+1) :
    3 ≤ w.primeFactors.card ∧ (¬3 ∣ w → 6 ≤ w.primeFactors.card) := by
  have hg : 3 ≤ w := by have := Nat.odd_iff.mp ho; omega
  have hh : 9 ≤ w^2 := by rw [pow_two]; exact Nat.mul_le_mul hg hg
  have hl := Nat.mul_le_mul_left (2*D) (show 5 ≤ s by omega)
  have ha : 15*w^2 < 8*sigma 1 (w^2) := by omega
  constructor
  · exact rank_bound (fun q => q ≠ 2) [3,5] ho.pos ha
      (fun _ _ hq e => no_two ho (e ▸ hq)) (by decide +kernel) (by decide) (by decide)
  · intro hn
    exact rank_bound (fun q => q ≠ 2 ∧ q ≠ 3) [5,7,11,13,17] ho.pos ha
      (fun _ _ hq => ⟨fun e => no_two ho (e ▸ hq),fun e => hn (e ▸ hq)⟩)
      (by decide +kernel) (by decide) (by decide)

/-- Special prime 3: the constrained square-divisor-sum equation. -/
def H1 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w → ¬3 ∣ w →
    4 ≤ w.primeFactors.card → (¬5 ∣ w → 5 ≤ w.primeFactors.card) →
    (5 ∣ w → 25 ∣ w) →
    (5 ∣ w → 7 ∣ w → ∀ q, q.Prime → q ∣ w → 7 < q → 31 < q) →
    (∀ d, d ∣ sigma 1 (w^2) → d % 12 = 1 ∨ d % 12 = 11) →
    2 * sigma 1 (w^2) + 1 ≠ 3 * w^2

/-- Other special primes: an exact quotient and a primality test. -/
def H2 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w →
    3 ≤ w.primeFactors.card → (¬3 ∣ w → 6 ≤ w.primeFactors.card) →
    let D := 2*w^2 - sigma 1 (w^2)
    let s := (w^2+1)/(2*D)
    0 < D → 2*D ∣ w^2+1 → s % 12 = 5 →
    (∀ d, d ∣ (w^2+1)/2 → d % 4 = 1) →
    Nat.Coprime (4*s-1) w → ¬(4*s-1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ u p w hu hod hnp hp hp8 hc huform _ he
  subst u
  have ho : Odd w := by
    have := (Nat.odd_mul.mp hod).2
    rw [pow_two] at this
    exact (Nat.odd_mul.mp this).1
  have hw : 1 < w := by
    have h₀ := ho.pos
    by_contra! ht
    exact hnp ⟨p,1,hp,by decide,by rw [show w=1 by omega]; simp⟩
  have hp' : sigma 1 p=p+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hp
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2).gcd_eq_one,hp'] at he
  by_cases hn : p=3
  · subst p
    have h : 2*sigma 1 (w^2)+1=3*w^2 := by omega
    have h3 := hp.coprime_iff_not_dvd.mp hc
    have hs := residue_three ho h
    obtain ⟨hl,hm⟩ := small_rank hw ho h3 h hs
    exact h₁ w hw ho h3 hl hm (five_square hs)
      (fun hf hg _ hq hq' => no_medium ho.pos h (five_square hs hf) hg hq hq') hs h
  · obtain ⟨hd,hdiv,hm,hs,hp'',hall⟩ := quotient hp hp8 ho hn he
    obtain ⟨hl,hu'⟩ := other_rank hw ho rfl hd hs hm
    have ht := h₂ w hw ho hl hu' hd hdiv hs hall
    rw [hp''] at ht
    exact ht hc hp

end OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1

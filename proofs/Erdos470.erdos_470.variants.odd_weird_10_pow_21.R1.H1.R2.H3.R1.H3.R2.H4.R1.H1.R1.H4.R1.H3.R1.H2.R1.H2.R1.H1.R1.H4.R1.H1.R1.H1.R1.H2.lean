import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1

/-
Credit: Astra 6.3 Medium.
Erdős 470, the bounded odd weird number problem (Fang 2022).

Write n = 315 M with M supported on five large primes, the smallest
two being r and p. Bounding each prime power's abundancy by the
corresponding geometric series gives p ≤ 545, the largest prime ≤ 1100,
and 0 < σ(n)-2n ≤ M. We realize this excess as a sum of divisors, so
the remaining proper divisors sum to n.

Maximize the sum of a divisor set whose subset sums fill the interval
from 318 to the total minus 318. Small enough divisors must then belong
to this set. For each v dividing M/(rp), we show inductively that the
two families rv and pv times all divisors of 315 fit into the set. At
v = w l, the combined mass from w first admits rv and pv, then their
larger multiples in stages. This works for arbitrary exponents. The
last stage gives total at least M+318, and small excesses are handled
by congruences.
-/


open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def base : Finset ℕ := {105,63,45,35,21,15,9,7,5,3,1}
private lemma base_band : band base 3 := by
  unfold base
  iterate 7 apply add_band (by decide) _ (by decide)
  intro i lo hi
  change i+3 ≤ 16 at hi
  have : i ≤ 13 := by omega
  interval_cases i
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1,3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{1,5}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{1,7}, by decide, by decide⟩
  · exact ⟨{1,3,5}, by decide, by decide⟩
  · exact ⟨{3,7}, by decide, by decide⟩
  · exact ⟨{1,3,7}, by decide, by decide⟩
  · exact ⟨{5,7}, by decide, by decide⟩
  · exact ⟨{1,5,7}, by decide, by decide⟩

private def allB := insert 315 base
private lemma base_hit {i : ℕ} (h : (3 ≤ i ∧ i ≤ 306) ∨ (318 ≤ i ∧ i ≤ 621)) :
    hits allB i := by
  have b : wt base = 309 := by decide
  rcases h with h|h
  · exact old_hit (base_band i h.1 (by omega))
  · rw [show i=315+(i-315) by omega]
    exact add_hit (by decide : 315 ∉ base) (base_band _ (by omega) (by omega))

private lemma seed {r t : ℕ} (hr : 461 ≤ r) (hr' : r ≤ 463)
    (ht : r+12 ≤ t) (ht' : t ≤ 660) :
    band (insert t (insert r allB)) 318 := by
  have small (x : ℕ) (hx : 461 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 315 := by decide
    intro he; have := h x he; omega
  have nr := small r hr
  have nt : t ∉ insert r allB := by simp [small t (by omega),show t ≠ r by omega]
  intro i lo hi
  rw [show wt (insert t (insert r allB)) = t + wt (insert r allB) from sum_insert nt,
      show wt (insert r allB) = r + wt allB from sum_insert nr,
      show wt allB = 624 by decide] at hi
  by_cases h : i ≤ 621
  · exact old_hit (old_hit (base_hit (by omega)))
  by_cases h1 : i ≤ r+306
  · rw [show i=r+(i-r) by omega]
    exact old_hit (add_hit nr (base_hit (by omega)))
  by_cases h2 : i ≤ t+306
  · rw [show i=t+(i-t) by omega]
    exact add_hit nt (old_hit (base_hit (by omega)))
  by_cases h3 : i ≤ r+621
  · rw [show i=r+(i-r) by omega]
    exact old_hit (add_hit nr (base_hit (by omega)))
  by_cases h4 : i ≤ t+621
  · rw [show i=t+(i-t) by omega]
    exact add_hit nt (old_hit (base_hit (by omega)))
  rw [show i=t+(r+(i-t-r)) by omega]
  exact add_hit nt (add_hit nr (base_hit (by omega)))


private def below (s : Finset ℕ) (v : ℕ) := s.filter (· ≤ v)

set_option maxHeartbeats 1100000 in
private lemma pair_mass {s : Finset ℕ} {x y n : ℕ} (hx : x ∣ n) (hy : y ∣ n)
    (hc : n.Coprime 315) (xy : x < y) (yx : 5*y ≤ 6*x) (xx : 461 ≤ x)
    (hs : ∀ d, d ∣ 315*n → d + 636 ≤ wt s → d ∈ s)
    (h : 3*x+636 ≤ wt s) : 624 * (x+y) ≤ wt (below s (315*y)) := by
  have sub : below s (315*y) ⊆ s := filter_subset _ _
  have mono : wt (below s (315*y)) ≤ wt s := sum_le_sum_of_subset sub
  have pair (a b : Finset ℕ) (p q j k : ℕ) (ha : wt a = p) (hb : wt b = q)
      (aj : ∀ v ∈ a, v ∣ 315 ∧ v ≤ j) (bk : ∀ v ∈ b, v ∣ 315 ∧ v ≤ k)
      (xj : j*x + 636 ≤ wt s) (yk : k*y + 636 ≤ wt s) :
      p*x + q*y ≤ wt (below s (315*y)) := by
    have all (a : Finset ℕ) (z m) (hz : z ∣ n) (zl : z ≤ y)
        (am : ∀ v ∈ a, v ∣ 315 ∧ v ≤ m) (zm : m*z+636 ≤ wt s) :
        a.image (· * z) ⊆ below s (315*y) := by
      intro d hd
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
      have hv' := Nat.le_of_dvd (by decide : 0 < 315) (am _ hv).1
      exact mem_filter.mpr ⟨hs _ (Nat.mul_dvd_mul (am _ hv).1 hz)
        ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (am _ hv).2) _).trans zm),Nat.mul_le_mul hv' zl⟩
    have dis : Disjoint (a.image (· * x)) (b.image (· * y)) := by
      rw [disjoint_left]
      intro d hd hd'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
      obtain ⟨w,hw,eq⟩ := mem_image.mp hd'
      have dy := ((hc.of_dvd_left hy).of_dvd_right (aj _ hv).1).dvd_of_dvd_mul_left
        (show y ∣ v*x from eq ▸ dvd_mul_left y w)
      have := Nat.le_of_dvd (by omega : 0 < x) dy
      omega
    have e := Finset.sum_le_sum_of_subset (f := fun d => d)
      (union_subset (all _ _ _ hx xy.le aj xj) (all _ _ _ hy le_rfl bk yk))
    rw [sum_union dis, sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_right (by omega : 0 < x) he),
      sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_right (by omega : 0 < y) he),
      ← sum_mul, ← sum_mul] at e
    rw [← ha,← hb]
    exact e
  have t0 := pair {1,3} {1} 4 1 3 1
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have t1 := pair {1,3} {1,3} 4 4 3 3
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have t2 := pair {1,3,5} {1,3,5} 9 9 5 5
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have t3 := pair {1,3,5,7,9} {1,3,5,7,9} 25 25 9 9
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have t4 := pair {1,3,5,7,9,15,21} {1,3,5,7,9,15,21} 61 61 21 21
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have t5 := pair {1,3,5,7,9,15,21,35,45} {1,3,5,7,9,15,21,35,45} 141 141 45 45
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have t6 := pair {1,3,5,7,9,15,21,35,45,63,105} {1,3,5,7,9,15,21,35,45,63,105} 309 309 105 105
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have t7 := pair {1,3,5,7,9,15,21,35,45,63,105,315} {1,3,5,7,9,15,21,35,45,63,105,315} 624 624 315 315
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  omega

set_option maxHeartbeats 1500000 in
private lemma climb {r p n X : ℕ} {z : Finset ℕ}
    (hp : 461 ≤ r) (rp : r < p) (pr : p ≤ 545)
    (hc : n.Coprime 315) (hn : n = r*p*X)
    (lim : ∀ l : ℕ, l.Prime → l ∣ X → 461 ≤ l ∧ l ≤ 1100)
    (pos : 0 < X)
    (closed : ∀ d, d ∣ 315*n → d+636 ≤ wt z → d ∈ z)
    (start : 3*r+636 ≤ wt z) : n + 318 ≤ wt z := by
  have grow (v : ℕ) (dv : v ∣ X) :
      624*(r*v+p*v) ≤ wt (below z (315*(p*v))) := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      have vp := Nat.pos_of_dvd_of_pos dv pos
      have rv : r*v ∣ n := by rw [hn]; exact Nat.mul_dvd_mul (dvd_mul_right _ _) dv
      have pv : p*v ∣ n := by rw [hn]; exact Nat.mul_dvd_mul (dvd_mul_left _ _) dv
      have lt := Nat.mul_lt_mul_of_pos_right rp vp
      have yy : 5*(p*v) ≤ 6*(r*v) := by
        rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have rr := Nat.le_mul_of_pos_right r vp
      refine pair_mass rv pv hc lt yy (by omega) closed ?_
      by_cases eq : v = 1
      · simpa [eq] using start
      obtain ⟨l,hl,w,he⟩ := Nat.exists_prime_and_dvd eq
      rw [he,mul_comm l] at dv ⊢
      have dw := (dvd_mul_right w l).trans dv
      have lp := (lim l hl ((dvd_mul_left l w).trans dv))
      have wp := Nat.pos_of_dvd_of_pos dw pos
      have hist := ih w (by rw [he,mul_comm]; simpa using Nat.mul_lt_mul_of_pos_left hl.one_lt wp) dw
      have rlo := Nat.mul_le_mul_right w hp
      have phi := Nat.mul_le_mul_right w pr
      have pl := Nat.mul_le_mul_right w rp.le
      have l1 : 461*(r*w) ≤ r*(w*l) := by
        rw [mul_comm 461,← mul_assoc]; exact Nat.mul_le_mul_left _ lp.1
      have l2 : p*(w*l) ≤ 1100*(p*w) := by
        rw [mul_comm 1100,← mul_assoc]; exact Nat.mul_le_mul_left _ lp.2
      rw [he,mul_comm l] at lt
      have mon : wt (below z (315*(p*w))) ≤ wt z := sum_le_sum_of_subset (filter_subset _ _)
      have y := closed (p*v) (dvd_mul_of_dvd_right pv 315) (by rw [he,mul_comm l]; omega)
      have x := closed (r*v) (dvd_mul_of_dvd_right rv 315) (by rw [he,mul_comm l]; omega)
      rw [he,mul_comm l] at x y
      let b := below z (315*(p*w))
      have nx : r*(w*l) ∉ b := fun e => by have := (mem_filter.mp e).2; omega
      have ny : p*(w*l) ∉ insert (r*(w*l)) b := by
        intro h; rcases mem_insert.mp h with e|e
        · omega
        · have := (mem_filter.mp e).2; omega
      have m : wt (insert (p*(w*l)) (insert (r*(w*l)) b)) ≤ wt z :=
        sum_le_sum_of_subset (insert_subset y (insert_subset x (filter_subset _ _)))
      rw [show wt (insert (p*(w*l)) (insert (r*(w*l)) b)) =
        p*(w*l)+wt (insert (r*(w*l)) b) from sum_insert ny,
        show wt (insert (r*(w*l)) b) = r*(w*l)+wt b from sum_insert nx] at m
      unfold b at m; omega
  have last := grow X (dvd_refl _)
  have mon : wt (below z (315*(p*X))) ≤ wt z := sum_le_sum_of_subset (filter_subset _ _)
  have h := Nat.mul_le_mul_right (p*X) (show r ≤ 545 by omega)
  have a := Nat.le_mul_of_pos_right r pos
  rw [hn,mul_assoc]
  omega
private lemma bound_pow {p : ℕ} (hp : p.Prime) (k v : ℕ) (h : v+1 ≤ p) :
    v * wt (p^k).divisors ≤ (v+1)*p^k := by
  unfold wt
  rw [Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k+1),mul_add]
    have h' := (ih.trans (Nat.mul_le_mul_right _ h))
    rw [pow_succ', add_mul,one_mul]
    omega

private lemma mul_wt {a b : ℕ} (hc : a.Coprime b) :
    wt (a*b).divisors = wt a.divisors * wt b.divisors := hc.sum_divisors_mul

set_option maxHeartbeats 2400000 in
private lemma estimate {r p q s t a b c d e : ℕ}
    (R : r.Prime) (P : p.Prime) (Q : q.Prime) (S : s.Prime) (T : t.Prime)
    (lr : 461 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qs : q+2 ≤ s) (st : s+2 ≤ t)
    (hw : (315 * (r^a*p^b*q^c*s^d*t^e)).Weird) :
    p ≤ 545 ∧ s ≤ 660 ∧ t ≤ 1100 ∧
    ∀ E, wt (315 * (r^a*p^b*q^c*s^d*t^e)).properDivisors =
      315 * (r^a*p^b*q^c*s^d*t^e) + E →
      6 ∣ E ∧ E%4 = 2 ∧ E ≤ r^a*p^b*q^c*s^d*t^e := by
  have cop {x : ℕ} (hx : x.Prime) (hl : 461 ≤ x) : Nat.Coprime 315 x :=
    (hx.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 315) he; omega)).symm
  have cr := cop R lr
  have cp := cop P (by omega)
  have cq := cop Q (by omega)
  have cs := cop S (by omega)
  have ct := cop T (by omega)
  have b315 : wt (Nat.divisors 315) = 624 := by
    change wt (Nat.divisors (3^2*5*7)) = _
    rw [mul_wt (by decide : Nat.Coprime (3^2*5) 7), mul_wt (by decide : Nat.Coprime (3^2) 5)]
    unfold wt
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
    decide
  have sigma : wt (315 * (r^a*p^b*q^c*s^d*t^e)).divisors =
      624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors := by
    rw [mul_wt (show Nat.Coprime 315 (r^a*p^b*q^c*s^d*t^e) by
          simp only [Nat.coprime_mul_iff_right]; exact ⟨⟨⟨⟨cr.pow_right _,cp.pow_right _⟩,cq.pow_right _⟩,cs.pow_right _⟩,ct.pow_right _⟩),
        mul_wt (show Nat.Coprime (r^a*p^b*q^c*s^d) (t^e) by
          apply Nat.Coprime.pow_right
          simp only [Nat.coprime_mul_iff_left]
          exact ⟨⟨⟨((Nat.coprime_primes R T).mpr (by omega)).pow_left _,((Nat.coprime_primes P T).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes Q T).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes S T).mpr (by omega)).pow_left _⟩),
        mul_wt (show Nat.Coprime (r^a*p^b*q^c) (s^d) by
          apply Nat.Coprime.pow_right
          simp only [Nat.coprime_mul_iff_left]
          exact ⟨⟨((Nat.coprime_primes R S).mpr (by omega)).pow_left _,((Nat.coprime_primes P S).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes Q S).mpr (by omega)).pow_left _⟩),
        mul_wt (show Nat.Coprime (r^a*p^b) (q^c) by
          apply Nat.Coprime.pow_right
          simp only [Nat.coprime_mul_iff_left]
          exact ⟨((Nat.coprime_primes R Q).mpr (by omega)).pow_left _,((Nat.coprime_primes P Q).mpr (by omega)).pow_left _⟩),
        mul_wt (show Nat.Coprime (r^a) (p^b) by
          apply Nat.Coprime.pow_right
          exact ((Nat.coprime_primes R P).mpr (by omega)).pow_left _),
        b315]
    ring
  have total : wt (315 * (r^a*p^b*q^c*s^d*t^e)).properDivisors + 315*(r^a*p^b*q^c*s^d*t^e) =
      624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors := Nat.sum_divisors_eq_sum_properDivisors_add_self.symm.trans sigma
  have ab : 315*(r^a*p^b*q^c*s^d*t^e) < wt (315 * (r^a*p^b*q^c*s^d*t^e)).properDivisors := hw.1
  have hip : p ≤ 545 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 460 (by omega))) (bound_pow P b 544 (by omega))) (bound_pow Q c 544 (by omega))) (bound_pow S d 544 (by omega))) (bound_pow T e 544 (by omega)))
    have bound : 40285933404160 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 25378825766190000 * (r^a*p^b*q^c*s^d*t^e) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  have his : s ≤ 660 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 460 (by omega))) (bound_pow P b 462 (by omega))) (bound_pow Q c 464 (by omega))) (bound_pow S d 659 (by omega))) (bound_pow T e 659 (by omega)))
    have bound : 42824136727680 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 26977849655328000 * (r^a*p^b*q^c*s^d*t^e) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  have hit : t ≤ 1100 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 460 (by omega))) (bound_pow P b 462 (by omega))) (bound_pow Q c 464 (by omega))) (bound_pow S d 466 (by omega))) (bound_pow T e 1099 (by omega)))
    have bound : 50501165003520 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 31814787346056000 * (r^a*p^b*q^c*s^d*t^e) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  refine ⟨hip,his,hit,?_⟩
  intro E eq
  have boundE : E ≤ r^a*p^b*q^c*s^d*t^e := by
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 460 (by omega))) (bound_pow P b 462 (by omega))) (bound_pow Q c 464 (by omega))) (bound_pow S d 466 (by omega))) (bound_pow T e 468 (by omega)))
    have bound : 21505500656640 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 13564668423000240 * (r^a*p^b*q^c*s^d*t^e) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab eq ⊢
    omega
  have odd : Odd (r^a*p^b*q^c*s^d*t^e) := (((((R.odd_of_ne_two (by omega)).pow).mul ((P.odd_of_ne_two (by omega)).pow)).mul
      ((Q.odd_of_ne_two (by omega)).pow)).mul ((S.odd_of_ne_two (by omega)).pow)).mul
      ((T.odd_of_ne_two (by omega)).pow)
  obtain ⟨k,hk⟩ := odd
  simp only [mul_assoc] at total eq hk boundE ⊢
  omega

set_option maxHeartbeats 1400000 in
private lemma finish {r p q s X M : ℕ}
    (hc : M.Coprime 315) (hm : M = r*p*X)
    (lim : ∀ l : ℕ, l.Prime → l ∣ X → 461 ≤ l ∧ l ≤ 1100)
    (lr : 461 ≤ r) (hr : r ≤ 463) (rt : r+12 ≤ s) (ht : s ≤ 660)
    (rp : r < p) (pq : p < q) (qs : q < s) (pr : p ≤ 545)
    (dr : r ∣ M) (dp : p ∣ M) (dq : q ∣ M) (ds : s ∣ M)
    (n : ℕ) (hn : n = 315 * M) (hnp : 0 < n)
    (he : ∀ E, wt n.properDivisors = n+E → 6 ∣ E ∧ E%4 = 2 ∧ E ≤ M)
    (hw : n.Weird) : False := by
  let a := insert s (insert r allB)
  let b := insert p a
  let c := insert q b
  have sm (x : ℕ) (hx : 461 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 315 := by decide
    intro hx'; have := h x hx'; omega
  have nr := sm r lr
  have nt : s ∉ insert r allB := by simp [sm s (by omega),show s ≠ r by omega]
  have np : p ∉ a := by simp [a,sm p (by omega)]; omega
  have nq : q ∉ b := by simp [b,a,sm q (by omega)]; omega
  have wa : wt a = s+r+624 := by
    unfold a wt
    rw [sum_insert nt, sum_insert nr,show (∑ x ∈ allB, x)=624 by decide]; omega
  have wb : wt b = p+wt a := sum_insert np
  have wc : wt c = q+wt b := sum_insert nq
  have ba : band a 318 := seed lr hr rt ht
  have bb : band b 318 := add_band np ba (by omega)
  have bc : band c 318 := add_band nq bb (by omega)
  have sub : c ⊆ n.divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hnp.ne'⟩
    simp only [c,b,a,mem_insert] at hx
    by_cases ha : x ∈ allB
    · have h : ∀ j ∈ allB, j ∣ 315 := by decide
      rw [hn]; exact dvd_mul_of_dvd_left (h _ ha) _
    · rw [hn]; apply dvd_mul_of_dvd_right
      rcases hx with rfl|rfl|rfl|rfl|h <;> first | assumption | contradiction
  classical
  let family := n.divisors.powerset.filter (fun u => band u 318)
  classical
  have hmc : c ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,bc⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨c,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have mx := maxz c hmc
  have closed (x) (hx : x ∣ 315 * M) (bound : x + 636 ≤ wt z) : x ∈ z := by
    rw [← hn] at hx
    by_contra hnz
    have hxi : x ∈ n.divisors := Nat.mem_divisors.mpr ⟨hx,hnp.ne'⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx hnp
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have pos : 0 < X := by
    by_contra! h; rw [hn,hm,show X = 0 by omega] at hnp; simp at hnp
  have full := climb lr rp pr hc hm lim pos closed (by omega)
  have abundant : n < wt n.properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  obtain ⟨h6,h4,hu⟩ := he E hE
  have rep : ∃ w ⊆ n.divisors, wt w = E := by
    by_cases big : 318 ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · have h : E ≤ 306 := by omega
      obtain ⟨w,hw',e⟩ := base_hit (i := E) (by omega)
      refine ⟨w,hw'.trans ?_,e⟩
      exact Subset.trans (by intro x hx; simp [c,b,a,hx]) sub
  obtain ⟨w,hw',e⟩ := rep
  have near : E < n := by rw [hn] at hnp ⊢; omega
  have sp : w ⊆ n.properDivisors := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    have le : x ≤ wt w := single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le _) hx
    exact ⟨(Nat.mem_divisors.mp (hw' hx)).1, by omega⟩
  apply hw.2
  refine ⟨hnp, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) sp
  unfold wt at e hE
  omega


set_option maxHeartbeats 1600000 in
private lemma arithmetic {r p q s t a b c d e : ℕ}
    (R : r.Prime) (P : p.Prime) (Q : q.Prime) (S : s.Prime) (T : t.Prime)
    (lr : 461 ≤ r) (hr : r ≤ 463) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qs : q+2 ≤ s) (st : s+2 ≤ t)
    (gap : r+12 ≤ s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw : (315 * (r^a*p^b*q^c*s^d*t^e)).Weird) : False := by
  obtain ⟨pr,ht,tt,he⟩ := estimate R P Q S T lr rp pq qs st hw
  let M := r^a*p^b*q^c*s^d*t^e
  let X := r^(a-1)*p^(b-1)*q^c*s^d*t^e
  have hm : M = r*p*X := by
    unfold M X
    conv_lhs =>
      rw [← Nat.sub_add_cancel ha,← Nat.sub_add_cancel hb,pow_succ,pow_succ]
    ring
  have cop {x : ℕ} (hx : x.Prime) (hl : 461 ≤ x) : x.Coprime 315 :=
    hx.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 315) he; omega)
  have cm : M.Coprime 315 := by
    simp only [M,Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(cop R lr).pow_left _,(cop P (by omega)).pow_left _⟩,
      (cop Q (by omega)).pow_left _⟩,(cop S (by omega)).pow_left _⟩,(cop T (by omega)).pow_left _⟩
  have lim (l : ℕ) (hl : l.Prime) (dv : l ∣ X) : 461 ≤ l ∧ l ≤ 1100 := by
    simp only [X,hl.dvd_mul] at dv
    rcases dv with (((h|h)|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hl R).mp (hl.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hl P).mp (hl.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hl Q).mp (hl.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hl S).mp (hl.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hl T).mp (hl.dvd_of_dvd_pow h); omega
  refine finish (q:=q) cm hm lim lr hr gap ht (by omega) (by omega) (by omega) pr ?_ ?_ ?_ ?_ _ rfl hw.1.pos he hw
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ hc.ne') _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _) _

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, _, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, _, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, _, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,a⟩, _, ⟨R, rfl, ha, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p3x,b⟩, _, ⟨P,rfl,hb,_⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨q,c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨s,d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,e⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hq, _, Q, _, hc, hs, _, S, _, hd, ht, _, T, _, he, _⟩
  intro n hn hw _
  change 1 ≤ a at ha
  change 1 ≤ b at hb

  have h0 : 2 = e0 := he0 rfl
  have h1 : 1 = e1 := he1 rfl
  have h2 : 1 = e2 := he2 rfl
  subst e0 e1 e2
  have en : n = 315 * (461^a*463^b*q^c*s^d*t^e) := by simp [n]; ring
  rw [en] at hw
  refine arithmetic (r:=461) R P Q S T (by decide) (by decide) (by omega) hq hs ht ?_ ha hb hc hd hw
  have low : 467 ≤ q := by
    by_contra! h
    interval_cases q <;> norm_num at Q
  by_contra! h
  have ll : 469 ≤ s := by omega
  interval_cases s <;> norm_num at S

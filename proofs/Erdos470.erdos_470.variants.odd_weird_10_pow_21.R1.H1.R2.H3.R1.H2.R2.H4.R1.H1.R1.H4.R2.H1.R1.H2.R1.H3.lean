import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1

/-
Credit: Astra 6.3 Medium.
Erdős 470, bounded odd weird numbers (Fang 2022).

Write n = 315 M, where the four primes in M are r < p < q < s.
A geometric series bounds each prime power's abundancy. This limits
s to 1686 (and to 1363 if q exceeds 364), with excess σ(n)-2n ≤ 2M.

Maximize the weight of a divisor set whose subset sums fill the interval
from 318 to the weight minus 318. Small enough divisors must already
lie in the set. For v dividing M/(rpq), consider the triple rpv, rqv,
pqv. Admitting this triple and its small multiples grows the weight to
at least 624 times the sum of the triple. From v to lv, for prime l,
the bound on s ensures the next triple fits. The last triple raises
the weight beyond 2M+318, so every relevant excess can be represented
(congruences handle the small values). Take complementary proper divisors.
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

private lemma seed {r t : ℕ} (hr : 311 ≤ r) (hr' : r ≤ 347) (nr : r ≠ 315)
    (tl : 347 ≤ t) (ht : r+12 ≤ t) (ht' : t ≤ 580) :
    band (insert t (insert r allB)) 318 := by
  have small (x : ℕ) (hx : 347 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 315 := by decide
    intro he; have := h x he; omega
  have nr : r ∉ allB := by
    have hh : ∀ j ∈ allB, j = 315 ∨ j ≤ 105 := by decide
    intro h; have := hh _ h; omega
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


private lemma boost {s V : Finset ℕ} {m n : ℕ}
    (hc : n.Coprime 315)
    (hs : ∀ d, d ∣ 315 * n → d + 636 ≤ wt s → d ∈ s)
    (size : 3*m+14 ≤ wt V) (hm : m ∈ V) (lo : 311 ≤ m)
    (hv : ∀ u ∈ V, u ∣ n ∧ m ≤ u ∧ u ≤ 2*m)
    (start : ∀ u ∈ V, u + 636 ≤ wt s)
    (gap : 3*m + 636 ≤ wt V ∨ ∀ u ∈ V, 3*u + 636 ≤ wt s) :
    624 * wt V ≤ wt s := by
  have dv (u) (hu : u ∈ V) := (hv u hu).1
  have pos (u) (hu : u ∈ V) : 0 < u := by have := hv u hu; omega
  have aux (c : Finset ℕ) (hd : ∀ a ∈ c, a ∣ 315)
      (hb : ∀ a ∈ c, ∀ u ∈ V, a * u + 636 ≤ wt s) :
      wt c * wt V ≤ wt s := by
    let g : ℕ × ℕ → ℕ := fun z => z.1 * z.2
    have inj : Set.InjOn g ↑(c ×ˢ V) := by
      rintro ⟨a,u⟩ h ⟨b,w⟩ h' eq
      obtain ⟨ha,hu⟩ := mem_product.mp h
      obtain ⟨hb',hw⟩ := mem_product.mp h'
      change a * u = b * w at eq
      have eqm : u = w := Nat.dvd_antisymm
        (((hc.of_dvd_left (dv u hu)).of_dvd_right (hd b hb')).dvd_of_dvd_mul_left
          (eq ▸ dvd_mul_left (u) a))
        (((hc.of_dvd_left (dv w hw)).of_dvd_right (hd a ha)).dvd_of_dvd_mul_left
          (eq.symm ▸ dvd_mul_left (w) b))
      rw [eqm] at eq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (pos _ hw) eq) eqm
    have sub : (c ×ˢ V).image g ⊆ s := by
      intro z hz
      obtain ⟨⟨a,u⟩,hm,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hu⟩ := mem_product.mp hm
      exact hs _ (Nat.mul_dvd_mul (hd _ ha) (dv u hu)) (hb _ ha _ hu)
    have hh := Finset.sum_le_sum_of_subset sub (f := fun x => x)
    rw [Finset.sum_image inj, Finset.sum_product, Finset.sum_comm] at hh
    simpa only [wt, g, Finset.mul_sum, Finset.sum_mul] using hh
  have expand (c : Finset ℕ) (m b : ℕ) (hc' : wt c = m)
      (hd : ∀ a ∈ c, a ∣ 315 ∧ a ≤ b)
      (h : ∀ u ∈ V, b * u + 636 ≤ wt s) : m * wt V ≤ wt s := by
    rw [← hc']
    apply aux c (fun a ha => (hd a ha).1)
    exact fun a ha u hu => le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (hd a ha).2) _) (h u hu)
  have sub : V ⊆ s := fun u hu => hs _ (dvd_mul_of_dvd_right (dv u hu) _) (start u hu)
  have ini : wt V ≤ wt s := Finset.sum_le_sum_of_subset sub
  have step (u) (hu : u ∈ V) : 3*u+636 ≤ wt s := by
    rcases gap with big|done
    · have dv3 : 3*m ∣ 315*n := Nat.mul_dvd_mul (by decide) (dv m hm)
      have h3 := hs _ dv3 (by omega)
      have n3 : 3*m ∉ V := by intro he; have := hv _ he; omega
      have h : wt (insert (3*m) V) ≤ wt s :=
        Finset.sum_le_sum_of_subset (insert_subset h3 sub)
      rw [show wt (insert (3*m) V) = 3*m+wt V from sum_insert n3] at h
      have := hv u hu
      omega
    · exact done u hu
  have w4 := expand {1,3} 4 3 (by decide) (by decide) step
  have w9 := expand {1,3,5} 9 5 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  have w25 := expand {1,3,5,7,9} 25 9 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  have w61 := expand {1,3,5,7,9,15,21} 61 21 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  have w141 := expand {1,3,5,7,9,15,21,35,45} 141 45 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  have wb := expand base 309 105 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  exact expand allB 624 315 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)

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
private lemma estimate {r p q s a b c d : ℕ}
    (R : r.Prime) (P : p.Prime) (Q : q.Prime) (S : s.Prime)
    (lr : 311 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qs : q+2 ≤ s) (pl : 347 ≤ p)
    (hw : (315 * (r^a*p^b*q^c*s^d)).Weird) :
    p ≤ 475 ∧ q ≤ 580 ∧ s ≤ 1686 ∧ (q ≤ 364 ∨ s ≤ 1363) ∧
    ∀ E, wt (315 * (r^a*p^b*q^c*s^d)).properDivisors =
      315 * (r^a*p^b*q^c*s^d) + E →
      6 ∣ E ∧ E%4 = 2 ∧ E ≤ 2*(r^a*p^b*q^c*s^d) := by
  have cop {x : ℕ} (hx : x.Prime) (hl : 311 ≤ x) : Nat.Coprime 315 x :=
    by
      change Nat.Coprime (3*105) x
      exact Nat.coprime_mul_iff_left.mpr ⟨(hx.coprime_iff_not_dvd.mpr
        (fun he => by have := Nat.le_of_dvd (by decide : 0 < 3) he; omega)).symm,
        (hx.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 105) he; omega)).symm⟩
  have cr := cop R lr
  have cp := cop P (by omega)
  have cq := cop Q (by omega)
  have cs := cop S (by omega)
  have b315 : wt (Nat.divisors 315) = 624 := by
    change wt (Nat.divisors (3^2*5*7)) = _
    rw [mul_wt (by decide : Nat.Coprime (3^2*5) 7), mul_wt (by decide : Nat.Coprime (3^2) 5)]
    unfold wt
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
    decide
  have sigma : wt (315 * (r^a*p^b*q^c*s^d)).divisors =
      624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors := by
    rw [mul_wt (show Nat.Coprime 315 (r^a*p^b*q^c*s^d) by
          simp only [Nat.coprime_mul_iff_right]; exact ⟨⟨⟨cr.pow_right _,cp.pow_right _⟩,cq.pow_right _⟩,cs.pow_right _⟩),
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
  have total : wt (315 * (r^a*p^b*q^c*s^d)).properDivisors + 315*(r^a*p^b*q^c*s^d) =
      624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors := Nat.sum_divisors_eq_sum_properDivisors_add_self.symm.trans sigma
  have ab : 315*(r^a*p^b*q^c*s^d) < wt (315 * (r^a*p^b*q^c*s^d)).properDivisors := hw.1
  have hip : p ≤ 475 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 310 (by omega))) (bound_pow P b 474 (by omega))) (bound_pow Q c 474 (by omega))) (bound_pow S d 474 (by omega)))
    have bound : 33013891440 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors) ≤ 20798202750000 * (r^a*p^b*q^c*s^d) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  have hiq : q ≤ 580 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 310 (by omega))) (bound_pow P b 346 (by omega))) (bound_pow Q c 579 (by omega))) (bound_pow S d 579 (by omega)))
    have bound : 35957949660 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors) ≤ 22653245971200 * (r^a*p^b*q^c*s^d) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  have his : s ≤ 1686 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 310 (by omega))) (bound_pow P b 346 (by omega))) (bound_pow Q c 348 (by omega))) (bound_pow S d 1686 (by omega)))
    have bound : 62932445280 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors) ≤ 39647422882704 * (r^a*p^b*q^c*s^d) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  have split : q ≤ 364 ∨ s ≤ 1363 := by
    by_contra! h
    have ql : 367 ≤ q := by
      by_contra! hh
      have : 365 ≤ q := by omega
      interval_cases q <;> norm_num at Q
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 310 (by omega))) (bound_pow P b 346 (by omega))) (bound_pow Q c 366 (by omega))) (bound_pow S d 1363 (by omega)))
    have bound : 53507509080 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors) ≤ 33709700042304 * (r^a*p^b*q^c*s^d) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  refine ⟨hip,hiq,his,split,?_⟩
  intro E eq
  have boundE : E ≤ 2*(r^a*p^b*q^c*s^d) := by
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 310 (by omega))) (bound_pow P b 346 (by omega))) (bound_pow Q c 348 (by omega))) (bound_pow S d 350 (by omega)))
    have bound : 13064268000 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors) ≤ 8249108139792 * (r^a*p^b*q^c*s^d) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab eq ⊢
    omega
  have odd : Odd (r^a*p^b*q^c*s^d) := ((((R.odd_of_ne_two (by omega)).pow).mul
      (P.odd_of_ne_two (by omega)).pow).mul (Q.odd_of_ne_two (by omega)).pow).mul
      (S.odd_of_ne_two (by omega)).pow
  obtain ⟨k,hk⟩ := odd
  simp only [mul_assoc] at total eq hk boundE ⊢
  omega


set_option maxHeartbeats 1500000 in
private lemma triple {r p q X M : ℕ} {z : Finset ℕ}
    (hc : M.Coprime 315) (hm : M = r*p*q*X)
    (lim : ∀ l : ℕ, l.Prime → l ∣ X → l ≤ 1686 ∧ (q ≤ 364 ∨ l ≤ 1363))
    (pos : 0 < X) (lr : 311 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (pr : p ≤ 475) (qr : q ≤ 580)
    (closed : ∀ d, d ∣ 315*M → d+636 ≤ wt z → d ∈ z)
    (start : 624*(r+p+q) ≤ wt z) : 2*M+318 ≤ wt z := by
  have low : 10000 ≤ r*p := calc
    _ ≤ 311*311 := by decide
    _ ≤ r*p := by gcongr <;> omega
  have pqmax : p*q ≤ 475*580 := Nat.mul_le_mul pr qr
  have l1 := Nat.mul_le_mul_left r pq
  have l2 := Nat.mul_le_mul_right q rp
  rw [Nat.mul_add,mul_comm r 2] at l1
  rw [Nat.add_mul] at l2
  have ratio (k : ℕ) (h : q ≤ k) : 311*(p*q) ≤ k*(r*p) := calc
    _ = 311*q*p := by ring
    _ ≤ r*k*p := by gcongr
    _ = _ := by ring
  have ratio' (k : ℕ) (h : p ≤ k) : 311*(p*q) ≤ k*(r*q) := calc
    _ = 311*p*q := by ring
    _ ≤ r*k*q := by gcongr
    _ = _ := by ring
  have h1 := ratio 580 qr
  have h2 := ratio' 475 pr
  have lower : 1364*(p*q) ≤ 624*(r*p+r*q+p*q) := by omega
  have size (l : ℕ) (hl : l.Prime) (dv : l ∣ X) :
      (l+1)*(p*q) ≤ 624*(r*p+r*q+p*q) := by
    obtain ⟨up,h⟩ := lim l hl dv
    rcases h with h|h
    · have h3 := ratio 364 h
      have h4 := ratio' 364 (by omega)
      exact (Nat.mul_le_mul_right (p*q) (show l+1 ≤ 1687 by omega)).trans (by omega)
    · exact (Nat.mul_le_mul_right (p*q) (show l+1 ≤ 1364 by omega)).trans lower
  have grow (v : ℕ) (dv : v ∣ X) : 624*((r*p+r*q+p*q)*v) ≤ wt z := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      have vp := Nat.pos_of_dvd_of_pos dv pos
      have init : p*q*v+636 ≤ wt z := by
        by_cases eq : v = 1
        · rw [eq,mul_one]; omega
        obtain ⟨l,hl,w,he⟩ := Nat.exists_prime_and_dvd eq
        rw [he,mul_comm l] at dv ⊢
        have dw := (dvd_mul_right w l).trans dv
        have wp := Nat.pos_of_dvd_of_pos dw pos
        have hist := ih w (by rw [he,mul_comm]; simpa using Nat.mul_lt_mul_of_pos_left hl.one_lt wp) dw
        have m := Nat.mul_le_mul_right w (size l hl ((dvd_mul_left l w).trans dv))
        have val := Nat.le_mul_of_pos_right (p*q) wp
        rw [show (l+1)*(p*q)*w = p*q*(w*l)+p*q*w by ring,mul_assoc 624] at m
        omega
      let V : Finset ℕ := {r*p*v,r*q*v,p*q*v}
      have a1 := Nat.mul_le_mul_right v l1
      have a2 := Nat.mul_le_mul_right v l2
      rw [Nat.add_mul] at a1 a2
      have a3 := Nat.le_mul_of_pos_right (2*r) vp
      have a4 := Nat.le_mul_of_pos_right (2*q) vp
      have mx := Nat.le_mul_of_pos_right (r*p) vp
      have a5 := Nat.mul_le_mul_right v h1
      rw [mul_assoc 311,mul_assoc 580] at a5
      have w : wt V = (r*p+r*q+p*q)*v := by
        simp [wt,V,show r*p*v ≠ r*q*v by omega,show r*p*v ≠ p*q*v by omega,show r*q*v ≠ p*q*v by omega]
        ring
      have d1 : r*p*v ∣ M := by rw [hm]; exact Nat.mul_dvd_mul (dvd_mul_right _ _) dv
      have d2 : r*q*v ∣ M := by rw [hm,mul_right_comm r p q]; exact Nat.mul_dvd_mul (dvd_mul_right _ _) dv
      have d3 : p*q*v ∣ M := by rw [hm,mul_assoc r p q]; exact Nat.mul_dvd_mul (dvd_mul_left _ _) dv
      rw [← w]
      rw [add_mul,add_mul] at w
      refine boost (m:=r*p*v) hc closed (by omega) (by simp [V]) (by omega) ?_ ?_ (.inl (by omega))
      · simp only [V,mem_insert,mem_singleton]
        rintro u (rfl|rfl|rfl) <;> exact ⟨by assumption,by omega,by omega⟩
      · simp only [V,mem_insert,mem_singleton]
        rintro u (rfl|rfl|rfl) <;> omega
  have last := grow X (dvd_refl _)
  have m := Nat.mul_le_mul_right X lower
  rw [mul_assoc 1364,mul_assoc 624] at m
  have le := Nat.mul_le_mul_right (p*q*X) (show r ≤ 475 by omega)
  have lo := Nat.le_mul_of_pos_right (p*q) pos
  rw [hm,mul_assoc r p q,mul_assoc r]
  omega


set_option maxHeartbeats 1500000 in
private lemma finish {r p q X M : ℕ}
    (hc : M.Coprime 315) (hm : M = r*p*q*X)
    (lim : ∀ l : ℕ, l.Prime → l ∣ X → l ≤ 1686 ∧ (q ≤ 364 ∨ l ≤ 1363))
    (lr : 311 ≤ r) (hr : r ≤ 347) (rn : r ≠ 315) (pl : 347 ≤ p)
    (rt : r+12 ≤ q) (ht : q ≤ 580) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (pr : p ≤ 475)
    (dr : r ∣ M) (dp : p ∣ M) (dq : q ∣ M)
    (n : ℕ) (hn : n = 315 * M) (hnp : 0 < n)
    (he : ∀ E, wt n.properDivisors = n+E → 6 ∣ E ∧ E%4 = 2 ∧ E ≤ 2*M)
    (hw : n.Weird) : False := by
  let a := insert q (insert r allB)
  let b := insert p a
  let c := insert (3*r) b
  have sm (x : ℕ) (hx : 347 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 315 := by decide
    intro hx'; have := h x hx'; omega
  have nr : r ∉ allB := by
    have h : ∀ j ∈ allB, j = 315 ∨ j ≤ 105 := by decide
    intro h'; have := h _ h'; omega
  have nt : q ∉ insert r allB := by simp [sm q (by omega),show q ≠ r by omega]
  have np : p ∉ a := by simp [a,sm p (by omega)]; omega
  have nq : 3*r ∉ b := by simp [b,a,sm (3*r) (by omega)]; omega
  have wa : wt a = q+r+624 := by
    unfold a wt
    rw [sum_insert nt, sum_insert nr,show (∑ x ∈ allB, x)=624 by decide]; omega
  have wb : wt b = p+wt a := sum_insert np
  have wc : wt c = 3*r+wt b := sum_insert nq
  have ba : band a 318 := seed lr hr rn (by omega) rt ht
  have bb : band b 318 := add_band np ba (by omega)
  have bc : band c 318 := add_band nq bb (by omega)
  have sub : c ⊆ n.divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hnp.ne'⟩
    simp only [c,b,a,mem_insert] at hx
    rw [hn]
    rcases hx with rfl|rfl|rfl|rfl|h
    · exact Nat.mul_dvd_mul (by decide) dr
    · exact dvd_mul_of_dvd_right dp _
    · exact dvd_mul_of_dvd_right dq _
    · exact dvd_mul_of_dvd_right dr _
    · have hs : ∀ j ∈ allB, j ∣ 315 := by decide
      exact dvd_mul_of_dvd_left (hs _ h) _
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
  let V : Finset ℕ := {r,p,q}
  have wv : wt V = r+p+q := by
    simp [wt,V,show r ≠ p by omega,show r ≠ q by omega,show p ≠ q by omega]; omega
  have start : 624*(r+p+q) ≤ wt z := by
    rw [← wv]
    refine boost (m:=r) hc closed (by omega) (by simp [V]) lr ?_ ?_ (.inr ?_)
    · simp only [V,mem_insert,mem_singleton]
      rintro u (rfl|rfl|rfl) <;> exact ⟨by assumption,by omega,by omega⟩
    · simp only [V,mem_insert,mem_singleton]
      rintro u (rfl|rfl|rfl) <;> omega
    · simp only [V,mem_insert,mem_singleton]
      rintro u (rfl|rfl|rfl) <;> omega
  have full := triple hc hm lim pos lr rp pq pr ht closed start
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
private lemma arithmetic {r p q s a b c d : ℕ}
    (R : r.Prime) (P : p.Prime) (Q : q.Prime) (S : s.Prime)
    (lr : 311 ≤ r) (hr : r ≤ 347) (rn : r ≠ 315) (pl : 347 ≤ p)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qs : q+2 ≤ s)
    (gap : r+12 ≤ q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : (315 * (r^a*p^b*q^c*s^d)).Weird) : False := by
  obtain ⟨pr,ht,tt,split,he⟩ := estimate R P Q S lr rp pq qs pl hw
  let M := r^a*p^b*q^c*s^d
  let X := r^(a-1)*p^(b-1)*q^(c-1)*s^d
  have hm : M = r*p*q*X := by
    unfold M X
    conv_lhs =>
      rw [← Nat.sub_add_cancel ha,← Nat.sub_add_cancel hb,← Nat.sub_add_cancel hc,pow_succ,pow_succ,pow_succ]
    ring
  have cop {x : ℕ} (hx : x.Prime) (hl : 311 ≤ x) : x.Coprime 315 := by
    change x.Coprime (3*105)
    exact Nat.coprime_mul_iff_right.mpr ⟨hx.coprime_iff_not_dvd.mpr
      (fun he => by have := Nat.le_of_dvd (by decide : 0 < 3) he; omega),
      hx.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 105) he; omega)⟩
  have cm : M.Coprime 315 := by
    simp only [M,Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(cop R lr).pow_left _,(cop P (by omega)).pow_left _⟩,
      (cop Q (by omega)).pow_left _⟩,(cop S (by omega)).pow_left _⟩
  have lim (l : ℕ) (hl : l.Prime) (dv : l ∣ X) : l ≤ 1686 ∧ (q ≤ 364 ∨ l ≤ 1363) := by
    simp only [X,hl.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hl R).mp (hl.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hl P).mp (hl.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hl Q).mp (hl.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hl S).mp (hl.dvd_of_dvd_pow h); omega
  refine finish cm hm lim lr hr rn pl gap ht rp pq pr ?_ ?_ ?_ _ rfl hw.1.pos he hw
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hc.ne') _) _
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H3 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, _, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, _, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, _, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,a⟩, _, ⟨R, rfl, ha, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,b⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨s,d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, P, _, hb, hq, _, Q, _, hc, hs, _, S, _, hd, _⟩
  intro n hn hw _
  change 1 ≤ a at ha

  have h0 : 2 = e0 := he0 rfl
  have h1 : 1 = e1 := he1 rfl
  have h2 : 1 = e2 := he2 rfl
  subst e0 e1 e2
  have en : n = 315 * (317^a*p^b*q^c*s^d) := by simp [n]; ring
  rw [en] at hw
  have pl : 347 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at P
  exact arithmetic (r:=317) R P Q S (by decide) (by decide) (by decide) pl (by omega) hq hs (by omega) ha hb hc hw

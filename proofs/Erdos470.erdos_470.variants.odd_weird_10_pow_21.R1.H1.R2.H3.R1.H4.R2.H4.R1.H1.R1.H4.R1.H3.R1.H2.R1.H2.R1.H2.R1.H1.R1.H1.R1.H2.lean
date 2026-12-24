import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-
Credit: Astra 6.3 Medium.
Erdős 470, bounded odd weird numbers (Fang 2022).

The size bound forces all six primes beyond 315 to have exponent one.
Let F be the product of the first five of these primes. Abundance bounds
the fifth by 859 and the last by 1748. It also gives 0 < σ(n)-2n ≤ 500F.
We realize this excess as a sum of distinct proper divisors, so the
remaining proper divisors sum to n.

Start with the divisors of 315 and five prime singletons. Their subset
sums fill an interval from 318 to their total minus 318. Maximize the
total over sets of proper divisors with this property. Every divisor
small enough to preserve the interval must already be in the set.
Grouping by the number of large primes in a divisor raises the guaranteed
total through four layers. Two further families of multiples then
cover the full range of the excess. For small excess use congruences.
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

private lemma seed {r t : ℕ} (hr : 541 ≤ r) (hr' : r ≤ 586)
    (ht : r+12 ≤ t) (ht' : t ≤ 731) :
    band (insert t (insert r allB)) 318 := by
  have small (x : ℕ) (hx : 541 ≤ x) : x ∉ allB := by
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

private def mass (u : Finset ℕ) := ∏ x ∈ u, x
private def weight (v : Finset (Finset ℕ)) := ∑ u ∈ v, mass u
private lemma layer {s f : Finset ℕ} {k : ℕ} (_hk : k ≤ 5)
    (hf : ∀ p ∈ f, p.Prime ∧ 541 ≤ p ∧ p ≤ 859)
    (hc : (mass f).Coprime 315)
    (hs : ∀ d, d ∣ 315 * mass f → d + 636 ≤ wt s → d ∈ s)
    (start : ∀ u ∈ f.powersetCard k, mass u + 636 ≤ wt s)
    (raw : ∀ u ∈ f.powersetCard k, 3 * mass u ≤ weight (f.powersetCard k))
    (ratio : ∀ u ∈ f.powersetCard k, 3 * mass u + 636 ≤ wt s ∨ 3 * mass u + 636 ≤ weight (f.powersetCard k))
    (big : 2700 ≤ weight (f.powersetCard k)) :
    624 * weight (f.powersetCard k) ≤ wt s := by
  let v := f.powersetCard k
  have dv (u) (hu : u ∈ v) : mass u ∣ mass f :=
    prod_dvd_prod_of_subset _ _ _ (mem_powersetCard.mp hu).1
  have pos (u) (hu : u ∈ v) : 0 < mass u :=
    prod_pos fun i hi => (hf _ ((mem_powersetCard.mp hu).1 hi)).1.pos
  have aux (c : Finset ℕ) (hd : ∀ a ∈ c, a ∣ 315)
      (hb : ∀ a ∈ c, ∀ u ∈ v, a * mass u + 636 ≤ wt s) :
      wt c * weight v ≤ wt s := by
    let g : ℕ × Finset ℕ → ℕ := fun z => z.1 * mass z.2
    have inj : Set.InjOn g ↑(c ×ˢ v) := by
      rintro ⟨a,u⟩ h ⟨b,w⟩ h' eq
      obtain ⟨ha,hu⟩ := mem_product.mp h
      obtain ⟨hb',hw⟩ := mem_product.mp h'
      change a * mass u = b * mass w at eq
      have eqm : mass u = mass w := Nat.dvd_antisymm
        (((hc.of_dvd_left (dv u hu)).of_dvd_right (hd b hb')).dvd_of_dvd_mul_left
          (eq ▸ dvd_mul_left (mass u) a))
        (((hc.of_dvd_left (dv w hw)).of_dvd_right (hd a ha)).dvd_of_dvd_mul_left
          (eq.symm ▸ dvd_mul_left (mass w) b))
      have pf (z) (hz : z ∈ v) : (mass z).primeFactors = z :=
        Nat.primeFactors_prod (fun i hi => (hf _ ((mem_powersetCard.mp hz).1 hi)).1)
      have eu : u = w := (pf _ hu).symm.trans ((congrArg Nat.primeFactors eqm).trans (pf _ hw))
      rw [eqm] at eq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (pos _ hw) eq) eu
    have sub : (c ×ˢ v).image g ⊆ s := by
      intro z hz
      obtain ⟨⟨a,u⟩,hm,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hu⟩ := mem_product.mp hm
      exact hs _ (Nat.mul_dvd_mul (hd _ ha) (dv u hu)) (hb _ ha _ hu)
    have hh := Finset.sum_le_sum_of_subset sub (f := fun x => x)
    rw [Finset.sum_image inj, Finset.sum_product, Finset.sum_comm] at hh
    simpa only [wt, weight, g, Finset.mul_sum, Finset.sum_mul] using hh
  have expand (c : Finset ℕ) (m b : ℕ) (hc' : wt c = m)
      (hd : ∀ a ∈ c, a ∣ 315 ∧ a ≤ b)
      (h : ∀ u ∈ v, b * mass u + 636 ≤ wt s) : m * weight v ≤ wt s := by
    rw [← hc']
    apply aux c (fun a ha => (hd a ha).1)
    exact fun a ha u hu => le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (hd a ha).2) _) (h u hu)
  change 2700 ≤ weight v at big
  have w1 := expand {1} 1 1 (by decide) (by decide) (by simpa only [one_mul] using start)
  have w4 := expand {1,3} 4 3 (by decide) (by decide) (fun u hu => by have := ratio u hu; change 3 * mass u + 636 ≤ wt s ∨ 3 * mass u + 636 ≤ weight v at this; omega)
  have w16 := expand {1,3,5,7} 16 7 (by decide) (by decide)
    (fun u hu => by have := raw u hu; change 3 * mass u ≤ weight v at this; omega)
  have w105 := expand {1,3,5,7,9,15,21,35} 96 35 (by decide) (by decide)
    (fun u hu => by have := raw u hu; change 3 * mass u ≤ weight v at this; omega)
  have wb := expand base 309 105 (by decide) (by decide)
    (fun u hu => by have := raw u hu; change 3 * mass u ≤ weight v at this; omega)

  exact expand allB 624 315 (by decide) (by decide)
    (fun u hu => by have := raw u hu; change 3 * mass u ≤ weight v at this; omega)

private lemma collect {s f : Finset ℕ} (hf : ∀ p ∈ f, p.Prime ∧ 541 ≤ p ∧ p ≤ 859)
    (hc : (mass f).Coprime 315) (cf : f.card = 5)
    (hs : ∀ d, d ∣ 315 * mass f → d + 636 ≤ wt s → d ∈ s)
    (seedSize : 3300 ≤ wt s) : 36*mass f ≤ 10*wt s := by
  have bounds (k) (u) (hu : u ∈ f.powersetCard k) :
      541^k ≤ mass u ∧ mass u ≤ 859^k := by
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hu
    rw [← size, ← prod_const, ← prod_const]
    exact ⟨prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (hf i (sub hi)).2.1),
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (hf i (sub hi)).2.2)⟩
  have lower (k) : ((5 : ℕ).choose k)*541^k ≤ weight (f.powersetCard k) := by
    have h := card_nsmul_le_sum (f.powersetCard k) mass (541^k)
      (fun u hu => (bounds k u hu).1)
    simpa [card_powersetCard, cf, weight] using h
  have first := layer (k:=1) (by decide) hf hc hs
    (fun u hu => by have := (bounds 1 u hu).2; omega)
    (fun u hu => by have h := (bounds 1 u hu).2; have := lower 1; norm_num [Nat.choose] at this; omega)
    (fun u hu => Or.inl (by have := (bounds 1 u hu).2; omega))
    (by have := lower 1; norm_num [Nat.choose] at this; omega)
  have step (k : ℕ) (hk : k ≤ 5) (h0 : 859^k + 636 ≤ wt s)
      (ratio : ∀ u ∈ f.powersetCard k, 3*mass u + 636 ≤ weight (f.powersetCard k))
      (big : 2700 ≤ weight (f.powersetCard k)) :
      624 * weight (f.powersetCard k) ≤ wt s :=
    layer hk hf hc hs (fun u hu => (Nat.add_le_add_right (bounds _ _ hu).2 _).trans h0)
      (fun u hu => by have := ratio u hu; omega)
      (fun u hu => Or.inr (ratio u hu)) big
  have a := lower 1
  have b := lower 2
  have c := lower 3
  have d := lower 4
  norm_num [Nat.choose] at a b c d
  have second := step 2 (by decide) (by omega)
    (fun u hu => by have := (bounds 2 u hu).2; omega) (by omega)
  have comp3 (u) (hu : u ∈ f.powersetCard 3) :
      292681*mass u ≤ mass f ∧ mass f ≤ 737881*mass u := by
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hu
    have hu' : f \ u ∈ f.powersetCard 2 := mem_powersetCard.mpr
      ⟨sdiff_subset, by rw [card_sdiff_of_subset sub,cf,size]⟩
    have he : mass (f \ u) * mass u = mass f := prod_sdiff sub
    rw [← he]
    have h := bounds 2 _ hu'
    exact ⟨Nat.mul_le_mul_right _ h.1,Nat.mul_le_mul_right _ h.2⟩
  have wc3 : 10 * mass f ≤ 737881 * weight (f.powersetCard 3) := by
    have h := sum_le_sum (s := f.powersetCard 3) (fun u hu => (comp3 u hu).2)
    simpa [weight,← Finset.mul_sum,card_powersetCard,cf,Nat.choose] using h
  have step3 := step 3 (by decide) (by omega)
    (fun u hu => by have := comp3 u hu; omega) (by omega)
  have comp4 (u) (hu : u ∈ f.powersetCard 4) :
      541*mass u ≤ mass f ∧ mass f ≤ 859*mass u := by
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hu
    have hu' : f \ u ∈ f.powersetCard 1 := mem_powersetCard.mpr
      ⟨sdiff_subset, by rw [card_sdiff_of_subset sub,cf,size]⟩
    have he : mass (f \ u) * mass u = mass f := prod_sdiff sub
    rw [← he]
    have h := bounds 1 _ hu'
    exact ⟨Nat.mul_le_mul_right _ h.1,Nat.mul_le_mul_right _ h.2⟩
  have wc4 : 5 * mass f ≤ 859 * weight (f.powersetCard 4) := by
    have h := sum_le_sum (s := f.powersetCard 4) (fun u hu => (comp4 u hu).2)
    simpa [weight,← Finset.mul_sum,card_powersetCard,cf,Nat.choose] using h
  have step4 := step 4 (by decide) (by omega)
    (fun u hu => by have := comp4 u hu; omega) (by omega)
  omega

set_option maxHeartbeats 600000 in
private lemma extend {s : Finset ℕ} {x y n : ℕ} (hx : x ∣ n) (hy : y ∣ n)
    (hc : n.Coprime 315) (xy : x + 1000 ≤ y) (yx : 10*y ≤ 33*x) (xx : 10000 ≤ x)
    (hs : ∀ d, d ∣ 315*n → d + 636 ≤ wt s → d ∈ s)
    (h : 10 * wt s ≥ 36 * x) : 500 * x + 318 ≤ wt s := by
  have pair (a b : Finset ℕ) (p q j k : ℕ) (ha : wt a = p) (hb : wt b = q)
      (aj : ∀ v ∈ a, v ∣ 315 ∧ v ≤ j) (bk : ∀ v ∈ b, v ∣ 315 ∧ v ≤ k)
      (xj : j*x + 636 ≤ wt s) (yk : k*y + 636 ≤ wt s) :
      p*x + q*y ≤ wt s := by
    have all (a : Finset ℕ) (z m) (hz : z ∣ n)
        (am : ∀ v ∈ a, v ∣ 315 ∧ v ≤ m) (zm : m*z+636 ≤ wt s) :
        a.image (· * z) ⊆ s := by
      intro d hd
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
      exact hs _ (Nat.mul_dvd_mul (am _ hv).1 hz)
        ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (am _ hv).2) _).trans zm)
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
      (union_subset (all _ _ _ hx aj xj) (all _ _ _ hy bk yk))
    rw [sum_union dis, sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_right (by omega : 0 < x) he),
      sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_right (by omega : 0 < y) he),
      ← sum_mul, ← sum_mul] at e
    rw [← ha,← hb]
    exact e
  have t1 := pair {1,3} {1} 4 1 3 1 (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
  have t2 := pair {1,3,5} {1} 9 1 5 1 (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
  have t3 := pair {1,3,5,7,9} {1} 25 1 9 1 (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
  have t4 := pair {1,3,5,7,9,15,21} {1} 61 1 21 1 (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
  have t5 := pair {1,3,5,7,9,15,21,35,45} {1} 141 1 45 1 (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
  have t6 := pair base {1} 309 1 105 1 (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
  have t7 := pair base {1,3,5,7,9,15,21,35,45,63} 309 204 105 63 (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
  omega

set_option maxHeartbeats 1000000 in
private lemma conclude {r p q s u t : ℕ} {f : Finset ℕ}
    (hf : ∀ i ∈ f, i.Prime ∧ 541 ≤ i ∧ i ≤ 859)
    (hc : (mass f).Coprime 315) (cf : f.card = 5)
    (hmem : f = {r,p,q,s,u})
    (lr : 541 ≤ r) (hr : r ≤ 586) (rt : r+12 ≤ s) (ht : s ≤ 731) (hu : u ≤ 859) (tt : t ≤ 1748)
    (rp : r < p) (pq : p < q) (qs : q < s) (su : s < u) (ut : u < t)
    (mf : mass f = r*p*q*s*u) (ct : t.Coprime 315) (n : ℕ) (hn : n = 315 * (mass f*t)) (hnp : 0 < n)
    (he : ∀ E, wt n.properDivisors = n+E → 0 < E → 6 ∣ E ∧ E%4 = 2 ∧ E ≤ 500*mass f)
    (hw : n.Weird) : False := by
  let a := insert s (insert r allB)
  let b := insert p a
  let c := insert q b
  let d := insert u c
  have sm (x : ℕ) (hx : 541 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 315 := by decide
    intro hx'; have := h x hx'; omega
  have nr := sm r lr
  have nt : s ∉ insert r allB := by simp [sm s (by omega),show s ≠ r by omega]
  have np : p ∉ a := by simp [a,sm p (by omega)]; omega
  have nq : q ∉ b := by simp [b,a,sm q (by omega)]; omega
  have ns : u ∉ c := by simp [c,b,a,sm u (by omega)]; omega
  have wa : wt a = s+r+624 := by
    unfold a wt
    rw [sum_insert nt, sum_insert nr,show (∑ x ∈ allB, x)=624 by decide]; omega
  have wb : wt b = p+wt a := sum_insert np
  have wc : wt c = q+wt b := sum_insert nq
  have wd : wt d = u+wt c := sum_insert ns
  have ba : band a 318 := seed lr hr rt ht
  have bb : band b 318 := add_band np ba (by omega)
  have bc : band c 318 := add_band nq bb (by omega)
  have bd : band d 318 := add_band ns bc (by omega)
  have fd (x) (hx : x ∈ f) : x ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => i) hx) _) _
  have sub : d ⊆ n.divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hnp.ne'⟩
    simp only [d,c,b,a,mem_insert] at hx
    by_cases ha : x ∈ allB
    · have h : ∀ j ∈ allB, j ∣ 315 := by decide
      rw [hn]; exact dvd_mul_of_dvd_left (h _ ha) _
    · apply fd; rw [hmem]; simp only [mem_insert,mem_singleton]; tauto
  classical
  let family := n.divisors.powerset.filter (fun u => band u 318)
  classical
  have hm : d ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,bd⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨d,hm⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have mx := maxz d hm
  have closed (x) (hx : x ∣ 315 * (mass f * t)) (bound : x + 636 ≤ wt z) : x ∈ z := by
    rw [← hn] at hx
    by_contra hnz
    have hxi : x ∈ n.divisors := Nat.mem_divisors.mpr ⟨hx,hnp.ne'⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx hnp
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have low := collect hf hc cf (s := z) (fun x hx => closed x
    (hx.trans (by rw [← mul_assoc]; exact dvd_mul_right _ _))) (by omega)
  have l : 10000 ≤ r*p*q*s := calc
    _ ≤ 541*541*541*541 := by decide
    _ ≤ _ := by gcongr <;> omega
  have x1 : mass f + 1000 ≤ r*p*q*s*t := by
    have := Nat.mul_le_mul_left (r*p*q*s) ut
    rw [Nat.mul_succ] at this
    omega
  have y1 : 10*(r*p*q*s*t) ≤ 33*mass f := by
    rw [mf]
    calc
      _ = r*p*q*s*(10*t) := by ring
      _ ≤ r*p*q*s*(33*u) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have x2 : 10000 ≤ mass f := by
    rw [mf]; exact l.trans (Nat.le_mul_of_pos_right _ (by omega))
  have full := extend (dvd_mul_right (mass f) t)
    (show r*p*q*s*t ∣ mass f*t by rw [mf]; exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _))
    (hc.mul_left ct) x1 y1 x2 closed low
  have abundant : n < wt n.properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  obtain ⟨h6,h4,hu⟩ := he E hE (by omega)
  have rep : ∃ w ⊆ n.divisors, wt w = E := by
    by_cases big : 318 ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · have h : E ≤ 306 := by omega
      obtain ⟨w,hw',e⟩ := base_hit (i := E) (by omega)
      refine ⟨w,hw'.trans ?_,e⟩
      exact Subset.trans (by intro x hx; simp [d,c,b,a,hx]) sub
  obtain ⟨w,hw',e⟩ := rep
  have near : E < n := by
    rw [hn]
    have lt := Nat.mul_le_mul_left (mass f) (by omega : 2 ≤ t)
    rw [mul_comm (mass f) 2] at lt
    omega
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

private lemma sigma_mul {a b : ℕ} (hc : a.Coprime b) :
    wt (a*b).divisors = wt a.divisors * wt b.divisors := hc.sum_divisors_mul

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : wt p.divisors = 1+p := by
  simpa [wt, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) hp)


private lemma frac {x v : ℕ} (h : v ≤ x) : v*(1+x) ≤ (v+1)*x := by nlinarith

private lemma large_cop {p : ℕ} (h : p.Prime) (l : 541 ≤ p) : Nat.Coprime 315 p :=
  (h.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 315) he; omega)).symm

set_option maxHeartbeats 3000000 in
private lemma arithmetic {r p q s u t : ℕ}
    (lr : 541 ≤ r) (hr : r ≤ 586) (rp : r + 2 ≤ p) (pq : p + 2 ≤ q) (qs : q + 2 ≤ s)
    (su : s + 2 ≤ u) (ut : u + 2 ≤ t)
    (R : r.Prime) (P : p.Prime) (Q : q.Prime) (S : s.Prime) (U : u.Prime) (T : t.Prime)
    (hw : (315 * (r*p*q*s*u*t)).Weird) : False := by
  have cr := large_cop R (by omega)
  have cp := large_cop P (by omega)
  have cq := large_cop Q (by omega)
  have cs := large_cop S (by omega)
  have cu := large_cop U (by omega)
  have ct := large_cop T (by omega)
  have sigma : wt (315 * (r*p*q*s*u*t)).divisors = 624*(1+r)*(1+p)*(1+q)*(1+s)*(1+u)*(1+t) := by
    rw [sigma_mul (show Nat.Coprime 315 (r*p*q*s*u*t) by
          simp only [Nat.coprime_mul_iff_right]; tauto),
        sigma_mul (show Nat.Coprime (r*p*q*s*u) t by
          simp only [Nat.coprime_mul_iff_left,Nat.coprime_primes R T, Nat.coprime_primes P T, Nat.coprime_primes Q T, Nat.coprime_primes S T, Nat.coprime_primes U T]; omega),
        sigma_mul (show Nat.Coprime (r*p*q*s) u by
          simp only [Nat.coprime_mul_iff_left,Nat.coprime_primes R U, Nat.coprime_primes P U, Nat.coprime_primes Q U, Nat.coprime_primes S U]; omega),
        sigma_mul (show Nat.Coprime (r*p*q) s by
          simp only [Nat.coprime_mul_iff_left,Nat.coprime_primes R S, Nat.coprime_primes P S, Nat.coprime_primes Q S]; omega),
        sigma_mul (show Nat.Coprime (r*p) q by
          simp only [Nat.coprime_mul_iff_left,Nat.coprime_primes R Q, Nat.coprime_primes P Q]; omega),
        sigma_mul (show Nat.Coprime (r) p by
          simp only [Nat.coprime_primes R P]; omega),
        sigma_prime R,sigma_prime P,sigma_prime Q,sigma_prime S,sigma_prime U,sigma_prime T]
    have b : wt (Nat.divisors 315) = 624 := by
      change wt (Nat.divisors (3^2*5*7)) = _
      rw [sigma_mul (by decide : Nat.Coprime (3^2*5) 7), sigma_mul (by decide : Nat.Coprime (3^2) 5),
        sigma_prime (by decide : Nat.Prime 5), sigma_prime (by decide : Nat.Prime 7)]
      unfold wt
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      decide
    rw [b]; ring
  have total : wt (315 * (r*p*q*s*u*t)).properDivisors + 315 * (r*p*q*s*u*t) =
      624*(1+r)*(1+p)*(1+q)*(1+s)*(1+u)*(1+t) :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm.trans sigma
  have ab : 315*(r*p*q*s*u*t) < wt (315 * (r*p*q*s*u*t)).properDivisors := hw.1
  have hp : 547 ≤ p := by
    by_contra! h
    have : 543 ≤ p := by omega
    interval_cases p <;> norm_num at P
  have hq : 557 ≤ q := by
    by_contra! h
    have : 549 ≤ q := by omega
    interval_cases q <;> norm_num at Q
  have hs : 563 ≤ s := by
    by_contra! h
    have : 559 ≤ s := by omega
    interval_cases s <;> norm_num at S
  have hu : 569 ≤ u := by
    by_contra! h
    have : 565 ≤ u := by omega
    interval_cases u <;> norm_num at U
  have ht : 571 ≤ t := by
    omega
  have his : s ≤ 731 := by
    by_contra! h
    have raw := (Nat.mul_le_mul_left 624 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (frac (by omega : 541 ≤ r)) (frac (by omega : 547 ≤ p))) (frac (by omega : 557 ≤ q))) (frac (by omega : 731 ≤ s))) (frac (by omega : 731 ≤ u))) (frac (by omega : 731 ≤ t))))
    have bound : 64386070010886049 * (624*(1+r)*(1+p)*(1+q)*(1+s)*(1+u)*(1+t)) ≤ 40563168989249028096 * (r*p*q*s*u*t) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab
    omega
  have hiu : u ≤ 859 := by
    by_contra! h
    have raw := (Nat.mul_le_mul_left 624 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (frac (by omega : 541 ≤ r)) (frac (by omega : 547 ≤ p))) (frac (by omega : 557 ≤ q))) (frac (by omega : 563 ≤ s))) (frac (by omega : 859 ≤ u))) (frac (by omega : 859 ≤ t))))
    have bound : 68475389161247017 * (624*(1+r)*(1+p)*(1+q)*(1+s)*(1+u)*(1+t)) ≤ 43139453604201676800 * (r*p*q*s*u*t) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab
    omega
  have hit : t ≤ 1748 := by
    by_contra! h
    have raw := (Nat.mul_le_mul_left 624 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (frac (by omega : 541 ≤ r)) (frac (by omega : 547 ≤ p))) (frac (by omega : 557 ≤ q))) (frac (by omega : 563 ≤ s))) (frac (by omega : 569 ≤ u))) (frac (by omega : 1748 ≤ t))))
    have bound : 92300037220698484 * (624*(1+r)*(1+p)*(1+q)*(1+s)*(1+u)*(1+t)) ≤ 58149020391612733440 * (r*p*q*s*u*t) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab
    omega
  have gap : r+12 ≤ s := by
    by_contra! hx
    have hle : s ≤ 597 := by omega
    have classify (x : ℕ) (lower : 541 ≤ x) (upper : x ≤ 597) (prime : x.Prime) :
        x = 541 ∨ x = 547 ∨ x = 557 ∨ x = 563 ∨ x = 569 ∨ x = 571 ∨ x = 577 ∨ x = 587 ∨ x = 593 := by
      interval_cases x <;> first | omega | norm_num at prime
    have ar := classify r lr (by omega) R
    have ap := classify p (by omega) (by omega) P
    have aq := classify q (by omega) (by omega) Q
    have as' := classify s (by omega) hle S
    omega
  let f : Finset ℕ := {r,p,q,s,u}
  have nrp : r ≠ p := by omega
  have nrq : r ≠ q := by omega
  have nrs : r ≠ s := by omega
  have nru : r ≠ u := by omega
  have npq : p ≠ q := by omega
  have nps : p ≠ s := by omega
  have npu : p ≠ u := by omega
  have nqs : q ≠ s := by omega
  have nqu : q ≠ u := by omega
  have nsu : s ≠ u := by omega
  have mf : mass f = r*p*q*s*u := by
    simp [mass,f,nrp,nrq,nrs,nru,npq,nps,npu,nqs,nqu,nsu]
    ring
  have cf : f.card = 5 := by simp [f,nrp,nrq,nrs,nru,npq,nps,npu,nqs,nqu,nsu]
  have hf : ∀ i ∈ f, i.Prime ∧ 541 ≤ i ∧ i ≤ 859 := by
    simp only [f,mem_insert,mem_singleton]
    rintro i (rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by assumption,by omega,by omega⟩
  refine conclude (r:=r) (p:=p) (q:=q) (s:=s) (u:=u) (t:=t) hf ?_ cf rfl lr hr gap his hiu hit
    (by omega) (by omega) (by omega) (by omega) (by omega) mf ct.symm _ (by rw [mf]) hw.1.pos ?_ hw
  · rw [mf]; apply Nat.Coprime.symm; simp only [Nat.coprime_mul_iff_right]; tauto
  · intro E eq pos
    have raw := Nat.mul_le_mul_right (1+t) (Nat.mul_le_mul_left 624 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (frac (by omega : 541 ≤ r)) (frac (by omega : 547 ≤ p))) (frac (by omega : 557 ≤ q))) (frac (by omega : 563 ≤ s))) (frac (by omega : 569 ≤ u))))
    have bound : 52803224954633 * (624*(1+r)*(1+p)*(1+q)*(1+s)*(1+u)*(1+t)) ≤ 33247009943746560 * (r*p*q*s*u) + 33247009943746560 * (r*p*q*s*u*t) := by
      convert raw using 1 <;> ring
    have ll := Nat.mul_le_mul_left (r*p*q*s*u) ht
    rw [mul_comm _ 571] at ll
    have odd := (((((R.odd_of_ne_two (by omega)).mul (P.odd_of_ne_two (by omega))).mul
      (Q.odd_of_ne_two (by omega))).mul (S.odd_of_ne_two (by omega))).mul
      (U.odd_of_ne_two (by omega))).mul (T.odd_of_ne_two (by omega))
    obtain ⟨k,hk⟩ := odd
    rw [mf]
    simp only [mul_assoc] at total bound eq hk ll ⊢
    omega

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro xs ys upper h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, _, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, _, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, _, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain rfl := List.forall₂_nil_left_iff.mp hs3
  obtain ⟨⟨r,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨q,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨u,e⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨t,f⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain rfl := List.length_eq_zero_iff.mp hl6
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hr, _, R, _, ha, hp, _, P, _, hb, hq, _, Q, _, hc, hs, _, S, _, hd, hu, _, U, _, he, ht, _, T, _, hf, _⟩
  have up : r ≤ 586 := by simp at upper; omega
  intro n hn hw _

  have h0 : 2 = e0 := he0 rfl
  have h1 : 1 = e1 := he1 rfl
  have h2 : 1 = e2 := he2 rfl
  subst e0 e1 e2
  have en : n = 315 * (r^a*p^b*q^c*s^d*u^e*t^f) := by
    simp [n]; ring
  have low : 315 * 541^(a+b+c+d+e+f) ≤ n := by
    rw [en, pow_add, pow_add, pow_add, pow_add, pow_add]
    gcongr <;> omega
  have lim : a+b+c+d+e+f < 7 := by
    by_contra! hg
    have ll := Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right (by decide : 0 < 541) hg)
    omega
  rw [en,show a=1 by omega,show b=1 by omega,show c=1 by omega,
    show d=1 by omega,show e=1 by omega,show f=1 by omega] at hw
  simp only [pow_one] at hw
  exact arithmetic (r:=r) (p:=p) (q:=q) (s:=s) (u:=u) (t:=t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R P Q S U T hw

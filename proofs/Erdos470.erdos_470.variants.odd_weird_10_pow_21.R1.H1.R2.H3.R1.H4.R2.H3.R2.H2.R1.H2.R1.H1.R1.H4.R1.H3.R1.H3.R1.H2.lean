import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
/-
Credit: Astra 6.3 Medium.
Erdős 470, the bounded odd weird number problem (Fang 2022).
Here the small primes give 1155 and the five remaining primes are all
at least 1811. The size bound forces all exponents to be one.

Write E = σ(n) - 2n. It suffices to realize E as a sum of distinct
proper divisors, since their complement then has sum n. Abundance
bounds the largest prime by 2600 and E by the product of the five
large primes. Small E is handled by congruences and divisors of 1155.

For the rest, start with divisors of 1155 and five prime singletons.
Their subset sums cover the whole interval between 1158 and their sum
minus 1158. Maximize the sum of a divisor set with that property.
Every divisor small enough to preserve the interval must already be
in the set. Grouping divisors by how many large primes they contain
then raises the guaranteed sum successively through four layers.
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

private def base : Finset ℕ := {385,231,165,105,77,55,35,33,21,15,11,7,5,3,1}
private lemma base_band : band base 3 := by
  unfold base
  iterate 11 apply add_band (by decide) _ (by decide)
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

private def allB := insert 1155 base
private lemma base_hit {i : ℕ} (h : (3 ≤ i ∧ i ≤ 1146) ∨ (1158 ≤ i ∧ i ≤ 2301)) :
    hits allB i := by
  have b : wt base = 1149 := by decide
  rcases h with h|h
  · exact old_hit (base_band i h.1 (by omega))
  · rw [show i=1155+(i-1155) by omega]
    exact add_hit (by decide : 1155 ∉ base) (base_band _ (by omega) (by omega))

private lemma seed {r t : ℕ} (hr : 1811 ≤ r) (hr' : r ≤ 1870)
    (ht : r+12 ≤ t) (ht' : t ≤ 2600) :
    band (insert t (insert r allB)) 1158 := by
  have small (x : ℕ) (hx : 1811 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 1155 := by decide
    intro he; have := h x he; omega
  have nr := small r hr
  have nt : t ∉ insert r allB := by simp [small t (by omega),show t ≠ r by omega]
  intro i lo hi
  rw [show wt (insert t (insert r allB)) = t + wt (insert r allB) from sum_insert nt,
      show wt (insert r allB) = r + wt allB from sum_insert nr,
      show wt allB = 2304 by decide] at hi
  by_cases h : i ≤ 2301
  · exact old_hit (old_hit (base_hit (by omega)))
  by_cases h1 : i ≤ r+1146
  · rw [show i=r+(i-r) by omega]
    exact old_hit (add_hit nr (base_hit (by omega)))
  by_cases h2 : i ≤ t+1146
  · rw [show i=t+(i-t) by omega]
    exact add_hit nt (old_hit (base_hit (by omega)))
  by_cases h3 : i ≤ r+2301
  · rw [show i=r+(i-r) by omega]
    exact old_hit (add_hit nr (base_hit (by omega)))
  by_cases h4 : i ≤ t+2301
  · rw [show i=t+(i-t) by omega]
    exact add_hit nt (old_hit (base_hit (by omega)))
  rw [show i=t+(r+(i-t-r)) by omega]
  exact add_hit nt (add_hit nr (base_hit (by omega)))


private def mass (u : Finset ℕ) := ∏ x ∈ u, x
private def weight (v : Finset (Finset ℕ)) := ∑ u ∈ v, mass u
private lemma layer {s f : Finset ℕ} {k : ℕ} (_hk : k ≤ 4)
    (hf : ∀ p ∈ f, p.Prime ∧ 1811 ≤ p ∧ p ≤ 2600)
    (hc : (mass f).Coprime 1155)
    (hs : ∀ d, d ∣ 1155 * mass f → d + 2316 ≤ wt s → d ∈ s)
    (start : ∀ u ∈ f.powersetCard k, mass u + 2316 ≤ wt s)
    (raw : ∀ u ∈ f.powersetCard k, 3 * mass u ≤ weight (f.powersetCard k))
    (ratio : ∀ u ∈ f.powersetCard k, 3 * mass u + 2316 ≤ wt s ∨ 3 * mass u + 2316 ≤ weight (f.powersetCard k))
    (big : 9000 ≤ weight (f.powersetCard k)) :
    1149 * weight (f.powersetCard k) ≤ wt s := by
  let v := f.powersetCard k
  have dv (u) (hu : u ∈ v) : mass u ∣ mass f :=
    prod_dvd_prod_of_subset _ _ _ (mem_powersetCard.mp hu).1
  have pos (u) (hu : u ∈ v) : 0 < mass u :=
    prod_pos fun i hi => (hf _ ((mem_powersetCard.mp hu).1 hi)).1.pos
  have aux (c : Finset ℕ) (hd : ∀ a ∈ c, a ∣ 1155)
      (hb : ∀ a ∈ c, ∀ u ∈ v, a * mass u + 2316 ≤ wt s) :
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
      (hd : ∀ a ∈ c, a ∣ 1155 ∧ a ≤ b)
      (h : ∀ u ∈ v, b * mass u + 2316 ≤ wt s) : m * weight v ≤ wt s := by
    rw [← hc']
    apply aux c (fun a ha => (hd a ha).1)
    exact fun a ha u hu => le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (hd a ha).2) _) (h u hu)
  change 9000 ≤ weight v at big
  have w1 := expand {1} 1 1 (by decide) (by decide) (by simpa only [one_mul] using start)
  have w4 := expand {1,3} 4 3 (by decide) (by decide) (fun u hu => by have := ratio u hu; change 3 * mass u + 2316 ≤ wt s ∨ 3 * mass u + 2316 ≤ weight v at this; omega)
  have w16 := expand {1,3,5,7} 16 7 (by decide) (by decide)
    (fun u hu => by have := raw u hu; change 3 * mass u ≤ weight v at this; omega)
  have w105 := expand {1,3,5,7,11,15,21,33,35} 131 35 (by decide) (by decide)
    (fun u hu => by have := raw u hu; change 3 * mass u ≤ weight v at this; omega)
  exact expand base 1149 385 (by decide) (by decide)
    (fun u hu => by have := raw u hu; change 3 * mass u ≤ weight v at this; omega)


private lemma collect {s f : Finset ℕ} (hf : ∀ p ∈ f, p.Prime ∧ 1811 ≤ p ∧ p ≤ 2600)
    (hc : (mass f).Coprime 1155) (cf : f.card = 5)
    (hs : ∀ d, d ∣ 1155 * mass f → d + 2316 ≤ wt s → d ∈ s)
    (seedSize : 11000 ≤ wt s) : mass f + 1158 ≤ wt s := by
  have bounds (k) (u) (hu : u ∈ f.powersetCard k) :
      1811^k ≤ mass u ∧ mass u ≤ 2600^k := by
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hu
    rw [← size, ← prod_const, ← prod_const]
    exact ⟨prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (hf i (sub hi)).2.1),
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (hf i (sub hi)).2.2)⟩
  have lower (k) : ((5 : ℕ).choose k)*1811^k ≤ weight (f.powersetCard k) := by
    have h := card_nsmul_le_sum (f.powersetCard k) mass (1811^k)
      (fun u hu => (bounds k u hu).1)
    simpa [card_powersetCard, cf, weight] using h
  have first := layer (k:=1) (by decide) hf hc hs
    (fun u hu => by have := (bounds 1 u hu).2; omega)
    (fun u hu => by have h := (bounds 1 u hu).2; have := lower 1; norm_num [Nat.choose] at this; omega)
    (fun u hu => Or.inl (by have := (bounds 1 u hu).2; omega))
    (by have := lower 1; norm_num [Nat.choose] at this; omega)
  have step (k : ℕ) (hk : k ≤ 4) (h0 : 2600^k + 2316 ≤ wt s)
      (ratio : ∀ u ∈ f.powersetCard k, 3*mass u + 2316 ≤ weight (f.powersetCard k))
      (big : 9000 ≤ weight (f.powersetCard k)) :
      1149 * weight (f.powersetCard k) ≤ wt s :=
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
  have third := step 3 (by decide) (by omega)
    (fun u hu => by have := (bounds 3 u hu).2; omega) (by omega)
  have comp (u) (hu : u ∈ f.powersetCard 4) :
      1811*mass u ≤ mass f ∧ mass f ≤ 2600*mass u := by
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hu
    have hu' : f \ u ∈ f.powersetCard 1 := mem_powersetCard.mpr
      ⟨sdiff_subset, by rw [card_sdiff_of_subset sub,cf,size]⟩
    have he : mass (f \ u) * mass u = mass f := prod_sdiff sub
    rw [← he]
    have h := bounds 1 _ hu'
    simp only [pow_one] at h
    exact ⟨Nat.mul_le_mul_right _ h.1,Nat.mul_le_mul_right _ h.2⟩
  have wc : 5 * mass f ≤ 2600 * weight (f.powersetCard 4) := by
    have h := sum_le_sum (s := f.powersetCard 4) (fun u hu => (comp u hu).2)
    simpa [weight,← Finset.mul_sum,card_powersetCard,cf,Nat.choose] using h
  have fourth := step 4 (by decide) (by omega)
    (fun u hu => by have := comp u hu; omega) (by omega)
  omega


private lemma conclude {r p q s t : ℕ} {f : Finset ℕ}
    (hf : ∀ i ∈ f, i.Prime ∧ 1811 ≤ i ∧ i ≤ 2600)
    (hc : (mass f).Coprime 1155) (cf : f.card = 5)
    (hmem : f = {r,p,q,s,t})
    (lr : 1811 ≤ r) (hr : r ≤ 1870) (rt : r+12 ≤ t) (ht : t ≤ 2600)
    (rp : r < p) (pq : p < q) (qs : q < s) (st : s < t)
    (n : ℕ) (hn : n = 1155 * mass f) (hnp : 0 < n)
    (he : ∀ E, wt n.properDivisors = n+E → 0 < E → 6 ∣ E ∧ E%4 = 2 ∧ E ≤ mass f)
    (hw : n.Weird) : False := by
  let a := insert t (insert r allB)
  let b := insert p a
  let c := insert q b
  let d := insert s c
  have sm (x : ℕ) (hx : 1811 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 1155 := by decide
    intro hx'; have := h x hx'; omega
  have nr := sm r lr
  have nt : t ∉ insert r allB := by simp [sm t (by omega),show t ≠ r by omega]
  have np : p ∉ a := by simp [a,sm p (by omega)]; omega
  have nq : q ∉ b := by simp [b,a,sm q (by omega)]; omega
  have ns : s ∉ c := by simp [c,b,a,sm s (by omega)]; omega
  have wa : wt a = t+r+2304 := by
    unfold a wt
    rw [sum_insert nt, sum_insert nr,show (∑ x ∈ allB, x)=2304 by decide]; omega
  have wb : wt b = p+wt a := sum_insert np
  have wc : wt c = q+wt b := sum_insert nq
  have wd : wt d = s+wt c := sum_insert ns
  have ba : band a 1158 := seed lr hr rt ht
  have bb : band b 1158 := add_band np ba (by omega)
  have bc : band c 1158 := add_band nq bb (by omega)
  have bd : band d 1158 := add_band ns bc (by omega)
  have fd (x) (hx : x ∈ f) : x ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => i) hx) _
  have sub : d ⊆ n.divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hnp.ne'⟩
    simp only [d,c,b,a,mem_insert] at hx
    by_cases ha : x ∈ allB
    · have h : ∀ j ∈ allB, j ∣ 1155 := by decide
      rw [hn]; exact dvd_mul_of_dvd_left (h _ ha) _
    · apply fd; rw [hmem]; simp only [mem_insert,mem_singleton]; tauto
  classical
  let family := n.divisors.powerset.filter (fun u => band u 1158)
  classical
  have hm : d ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,bd⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨d,hm⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have mx := maxz d hm
  have closed (x) (hx : x ∣ 1155 * mass f) (bound : x + 2316 ≤ wt z) : x ∈ z := by
    rw [← hn] at hx
    by_contra hnz
    have hxi : x ∈ n.divisors := Nat.mem_divisors.mpr ⟨hx,hnp.ne'⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx hnp
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := collect hf hc cf closed (by omega)
  have abundant : n < wt n.properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  obtain ⟨h6,h4,hu⟩ := he E hE (by omega)
  have rep : ∃ w ⊆ n.divisors, wt w = E := by
    by_cases big : 1158 ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · have h : E ≤ 1146 := by omega
      obtain ⟨w,hw',e⟩ := base_hit (i := E) (by omega)
      refine ⟨w,hw'.trans ?_,e⟩
      exact Subset.trans (by intro x hx; simp [d,c,b,a,hx]) sub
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


private lemma sigma_mul {a b : ℕ} (hc : a.Coprime b) :
    wt (a*b).divisors = wt a.divisors * wt b.divisors := hc.sum_divisors_mul

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : wt p.divisors = 1+p := by
  simpa [wt, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) hp)

private lemma product_bound {r p q s t b : ℕ} (hr : 1811 ≤ r) (hp : 1811 ≤ p)
    (hq : 1811 ≤ q) (hs : 1811 ≤ s) (ht : b ≤ t) :
    (1811^4*b)*(2304*(1+r)*(1+p)*(1+q)*(1+s)*(1+t)) ≤
      (2304*1812^4*(b+1))*(r*p*q*s*t) := by
  have h (x : ℕ) (hx : 1811 ≤ x) : 1811*(1+x) ≤ 1812*x := by omega
  have g : b*(1+t) ≤ (b+1)*t := by nlinarith
  have hh := Nat.mul_le_mul_left 2304 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (h _ hr) (h _ hp)) (h _ hq)) (h _ hs)) g)
  convert hh using 1 <;> ring

private lemma large_cop {p : ℕ} (h : p.Prime) (l : 1811 ≤ p) : Nat.Coprime 1155 p :=
  (h.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 1155) he; omega)).symm

set_option maxHeartbeats 1200000 in
private lemma arithmetic {r p q s t : ℕ}
    (lr : 1811 ≤ r) (hr : r ≤ 1870) (rt : r+12 ≤ t)
    (rp : r < p) (pq : p < q) (qs : q < s) (st : s < t)
    (R : r.Prime) (P : p.Prime) (Q : q.Prime) (S : s.Prime) (T : t.Prime)
    (hw : (1155 * (r*p*q*s*t)).Weird) : False := by
  have cr := large_cop R lr
  have cp := large_cop P (by omega)
  have cq := large_cop Q (by omega)
  have cs := large_cop S (by omega)
  have ct := large_cop T (by omega)
  have sigma : wt (1155 * (r*p*q*s*t)).divisors = 2304*(1+r)*(1+p)*(1+q)*(1+s)*(1+t) := by
    rw [sigma_mul (show Nat.Coprime 1155 (r*p*q*s*t) by
          simp only [Nat.coprime_mul_iff_right]; tauto),
        sigma_mul (show Nat.Coprime (r*p*q*s) t by
          simp only [Nat.coprime_mul_iff_left, Nat.coprime_primes R T, Nat.coprime_primes P T,
            Nat.coprime_primes Q T,Nat.coprime_primes S T]; omega),
        sigma_mul (show Nat.Coprime (r*p*q) s by
          simp only [Nat.coprime_mul_iff_left, Nat.coprime_primes R S,Nat.coprime_primes P S,
            Nat.coprime_primes Q S]; omega),
        sigma_mul (show Nat.Coprime (r*p) q by
          simp only [Nat.coprime_mul_iff_left, Nat.coprime_primes R Q,Nat.coprime_primes P Q]; omega),
        sigma_mul ((Nat.coprime_primes R P).mpr rp.ne),
        sigma_prime R,sigma_prime P,sigma_prime Q,sigma_prime S,sigma_prime T]
    have b : wt (Nat.divisors 1155) = 2304 := by
      change wt (Nat.divisors (3*5*7*11)) = _
      rw [sigma_mul (by decide : Nat.Coprime (3*5*7) 11),
        sigma_mul (by decide : Nat.Coprime (3*5) 7), sigma_mul (by decide : Nat.Coprime 3 5),
        sigma_prime (by decide : Nat.Prime 3), sigma_prime (by decide : Nat.Prime 5),
        sigma_prime (by decide : Nat.Prime 7), sigma_prime (by decide : Nat.Prime 11)]
    rw [b]; ring
  have total : wt (1155 * (r*p*q*s*t)).properDivisors + 1155 * (r*p*q*s*t) =
      2304*(1+r)*(1+p)*(1+q)*(1+s)*(1+t) :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm.trans sigma
  have ab : 1155*(r*p*q*s*t) < wt (1155 * (r*p*q*s*t)).properDivisors := hw.1
  have ht : t ≤ 2600 := by
    by_contra! h
    have b := product_bound lr (by omega : 1811 ≤ p) (by omega : 1811 ≤ q)
      (by omega : 1811 ≤ s) (by omega : 2600 ≤ t)
    simp only [mul_assoc] at total b ab
    omega
  let f : Finset ℕ := {r,p,q,s,t}
  have mf : mass f = r*p*q*s*t := by
    simp [mass,f,ne_of_lt rp,ne_of_lt pq,ne_of_lt qs,ne_of_lt st,ne_of_lt (rp.trans pq),
      ne_of_lt (pq.trans qs),ne_of_lt (qs.trans st),ne_of_lt (rp.trans (pq.trans qs)),
      ne_of_lt (pq.trans (qs.trans st)),ne_of_lt (rp.trans (pq.trans (qs.trans st)))]
    ring
  have cf : f.card = 5 := by
    simp [f,ne_of_lt rp,ne_of_lt pq,ne_of_lt qs,ne_of_lt st,ne_of_lt (rp.trans pq),
      ne_of_lt (pq.trans qs),ne_of_lt (qs.trans st),ne_of_lt (rp.trans (pq.trans qs)),
      ne_of_lt (pq.trans (qs.trans st)),ne_of_lt (rp.trans (pq.trans (qs.trans st)))]
  have hf : ∀ i ∈ f, i.Prime ∧ 1811 ≤ i ∧ i ≤ 2600 := by
    simp only [f,mem_insert,mem_singleton]
    rintro i (rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by assumption,by omega,by omega⟩
  refine conclude hf ?_ cf rfl lr hr rt ht rp pq qs st _ (by rw [mf]) hw.1.pos ?_ hw
  · rw [mf]; exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right cr cp) cq) cs) ct).symm
  · intro E eq pos
    have b := product_bound lr (by omega : 1811 ≤ p) (by omega : 1811 ≤ q)
      (by omega : 1811 ≤ s) (by omega : 1811 ≤ t)
    have odd := ((((R.odd_of_ne_two (by omega)).mul (P.odd_of_ne_two (by omega))).mul
      (Q.odd_of_ne_two (by omega))).mul (S.odd_of_ne_two (by omega))).mul (T.odd_of_ne_two (by omega))
    obtain ⟨k,hk⟩ := odd
    rw [mf]
    simp only [mul_assoc] at total b eq hk ⊢
    omega

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, _, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, _, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, _, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, _, he3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,a⟩, _, ⟨R, rfl, ha, _⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,b⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨s,d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,e⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, P, _, hb, hq, _, Q, _, hc, hs, _, S, _, hd, ht, _, T, _, he, _⟩
  intro n hn hw _
  change 1 ≤ a at ha
  have h0 : 1 = e0 := he0 rfl
  have h1 : 1 = e1 := he1 rfl
  have h2 : 1 = e2 := he2 rfl
  have h3 : 1 = e3 := he3 rfl
  subst e0 e1 e2 e3
  have en : n = 1155 * (1867^a*p^b*q^c*s^d*t^e) := by
    simp [n]; ring
  have low : 1155 * 1811^(a+b+c+d+e) ≤ n := by
    rw [en, pow_add, pow_add, pow_add, pow_add]
    gcongr <;> omega
  have lim : a+b+c+d+e < 6 := by
    by_contra! hg
    have ll := Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right (by decide : 0 < 1811) hg)
    omega
  rw [en,show a=1 by omega,show b=1 by omega,show c=1 by omega,
    show d=1 by omega,show e=1 by omega] at hw
  simp only [pow_one] at hw
  have gap : 1867 + 12 ≤ t := by
    by_contra! heq
    have h1 : p ≠ 1869 := by rintro rfl; norm_num at P
    have h2 : p ≠ 1870 := by rintro rfl; norm_num at P
    have h3 : s ≠ 1875 := by rintro rfl; norm_num at S
    have h4 : s ≠ 1876 := by rintro rfl; norm_num at S
    omega
  exact arithmetic (r:=1867) (p:=p) (q:=q) (s:=s) (t:=t)
    (by decide) (by decide) gap (by omega) (by omega) (by omega) (by omega) R P Q S T hw

import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-
Proof by Astra 6.3 Medium. The initial subset-sum lemmas are shared
with Astra3. We grow a maximal interval of attainable sums by using
scaled copies of the proper divisors of 13300266105. Each copy is checked
against the sum of its preceding terms. Their total forces every
proper divisor into the interval construction, even with repeated
prime factors. Congruences modulo 3 and 4 cover the small excess.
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

private lemma seed {r t : ℕ} (hr : 330 ≤ r) (hr' : r ≤ 420)
    (ht : r+12 ≤ t) (ht' : t ≤ 500) :
    band (insert t (insert r allB)) 318 := by
  have small (x : ℕ) (hx : 330 ≤ x) : x ∉ allB := by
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

/-- Ordered proper divisors which, when multiplied by m, expand a maximal
band. The small entries are admitted using the initial weight. Later
entries fit because of the sum of the preceding ones. -/
private def checks (D : ℕ) : ℕ → ℕ → List ℕ → Bool
  | w, _, [] => decide (10000000000 ≤ w)
  | w, p, d::ds => decide (p < d ∧ d < D ∧ d ∣ D ∧ (d ≤ 500 ∨ d+636 ≤ w)) &&
      checks D (w+d) d ds

private lemma expand {D n : ℕ} {l : List ℕ} {z : Finset ℕ}
    (hc : checks D 0 0 l = true)
    (closed : ∀ d ∈ n.properDivisors, d+636 ≤ wt z → d ∈ z)
    (m : ℕ) (hm : 0 < m) (hd : m*D ∣ n) (hn : 0 < n)
    (h0 : m*500+636 ≤ wt z) : m*10000000000 ≤ wt z := by
  suffices aux : ∀ (ds : List ℕ) (w p : ℕ) (t : Finset ℕ), checks D w p ds = true →
      t ⊆ z → wt t = m*w → (∀ a ∈ t, a ≤ m*p) → m*10000000000 ≤ wt z by
    exact aux l 0 0 ∅ hc (empty_subset _) (by simp [wt]) (by simp)
  intro ds
  induction ds with
  | nil =>
    intro w p t hv ht hw _
    simp only [checks,decide_eq_true_eq] at hv
    exact le_trans (Nat.mul_le_mul_left m hv) (hw ▸ (sum_le_sum_of_subset ht (f := fun i => i) : wt t ≤ wt z))
  | cons d ds ih =>
    intro w p t hv ht hw hp
    rw [checks, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hl,hu,hdiv,fit⟩,rest⟩ := hv
    have hlt := Nat.mul_lt_mul_of_pos_left hl hm
    have hnew : m*d ∉ t := fun h => hlt.not_ge (hp _ h)
    have hz : m*d ∈ z := by
      apply closed
      · exact Nat.mem_properDivisors.mpr ⟨dvd_trans (Nat.mul_dvd_mul_left m hdiv) hd,
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hu hm) (Nat.le_of_dvd hn hd)⟩
      · rcases fit with h|h
        · have := Nat.mul_le_mul_left m h
          omega
        have h1 := Nat.mul_le_mul_left m h
        rw [mul_add] at h1
        have h2 : wt t ≤ wt z := sum_le_sum_of_subset ht
        omega
    apply ih (w+d) d (insert (m*d) t) rest (insert_subset hz ht)
    · unfold wt
      rw [sum_insert hnew, mul_add,add_comm]
      exact congrArg (· + m*d) hw
    · intro a ha
      rcases mem_insert.mp ha with rfl|h
      · exact le_rfl
      exact (hp _ h).trans hlt.le

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private lemma coverage {D n x y : ℕ} {l : List ℕ} {z : Finset ℕ}
    (hc : checks D 0 0 l = true) (lo : 10000000000 ≤ D) (hi : D ≤ 18000000000)
    (closed : ∀ d ∈ n.properDivisors, d+636 ≤ wt z → d ∈ z)
    (hseed : 1200 ≤ wt z) (hx : 330 ≤ x) (hy : x ≤ y)
    (hd : x*y*D ∣ n) (hn : 0 < n) (hlim : n < 10^21) :
    n.properDivisors ⊆ z := by
  have sm := lt_of_le_of_lt (Nat.le_of_dvd hn hd) hlim
  have sm' := lt_of_le_of_lt (Nat.mul_le_mul_left (x*y) lo) sm
  have hx' : x ≤ 1000000 := by
    by_contra! h
    have := Nat.mul_le_mul h.le (le_trans h.le hy)
    omega
  have hy' : y ≤ 400000000 := by
    have := Nat.mul_le_mul_right y hx
    omega
  have hxy : 100000 ≤ x*y := le_trans (by decide : 100000 ≤ 330*330)
    (Nat.mul_le_mul hx (le_trans hx hy))
  have hD := dvd_trans (dvd_mul_left D (x*y)) hd
  have hbase := expand hc closed 1 (by decide) (by simpa using hD) hn (by omega)
  have hxD := expand hc closed x (by omega)
    (dvd_trans (Nat.mul_dvd_mul (dvd_mul_right x y) (dvd_refl D)) hd) hn (by omega)
  have hyD := expand hc closed y (by omega)
    (dvd_trans (Nat.mul_dvd_mul (dvd_mul_left y x) (dvd_refl D)) hd) hn (by omega)
  have hxyD := expand hc closed (x*y) (by omega) hd hn (by
    have := Nat.mul_le_mul_right y hx'
    omega)
  obtain ⟨u,hu⟩ := hd
  have ub : u ≤ 1000000 := by
    have hh := Nat.mul_le_mul_right u (Nat.mul_le_mul hxy lo)
    omega
  have up : 0 < u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at hu
    omega
  have hi' : 0 < x*y*u := Nat.mul_pos (by omega) up
  have eq : n = x*y*u*D := by rw [hu,mul_right_comm]
  have hfull := expand hc closed (x*y*u) hi' (by rw [← eq]) hn (by
    have := Nat.mul_le_mul_left (x*y) ub
    omega)
  intro d h
  apply closed _ h
  have hh := Nat.mul_le_mul_left (x*y*u) hi
  obtain ⟨hd',hlt⟩ := Nat.mem_properDivisors.mp h
  obtain ⟨k,hk⟩ := hd'
  have kl : 2 ≤ k := by
    by_contra! hk'
    interval_cases k <;> simp at hk <;> omega
  have := Nat.mul_le_mul_left d kl
  omega

private lemma conclude {D n x y r t : ℕ} {l : List ℕ}
    (hc : checks D 0 0 l = true) (lo : 10000000000 ≤ D) (hi : D ≤ 18000000000)
    (hr : 330 ≤ r) (hr' : r ≤ 420) (ht : r+12 ≤ t) (ht' : t ≤ 500)
    (hrd : r ∣ D) (htd : t ∣ D) (h315 : 315 ∣ D)
    (hx : 330 ≤ x) (hy : x ≤ y)
    (hd : x*y*D ∣ n) (hlim : n < 10^21) (hw : n.Weird)
    (odd : Odd n) (sig : 624 ∣ wt n.divisors) : False := by
  have hn := hw.pos
  have hD := dvd_trans (dvd_mul_left D (x*y)) hd
  have large := le_trans lo (Nat.le_of_dvd hn hD)
  let a := insert t (insert r allB)
  have sm (x : ℕ) (h : 330 ≤ x) : x ∉ allB := by
    have b : ∀ j ∈ allB, j ≤ 315 := by decide
    intro h'; have := b x h'; omega
  have nr := sm r hr
  have nt : t ∉ insert r allB := by simp [sm t (by omega),show t ≠ r by omega]
  have wa : wt a = t+(r+624) := by
    unfold a wt
    rw [sum_insert nt, sum_insert nr,show (∑ x ∈ allB, x)=624 by decide]
  have ba : band a 318 := seed hr hr' ht ht'
  have sub : a ⊆ n.properDivisors := by
    intro d hd'
    apply Nat.mem_properDivisors.mpr
    simp only [a,mem_insert] at hd'
    rcases hd' with rfl|rfl|h
    · exact ⟨dvd_trans htd hD, by omega⟩
    · exact ⟨dvd_trans hrd hD, by omega⟩
    have hd315 : ∀ j ∈ allB, j ∣ 315 ∧ j ≤ 315 := by decide
    obtain ⟨h1,h2⟩ := hd315 d h
    exact ⟨dvd_trans h1 (dvd_trans h315 hD),by omega⟩
  classical
  let family := n.properDivisors.powerset.filter (fun u => band u 318)
  have hm : a ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,ba⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨a,hm⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have mx := maxz a hm
  have closed (d) (hd' : d ∈ n.properDivisors) (bound : d+636 ≤ wt z) : d ∈ z := by
    by_contra hnz
    have hh := maxz (insert d z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hd' hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd').1 hn
    rw [show wt (insert d z) = d + wt z from sum_insert hnz] at hh
    omega
  have eq := Finset.Subset.antisymm hsub (coverage hc lo hi closed (by omega) hx hy hd hn hlim)
  rw [eq] at bz
  have abundant : n < wt n.properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have three : 3 ∣ n := dvd_trans (by decide : 3 ∣ 315) (dvd_trans h315 hD)
    have hs : wt n.divisors = wt n.properDivisors + n := Nat.sum_divisors_eq_sum_properDivisors_add_self
    obtain ⟨u,hu⟩ := odd
    omega
  have rep : hits n.properDivisors E := by
    rcases he.2 with small|big
    · obtain ⟨w,h,e⟩ := base_hit (i := E) (by omega)
      exact ⟨w,h.trans ((by intro i hi; simp [a,hi] : allB ⊆ a).trans sub),e⟩
    exact bz E big (by omega)
  obtain ⟨w,hw',e⟩ := rep
  apply hw.2
  refine ⟨hn, n.properDivisors \ w, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun i => i) hw'
  unfold wt at e hE
  omega

private lemma prime_cop {x : ℕ} (hx : x.Prime) (h : 330 ≤ x) : Nat.Coprime 315 x :=
  (hx.coprime_iff_not_dvd.mpr (fun h' => by have := Nat.le_of_dvd (by decide : 0 < 315) h'; omega)).symm

private lemma sigma_factor (b : ℕ) (hc : Nat.Coprime 315 b) :
    624 ∣ wt (315*b).divisors := by
  have hs : wt (315*b).divisors = wt (315:ℕ).divisors * wt b.divisors := hc.sum_divisors_mul
  rw [hs, show wt (315:ℕ).divisors = 624 by decide]
  exact dvd_mul_right _ _

private lemma verified : ∃ l, checks 13300266105 0 0 l = true := by
  exact ⟨[1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 337, 349, 359, 1011, 1047, 1077, 1685, 1745, 1795, 2359, 2443, 2513, 3033, 3141, 3231, 5055, 5235, 5385, 7077, 7329, 7539, 11795, 12215, 12565, 15165, 15705, 16155, 21231, 21987, 22617, 35385, 36645, 37695, 106155, 109935, 113085, 117613, 120983, 125291, 352839, 362949, 375873, 588065, 604915, 626455, 823291, 846881, 877037, 1058517, 1088847, 1127619, 1764195, 1814745, 1879365, 2469873, 2540643, 2631111, 4116455, 4234405, 4385185, 5292585, 5444235, 5638095, 7409619, 7621929, 7893333, 12349365, 12703215, 13155555, 37048095, 38109645, 39466665, 42223067, 126669201, 211115335, 295561469, 380007603, 633346005, 886684407, 1477807345, 1900038015, 2660053221, 4433422035], by decide⟩

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨hp0, rfl, h0, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨hp1, rfl, h1, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨hp2, rfl, h2, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨hp3, rfl, h3, he3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4, e4⟩, _, ⟨hp4, rfl, h4, he4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5, e5⟩, _, ⟨hp5, rfl, h5, he5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨x,f⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨y,g⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx, _, hpX, hoX, hf, hy, _, hpY, hoY, hg, _⟩
  change 361 ≤ x at hx
  have eq0 : 2 = e0 := he0 rfl
  have eq1 : 1 = e1 := he1 rfl
  have eq2 : 1 = e2 := he2 rfl
  subst e0 e1 e2
  change 0 < e3 at h3
  change 0 < e4 at h4
  change 0 < e5 at h5
  intro n hn hw _
  let b := 337^e3*349^e4*359^e5*x^f*y^g
  have eq : n = 315*b := by
    dsimp only [n,b]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  obtain ⟨l,hc⟩ := verified
  refine conclude (x := x) (y := y) (r := 337) (t := 359) hc (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) ?_ hn hw ?_ ?_
  · rw [eq, show x*y*13300266105 = 315*(337*349*359*x*y) by ring]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_pow_self _ h3.ne') (dvd_pow_self _ h4.ne')) (dvd_pow_self _ h5.ne'))
      (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hg.ne'))
  · rw [eq]
    exact Odd.mul (by decide : Odd 315)
      (((((by decide : Odd 337).pow).mul ((by decide : Odd 349).pow)).mul
        ((by decide : Odd 359).pow)).mul hoX.pow |>.mul hoY.pow)
  · rw [eq]
    exact sigma_factor b (((((prime_cop hp3 (by dsimp; decide)).pow_right _).mul_right
      ((prime_cop hp4 (by dsimp; decide)).pow_right _)).mul_right
      ((prime_cop hp5 (by dsimp; decide)).pow_right _)).mul_right
      ((prime_cop hpX (by omega)).pow_right _) |>.mul_right
      ((prime_cop hpY (by omega)).pow_right _))

import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-
Proof by Astra 6.3 Medium, using the team's initial subset-sum lemmas.
Small divisors fill an interval of consecutive sums. To expand that
interval, use ordered proper divisors of 37048095 and scaled copies of
the same list. Its sum and the size bound suffice even with repeated
prime factors. Small excesses are covered using residues modulo 12.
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

/-- Ordered proper divisors which, when multiplied by m, expand a maximal
band. The small entries are admitted using the initial weight. Later
entries fit because of the sum of the preceding ones. -/
private def checks (D : ℕ) : ℕ → ℕ → List ℕ → Bool
  | w, _, [] => decide (36000000 ≤ w)
  | w, p, d::ds => decide (p < d ∧ d < D ∧ d ∣ D ∧ (d ≤ 1685 ∨ d+2040 ≤ w) ∧ (d ≤ 315 ∨ d+7 ≤ w)) &&
      checks D (w+d) d ds

private lemma expand {D n : ℕ} {l : List ℕ} {z : Finset ℕ}
    (hc : checks D 0 0 l = true)
    (closed : ∀ d ∈ n.properDivisors, d+2040 ≤ wt z → d ∈ z)
    (m : ℕ) (hm : 0 < m) (hd : m*D ∣ n) (hn : 0 < n)
    (h0 : (m = 1 ∧ 4000 ≤ wt z) ∨ (330 ≤ m ∧ m*315+2040 ≤ wt z)) : m*36000000 ≤ wt z := by
  suffices aux : ∀ (ds : List ℕ) (w p : ℕ) (t : Finset ℕ), checks D w p ds = true →
      t ⊆ z → wt t = m*w → (∀ a ∈ t, a ≤ m*p) → m*36000000 ≤ wt z by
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
      · have h2 : wt t ≤ wt z := sum_le_sum_of_subset ht
        rcases h0 with ⟨rfl,h0⟩|⟨hm1,h0⟩
        · simp only [one_mul] at hw ⊢
          rcases fit.1 with h|h <;> omega
        rcases fit.2 with h|h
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma coverage {D n x y t : ℕ} {l : List ℕ} {z : Finset ℕ}
    (hc : checks D 0 0 l = true) (lo : 36000000 ≤ D) (hi : D ≤ 39000000)
    (closed : ∀ d ∈ n.properDivisors, d+2040 ≤ wt z → d ∈ z)
    (hseed : 4000 ≤ wt z) (hx : 330 ≤ x) (hy : x ≤ y) (ht : y ≤ t)
    (hd : x*y*t*D ∣ n) (hn : 0 < n) (hlim : n < 10^21) :
    n.properDivisors ⊆ z := by
  obtain ⟨u,hu⟩ := hd
  let v := t*u
  have eq : n = x*y*v*D := by rw [hu]; dsimp [v]; ring
  have sm := lt_of_le_of_lt (Nat.mul_le_mul_left (x*y*v) lo) (show x*y*v*D < 10^21 by omega)
  have small : x*y*v ≤ 28000000000000 := by omega
  have up : 0 < u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at hu
    omega
  have hv : y ≤ v := le_trans ht (Nat.le_mul_of_pos_right t up)
  have hx' : x ≤ 40000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul h.le (le_trans h.le hy)) (le_trans (le_trans h.le hy) hv)
    omega
  have hy' : y ≤ 300000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul hx h.le) (le_trans h.le hv)
    omega
  have xy : 100000 ≤ x*y := le_trans (by decide : 100000 ≤ 330*330)
    (Nat.mul_le_mul hx (le_trans hx hy))
  have hv' : v ≤ 300000000 := by
    have := Nat.mul_le_mul_right v xy
    omega
  have dvd (a : ℕ) (ha : a ∣ x*y*v) : a*D ∣ n := by
    rw [eq]
    exact Nat.mul_dvd_mul ha (dvd_refl D)
  have step (a b : ℕ) (ha : 330 ≤ a) (hab : a ≤ 100000*b) (hd' : a ∣ x*y*v)
      (h : b*36000000 ≤ wt z) : a*36000000 ≤ wt z := by
    apply expand hc closed a (by omega) (dvd _ hd') hn
    exact Or.inr ⟨ha,by omega⟩
  have hbase := expand hc closed 1 (by decide) (dvd _ (one_dvd _)) hn (Or.inl ⟨rfl,hseed⟩)
  have h1 := step x 1 hx (by omega) (dvd_trans (dvd_mul_right x y) (dvd_mul_right _ v)) hbase
  have h2 := step y x (by omega) (by omega) (dvd_trans (dvd_mul_left y x) (dvd_mul_right _ v)) h1
  have h3 := step (x*y) y (by omega) (by
    have := Nat.mul_le_mul_right y hx'
    omega) (dvd_mul_right _ v) h2
  have h4 := step v (x*y) (by omega) (by omega) (dvd_mul_left _ _) h3
  have dy : y*v ∣ x*y*v := by rw [mul_assoc]; exact dvd_mul_left _ _
  have hy2 : 330 ≤ y*v := le_trans (le_trans hx hy) (Nat.le_mul_of_pos_right y (by omega))
  have h5 : y*v*36000000 ≤ wt z := by
    by_cases h : y ≤ 100000
    · exact step _ v hy2 (Nat.mul_le_mul_right v h) dy h4
    have bound : v ≤ 1000000 := by
      have := Nat.mul_le_mul_right v (Nat.mul_le_mul hx (show 100000 ≤ y by omega))
      omega
    apply step _ (x*y) hy2 _ dy h3
    have a := Nat.mul_le_mul_left y bound
    have b := Nat.mul_le_mul_right y hx
    omega
  have hfull := step (x*y*v) (y*v) (by
      exact le_trans (by omega : 330 ≤ x*y) (Nat.le_mul_of_pos_right _ (by omega)))
    (by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)) (dvd_refl _) h5
  intro d h
  apply closed _ h
  have hh := Nat.mul_le_mul_left (x*y*v) hi
  have big := Nat.mul_le_mul xy (le_trans (le_trans hx hy) hv)
  obtain ⟨hd',hlt⟩ := Nat.mem_properDivisors.mp h
  obtain ⟨k,hk⟩ := hd'
  have kl : 2 ≤ k := by
    by_contra! hk'
    interval_cases k <;> simp at hk <;> omega
  have := Nat.mul_le_mul_left d kl
  omega

private def seed := (insert 1745 (insert 1685 (insert 1047 (insert 1011 (insert 349 (insert 337 allB))))))
private lemma seed_weight : wt seed = 6798 := by decide
private lemma seed_sub : ∀ j ∈ seed, j ∣ 37048095 ∧ j ≤ 2000 := by decide

set_option maxHeartbeats 1800000 in
private lemma covered : band seed 1020 := by
  intro i lo hi
  rw [seed_weight] at hi
  by_cases hh0 : i ≤ 1317
  · rw [show i = 1011+(i-1011) by omega]
    exact (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh1 : i ≤ 1353
  · rw [show i = 1047+(i-1047) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh2 : i ≤ 1654
  · rw [show i = (1011+(337+(i-1348))) by omega]
    exact (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh3 : i ≤ 1702
  · rw [show i = (1047+(349+(i-1396))) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh4 : i ≤ 2005
  · rw [show i = (1047+(337+(i-1384))) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh5 : i ≤ 2306
  · rw [show i = 1685+(i-1685) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh6 : i ≤ 2400
  · rw [show i = (1745+(349+(i-2094))) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh7 : i ≤ 2703
  · rw [show i = (1745+(337+(i-2082))) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh8 : i ≤ 3002
  · rw [show i = (1685+(1011+(i-2696))) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh9 : i ≤ 3098
  · rw [show i = (1745+(1047+(i-2792))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh10 : i ≤ 3399
  · rw [show i = (1745+(1011+(337+(i-3093)))) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh11 : i ≤ 3702
  · rw [show i = (1685+(1047+(349+(i-3081)))) by omega]
    exact (old_hit (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh12 : i ≤ 4003
  · rw [show i = (1685+(1011+(349+(337+(i-3382))))) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh13 : i ≤ 4109
  · rw [show i = (1745+(1047+(1011+(i-3803)))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh14 : i ≤ 4400
  · rw [show i = (1745+(1685+(349+(i-3779)))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh15 : i ≤ 4701
  · rw [show i = (1685+(1047+(1011+(337+(i-4080))))) by omega]
    exact (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh16 : i ≤ 4795
  · rw [show i = (1745+(1047+(1011+(349+(337+(i-4489)))))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh17 : i ≤ 5098
  · rw [show i = (1745+(1685+(1047+(i-4477)))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh18 : i ≤ 5399
  · rw [show i = (1745+(1685+(1011+(337+(i-4778))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh19 : i ≤ 5469
  · rw [show i = (1745+(1685+(1047+(349+(337+(i-5163)))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh20 : i ≤ 5748
  · rw [show i = (1745+(1685+(1011+(349+(337+(i-5127)))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh21 : i ≤ 5794
  · rw [show i = (1745+(1685+(1047+(1011+(i-5488))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  omega

set_option maxHeartbeats 1000000 in
private lemma small (i : ℕ) (lo : 0 < i) (hi : i < 1020)
    (h3 : 3 ∣ i) (h4 : i%4=2) : hits seed i := by
  by_cases special : i = 1002
  · subst i
    exact ⟨{337,349,315,1},by decide,by decide⟩
  by_cases hh0 : i ≤ 306
  · exact (old_hit (old_hit (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh1 : i ≤ 621
  · exact (old_hit (old_hit (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh2 : i ≤ 655
  · rw [show i = 349+(i-349) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh3 : i ≤ 958
  · rw [show i = 337+(i-337) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh4 : i ≤ 992
  · rw [show i = (349+(337+(i-686))) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh5 : i ≤ 1317
  · rw [show i = 1011+(i-1011) by omega]
    exact (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  omega

private lemma excess_mod {n E : ℕ} (ha : n < wt n.properDivisors)
    (hE : wt n.properDivisors = n+E) (h : Odd n) (sig : 624 ∣ wt n.divisors)
    (three : 3 ∣ n) : 0 < E ∧ 3 ∣ E ∧ E%4=2 := by
  have hs : wt n.divisors = wt n.properDivisors+n := Nat.sum_divisors_eq_sum_properDivisors_add_self
  obtain ⟨u,hu⟩ := h
  omega

private lemma valid : ∃ l, checks 37048095 0 0 l = true := by
  exact ⟨[1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 337, 349, 1011, 1047, 1685, 1745, 2359, 2443, 3033, 3141, 5055, 5235, 7077, 7329, 11795, 12215, 15165, 15705, 21231, 21987, 35385, 36645, 106155, 109935, 117613, 352839, 588065, 823291, 1058517, 1764195, 2469873, 4116455, 5292585, 7409619, 12349365], by decide⟩

set_option maxHeartbeats 1200000 in
private lemma conclude {n x y t : ℕ}
    (hx : 330 ≤ x) (hy : x ≤ y) (ht : y ≤ t)
    (hd : x*y*t*37048095 ∣ n) (hlim : n < 10^21) (hw : n.Weird)
    (odd : Odd n) (sig : 624 ∣ wt n.divisors) : False := by
  obtain ⟨l,hc⟩ := valid
  have hn := hw.pos
  have hD := dvd_trans (dvd_mul_left 37048095 (x*y*t)) hd
  have large := Nat.le_of_dvd hn hD
  have lo : 36000000 ≤ 37048095 := by decide
  have hi : 37048095 ≤ 39000000 := by decide
  have ba := covered
  have sub : seed ⊆ n.properDivisors := by
    intro d hd'
    obtain ⟨h1,h2⟩ := seed_sub d hd'
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1 hD,by omega⟩
  have wa := seed_weight
  classical
  let family := n.properDivisors.powerset.filter (fun u => band u 1020)
  have hm : seed ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,ba⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨seed,hm⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have mx := maxz seed hm
  have closed (d) (hd' : d ∈ n.properDivisors) (bound : d+2040 ≤ wt z) : d ∈ z := by
    by_contra hnz
    have hh := maxz (insert d z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hd' hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd').1 hn
    rw [show wt (insert d z) = d + wt z from sum_insert hnz] at hh
    omega
  have eq := Finset.Subset.antisymm hsub (coverage hc lo hi closed (by omega) hx hy ht hd hn hlim)
  rw [eq] at bz
  have abundant : n < wt n.properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have rep : hits n.properDivisors E := by
    by_cases big : 1020 ≤ E
    · exact bz E big (by omega)
    have three : 3 ∣ n := dvd_trans (by decide : 3 ∣ 37048095) hD
    have hs : wt n.divisors = wt n.properDivisors + n := Nat.sum_divisors_eq_sum_properDivisors_add_self
    obtain ⟨ep,e3,e4⟩ := excess_mod abundant hE odd sig three
    obtain ⟨w,h,e⟩ := small E ep (lt_of_not_ge big) e3 e4
    exact ⟨w,h.trans sub,e⟩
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

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨hp0, rfl, h0, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨hp1, rfl, h1, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨hp2, rfl, h2, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨hp3, rfl, h3, he3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4, e4⟩, _, ⟨hp4, rfl, h4, he4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨x,f⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨y,g⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨t,j⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx, _, hpX, hoX, hf, hy, _, hpY, hoY, hg, ht, _, hpT, hoT, hj, _⟩
  change 375 ≤ x at hx
  have eq0 : 2 = e0 := he0 rfl
  have eq1 : 1 = e1 := he1 rfl
  have eq2 : 1 = e2 := he2 rfl
  subst e0 e1 e2
  change 0 < e3 at h3
  change 0 < e4 at h4
  intro n hn hw _
  let b := 337^e3*349^e4*x^f*y^g*t^j
  have eq : n = 315*b := by
    dsimp only [n,b]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  refine conclude (x := x) (y := y) (t := t) (by omega) (by omega) (by omega) ?_ hn hw ?_ ?_
  · rw [eq, show x*y*t*37048095 = 315*(337*349*x*y*t) by ring]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_pow_self _ h3.ne') (dvd_pow_self _ h4.ne')) (dvd_pow_self _ hf.ne'))
      (dvd_pow_self _ hg.ne')) (dvd_pow_self _ hj.ne'))
  · rw [eq]
    exact Odd.mul (by decide : Odd 315)
      (((((by decide : Odd 337).pow).mul ((by decide : Odd 349).pow)).mul hoX.pow).mul hoY.pow |>.mul hoT.pow)
  · rw [eq]
    exact sigma_factor b (((((prime_cop hp3 (by dsimp; decide)).pow_right _).mul_right
      ((prime_cop hp4 (by dsimp; decide)).pow_right _)).mul_right
      ((prime_cop hpX (by omega)).pow_right _)).mul_right
      ((prime_cop hpY (by omega)).pow_right _) |>.mul_right
      ((prime_cop hpT (by omega)).pow_right _))

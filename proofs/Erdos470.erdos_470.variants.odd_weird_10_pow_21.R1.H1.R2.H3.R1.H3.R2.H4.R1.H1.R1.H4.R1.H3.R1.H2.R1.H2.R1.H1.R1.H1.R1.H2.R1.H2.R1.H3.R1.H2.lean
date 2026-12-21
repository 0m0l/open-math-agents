import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-
Proof by Astra 6.3 Medium, using the team's initial subset-sum lemmas.
Small divisors fill an interval of consecutive sums. To expand that
interval, use ordered proper divisors of 36835785 and scaled copies of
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

private def seed := (insert 1735 (insert 1685 (insert 1041 (insert 1011 (insert 347 (insert 337 allB))))))
private lemma seed_weight : wt seed = 6780 := by decide
private lemma seed_sub : ∀ j ∈ seed, j ∣ 36835785 ∧ j ≤ 2000 := by decide

set_option maxHeartbeats 1800000 in
private lemma covered : band seed 1020 := by
  intro i lo hi
  rw [seed_weight] at hi
  by_cases hh0 : i ≤ 1317
  · rw [show i = 1011+(i-1011) by omega]
    exact (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh1 : i ≤ 1347
  · rw [show i = 1041+(i-1041) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh2 : i ≤ 1632
  · rw [show i = 1011+(i-1011) by omega]
    exact (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh3 : i ≤ 1694
  · rw [show i = (1041+(347+(i-1388))) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh4 : i ≤ 1991
  · rw [show i = 1685+(i-1685) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh5 : i ≤ 2041
  · rw [show i = 1735+(i-1735) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh6 : i ≤ 2338
  · rw [show i = (1685+(347+(i-2032))) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh7 : i ≤ 2388
  · rw [show i = (1735+(347+(i-2082))) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh8 : i ≤ 2675
  · rw [show i = (1685+(347+(337+(i-2369)))) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (old_hit (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh9 : i ≤ 2725
  · rw [show i = (1735+(347+(337+(i-2419)))) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (old_hit (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh10 : i ≤ 3020
  · rw [show i = (1041+(1011+(347+(i-2399)))) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh11 : i ≤ 3317
  · rw [show i = (1685+(1011+(i-2696))) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh12 : i ≤ 3429
  · rw [show i = (1735+(1041+(347+(i-3123)))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh13 : i ≤ 3726
  · rw [show i = (1735+(1685+(i-3420))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh14 : i ≤ 4001
  · rw [show i = (1685+(1011+(347+(337+(i-3380))))) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh15 : i ≤ 4093
  · rw [show i = (1735+(1041+(1011+(i-3787)))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh16 : i ≤ 4390
  · rw [show i = (1685+(1041+(1011+(347+(i-4084))))) by omega]
    exact (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh17 : i ≤ 4440
  · rw [show i = (1735+(1041+(1011+(347+(i-4134))))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh18 : i ≤ 4737
  · rw [show i = (1735+(1685+(1011+(i-4431)))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh19 : i ≤ 4777
  · rw [show i = (1735+(1041+(1011+(347+(337+(i-4471)))))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh20 : i ≤ 5074
  · rw [show i = (1735+(1685+(1011+(337+(i-4768))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh21 : i ≤ 5114
  · rw [show i = (1735+(1685+(1041+(347+(i-4808))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh22 : i ≤ 5399
  · rw [show i = (1735+(1685+(1011+(347+(i-4778))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh23 : i ≤ 5451
  · rw [show i = (1735+(1685+(1041+(347+(337+(i-5145)))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh24 : i ≤ 5736
  · rw [show i = (1735+(1685+(1011+(347+(337+(i-5115)))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh25 : i ≤ 5778
  · rw [show i = (1735+(1685+(1041+(1011+(i-5472))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  omega

set_option maxHeartbeats 1000000 in
private lemma small (i : ℕ) (lo : 0 < i) (hi : i < 1020)
    (h3 : 3 ∣ i) (h4 : i%4=2) (no : i ≠ 654) : hits seed i := by
  by_cases hh0 : i ≤ 306
  · exact (old_hit (old_hit (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh1 : i ≤ 621
  · exact (old_hit (old_hit (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh2 : i ≤ 653
  · rw [show i = 347+(i-347) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh3 : i ≤ 968
  · rw [show i = 347+(i-347) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh4 : i ≤ 990
  · rw [show i = (347+(337+(i-684))) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh5 : i ≤ 1305
  · rw [show i = (347+(337+(i-684))) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  omega

private lemma excess_mod {n E : ℕ} (ha : n < wt n.properDivisors)
    (hE : wt n.properDivisors = n+E) (h : Odd n) (sig : 624 ∣ wt n.divisors)
    (three : 3 ∣ n) : 0 < E ∧ 3 ∣ E ∧ E%4=2 := by
  have hs : wt n.divisors = wt n.properDivisors+n := Nat.sum_divisors_eq_sum_properDivisors_add_self
  obtain ⟨u,hu⟩ := h
  omega

private lemma valid : ∃ l, checks 36835785 0 0 l = true := by
  exact ⟨[1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 337, 347, 1011, 1041, 1685, 1735, 2359, 2429, 3033, 3123, 5055, 5205, 7077, 7287, 11795, 12145, 15165, 15615, 21231, 21861, 35385, 36435, 106155, 109305, 116939, 350817, 584695, 818573, 1052451, 1754085, 2455719, 4092865, 5262255, 7367157, 12278595], by decide⟩

private lemma special_sum {x n : ℕ} (hx : 381 ≤ x) (ho : Odd x)
    (h : x < 655) (mem : x ∈ n.properDivisors)
    (sub : seed ⊆ n.properDivisors) : hits n.properDivisors 654 := by
  have base_sub : allB ⊆ n.properDivisors := (by
    intro i hi
    simp [seed,hi] : allB ⊆ seed).trans sub
  have sm : ∀ j ∈ allB, j ≤ 315 := by decide
  have vn : x ∉ allB := fun h => by have := sm _ h; omega
  rw [show 654 = x + (654-x) by omega]
  have b : hits allB (654-x) := by
    by_cases high : x = 653
    · rw [high]
      exact ⟨{1},by decide,by decide⟩
    obtain ⟨u,hu⟩ := ho
    exact base_hit (by omega)
  obtain ⟨w,h1,h2⟩ := add_hit vn b
  exact ⟨w,h1.trans (insert_subset mem base_sub),h2⟩

private lemma proper_pair {D n x y t : ℕ} (hx : 355 ≤ x) (hy : x+2 ≤ y) (ht : y+2 ≤ t)
    (hD : 2 ≤ D) (h : x*y*t*D ∣ n) (hn : 0 < n) :
    x ∈ n.properDivisors ∧ y ∈ n.properDivisors := by
  have hxy := lt_of_lt_of_le (show x*y < x*y*t*D by
    have hpos := Nat.mul_pos (show 0 < x by omega) (show 0 < y by omega)
    have := Nat.le_mul_of_pos_right (x*y) (show 0 < t by omega)
    have := Nat.mul_le_mul_left (x*y*t) hD
    omega) (Nat.le_of_dvd hn h)
  have dxy := dvd_trans (dvd_mul_right (x*y) t) (dvd_trans (dvd_mul_right (x*y*t) D) h)
  exact ⟨Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right x y) dxy,
          lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hxy⟩,
         Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_left y x) dxy,
          lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hxy⟩⟩

set_option maxHeartbeats 1200000 in
private lemma conclude {n x y t : ℕ}
    (hx : 381 ≤ x) (hy : x+2 ≤ y) (ht : y+2 ≤ t)
    (ho : Odd x) (hu : 655 ≤ x → wt n.divisors = n+n+654 → False)
    (hd : x*y*t*36835785 ∣ n) (hlim : n < 10^21) (hw : n.Weird)
    (odd : Odd n) (sig : 624 ∣ wt n.divisors) : False := by
  obtain ⟨l,hc⟩ := valid
  have hn := hw.pos
  have hD := dvd_trans (dvd_mul_left 36835785 (x*y*t)) hd
  have large := Nat.le_of_dvd hn hD
  have lo : 36000000 ≤ 36835785 := by decide
  have hi : 36835785 ≤ 39000000 := by decide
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
  have eq := Finset.Subset.antisymm hsub (coverage hc lo hi closed (by omega) (by omega) (by omega) (by omega) hd hn hlim)
  rw [eq] at bz
  have abundant : n < wt n.properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have rep : hits n.properDivisors E := by
    by_cases big : 1020 ≤ E
    · exact bz E big (by omega)
    have three : 3 ∣ n := dvd_trans (by decide : 3 ∣ 36835785) hD
    have hs : wt n.divisors = wt n.properDivisors + n := Nat.sum_divisors_eq_sum_properDivisors_add_self
    obtain ⟨ep,e3,e4⟩ := excess_mod abundant hE odd sig three
    by_cases special : E = 654
    · rw [special]
      obtain ⟨mx,my⟩ := proper_pair (le_trans (by decide : 355 ≤ 381) hx) hy ht (by decide) hd hn
      have hsmall : x < 655 := by
        by_contra! large'
        exact hu large' (by rw [hs,hE,special, Nat.add_right_comm])
      exact special_sum hx ho hsmall mx sub
    obtain ⟨w,h,e⟩ := small E ep (lt_of_not_ge big) e3 e4 special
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

private lemma mul_sig {m n : ℕ} (h : m.Coprime n) :
    wt (m*n).divisors = wt m.divisors * wt n.divisors := h.sum_divisors_mul

private lemma prime_sig {p : ℕ} (hp : p.Prime) : wt p.divisors = 1+p := by
  simpa [wt, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) hp)

private lemma pm {p : ℕ} (hp : p.Prime) (h : 655 ≤ p) :
    (1+p)%3 = 2 ∨ (1+p)%3 = 0 := by
  have h' : ¬ 3 ∣ p := fun h3 => by rcases (Nat.dvd_prime hp).mp h3 with h3|h3 <;> omega
  omega

private lemma small_pow {a r v : ℕ} (ha : 337 ≤ a) (hd : a^r ∣ v) (hv : v < 337)
    (hp : 0 < v) : r = 0 := by
  by_contra h
  have := Nat.le_of_dvd hp (dvd_trans (dvd_pow_self a h) hd)
  omega

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
private lemma rare {x y t f g j a b n : ℕ}
    (px : x.Prime) (py : y.Prime) (pt : t.Prime)
    (hx : 655 ≤ x) (xy : x+2 ≤ y) (yt : y+2 ≤ t)
    (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (hg : 0 < g) (hj : 0 < j)
    (hn : n = 315*(337^a*347^b*x^f*y^g*t^j))
    (lim : n < 10^21) (hp : 0 < n)
    (excess : wt n.divisors = n+n+654) : False := by
  have p : Nat.Prime 337 := by norm_num
  have q : Nat.Prime 347 := by norm_num
  have dn : 9 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (by decide : 9 ∣ 315) _
  have total : wt n.divisors =
      624*(wt (337^a : ℕ).divisors * wt (347^b : ℕ).divisors *
      wt (x^f).divisors * wt (y^g).divisors * wt (t^j).divisors) := by
    have c0 : Nat.Coprime 315 (337^a*347^b*x^f*y^g*t^j) :=
      (((((prime_cop p (by decide)).pow_right _).mul_right
      ((prime_cop q (by decide)).pow_right _)).mul_right
      ((prime_cop px (by omega)).pow_right _)).mul_right
      ((prime_cop py (by omega)).pow_right _) |>.mul_right
      ((prime_cop pt (by omega)).pow_right _))
    have c1 : Nat.Coprime (337^a) (347^b) :=
      ((Nat.coprime_primes p q).mpr (by decide)).pow_left _ |>.pow_right _
    have c2 : Nat.Coprime (337^a*347^b) (x^f) := Nat.Coprime.pow_right _ (Nat.Coprime.mul_left
      (((Nat.coprime_primes p px).mpr (by omega)).pow_left _)
      (((Nat.coprime_primes q px).mpr (by omega)).pow_left _))
    have c3 : Nat.Coprime (337^a*347^b*x^f) (y^g) := Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (((Nat.coprime_primes p py).mpr (by omega)).pow_left _)
      (((Nat.coprime_primes q py).mpr (by omega)).pow_left _))
      (((Nat.coprime_primes px py).mpr (by omega)).pow_left _))
    have c4 : Nat.Coprime (337^a*347^b*x^f*y^g) (t^j) := Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (((Nat.coprime_primes p pt).mpr (by omega)).pow_left _)
      (((Nat.coprime_primes q pt).mpr (by omega)).pow_left _))
      (((Nat.coprime_primes px pt).mpr (by omega)).pow_left _))
      (((Nat.coprime_primes py pt).mpr (by omega)).pow_left _))
    rw [hn,mul_sig c0,mul_sig c4,mul_sig c3,mul_sig c2,mul_sig c1,
      show wt (315 : ℕ).divisors = 624 by decide]
  by_cases hb1 : b = 1
  · rw [hb1,pow_one,prime_sig q] at total
    have nine : 9 ∣ wt n.divisors := by
      rw [total]
      exact Nat.mul_dvd_mul (by decide : 3 ∣ 624)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by decide : 3 ∣ 1+347) _) _) _) _)
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ b by omega)
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  let v := 337^a*347^b*x^f*y^g*t^j
  have eq : n = 315*337*347^2*x*y*t*v := by
    rw [hn]
    simp only [pow_add,pow_one,v]
    ring
  have vp : 0 < v := by
    by_contra! h
    rw [show v=0 by omega, mul_zero] at eq
    omega
  have small : v < 337 := by
    by_contra! h
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (315*337*347^2) hx)
      (show 655 ≤ y by omega)) (show 655 ≤ t by omega)) h
    omega
  have a0 : a = 0 := small_pow (by decide : 337 ≤ 337)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) small vp
  have b0 : b = 0 := small_pow (by decide : 337 ≤ 347)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) small vp
  have f0 : f = 0 := small_pow (by omega : 337 ≤ x)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) small vp
  have g0 : g = 0 := small_pow (by omega : 337 ≤ y)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) small vp
  have j0 : j = 0 := small_pow (by omega : 337 ≤ t) (dvd_mul_left _ _) small vp
  have sq : wt (347^2 : ℕ).divisors = 120757 := by
    unfold wt
    rw [Nat.sum_divisors_prime_pow q]
    decide
  simp only [a0,b0,f0,g0,j0,add_zero,pow_one,sq,prime_sig p,
    prime_sig px,prime_sig py,prime_sig pt] at total
  have congr : ((1+x)*(1+y)*(1+t))%3 = 2 ∨ ((1+x)*(1+y)*(1+t))%3 = 0 := by
    rw [Nat.mul_mod,Nat.mul_mod (1+x)]
    rcases pm px hx with h|h <;> rcases pm py (by omega) with k|k <;>
      rcases pm pt (by omega) with u|u <;> rw [h,k,u] <;> decide
  rw [mul_assoc _ (1+x),mul_assoc _ ((1+x)*(1+y))] at total
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  change 381 ≤ x at hx
  have eq0 : 2 = e0 := he0 rfl
  have eq1 : 1 = e1 := he1 rfl
  have eq2 : 1 = e2 := he2 rfl
  subst e0 e1 e2
  change 0 < e3 at h3
  change 0 < e4 at h4
  intro n hn hw _
  let b := 337^e3*347^e4*x^f*y^g*t^j
  have eq : n = 315*b := by
    dsimp only [n,b]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hu : 655 ≤ x → wt n.divisors = n+n+654 → False := by
    intro h
    exact rare hpX hpY hpT h hy ht h3 h4 hf hg hj eq hn hw.pos
  refine conclude (x := x) (y := y) (t := t) hx hy ht hoX hu ?_ hn hw ?_ ?_
  · rw [eq, show x*y*t*36835785 = 315*(337*347*x*y*t) by ring]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_pow_self _ h3.ne') (dvd_pow_self _ h4.ne')) (dvd_pow_self _ hf.ne'))
      (dvd_pow_self _ hg.ne')) (dvd_pow_self _ hj.ne'))
  · rw [eq]
    exact Odd.mul (by decide : Odd 315)
      (((((by decide : Odd 337).pow).mul ((by decide : Odd 347).pow)).mul hoX.pow).mul hoY.pow |>.mul hoT.pow)
  · rw [eq]
    exact sigma_factor b (((((prime_cop hp3 (by dsimp; decide)).pow_right _).mul_right
      ((prime_cop hp4 (by dsimp; decide)).pow_right _)).mul_right
      ((prime_cop hpX (by omega)).pow_right _)).mul_right
      ((prime_cop hpY (by omega)).pow_right _) |>.mul_right
      ((prime_cop hpT (by omega)).pow_right _))

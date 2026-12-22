import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-
Proof by Astra 6.3 Medium, using the team's initial subset-sum lemmas.
Small divisors fill an interval of consecutive sums. To expand that
interval, use ordered proper divisors of 37472715 and scaled copies of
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

private def seed := (insert 1765 (insert 1685 (insert 1059 (insert 1011 (insert 353 (insert 337 allB))))))
private lemma seed_weight : wt seed = 6834 := by decide
private lemma seed_sub : ∀ j ∈ seed, j ∣ 37472715 ∧ j ≤ 2000 := by decide

set_option maxHeartbeats 1800000 in
private lemma covered : band seed 1020 := by
  intro i lo hi
  rw [seed_weight] at hi
  by_cases hh0 : i ≤ 1317
  · rw [show i = 1011+(i-1011) by omega]
    exact (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh1 : i ≤ 1365
  · rw [show i = 1059+(i-1059) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh2 : i ≤ 1654
  · rw [show i = (1011+(337+(i-1348))) by omega]
    exact (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh3 : i ≤ 1718
  · rw [show i = (1059+(353+(i-1412))) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh4 : i ≤ 2017
  · rw [show i = (1059+(337+(i-1396))) by omega]
    exact (old_hit (old_hit (add_hit (by decide) (old_hit (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh5 : i ≤ 2306
  · rw [show i = 1685+(i-1685) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh6 : i ≤ 2424
  · rw [show i = (1765+(353+(i-2118))) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh7 : i ≤ 2723
  · rw [show i = (1765+(337+(i-2102))) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh8 : i ≤ 3002
  · rw [show i = (1685+(1011+(i-2696))) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh9 : i ≤ 3130
  · rw [show i = (1765+(1059+(i-2824))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh10 : i ≤ 3419
  · rw [show i = (1765+(1011+(337+(i-3113)))) by omega]
    exact (add_hit (by decide) (old_hit (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh11 : i ≤ 3718
  · rw [show i = (1685+(1059+(353+(i-3097)))) by omega]
    exact (old_hit (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh12 : i ≤ 4007
  · rw [show i = (1685+(1011+(353+(337+(i-3386))))) by omega]
    exact (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh13 : i ≤ 4141
  · rw [show i = (1765+(1059+(1011+(i-3835)))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh14 : i ≤ 4424
  · rw [show i = (1765+(1685+(353+(i-3803)))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh15 : i ≤ 4713
  · rw [show i = (1685+(1059+(1011+(337+(i-4092))))) by omega]
    exact (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh16 : i ≤ 4831
  · rw [show i = (1765+(1059+(1011+(353+(337+(i-4525)))))) by omega]
    exact (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh17 : i ≤ 5130
  · rw [show i = (1765+(1685+(1059+(i-4509)))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh18 : i ≤ 5419
  · rw [show i = (1765+(1685+(1011+(337+(i-4798))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh19 : i ≤ 5505
  · rw [show i = (1765+(1685+(1059+(353+(337+(i-5199)))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh20 : i ≤ 5772
  · rw [show i = (1765+(1685+(1011+(353+(337+(i-5151)))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (old_hit (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh21 : i ≤ 5826
  · rw [show i = (1765+(1685+(1059+(1011+(i-5520))))) by omega]
    exact (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (add_hit (by decide) (old_hit (old_hit (base_hit (by omega))))))))
  omega

set_option maxHeartbeats 1000000 in
private lemma small (i : ℕ) (lo : 0 < i) (hi : i < 1020)
    (h3 : 3 ∣ i) (h4 : i%4=2) (no : i ≠ 1002) : hits seed i := by
  by_cases hh0 : i ≤ 306
  · exact (old_hit (old_hit (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh1 : i ≤ 621
  · exact (old_hit (old_hit (old_hit (old_hit (old_hit (old_hit (base_hit (by omega))))))))
  by_cases hh2 : i ≤ 659
  · rw [show i = 353+(i-353) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (old_hit (base_hit (by omega))))))))
  by_cases hh3 : i ≤ 958
  · rw [show i = 337+(i-337) by omega]
    exact (old_hit (old_hit (old_hit (old_hit (old_hit (add_hit (by decide) (base_hit (by omega))))))))
  by_cases hh4 : i ≤ 996
  · rw [show i = (353+(337+(i-690))) by omega]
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

private lemma valid : ∃ l, checks 37472715 0 0 l = true := by
  exact ⟨[1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 337, 353, 1011, 1059, 1685, 1765, 2359, 2471, 3033, 3177, 5055, 5295, 7077, 7413, 11795, 12355, 15165, 15885, 21231, 22239, 35385, 37065, 106155, 111195, 118961, 356883, 594805, 832727, 1070649, 1784415, 2498181, 4163635, 5353245, 7494543, 12490905], by decide⟩

private lemma cover_special {x y n : ℕ} (hx : 355 ≤ x) (hy : x+2 ≤ y)
    (px : x.Prime) (py : y.Prime) (hu : 685 ≤ x → y < 1000)
    (sx : x ∈ n.properDivisors) (sy : y ∈ n.properDivisors)
    (sub : seed ⊆ n.properDivisors) : hits n.properDivisors 1002 := by
  have lowered : 359 ≤ x := by
    by_contra! h
    interval_cases x <;> norm_num at px
  have base_sub : allB ⊆ n.properDivisors := (by
    intro i hi
    simp [seed,hi] : allB ⊆ seed).trans sub
  have choose (v : ℕ) (hv : 359 ≤ v) (hv' : v ≤ 999)
      (range_ok : v ≤ 684 ∨ 696 ≤ v) (mem : v ∈ n.properDivisors) : hits n.properDivisors 1002 := by
    have small : ∀ j ∈ allB, j ≤ 315 := by decide
    have vn : v ∉ allB := fun h => by have := small _ h; omega
    rw [show 1002 = v + (1002-v) by omega]
    by_cases h : 381 ≤ v
    · obtain ⟨w,h1,h2⟩ := add_hit vn (base_hit (i := 1002-v) (by omega))
      exact ⟨w,h1.trans (insert_subset mem base_sub),h2⟩
    have vn' : v ∉ insert 337 allB := by simp [vn,show v ≠ 337 by omega]
    rw [show 1002-v = 337 + (665-v) by omega]
    obtain ⟨w,h1,h2⟩ := add_hit vn' (add_hit (by decide : 337 ∉ allB)
      (base_hit (i := 665-v) (by omega)))
    have mem' : 337 ∈ n.properDivisors := sub (by decide)
    exact ⟨w,h1.trans (insert_subset mem (insert_subset mem' base_sub)),h2⟩
  by_cases low : x ≤ 684
  · exact choose x lowered (by omega) (Or.inl low) sx
  have h := hu (by omega)
  by_cases high : 696 ≤ x
  · exact choose x lowered (by omega) (Or.inr high) sx
  have tight : 685 ≤ x := by omega
  have x1 : 691 ≤ x := by
    by_contra! h'
    interval_cases x <;> norm_num at px
  have y1 : 696 ≤ y := by
    by_contra! h'
    have h'1 : 693 ≤ y := by omega
    interval_cases y <;> norm_num at py
  exact choose y (by omega) (by omega) (Or.inr y1) sy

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
    (hx : 355 ≤ x) (hy : x+2 ≤ y) (ht : y+2 ≤ t)
    (px : x.Prime) (py : y.Prime) (hu : 685 ≤ x → y < 1000)
    (hd : x*y*t*37472715 ∣ n) (hlim : n < 10^21) (hw : n.Weird)
    (odd : Odd n) (sig : 624 ∣ wt n.divisors) : False := by
  obtain ⟨l,hc⟩ := valid
  have hn := hw.pos
  have hD := dvd_trans (dvd_mul_left 37472715 (x*y*t)) hd
  have large := Nat.le_of_dvd hn hD
  have lo : 36000000 ≤ 37472715 := by decide
  have hi : 37472715 ≤ 39000000 := by decide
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
    have three : 3 ∣ n := dvd_trans (by decide : 3 ∣ 37472715) hD
    obtain ⟨ep,e3,e4⟩ := excess_mod abundant hE odd sig three
    by_cases special : E = 1002
    · rw [special]
      obtain ⟨mx,my⟩ := proper_pair hx hy ht (by decide) hd hn
      exact cover_special hx hy px py hu mx my sub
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

private lemma upper_power {p a : ℕ} (hp : p.Prime) (lo : a+1 ≤ p) (k : ℕ) :
    a * wt (p^k).divisors ≤ (a+1)*p^k := by
  have aux : a * wt (p^k).divisors + 1 ≤ (a+1)*p^k := by
    unfold wt
    rw [Nat.sum_divisors_prime_pow hp]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add,add_mul a 1 (p^(k+1)),one_mul]
      have h := Nat.mul_le_mul_right (p^k) lo
      rw [mul_comm p,← pow_succ] at h
      omega
  omega

private lemma combine {m n a b c d : ℕ} (cp : m.Coprime n)
    (hm : a * wt m.divisors ≤ b*m) (hn : c * wt n.divisors ≤ d*n) :
    (a*c)*wt (m*n).divisors ≤ (b*d)*(m*n) := by
  rw [show wt (m*n).divisors = wt m.divisors * wt n.divisors from cp.sum_divisors_mul,
    mul_mul_mul_comm, mul_mul_mul_comm b d]
  exact Nat.mul_le_mul hm hn

set_option maxHeartbeats 900000 in
private lemma bound_primes {x y t f g j a b : ℕ}
    (px : x.Prime) (py : y.Prime) (pt : t.Prime)
    (xy : x+2 ≤ y) (yt : y+2 ≤ t)
    (hw : (315*(337^a*353^b*x^f*y^g*t^j)).Weird)
    (hx : 685 ≤ x) : y < 1000 := by
  by_contra! hy
  have p : Nat.Prime 337 := by norm_num
  have q : Nat.Prime 353 := by norm_num
  have h0 : 315 * wt (315:ℕ).divisors ≤ 624*315 := by decide
  have h1 := upper_power (a := 336) p (by decide) a
  have h2 := upper_power (a := 352) q (by decide) b
  have h3 := upper_power (a := 684) px (by omega) f
  have h4 := upper_power (a := 999) py (by omega) g
  have h5 := upper_power (a := 999) pt (by omega) j
  have m1 := combine (((Nat.coprime_primes p q).mpr (by decide)).pow_left _ |>.pow_right _) h1 h2
  have m2 := combine (Nat.Coprime.pow_right _ (Nat.Coprime.mul_left
    (((Nat.coprime_primes p px).mpr (by omega)).pow_left _)
    (((Nat.coprime_primes q px).mpr (by omega)).pow_left _))) m1 h3
  have m3 := combine (Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (((Nat.coprime_primes p py).mpr (by omega)).pow_left _)
    (((Nat.coprime_primes q py).mpr (by omega)).pow_left _))
    (((Nat.coprime_primes px py).mpr (by omega)).pow_left _))) m2 h4
  have m4 := combine (Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (((Nat.coprime_primes p pt).mpr (by omega)).pow_left _)
    (((Nat.coprime_primes q pt).mpr (by omega)).pow_left _))
    (((Nat.coprime_primes px pt).mpr (by omega)).pow_left _))
    (((Nat.coprime_primes py pt).mpr (by omega)).pow_left _))) m3 h5
  have h := combine (((((prime_cop p (by decide)).pow_right _).mul_right
      ((prime_cop q (by decide)).pow_right _)).mul_right
      ((prime_cop px (by omega)).pow_right _)).mul_right
      ((prime_cop py (by omega)).pow_right _) |>.mul_right
      ((prime_cop pt (by omega)).pow_right _)) h0 m4
  let n := 315*(337^a*353^b*x^f*y^g*t^j)
  have ab : n < wt n.properDivisors := hw.1
  have hs : wt n.divisors = wt n.properDivisors+n := Nat.sum_divisors_eq_sum_properDivisors_add_self
  dsimp only [n] at ab hs
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  change 355 ≤ x at hx
  have eq0 : 2 = e0 := he0 rfl
  have eq1 : 1 = e1 := he1 rfl
  have eq2 : 1 = e2 := he2 rfl
  subst e0 e1 e2
  change 0 < e3 at h3
  change 0 < e4 at h4
  intro n hn hw _
  let b := 337^e3*353^e4*x^f*y^g*t^j
  have eq : n = 315*b := by
    dsimp only [n,b]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hw' := hw
  rw [eq] at hw'
  have hu := bound_primes (a := e3) (b := e4) (f := f) (g := g) (j := j) hpX hpY hpT hy ht hw'
  refine conclude (x := x) (y := y) (t := t) hx hy ht hpX hpY hu ?_ hn hw ?_ ?_
  · rw [eq, show x*y*t*37472715 = 315*(337*353*x*y*t) by ring]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_pow_self _ h3.ne') (dvd_pow_self _ h4.ne')) (dvd_pow_self _ hf.ne'))
      (dvd_pow_self _ hg.ne')) (dvd_pow_self _ hj.ne'))
  · rw [eq]
    exact Odd.mul (by decide : Odd 315)
      (((((by decide : Odd 337).pow).mul ((by decide : Odd 353).pow)).mul hoX.pow).mul hoY.pow |>.mul hoT.pow)
  · rw [eq]
    exact sigma_factor b (((((prime_cop hp3 (by dsimp; decide)).pow_right _).mul_right
      ((prime_cop hp4 (by dsimp; decide)).pow_right _)).mul_right
      ((prime_cop hpX (by omega)).pow_right _)).mul_right
      ((prime_cop hpY (by omega)).pow_right _) |>.mul_right
      ((prime_cop hpT (by omega)).pow_right _))

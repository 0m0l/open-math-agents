import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2

/-
Formal verification by Astra 6.3 Medium. Fang established the original odd
weird number bound (arXiv:2207.12906). Use the given higher-cutoff case when available. For the remaining
interval use the divisor-band
method developed with the parallel Astra 6.3 Medium team. Starting with
the divisors of 1155, propagate the three pair products through the other
factors. The largest prime first provides enough weight to handle all
remaining factors coprime to it, then induction handles its powers.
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
  iterate 10 apply add_band (by decide) _ (by decide)
  intro i lo hi
  change i+3 ≤ 27 at hi
  have : i ≤ 24 := by omega
  interval_cases i
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{7},by decide,by decide⟩
  · exact ⟨{1,7},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{11},by decide,by decide⟩
  · exact ⟨{1,11},by decide,by decide⟩
  · exact ⟨{1,5,7},by decide,by decide⟩
  · exact ⟨{3,11},by decide,by decide⟩
  · exact ⟨{1,3,11},by decide,by decide⟩
  · exact ⟨{5,11},by decide,by decide⟩
  · exact ⟨{1,5,11},by decide,by decide⟩
  · exact ⟨{7,11},by decide,by decide⟩
  · exact ⟨{1,7,11},by decide,by decide⟩
  · exact ⟨{1,3,5,11},by decide,by decide⟩
  · exact ⟨{3,7,11},by decide,by decide⟩
  · exact ⟨{1,3,7,11},by decide,by decide⟩
  · exact ⟨{5,7,11},by decide,by decide⟩
  · exact ⟨{1,5,7,11},by decide,by decide⟩
private def allB := insert 1155 base
private lemma base_hit {i : ℕ} (h : (3 ≤ i ∧ i ≤ 1146) ∨ (1158 ≤ i ∧ i ≤ 2301)) :
    hits allB i := by
  have b : wt base = 1149 := by decide
  rcases h with h|h
  · exact old_hit (base_band i h.1 (by omega))
  · rw [show i=1155+(i-1155) by omega]
    exact add_hit (by decide : 1155 ∉ base) (base_band _ (by omega) (by omega))

private lemma seed {r t : ℕ} (hr : 1193 ≤ r) (hr' : r ≤ 1367)
    (ht : r+12 ≤ t) (ht' : t ≤ 2300) :
    band (insert t (insert r allB)) 1158 := by
  have small (x : ℕ) (hx : 1193 ≤ x) : x ∉ allB := by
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


private lemma boost {s V : Finset ℕ} {m n : ℕ}
    (hc : n.Coprime 1155)
    (hs : ∀ d, d ∣ 1155 * n → d + 2316 ≤ wt s → d ∈ s)
    (size : 3*m ≤ wt V) (hm : m ∈ V) (lo : 1193 ≤ m)
    (hv : ∀ u ∈ V, u ∣ n ∧ m ≤ u ∧ u ≤ 2*m)
    (start : ∀ u ∈ V, u + 2316 ≤ wt s)
    (gap : 3*m + 2316 ≤ wt V ∨ ∀ u ∈ V, 3*u + 2316 ≤ wt s) :
    2304 * wt V ≤ wt s := by
  have dv (u) (hu : u ∈ V) := (hv u hu).1
  have pos (u) (hu : u ∈ V) : 0 < u := by have := hv u hu; omega
  have aux (c : Finset ℕ) (hd : ∀ a ∈ c, a ∣ 1155)
      (hb : ∀ a ∈ c, ∀ u ∈ V, a * u + 2316 ≤ wt s) :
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
      (hd : ∀ a ∈ c, a ∣ 1155 ∧ a ≤ b)
      (h : ∀ u ∈ V, b * u + 2316 ≤ wt s) : m * wt V ≤ wt s := by
    rw [← hc']
    apply aux c (fun a ha => (hd a ha).1)
    exact fun a ha u hu => le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (hd a ha).2) _) (h u hu)
  have sub : V ⊆ s := fun u hu => hs _ (dvd_mul_of_dvd_right (dv u hu) _) (start u hu)
  have ini : wt V ≤ wt s := Finset.sum_le_sum_of_subset sub
  have step (u) (hu : u ∈ V) : 3*u+2316 ≤ wt s := by
    rcases gap with big|done
    · have dv3 : 3*m ∣ 1155*n := Nat.mul_dvd_mul (by decide) (dv m hm)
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
  have w27 := expand {1,3,5,7,11} 27 11 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  have w131 := expand {1,3,5,7,11,15,21,33,35} 131 35 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  have w533 := expand {1,3,5,7,11,15,21,33,35,55,77,105,165} 533 165 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  have w1149 := expand base 1149 385 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)
  exact expand allB 2304 1155 (by decide) (by decide)
    (fun u hu => by have := hv u hu; omega)

private lemma triple {s : Finset ℕ} {n a b c : ℕ}
    (hc : n.Coprime 1155)
    (hs : ∀ d, d ∣ 1155 * n → d + 2316 ≤ wt s → d ∈ s)
    (ha : a ∣ n) (hb : b ∣ n) (hd : c ∣ n)
    (lo : 1193 ≤ a) (ab : a < b) (bc : b < c) (ca : c ≤ 2*a)
    (start : c + 2316 ≤ wt s)
    (gap : 3*a + 2316 ≤ a+b+c ∨ 3*c + 2316 ≤ wt s) :
    2304 * (a+b+c) ≤ wt s := by
  have eq : wt {a,b,c} = a+b+c := by
    simp [wt,show a ≠ b by omega,show a ≠ c by omega,show b ≠ c by omega]; omega
  rw [← eq]
  refine boost hc hs (m := a) (by omega) (by simp) lo ?_ ?_ ?_
  · simp only [mem_insert,mem_singleton]
    rintro u (rfl|rfl|rfl) <;> exact ⟨by assumption,by omega,by omega⟩
  · intro u hu; simp only [mem_insert,mem_singleton] at hu; omega
  · by_cases h : 3*a + 2316 ≤ a+b+c
    · exact Or.inl (by omega)
    right; intro u hu; simp only [mem_insert,mem_singleton] at hu; omega

private lemma promote {z : Finset ℕ} {n r p q v : ℕ}
    (hc : n.Coprime 1155)
    (hs : ∀ d, d ∣ 1155 * n → d + 2316 ≤ wt z → d ∈ z)
    (ha : r*p*v ∣ n) (hb : r*q*v ∣ n) (hd : p*q*v ∣ n)
    (lr : 1193 ≤ r) (rp : r < p) (pq : p < q) (qr : q ≤ 2300)
    (gap : r+12 ≤ q) (vp : 0 < v)
    (start : q*v + 2316 ≤ wt z)
    (alt : 193 ≤ v ∨ 3*(q*v)+2316 ≤ wt z) :
    2304*(r*p+r*q+p*q)*v ≤ wt z := by
  have vr : r*v ∣ n := (Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_refl v)).trans ha
  have vp' : p*v ∣ n := (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl v)).trans ha
  have vq : q*v ∣ n := (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl v)).trans hb
  have rv := Nat.mul_lt_mul_of_pos_right rp vp
  have pv := Nat.mul_lt_mul_of_pos_right pq vp
  have l := lr.trans (Nat.le_mul_of_pos_right r vp)
  have big := Nat.mul_le_mul_right v gap
  rw [add_mul] at big
  have hq : q*v ≤ 2*(r*v) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have first := triple hc hs vr vp' vq l rv pv hq start (by omega)
  have rr := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left pq (by omega : 0 < r)) vp
  have pp := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right rp (by omega : 0 < q)) vp
  have u : p*q*v ≤ 2*(r*p*v) := by
    rw [mul_comm p q, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ 2*r))
  have t : p*q*v + 2316 ≤ wt z := by
    have le := Nat.mul_le_mul_left (p*v) qr
    rw [mul_comm _ 2300, mul_right_comm p v q] at le
    omega
  have cap : 3*(r*p*v)+2316 ≤ r*p*v+r*q*v+p*q*v := by
    have l1 := Nat.mul_le_mul_right v (Nat.mul_le_mul_left r pq)
    have l2 := Nat.mul_le_mul_right v (Nat.mul_le_mul_right q rp)
    rw [Nat.mul_succ,add_mul] at l1
    rw [Nat.succ_mul,add_mul] at l2
    omega
  have h := triple hc hs ha hb hd
    (l.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))) rr pp u t (Or.inl cap)
  simpa only [mul_assoc,add_mul] using h

private lemma climb {z : Finset ℕ} {M r p q s X : ℕ}
    (hc : M.Coprime 1155)
    (hs : ∀ d, d ∣ 1155 * M → d + 2316 ≤ wt z → d ∈ z)
    (hm : M = r*p*q*X) (xp : 0 < X) (sx : s ∣ X) (sp : s.Prime)
    (lr : 1193 ≤ r) (rp : r < p) (pq : p < q) (qs : q < s)
    (qr : q ≤ 2300) (su : s ≤ 1000000)
    (gap : r+12 ≤ q) (start : 3*q + 2316 ≤ wt z)
    (top : 1155*M < 10^21) : 2*M+1158 ≤ wt z := by
  have rpos : 0 < r := by omega
  have ppos : 0 < p := by omega
  have qpos : 0 < q := by omega
  have spos : 0 < s := by omega
  have step (v : ℕ) (vx : v ∣ X) (init : q*v + 2316 ≤ wt z)
      (alt : 193 ≤ v ∨ 3*(q*v)+2316 ≤ wt z) :
      2304*(r*p+r*q+p*q)*v ≤ wt z := by
    apply promote hc hs _ _ _ lr rp pq qr gap (Nat.pos_of_dvd_of_pos vx xp) init alt
    · rw [hm]; exact Nat.mul_dvd_mul (dvd_mul_right _ _) vx
    · rw [hm]; apply Nat.mul_dvd_mul _ vx; exact ⟨p,by ring⟩
    · rw [hm]; apply Nat.mul_dvd_mul _ vx; exact ⟨r,by ring⟩
  have base1 := step 1 (one_dvd _) (by omega) (Or.inr (by omega))
  rw [mul_one] at base1
  have room : q*s+2316 ≤ 2304*(r*p+r*q+p*q) := by
    have h1 := Nat.mul_le_mul_left q su
    rw [mul_comm _ 1000000] at h1
    have h2 := Nat.mul_le_mul_right q lr
    omega
  have mid := step s sx (room.trans base1) (Or.inl (by omega))
  have core : 1193*1193*1193 ≤ r*p*s := by gcongr <;> omega
  have large : 1000000000000 ≤ wt z := by
    have a := Nat.mul_le_mul_right s (Nat.mul_le_mul_left r pq.le)
    have b := Nat.mul_le_mul_right s (Nat.mul_le_mul_right q rp.le)
    rw [mul_assoc 2304,add_mul,add_mul] at mid
    omega
  have stepAll (v : ℕ) (vx : v ∣ X) : 2304*(r*p+r*q+p*q)*v ≤ wt z := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      have vp := Nat.pos_of_dvd_of_pos vx xp
      apply step v vx
      · by_cases dv : s ∣ v
        · obtain ⟨w,rfl⟩ := dv
          have wx := (dvd_mul_left _ _).trans vx
          have wp := Nat.pos_of_dvd_of_pos wx xp
          have hist := ih w (by simpa using Nat.mul_lt_mul_of_pos_right sp.one_lt wp) wx
          have h := Nat.mul_le_mul_right w room
          rw [add_mul,mul_assoc q] at h
          have := Nat.mul_le_mul_left 2316 wp
          omega
        · have sv := (sp.coprime_iff_not_dvd.mpr dv).mul_dvd_of_dvd_of_dvd sx vx
          have h := Nat.le_of_dvd xp sv
          have ub : 1155*(1193*1193*1193)*(q*v) < 10^21 := calc
            _ ≤ 1155*(r*p*s)*(q*v) := by gcongr
            _ = 1155*(r*p*q*(s*v)) := by ring
            _ ≤ 1155*(r*p*q*X) := by gcongr
            _ < _ := by rw [← hm]; exact top
          omega
      · by_cases h : 193 ≤ v
        · exact Or.inl h
        · have := Nat.mul_le_mul qr (show v ≤ 192 by omega)
          omega
  have endX := stepAll X (dvd_refl _)
  have low : 2*(r*p*q)+1158 ≤ 2304*(r*p+r*q+p*q) := by
    have a := Nat.mul_le_mul_left (r*p) qr
    rw [mul_comm _ 2300] at a
    have b := Nat.mul_le_mul_left r pq.le
    have c := Nat.mul_le_mul_right q rp.le
    have := Nat.le_mul_of_pos_right r ppos
    omega
  have h := Nat.mul_le_mul_right X low
  rw [add_mul,mul_assoc 2,← hm] at h
  have := Nat.mul_le_mul_left 1158 xp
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
private lemma estimate {r p q s a b c d : ℕ}
    (R : r.Prime) (P : p.Prime) (Q : q.Prime) (S : s.Prime)
    (lr : 1193 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qs : q+2 ≤ s)
    (hw : (1155 * (r^a*p^b*q^c*s^d)).Weird) :
    q ≤ 2300 ∧ s ≤ 1000000 ∧
    ∀ E, wt (1155 * (r^a*p^b*q^c*s^d)).properDivisors =
      1155 * (r^a*p^b*q^c*s^d) + E →
      6 ∣ E ∧ E%4 = 2 ∧ E ≤ 2*(r^a*p^b*q^c*s^d) := by
  have cop {x : ℕ} (hx : x.Prime) (hl : 1193 ≤ x) : Nat.Coprime 1155 x :=
    (hx.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 1155) he; omega)).symm
  have cr := cop R lr
  have cp := cop P (by omega)
  have cq := cop Q (by omega)
  have cs := cop S (by omega)
  have b315 : wt (Nat.divisors 1155) = 2304 := by
    change wt (Nat.divisors (3*5*7*11)) = _
    rw [mul_wt (by decide : Nat.Coprime (3*5*7) 11), mul_wt (by decide : Nat.Coprime (3*5) 7),
      mul_wt (by decide : Nat.Coprime 3 5)]
    decide
  have sigma : wt (1155 * (r^a*p^b*q^c*s^d)).divisors =
      2304*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors := by
    rw [mul_wt (show Nat.Coprime 1155 (r^a*p^b*q^c*s^d) by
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
  have total : wt (1155 * (r^a*p^b*q^c*s^d)).properDivisors + 1155*(r^a*p^b*q^c*s^d) =
      2304*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors := Nat.sum_divisors_eq_sum_properDivisors_add_self.symm.trans sigma
  have ab : 1155*(r^a*p^b*q^c*s^d) < wt (1155 * (r^a*p^b*q^c*s^d)).properDivisors := hw.1
  have hiq : q ≤ 2300 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2304) (bound_pow R a 1192 (by omega))) (bound_pow P b 1194 (by omega))) (bound_pow Q c 2300 (by omega))) (bound_pow S d 2300 (by omega)))
    have bound : 7528981920000 * (2304*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors) ≤ 17390980216247040 * (r^a*p^b*q^c*s^d) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  have his : s ≤ 1000000 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2304) (bound_pow R a 1192 (by omega))) (bound_pow P b 1194 (by omega))) (bound_pow Q c 1196 (by omega))) (bound_pow S d 1000000 (by omega)))
    have bound : 1702204608000000 * (2304*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors) ≤ 3931745590621658880 * (r^a*p^b*q^c*s^d) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab 
    omega
  refine ⟨hiq,his,?_⟩
  intro E eq
  have boundE : E ≤ 2*(r^a*p^b*q^c*s^d) := by
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2304) (bound_pow R a 1192 (by omega))) (bound_pow P b 1194 (by omega))) (bound_pow Q c 1196 (by omega))) (bound_pow S d 1198 (by omega)))
    have bound : 2039241120384 * (2304*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors) ≤ 4714158248997120 * (r^a*p^b*q^c*s^d) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab eq ⊢
    omega
  have odd : Odd (r^a*p^b*q^c*s^d) :=
    ((((R.odd_of_ne_two (by omega)).pow).mul ((P.odd_of_ne_two (by omega)).pow)).mul
      ((Q.odd_of_ne_two (by omega)).pow)).mul ((S.odd_of_ne_two (by omega)).pow)
  obtain ⟨k,hk⟩ := odd
  simp only [mul_assoc] at total eq hk boundE ⊢
  omega

set_option maxHeartbeats 1400000 in
private lemma finish {r p q s X M : ℕ}
    (hc : M.Coprime 1155) (hm : M = r*p*q*X)
    (sx : s ∣ X) (sp : s.Prime) (top : 1155*M < 10^21)
    (lr : 1193 ≤ r) (hr : r ≤ 1367) (rt : r+12 ≤ q) (ht : s ≤ 1000000)
    (rp : r < p) (pq : p < q) (qs : q < s) (qr : q ≤ 2300)
    (dr : r ∣ M) (dp : p ∣ M) (dq : q ∣ M)
    (n : ℕ) (hn : n = 1155 * M) (hnp : 0 < n)
    (he : ∀ E, wt n.properDivisors = n+E → 6 ∣ E ∧ E%4 = 2 ∧ E ≤ 2*M)
    (hw : n.Weird) : False := by
  let a := insert q (insert r allB)
  let b := insert p a
  have sm (x : ℕ) (hx : 1193 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 1155 := by decide
    intro hx'; have := h x hx'; omega
  have nr := sm r lr
  have nt : q ∉ insert r allB := by simp [sm q (by omega),show q ≠ r by omega]
  have np : p ∉ a := by simp [a,sm p (by omega)]; omega
  have wa : wt a = q+r+2304 := by
    unfold a wt
    rw [sum_insert nt, sum_insert nr,show (∑ x ∈ allB, x)=2304 by decide]; omega
  have wb : wt b = p+wt a := sum_insert np
  have ba : band a 1158 := seed lr hr rt qr
  have bb : band b 1158 := add_band np ba (by omega)
  have sub : b ⊆ n.divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hnp.ne'⟩
    simp only [b,a,mem_insert] at hx
    by_cases ha : x ∈ allB
    · have h : ∀ j ∈ allB, j ∣ 1155 := by decide
      rw [hn]; exact dvd_mul_of_dvd_left (h _ ha) _
    · rw [hn]; apply dvd_mul_of_dvd_right
      rcases hx with rfl|rfl|rfl|h <;> first | assumption | contradiction
  classical
  let family := n.divisors.powerset.filter (fun u => band u 1158)
  classical
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,bb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have mx := maxz b hmc
  have closed (x) (hx : x ∣ 1155 * M) (bound : x + 2316 ≤ wt z) : x ∈ z := by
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
  have d3r : 3*r ∣ 1155*M := Nat.mul_dvd_mul (by decide) dr
  have m3 := closed _ d3r (by omega)
  have mb : b ⊆ z := by
    intro x hx
    have hdiv := (Nat.mem_divisors.mp (sub hx)).1
    rw [hn] at hdiv
    apply closed _ hdiv
    simp only [b,a,mem_insert] at hx
    have h : ∀ j ∈ allB, j ≤ 1155 := by decide
    rcases hx with h1|h1|h1|h1
    · omega
    · omega
    · omega
    · have := h x h1; omega
  have no : 3*r ∉ b := by simp [b,a,sm (3*r) (by omega)]; omega
  have grow : wt (insert (3*r) b) ≤ wt z := Finset.sum_le_sum_of_subset (insert_subset m3 mb)
  rw [show wt (insert (3*r) b) = 3*r+wt b from sum_insert no] at grow
  have full := climb hc closed hm pos sx sp lr rp pq qs qr ht rt (by omega) top
  have abundant : n < wt n.properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  obtain ⟨h6,h4,hu⟩ := he E hE
  have rep : ∃ w ⊆ n.divisors, wt w = E := by
    by_cases big : 1158 ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · have h : E ≤ 1146 := by omega
      obtain ⟨w,hw',e⟩ := base_hit (i := E) (by omega)
      refine ⟨w,hw'.trans ?_,e⟩
      exact Subset.trans (by intro x hx; simp [b,a,hx]) sub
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
    (lr : 1193 ≤ r) (hr : r ≤ 1367) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qs : q+2 ≤ s)
    (gap : r+12 ≤ q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (top : 1155*(r^a*p^b*q^c*s^d) < 10^21)
    (hw : (1155 * (r^a*p^b*q^c*s^d)).Weird) : False := by
  obtain ⟨qr,ht,he⟩ := estimate R P Q S lr rp pq qs hw
  let M := r^a*p^b*q^c*s^d
  let X := r^(a-1)*p^(b-1)*q^(c-1)*s^d
  have hm : M = r*p*q*X := by
    unfold M X
    conv_lhs =>
      rw [← Nat.sub_add_cancel ha,← Nat.sub_add_cancel hb,← Nat.sub_add_cancel hc,pow_succ,pow_succ,pow_succ]
    ring
  have cop {x : ℕ} (hx : x.Prime) (hl : 1193 ≤ x) : x.Coprime 1155 :=
    hx.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 1155) he; omega)
  have cm : M.Coprime 1155 := by
    simp only [M,Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(cop R lr).pow_left _,(cop P (by omega)).pow_left _⟩,
      (cop Q (by omega)).pow_left _⟩,(cop S (by omega)).pow_left _⟩
  have sx : s ∣ X := dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _
  refine finish (q:=q) cm hm sx S top lr hr gap ht (by omega) (by omega) (by omega) qr ?_ ?_ ?_ _ rfl hw.1.pos he hw
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hc.ne') _) _

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2.H1 := by
  intro outer xs ys h pair
  have orig := h
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨v0,e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1,e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2,e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3,e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4,a⟩, _, ⟨R, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,b⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨s,d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  have tail := ht.2
  rcases ht with ⟨hp, _, P, _, ep, hq, _, Q, _, eq, hs, _, S, _, es, _⟩
  by_cases high : 1375 ≤ p
  · refine outer.2.2 _ _ ⟨orig.1,?_,orig.2.2⟩ pair
    simp only [List.foldr_cons, List.foldr_nil]
    exact ⟨high,tail⟩
  by_cases hp1301 : p = 1301
  · subst p
    refine outer.1 [(3,e0),(5,e1),(7,e2),(11,e3),(1297,a),(1301,b)] [(q,c),(s,d)] ⟨?_,?_,rfl⟩ pair
    · exact .cons ⟨(by decide : Nat.Prime 3),rfl,h0,g0⟩ (.cons ⟨(by decide : Nat.Prime 5),rfl,h1,g1⟩
        (.cons ⟨(by decide : Nat.Prime 7),rfl,h2,g2⟩ (.cons ⟨(by decide : Nat.Prime 11),rfl,h3,g3⟩
        (.cons ⟨R,rfl,h4,g4⟩ (.cons ⟨P,rfl,ep,by simp⟩ .nil)))))
    · simpa only [List.foldr_cons, List.foldr_nil] using tail.2.2.2.2
  by_cases hp1303 : p = 1303
  · subst p
    refine outer.2.1 [(3,e0),(5,e1),(7,e2),(11,e3),(1297,a),(1303,b)] [(q,c),(s,d)] ⟨?_,?_,rfl⟩ pair
    · exact .cons ⟨(by decide : Nat.Prime 3),rfl,h0,g0⟩ (.cons ⟨(by decide : Nat.Prime 5),rfl,h1,g1⟩
        (.cons ⟨(by decide : Nat.Prime 7),rfl,h2,g2⟩ (.cons ⟨(by decide : Nat.Prime 11),rfl,h3,g3⟩
        (.cons ⟨R,rfl,h4,g4⟩ (.cons ⟨P,rfl,ep,by simp⟩ .nil)))))
    · simpa only [List.foldr_cons, List.foldr_nil] using tail.2.2.2.2
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw _
  have en : n = 1155 * (1297^a*p^b*q^c*s^d) := by simp [n]; ring
  rw [en] at hw hn
  refine arithmetic (r := 1297) R P Q S (by decide) (by decide) (by omega) (by omega) hs ?_ h4 ep eq es hn hw
  by_contra! h
  have upper : p ≤ 1306 := by omega
  interval_cases p <;> first | omega | norm_num at P

import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2

/-
Astra 6.3 Medium, formal branch of Fang's known bound (arXiv:2207.12906).
The divisors of 1155 start a central interval when the first and third
large primes differ by at least twelve. In the exceptional close triples
a larger interval starts at 6000. A direct divisor-sum calculation rules
out smaller positive excesses. This combines the team's maximal-band and
squarefree-kernel methods with the explicit close-triple calculation.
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

open Finset

private def reaches (n b t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n ∧ i < b) ∧ ∑ i ∈ s, i = t

private def covers (n b S L : ℕ) : Prop :=
  ∀ t, t = S ∨ (L ≤ t ∧ t + L ≤ S) → reaches n b t

private lemma addCoin {n b S L a c : ℕ} (h : covers n b S L)
    (ha : a ∣ n) (hb : b ≤ a) (hc : a < c) (hs : a + 2*L ≤ S+1) :
    covers n c (S+a) L := by
  intro t ht
  by_cases hlow : t + L ≤ S
  · obtain ⟨s, hh, he⟩ := h t (.inr ⟨by omega, hlow⟩)
    exact ⟨s, fun i hi => ⟨(hh i hi).1, by have := (hh i hi).2; omega⟩, he⟩
  obtain ⟨s, hh, he⟩ := h (t-a) (by omega)
  have hout : a ∉ s := fun ha' => (hh a ha').2.not_ge hb
  refine ⟨insert a s, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨ha,hc⟩
    · exact ⟨(hh i hi).1, by have := (hh i hi).2; omega⟩
  · rw [sum_insert hout, he]; omega

private lemma splitSum {t p S L : ℕ} (hp : 1 < p) (hl : 1 ≤ L)
    (hwide : p*L + 2*L ≤ S)
    (ht : t = S+p*S ∨ (L ≤ t ∧ t+L ≤ S+p*S)) :
    ∃ a b, (a = S ∨ (L ≤ a ∧ a+L ≤ S)) ∧
      (b = 0 ∨ b = S ∨ (L ≤ b ∧ b+L ≤ S)) ∧ a+p*b = t := by
  by_cases e : t = S+p*S
  · exact ⟨S,S,.inl rfl,.inr (.inl rfl),e.symm⟩
  by_cases low : t+L ≤ S
  · exact ⟨t,0,by omega,.inl rfl,by simp⟩
  by_cases high : p*S+L ≤ t
  · exact ⟨t-p*S,S,by omega,.inr (.inl rfl),by omega⟩
  have hpl := Nat.mul_le_mul_left p hl
  rw [mul_one] at hpl
  let q := (t-L)/p
  have hq : L ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [mul_comm]; omega)
  have hq' : p*q ≤ t-L := Nat.mul_div_le _ _
  have hq'' : t-L < p*q+p := by
    have hmod := Nat.mod_lt (t-L) (show 0 < p by omega)
    have he := Nat.mod_add_div (t-L) p
    unfold q; omega
  by_cases mid : q+L ≤ S
  · exact ⟨t-p*q,q,by omega,.inr (.inr ⟨hq,mid⟩),by omega⟩
  have he : p*(S-L) = p*S-p*L := Nat.mul_sub p S L
  have hle := Nat.mul_le_mul_left p (show S-L ≤ q by omega)
  exact ⟨t-p*(S-L),S-L,by omega,by omega,by omega⟩

private lemma combine {n p a b : ℕ} (hp : 1 < p) (hcp : n.Coprime p)
    (ha : reaches n n a) (hb : reaches n n b) :
    ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n*p ∧ i < n*p ∧ i ≠ n) ∧ ∑ i ∈ s, i = a+p*b := by
  obtain ⟨s,hs,rfl⟩ := ha
  obtain ⟨u,hu,rfl⟩ := hb
  have inj : Function.Injective (p * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
  have disj : Disjoint s (u.image (p * ·)) := by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have hv : p ∣ n := dvd_trans (dvd_mul_right _ _) (hs _ hi).1
    exact hp.ne' (Nat.eq_one_of_dvd_one (by simpa [hcp.gcd_eq_one] using Nat.dvd_gcd hv (dvd_refl p)))
  refine ⟨s ∪ u.image (p * ·), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · have hh := hs i h
      exact ⟨dvd_mul_of_dvd_left hh.1 _, hh.2.trans_le (Nat.le_mul_of_pos_right _ (by omega)),hh.2.ne⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hne : p*j ≠ n := by
        intro h
        have hv : p ∣ n := h ▸ dvd_mul_right _ _
        exact hp.ne' (Nat.eq_one_of_dvd_one (by simpa [hcp.gcd_eq_one] using Nat.dvd_gcd hv (dvd_refl p)))
      rw [mul_comm n p]
      exact ⟨Nat.mul_dvd_mul (dvd_refl p) (hu j hj).1, Nat.mul_lt_mul_of_pos_left (hu j hj).2 (by omega), hne⟩
  · rw [sum_union disj, sum_image inj.injOn, Finset.mul_sum]

private lemma grow {n p S L : ℕ} (h : covers n n S L) (hp : 1 < p)
    (hcp : n.Coprime p) (hl : 1 ≤ L) (hwide : p*L + 2*L ≤ S)
    (hgap : n + 2*L ≤ S+p*S+1) :
    covers (n*p) (n*p) (S+p*S+n) L := by
  intro t ht
  have core (v : ℕ) (hv : v = S+p*S ∨ (L ≤ v ∧ v+L ≤ S+p*S)) :
      ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n*p ∧ i < n*p ∧ i ≠ n) ∧ ∑ i ∈ s, i = v := by
    obtain ⟨a,b,ha,hb,rfl⟩ := splitSum hp hl hwide hv
    have hbb : reaches n n b := by
      rcases hb with rfl|h'
      · exact ⟨∅, by simp⟩
      exact h _ h'
    exact combine hp hcp (h _ ha) hbb
  by_cases small : t+L ≤ S+p*S
  · obtain ⟨s,hs,he⟩ := core t (by omega)
    exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.1⟩,he⟩
  obtain ⟨s,hs,he⟩ := core (t-n) (by omega)
  have hn : 0 < n := by
    by_contra! hzero
    simp [show n=0 by omega] at hcp
    omega
  refine ⟨insert n s, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hp hn⟩
    exact ⟨(hs i hi).1,(hs i hi).2.1⟩
  · rw [sum_insert (fun hi => (hs _ hi).2.2 rfl),he]; omega

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma sig_def {n d z : ℕ} (hn : 0 < n) (hz : 1 < z)
    (hd : d*z ∣ n) (h : ∀ k ∈ n.properDivisors, k.Deficient) : sig d < 2*d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
  have hlt : d < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
    (Nat.le_of_dvd hn hd)
  have hh := h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
  unfold Nat.Deficient at hh
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega


private lemma small : covers 1155 1155 1149 3 := by
  have h5 : covers 1155 15 27 3 := by
    intro t ht
    rcases ht with rfl|⟨h,h2⟩
    · exact ⟨{1,3,5,7,11},by decide,by decide⟩
    have : t ≤ 24 := by omega
    interval_cases t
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
  have h6 : covers 1155 21 42 3 := addCoin h5 (a := 15) (by decide) (by decide) (by decide) (by decide)
  have h7 : covers 1155 33 63 3 := addCoin h6 (a := 21) (by decide) (by decide) (by decide) (by decide)
  have h8 : covers 1155 35 96 3 := addCoin h7 (a := 33) (by decide) (by decide) (by decide) (by decide)
  have h9 : covers 1155 55 131 3 := addCoin h8 (a := 35) (by decide) (by decide) (by decide) (by decide)
  have h10 : covers 1155 77 186 3 := addCoin h9 (a := 55) (by decide) (by decide) (by decide) (by decide)
  have h11 : covers 1155 105 263 3 := addCoin h10 (a := 77) (by decide) (by decide) (by decide) (by decide)
  have h12 : covers 1155 165 368 3 := addCoin h11 (a := 105) (by decide) (by decide) (by decide) (by decide)
  have h13 : covers 1155 231 533 3 := addCoin h12 (a := 165) (by decide) (by decide) (by decide) (by decide)
  have h14 : covers 1155 385 764 3 := addCoin h13 (a := 231) (by decide) (by decide) (by decide) (by decide)
  have h15 : covers 1155 1155 1149 3 := addCoin h14 (a := 385) (by decide) (by decide) (by decide) (by decide)
  exact h15

set_option maxHeartbeats 1000000 in
private lemma seedEdge : covers 1948943535 1948943535 1944807249 6000 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ 1948943535 ∧ i < 9107) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches 1948943535 9107 t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (by decide : 1155 ∣ 1948943535), (hs i h).2.trans (by decide)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h23 : covers 1948943535 9107 34765 6000 := by
    intro t ht
    by_cases e5204 : t ≤ 6350
    · apply patch {1301,3903} (by decide)
      rw [show (∑ i ∈ ({1301,3903} : Finset ℕ), i) = 5204 by decide]; omega
    by_cases e6347 : t ≤ 7493
    · apply patch {1155,1301,3891} (by decide)
      rw [show (∑ i ∈ ({1155,1301,3891} : Finset ℕ), i) = 6347 by decide]; omega
    by_cases e6505 : t ≤ 7651
    · apply patch {6505} (by decide)
      rw [show (∑ i ∈ ({6505} : Finset ℕ), i) = 6505 by decide]; omega
    by_cases e7644 : t ≤ 8790
    · apply patch {1155,1297,1301,3891} (by decide)
      rw [show (∑ i ∈ ({1155,1297,1301,3891} : Finset ℕ), i) = 7644 by decide]; omega
    by_cases e7806 : t ≤ 8952
    · apply patch {1301,6505} (by decide)
      rw [show (∑ i ∈ ({1301,6505} : Finset ℕ), i) = 7806 by decide]; omega
    by_cases e8949 : t ≤ 10095
    · apply patch {1155,3891,3903} (by decide)
      rw [show (∑ i ∈ ({1155,3891,3903} : Finset ℕ), i) = 8949 by decide]; omega
    by_cases e9103 : t ≤ 10249
    · apply patch {1297,1301,6505} (by decide)
      rw [show (∑ i ∈ ({1297,1301,6505} : Finset ℕ), i) = 9103 by decide]; omega
    by_cases e10246 : t ≤ 11392
    · apply patch {1155,1297,3891,3903} (by decide)
      rw [show (∑ i ∈ ({1155,1297,3891,3903} : Finset ℕ), i) = 10246 by decide]; omega
    by_cases e10408 : t ≤ 11554
    · apply patch {3903,6505} (by decide)
      rw [show (∑ i ∈ ({3903,6505} : Finset ℕ), i) = 10408 by decide]; omega
    by_cases e11551 : t ≤ 12697
    · apply patch {1155,3891,6505} (by decide)
      rw [show (∑ i ∈ ({1155,3891,6505} : Finset ℕ), i) = 11551 by decide]; omega
    by_cases e11709 : t ≤ 12855
    · apply patch {1301,3903,6505} (by decide)
      rw [show (∑ i ∈ ({1301,3903,6505} : Finset ℕ), i) = 11709 by decide]; omega
    by_cases e12852 : t ≤ 13998
    · apply patch {1155,1301,3891,6505} (by decide)
      rw [show (∑ i ∈ ({1155,1301,3891,6505} : Finset ℕ), i) = 12852 by decide]; omega
    by_cases e13006 : t ≤ 14152
    · apply patch {1297,1301,3903,6505} (by decide)
      rw [show (∑ i ∈ ({1297,1301,3903,6505} : Finset ℕ), i) = 13006 by decide]; omega
    by_cases e14149 : t ≤ 15295
    · apply patch {1155,1297,1301,3891,6505} (by decide)
      rw [show (∑ i ∈ ({1155,1297,1301,3891,6505} : Finset ℕ), i) = 14149 by decide]; omega
    by_cases e14299 : t ≤ 15445
    · apply patch {3891,3903,6505} (by decide)
      rw [show (∑ i ∈ ({3891,3903,6505} : Finset ℕ), i) = 14299 by decide]; omega
    by_cases e15442 : t ≤ 16588
    · apply patch {1155,1297,6485,6505} (by decide)
      rw [show (∑ i ∈ ({1155,1297,6485,6505} : Finset ℕ), i) = 15442 by decide]; omega
    by_cases e15600 : t ≤ 16746
    · apply patch {1301,3891,3903,6505} (by decide)
      rw [show (∑ i ∈ ({1301,3891,3903,6505} : Finset ℕ), i) = 15600 by decide]; omega
    by_cases e16743 : t ≤ 17889
    · apply patch {1155,1297,1301,6485,6505} (by decide)
      rw [show (∑ i ∈ ({1155,1297,1301,6485,6505} : Finset ℕ), i) = 16743 by decide]; omega
    by_cases e16897 : t ≤ 18043
    · apply patch {1297,1301,3891,3903,6505} (by decide)
      rw [show (∑ i ∈ ({1297,1301,3891,3903,6505} : Finset ℕ), i) = 16897 by decide]; omega
    by_cases e18040 : t ≤ 19186
    · apply patch {1155,1301,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1155,1301,6505,9079} : Finset ℕ), i) = 18040 by decide]; omega
    by_cases e18194 : t ≤ 19340
    · apply patch {1301,3903,6485,6505} (by decide)
      rw [show (∑ i ∈ ({1301,3903,6485,6505} : Finset ℕ), i) = 18194 by decide]; omega
    by_cases e19337 : t ≤ 20483
    · apply patch {1155,1301,3891,6485,6505} (by decide)
      rw [show (∑ i ∈ ({1155,1301,3891,6485,6505} : Finset ℕ), i) = 19337 by decide]; omega
    by_cases e19491 : t ≤ 20637
    · apply patch {1297,1301,3903,6485,6505} (by decide)
      rw [show (∑ i ∈ ({1297,1301,3903,6485,6505} : Finset ℕ), i) = 19491 by decide]; omega
    by_cases e20634 : t ≤ 21780
    · apply patch {1155,1297,1301,3891,6485,6505} (by decide)
      rw [show (∑ i ∈ ({1155,1297,1301,3891,6485,6505} : Finset ℕ), i) = 20634 by decide]; omega
    by_cases e20788 : t ≤ 21934
    · apply patch {1301,3903,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1301,3903,6505,9079} : Finset ℕ), i) = 20788 by decide]; omega
    by_cases e21931 : t ≤ 23077
    · apply patch {1155,1301,3891,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1155,1301,3891,6505,9079} : Finset ℕ), i) = 21931 by decide]; omega
    by_cases e22085 : t ≤ 23231
    · apply patch {1301,3891,3903,6485,6505} (by decide)
      rw [show (∑ i ∈ ({1301,3891,3903,6485,6505} : Finset ℕ), i) = 22085 by decide]; omega
    by_cases e23228 : t ≤ 24374
    · apply patch {1155,1297,1301,3891,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1155,1297,1301,3891,6505,9079} : Finset ℕ), i) = 23228 by decide]; omega
    by_cases e23382 : t ≤ 24528
    · apply patch {1297,1301,3891,3903,6485,6505} (by decide)
      rw [show (∑ i ∈ ({1297,1301,3891,3903,6485,6505} : Finset ℕ), i) = 23382 by decide]; omega
    by_cases e24525 : t ≤ 25671
    · apply patch {1155,1301,6485,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1155,1301,6485,6505,9079} : Finset ℕ), i) = 24525 by decide]; omega
    by_cases e24679 : t ≤ 25825
    · apply patch {1301,3891,3903,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1301,3891,3903,6505,9079} : Finset ℕ), i) = 24679 by decide]; omega
    by_cases e25822 : t ≤ 26968
    · apply patch {1155,1297,1301,6485,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1155,1297,1301,6485,6505,9079} : Finset ℕ), i) = 25822 by decide]; omega
    by_cases e25976 : t ≤ 27122
    · apply patch {1297,1301,3891,3903,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1297,1301,3891,3903,6505,9079} : Finset ℕ), i) = 25976 by decide]; omega
    by_cases e27115 : t ≤ 28261
    · apply patch {1155,3891,6485,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1155,3891,6485,6505,9079} : Finset ℕ), i) = 27115 by decide]; omega
    by_cases e27273 : t ≤ 28419
    · apply patch {1301,3903,6485,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1301,3903,6485,6505,9079} : Finset ℕ), i) = 27273 by decide]; omega
    by_cases e28416 : t ≤ 29562
    · apply patch {1155,1301,3891,6485,6505,9079} (by decide)
      rw [show (∑ i ∈ ({1155,1301,3891,6485,6505,9079} : Finset ℕ), i) = 28416 by decide]; omega
    apply patch {1155,1297,1301,3891,3903,6485,6505,9079} (by decide)
    rw [show (∑ i ∈ ({1155,1297,1301,3891,3903,6485,6505,9079} : Finset ℕ), i) = 33616 by decide]; omega
  have h24 : covers 1948943535 14267 43872 6000 := addCoin h23 (a := 9107) (by decide) (by decide) (by decide) (by decide)
  have h25 : covers 1948943535 14311 58139 6000 := addCoin h24 (a := 14267) (by decide) (by decide) (by decide) (by decide)
  have h26 : covers 1948943535 19455 72450 6000 := addCoin h25 (a := 14311) (by decide) (by decide) (by decide) (by decide)
  have h27 : covers 1948943535 19515 91905 6000 := addCoin h26 (a := 19455) (by decide) (by decide) (by decide) (by decide)
  have h28 : covers 1948943535 27237 111420 6000 := addCoin h27 (a := 19515) (by decide) (by decide) (by decide) (by decide)
  have h29 : covers 1948943535 27321 138657 6000 := addCoin h28 (a := 27237) (by decide) (by decide) (by decide) (by decide)
  have h30 : covers 1948943535 42801 165978 6000 := addCoin h29 (a := 27321) (by decide) (by decide) (by decide) (by decide)
  have h31 : covers 1948943535 42933 208779 6000 := addCoin h30 (a := 42801) (by decide) (by decide) (by decide) (by decide)
  have h32 : covers 1948943535 45395 251712 6000 := addCoin h31 (a := 42933) (by decide) (by decide) (by decide) (by decide)
  have h33 : covers 1948943535 45535 297107 6000 := addCoin h32 (a := 45395) (by decide) (by decide) (by decide) (by decide)
  have h34 : covers 1948943535 71335 342642 6000 := addCoin h33 (a := 45535) (by decide) (by decide) (by decide) (by decide)
  have h35 : covers 1948943535 71555 413977 6000 := addCoin h34 (a := 71335) (by decide) (by decide) (by decide) (by decide)
  have h36 : covers 1948943535 99869 485532 6000 := addCoin h35 (a := 71555) (by decide) (by decide) (by decide) (by decide)
  have h37 : covers 1948943535 100177 585401 6000 := addCoin h36 (a := 99869) (by decide) (by decide) (by decide) (by decide)
  have h38 : covers 1948943535 136185 685578 6000 := addCoin h37 (a := 100177) (by decide) (by decide) (by decide) (by decide)
  have h39 : covers 1948943535 136605 821763 6000 := addCoin h38 (a := 136185) (by decide) (by decide) (by decide) (by decide)
  have h40 : covers 1948943535 214005 958368 6000 := addCoin h39 (a := 136605) (by decide) (by decide) (by decide) (by decide)
  have h41 : covers 1948943535 214665 1172373 6000 := addCoin h40 (a := 214005) (by decide) (by decide) (by decide) (by decide)
  have h42 : covers 1948943535 299607 1387038 6000 := addCoin h41 (a := 214665) (by decide) (by decide) (by decide) (by decide)
  have h43 : covers 1948943535 300531 1686645 6000 := addCoin h42 (a := 299607) (by decide) (by decide) (by decide) (by decide)
  have h44 : covers 1948943535 499345 1987176 6000 := addCoin h43 (a := 300531) (by decide) (by decide) (by decide) (by decide)
  have h45 : covers 1948943535 500885 2486521 6000 := addCoin h44 (a := 499345) (by decide) (by decide) (by decide) (by decide)
  have h46 : covers 1948943535 1498035 2987406 6000 := addCoin h45 (a := 500885) (by decide) (by decide) (by decide) (by decide)
  have h47 : covers 1948943535 1502655 4485441 6000 := addCoin h46 (a := 1498035) (by decide) (by decide) (by decide) (by decide)
  have h48 : covers 1948943535 1687397 5988096 6000 := addCoin h47 (a := 1502655) (by decide) (by decide) (by decide) (by decide)
  have h49 : covers 1948943535 5062191 7675493 6000 := addCoin h48 (a := 1687397) (by decide) (by decide) (by decide) (by decide)
  have h50 : covers 1948943535 8436985 12737684 6000 := addCoin h49 (a := 5062191) (by decide) (by decide) (by decide) (by decide)
  have h51 : covers 1948943535 11811779 21174669 6000 := addCoin h50 (a := 8436985) (by decide) (by decide) (by decide) (by decide)
  have h52 : covers 1948943535 18561367 32986448 6000 := addCoin h51 (a := 11811779) (by decide) (by decide) (by decide) (by decide)
  have h53 : covers 1948943535 25310955 51547815 6000 := addCoin h52 (a := 18561367) (by decide) (by decide) (by decide) (by decide)
  have h54 : covers 1948943535 35435337 76858770 6000 := addCoin h53 (a := 25310955) (by decide) (by decide) (by decide) (by decide)
  have h55 : covers 1948943535 55684101 112294107 6000 := addCoin h54 (a := 35435337) (by decide) (by decide) (by decide) (by decide)
  have h56 : covers 1948943535 59058895 167978208 6000 := addCoin h55 (a := 55684101) (by decide) (by decide) (by decide) (by decide)
  have h57 : covers 1948943535 92806835 227037103 6000 := addCoin h56 (a := 59058895) (by decide) (by decide) (by decide) (by decide)
  have h58 : covers 1948943535 129929569 319843938 6000 := addCoin h57 (a := 92806835) (by decide) (by decide) (by decide) (by decide)
  have h59 : covers 1948943535 177176685 449773507 6000 := addCoin h58 (a := 129929569) (by decide) (by decide) (by decide) (by decide)
  have h60 : covers 1948943535 278420505 626950192 6000 := addCoin h59 (a := 177176685) (by decide) (by decide) (by decide) (by decide)
  have h61 : covers 1948943535 389788707 905370697 6000 := addCoin h60 (a := 278420505) (by decide) (by decide) (by decide) (by decide)
  have h62 : covers 1948943535 649647845 1295159404 6000 := addCoin h61 (a := 389788707) (by decide) (by decide) (by decide) (by decide)
  have h63 : covers 1948943535 1948943535 1944807249 6000 := addCoin h62 (a := 649647845) (by decide) (by decide) (by decide) (by decide)
  exact h63

private lemma excess_bound {N p : ℕ} (hp : p.Prime) (dp : p ∣ N) (hn : 0 < N)
    (defi : ∀ d ∈ (N*p).properDivisors, d.Deficient) :
    (sig (N*p) - 2*(N*p))*p ≤ 2*N := by
  have np := Nat.mul_pos hn hp.pos
  have low := sig_def np hp.one_lt (dvd_refl (N*p)) defi
  obtain ⟨a,ha⟩ := dp
  have ap : 0 < a := by rw [ha] at hn; exact Nat.pos_of_mul_pos_left hn
  have low' := sig_def np hp.one_lt (show a*p ∣ N*p by
    rw [mul_comm a, ← ha]; exact dvd_mul_right _ _) defi
  have part : (N*p).divisors ⊆ a.divisors ∪ N.divisors.image (p * ·) := by
    intro d hd
    have dd := Nat.dvd_of_mem_divisors hd
    by_cases h : p ∣ d
    · obtain ⟨k,rfl⟩ := h
      rw [mul_comm N p] at dd
      exact mem_union_right _ (mem_image.mpr ⟨k,Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos dd,hn.ne'⟩,rfl⟩)
    have hcp := (hp.coprime_iff_not_dvd.mpr h).symm
    have dd' := hcp.dvd_of_dvd_mul_right dd
    rw [ha] at dd'
    exact mem_union_left _ (Nat.mem_divisors.mpr ⟨hcp.dvd_of_dvd_mul_left dd',ap.ne'⟩)
  have major : sig (N*p) ≤ sig a + p * sig N := by
    have hi : Function.Injective (p * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    unfold sig
    apply le_trans (sum_le_sum_of_subset part)
    have h := sum_union_inter (s₁ := a.divisors) (s₂ := N.divisors.image (p * ·))  (f := fun x => x)
    rw [sum_image hi.injOn, ← Finset.mul_sum] at h
    omega
  have hh := Nat.mul_le_mul_left p low.le
  rw [show p*(2*N) = 2*(N*p) by ring] at hh
  calc
    _ ≤ 2*a*p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [ha]; ring

private lemma enough {n N S : ℕ} (hw : n.Weird) (D : N ∣ n)
    (cov : covers N N S 6000) (lo : 2*n+6000 ≤ sig n)
    (hi : sig n - 2*n + 6000 ≤ S) : False := by
  have hn := hw.1.pos
  have hsum : sig n = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  obtain ⟨w,hw',eq⟩ := cov (sig n-2*n) (.inr ⟨by omega,hi⟩)
  have sub : w ⊆ n.properDivisors := fun i hi => Nat.mem_properDivisors.mpr
    ⟨dvd_trans (hw' i hi).1 D, (hw' i hi).2.trans_le (Nat.le_of_dvd hn D)⟩
  refine hw.2 ⟨hn,n.properDivisors \ w,sdiff_subset,?_⟩
  have := sum_sdiff sub (f := fun x => x)
  omega

private lemma extra {n N S u : ℕ} (hw : n.Weird) (defi : ∀ d ∈ n.properDivisors, d.Deficient)
    (cov : covers N N S 6000) (large : 20000 ≤ N) (hn : N ≤ 2*S)
    (hp : u.Prime) (hu : 100 ≤ u) (dv : u ∣ N) (eq : n = N*u)
    (lo : 2*n+6000 ≤ sig n) : False := by
  subst n
  have hv := excess_bound hp dv (by omega) defi
  have := Nat.mul_le_mul_left (sig (N*u)-2*(N*u)) hu
  exact enough hw (dvd_mul_right _ _) cov lo (by omega)

private lemma abundant' {n : ℕ} (hw : n.Weird) : 2*n < sig n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right hw.1 n

private lemma sig_sq {s : ℕ} (S : s.Prime) : sig (s^2) = 1+s+s*s := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow S]
  simp [sum_range_succ,pow_two]

private lemma radical {r p q a b c d : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1299 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hn : 1155 * 1297^a * r^b * p^c * q^d < 10^21) :
    let N := 1498035 * r * p * q
    let n := 1155 * 1297^a * r^b * p^c * q^d
    N < 10^21 ∧ (n = N ∨ n = N*1297 ∨ n = N*r ∨ n = N*p ∨ n = N*q) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  dsimp only
  let N := 1498035*r*p*q
  have Npos : 0 < N := by dsimp [N]; have := hr.pos; have := hpr.pos; have := hqr.pos; positivity
  have bound : N * 1297^(i+j+k+l) < 10^21 := by
    refine lt_of_le_of_lt ?_ hn
    rw [pow_add, pow_add, pow_add]
    have h := Nat.mul_le_mul_left N
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1297^i)
        (Nat.pow_le_pow_left (show 1297 ≤ r by omega) j))
        (Nat.pow_le_pow_left (show 1297 ≤ p by omega) k))
        (Nat.pow_le_pow_left (show 1297 ≤ q by omega) l))
    apply h.trans
    dsimp [N]; simp only [pow_succ]; exact le_of_eq (by ring)
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right N (by positivity)) bound,?_⟩
  have total : i+j+k+l < 2 := by
    by_contra! ht
    have minN : 1498035*1299*1299*1299 ≤ N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr0) (by omega)) (by omega)
    have bad := Nat.mul_le_mul minN (Nat.pow_le_pow_right (by decide : 0<1297) ht)
    omega
  have modes : (i=0 ∧ j=0 ∧ k=0 ∧ l=0) ∨ (i=1 ∧ j=0 ∧ k=0 ∧ l=0) ∨
      (i=0 ∧ j=1 ∧ k=0 ∧ l=0) ∨ (i=0 ∧ j=0 ∧ k=1 ∧ l=0) ∨
      (i=0 ∧ j=0 ∧ k=0 ∧ l=1) := by omega
  rcases modes with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left; ring
  · right; left; ring
  · right; right; left; ring
  · right; right; right; left; ring
  · right; right; right; right; ring



set_option maxHeartbeats 2600000 in
private lemma edge1303 {s a b c d : ℕ} (S : s.Prime) (qs : 1303+2 ≤ s)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (top : 1155*1297^a*1301^b*1303^c*s^d < 10^21)
    (hw : (1155*1297^a*1301^b*1303^c*s^d).Weird)
    (defi : ∀ j ∈ (1155*1297^a*1301^b*1303^c*s^d).properDivisors, j.Deficient) : False := by
  have Q : Nat.Prime 1303 := by norm_num
  have P : Nat.Prime 1301 := by norm_num
  have R : Nat.Prime 1297 := by norm_num
  obtain ⟨lim,modes⟩ := radical P Q S (by decide) (by decide) qs ha hb hc hd top
  change 2539473426105*s < 10^21 at lim
  have ub : s ≤ 400000000 := by omega
  have cop : Nat.Coprime 2539473426105 s := by
    change Nat.Coprime (3*5*7*11*1297*1301*1303) s
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide) S).mpr (by omega),
      (Nat.coprime_primes (by decide) S).mpr (by omega)⟩,
      (Nat.coprime_primes (by decide) S).mpr (by omega)⟩,
      (Nat.coprime_primes (by decide) S).mpr (by omega)⟩,
      (Nat.coprime_primes R S).mpr (by omega)⟩,
      (Nat.coprime_primes P S).mpr (by omega)⟩,
      (Nat.coprime_primes Q S).mpr (by omega)⟩
  have total : sig (3*5*7*11*1297*1301*1303) = 5077451022336 := by
    rw [sig_mul (a:=3*5*7*11*1297*1301) (b:=1303) (by decide)]
    rw [sig_mul (a:=3*5*7*11*1297) (b:=1301) (by decide)]
    rw [sig_mul (a:=3*5*7*11) (b:=1297) (by decide)]
    rw [sig_mul (a:=3*5*7) (b:=11) (by decide)]
    rw [sig_mul (a:=3*5) (b:=7) (by decide)]
    rw [sig_mul (a:=3) (b:=5) (by decide)]
    rw [sig_prime (by norm_num : Nat.Prime 3)]
    rw [sig_prime (by norm_num : Nat.Prime 5)]
    rw [sig_prime (by norm_num : Nat.Prime 7)]
    rw [sig_prime (by norm_num : Nat.Prime 11)]
    rw [sig_prime (by norm_num : Nat.Prime 1297)]
    rw [sig_prime (by norm_num : Nat.Prime 1301)]
    rw [sig_prime (by norm_num : Nat.Prime 1303)]
  change sig 2539473426105 = 5077451022336 at total
  have c0 : covers 2539473426105 2539473426105 2537977596231 6000 :=
    grow (p:=1303) seedEdge (by decide) (by decide) (by decide) (by decide) (by decide)
  have cov := grow c0 S.one_lt cop (by decide) (by omega) (by omega)
  have big : 20000 ≤ 2539473426105*s := by omega
  have wide : 2539473426105*s ≤ 2*(2537977596231+s*2537977596231+2539473426105) := by omega
  have hab := abundant' hw
  rcases modes with h|h|h|h|h
  · change 1155*1297^a*1301^b*1303^c*s^d = 2539473426105*s at h
    rw [h] at hw hab
    apply enough hw (dvd_refl _) cov
    · rw [sig_mul cop,total,sig_prime S] at hab ⊢
      by_cases hs : s ≤ 3394 <;> omega
    · rw [sig_mul cop,total,sig_prime S]
      omega
  · change 1155*1297^a*1301^b*1303^c*s^d = 2539473426105*s*1297 at h
    refine extra hw defi cov big wide R (by decide) (dvd_mul_of_dvd_left (by decide) _) h ?_
    have cc := cop.mul_left ((Nat.coprime_primes R S).mpr (by omega))
    rw [h,mul_right_comm 2539473426105,sig_mul cc,sig_prime S] at hab ⊢
    have partialSum : sig (3*5*7*11*(1297^2)*1301*1303) = 6585457887719424 := by
      rw [sig_mul (a:=3*5*7*11*(1297^2)*1301) (b:=1303) (by decide)]
      rw [sig_mul (a:=3*5*7*11*(1297^2)) (b:=1301) (by decide)]
      rw [sig_mul (a:=3*5*7*11) (b:=(1297^2)) (by decide)]
      rw [sig_mul (a:=3*5*7) (b:=11) (by decide)]
      rw [sig_mul (a:=3*5) (b:=7) (by decide)]
      rw [sig_mul (a:=3) (b:=5) (by decide)]
      rw [sig_prime (by norm_num : Nat.Prime 3)]
      rw [sig_prime (by norm_num : Nat.Prime 5)]
      rw [sig_prime (by norm_num : Nat.Prime 7)]
      rw [sig_prime (by norm_num : Nat.Prime 11)]
      rw [sig_sq (by norm_num : Nat.Prime 1297)]
      rw [sig_prime (by norm_num : Nat.Prime 1301)]
      rw [sig_prime (by norm_num : Nat.Prime 1303)]
    change sig (2539473426105*1297) = 6585457887719424 at partialSum
    rw [partialSum] at hab ⊢
    by_cases hs : s ≤ 3401 <;> omega
  · change 1155*1297^a*1301^b*1303^c*s^d = 2539473426105*s*1301 at h
    refine extra hw defi cov big wide P (by decide) (dvd_mul_of_dvd_left (by decide) _) h ?_
    have cc := cop.mul_left ((Nat.coprime_primes P S).mpr (by omega))
    rw [h,mul_right_comm 2539473426105,sig_mul cc,sig_prime S] at hab ⊢
    have partialSum : sig (3*5*7*11*1297*(1301^2)*1303) = 6605767679791104 := by
      rw [sig_mul (a:=3*5*7*11*1297*(1301^2)) (b:=1303) (by decide)]
      rw [sig_mul (a:=3*5*7*11*1297) (b:=(1301^2)) (by decide)]
      rw [sig_mul (a:=3*5*7*11) (b:=1297) (by decide)]
      rw [sig_mul (a:=3*5*7) (b:=11) (by decide)]
      rw [sig_mul (a:=3*5) (b:=7) (by decide)]
      rw [sig_mul (a:=3) (b:=5) (by decide)]
      rw [sig_prime (by norm_num : Nat.Prime 3)]
      rw [sig_prime (by norm_num : Nat.Prime 5)]
      rw [sig_prime (by norm_num : Nat.Prime 7)]
      rw [sig_prime (by norm_num : Nat.Prime 11)]
      rw [sig_prime (by norm_num : Nat.Prime 1297)]
      rw [sig_sq (by norm_num : Nat.Prime 1301)]
      rw [sig_prime (by norm_num : Nat.Prime 1303)]
    change sig (2539473426105*1301) = 6605767679791104 at partialSum
    rw [partialSum] at hab ⊢
    by_cases hs : s ≤ 3401 <;> omega
  · change 1155*1297^a*1301^b*1303^c*s^d = 2539473426105*s*1303 at h
    refine extra hw defi cov big wide Q (by decide) (dvd_mul_of_dvd_left (by decide) _) h ?_
    have cc := cop.mul_left ((Nat.coprime_primes Q S).mpr (by omega))
    rw [h,mul_right_comm 2539473426105,sig_mul cc,sig_prime S] at hab ⊢
    have partialSum : sig (3*5*7*11*1297*1301*(1303^2)) = 6615922575854592 := by
      rw [sig_mul (a:=3*5*7*11*1297*1301) (b:=(1303^2)) (by decide)]
      rw [sig_mul (a:=3*5*7*11*1297) (b:=1301) (by decide)]
      rw [sig_mul (a:=3*5*7*11) (b:=1297) (by decide)]
      rw [sig_mul (a:=3*5*7) (b:=11) (by decide)]
      rw [sig_mul (a:=3*5) (b:=7) (by decide)]
      rw [sig_mul (a:=3) (b:=5) (by decide)]
      rw [sig_prime (by norm_num : Nat.Prime 3)]
      rw [sig_prime (by norm_num : Nat.Prime 5)]
      rw [sig_prime (by norm_num : Nat.Prime 7)]
      rw [sig_prime (by norm_num : Nat.Prime 11)]
      rw [sig_prime (by norm_num : Nat.Prime 1297)]
      rw [sig_prime (by norm_num : Nat.Prime 1301)]
      rw [sig_sq (by norm_num : Nat.Prime 1303)]
    change sig (2539473426105*1303) = 6615922575854592 at partialSum
    rw [partialSum] at hab ⊢
    by_cases hs : s ≤ 3401 <;> omega
  · change 1155*1297^a*1301^b*1303^c*s^d = 2539473426105*s*s at h
    refine extra hw defi cov big wide S (by omega) (dvd_mul_left _ _) h ?_
    rw [h,mul_assoc 2539473426105,← pow_two,sig_mul (cop.pow_right _),sig_sq S,total,pow_two] at hab ⊢
    by_cases hs : s ≤ 3394
    · have := Nat.mul_le_mul_left s hs
      nlinarith only [this]
    by_cases hi : 3396 ≤ s
    · have := Nat.mul_le_mul_left s hi
      nlinarith only [hi,this,hab]
    have fix : s = 3395 := by omega
    subst s
    decide


set_option maxHeartbeats 2600000 in
private lemma edge1307 {s a b c d : ℕ} (S : s.Prime) (qs : 1307+2 ≤ s)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (top : 1155*1297^a*1301^b*1307^c*s^d < 10^21)
    (hw : (1155*1297^a*1301^b*1307^c*s^d).Weird)
    (defi : ∀ j ∈ (1155*1297^a*1301^b*1307^c*s^d).properDivisors, j.Deficient) : False := by
  have Q : Nat.Prime 1307 := by norm_num
  have P : Nat.Prime 1301 := by norm_num
  have R : Nat.Prime 1297 := by norm_num
  obtain ⟨lim,modes⟩ := radical P Q S (by decide) (by decide) qs ha hb hc hd top
  change 2547269200245*s < 10^21 at lim
  have ub : s ≤ 400000000 := by omega
  have cop : Nat.Coprime 2547269200245 s := by
    change Nat.Coprime (3*5*7*11*1297*1301*1307) s
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide) S).mpr (by omega),
      (Nat.coprime_primes (by decide) S).mpr (by omega)⟩,
      (Nat.coprime_primes (by decide) S).mpr (by omega)⟩,
      (Nat.coprime_primes (by decide) S).mpr (by omega)⟩,
      (Nat.coprime_primes R S).mpr (by omega)⟩,
      (Nat.coprime_primes P S).mpr (by omega)⟩,
      (Nat.coprime_primes Q S).mpr (by omega)⟩
  have total : sig (3*5*7*11*1297*1301*1307) = 5093026025472 := by
    rw [sig_mul (a:=3*5*7*11*1297*1301) (b:=1307) (by decide)]
    rw [sig_mul (a:=3*5*7*11*1297) (b:=1301) (by decide)]
    rw [sig_mul (a:=3*5*7*11) (b:=1297) (by decide)]
    rw [sig_mul (a:=3*5*7) (b:=11) (by decide)]
    rw [sig_mul (a:=3*5) (b:=7) (by decide)]
    rw [sig_mul (a:=3) (b:=5) (by decide)]
    rw [sig_prime (by norm_num : Nat.Prime 3)]
    rw [sig_prime (by norm_num : Nat.Prime 5)]
    rw [sig_prime (by norm_num : Nat.Prime 7)]
    rw [sig_prime (by norm_num : Nat.Prime 11)]
    rw [sig_prime (by norm_num : Nat.Prime 1297)]
    rw [sig_prime (by norm_num : Nat.Prime 1301)]
    rw [sig_prime (by norm_num : Nat.Prime 1307)]
  change sig 2547269200245 = 5093026025472 at total
  have c0 : covers 2547269200245 2547269200245 2545756825227 6000 :=
    grow (p:=1307) seedEdge (by decide) (by decide) (by decide) (by decide) (by decide)
  have cov := grow c0 S.one_lt cop (by decide) (by omega) (by omega)
  have big : 20000 ≤ 2547269200245*s := by omega
  have wide : 2547269200245*s ≤ 2*(2545756825227+s*2545756825227+2547269200245) := by omega
  have hab := abundant' hw
  rcases modes with h|h|h|h|h
  · change 1155*1297^a*1301^b*1307^c*s^d = 2547269200245*s at h
    rw [h] at hw hab
    apply enough hw (dvd_refl _) cov
    · rw [sig_mul cop,total,sig_prime S] at hab ⊢
      by_cases hs : s ≤ 3367 <;> omega
    · rw [sig_mul cop,total,sig_prime S]
      omega
  · change 1155*1297^a*1301^b*1307^c*s^d = 2547269200245*s*1297 at h
    refine extra hw defi cov big wide R (by decide) (dvd_mul_of_dvd_left (by decide) _) h ?_
    have cc := cop.mul_left ((Nat.coprime_primes R S).mpr (by omega))
    rw [h,mul_right_comm 2547269200245,sig_mul cc,sig_prime S] at hab ⊢
    have partialSum : sig (3*5*7*11*(1297^2)*1301*1307) = 6605658678786048 := by
      rw [sig_mul (a:=3*5*7*11*(1297^2)*1301) (b:=1307) (by decide)]
      rw [sig_mul (a:=3*5*7*11*(1297^2)) (b:=1301) (by decide)]
      rw [sig_mul (a:=3*5*7*11) (b:=(1297^2)) (by decide)]
      rw [sig_mul (a:=3*5*7) (b:=11) (by decide)]
      rw [sig_mul (a:=3*5) (b:=7) (by decide)]
      rw [sig_mul (a:=3) (b:=5) (by decide)]
      rw [sig_prime (by norm_num : Nat.Prime 3)]
      rw [sig_prime (by norm_num : Nat.Prime 5)]
      rw [sig_prime (by norm_num : Nat.Prime 7)]
      rw [sig_prime (by norm_num : Nat.Prime 11)]
      rw [sig_sq (by norm_num : Nat.Prime 1297)]
      rw [sig_prime (by norm_num : Nat.Prime 1301)]
      rw [sig_prime (by norm_num : Nat.Prime 1307)]
    change sig (2547269200245*1297) = 6605658678786048 at partialSum
    rw [partialSum] at hab ⊢
    by_cases hs : s ≤ 3374 <;> omega
  · change 1155*1297^a*1301^b*1307^c*s^d = 2547269200245*s*1301 at h
    refine extra hw defi cov big wide P (by decide) (dvd_mul_of_dvd_left (by decide) _) h ?_
    have cc := cop.mul_left ((Nat.coprime_primes P S).mpr (by omega))
    rw [h,mul_right_comm 2547269200245,sig_mul cc,sig_prime S] at hab ⊢
    have partialSum : sig (3*5*7*11*1297*(1301^2)*1307) = 6626030770833408 := by
      rw [sig_mul (a:=3*5*7*11*1297*(1301^2)) (b:=1307) (by decide)]
      rw [sig_mul (a:=3*5*7*11*1297) (b:=(1301^2)) (by decide)]
      rw [sig_mul (a:=3*5*7*11) (b:=1297) (by decide)]
      rw [sig_mul (a:=3*5*7) (b:=11) (by decide)]
      rw [sig_mul (a:=3*5) (b:=7) (by decide)]
      rw [sig_mul (a:=3) (b:=5) (by decide)]
      rw [sig_prime (by norm_num : Nat.Prime 3)]
      rw [sig_prime (by norm_num : Nat.Prime 5)]
      rw [sig_prime (by norm_num : Nat.Prime 7)]
      rw [sig_prime (by norm_num : Nat.Prime 11)]
      rw [sig_prime (by norm_num : Nat.Prime 1297)]
      rw [sig_sq (by norm_num : Nat.Prime 1301)]
      rw [sig_prime (by norm_num : Nat.Prime 1307)]
    change sig (2547269200245*1301) = 6626030770833408 at partialSum
    rw [partialSum] at hab ⊢
    by_cases hs : s ≤ 3374 <;> omega
  · change 1155*1297^a*1301^b*1307^c*s^d = 2547269200245*s*1307 at h
    refine extra hw defi cov big wide Q (by decide) (dvd_mul_of_dvd_left (by decide) _) h ?_
    have cc := cop.mul_left ((Nat.coprime_primes Q S).mpr (by omega))
    rw [h,mul_right_comm 2547269200245,sig_mul cc,sig_prime S] at hab ⊢
    have partialSum : sig (3*5*7*11*1297*1301*(1307^2)) = 6656588909042688 := by
      rw [sig_mul (a:=3*5*7*11*1297*1301) (b:=(1307^2)) (by decide)]
      rw [sig_mul (a:=3*5*7*11*1297) (b:=1301) (by decide)]
      rw [sig_mul (a:=3*5*7*11) (b:=1297) (by decide)]
      rw [sig_mul (a:=3*5*7) (b:=11) (by decide)]
      rw [sig_mul (a:=3*5) (b:=7) (by decide)]
      rw [sig_mul (a:=3) (b:=5) (by decide)]
      rw [sig_prime (by norm_num : Nat.Prime 3)]
      rw [sig_prime (by norm_num : Nat.Prime 5)]
      rw [sig_prime (by norm_num : Nat.Prime 7)]
      rw [sig_prime (by norm_num : Nat.Prime 11)]
      rw [sig_prime (by norm_num : Nat.Prime 1297)]
      rw [sig_prime (by norm_num : Nat.Prime 1301)]
      rw [sig_sq (by norm_num : Nat.Prime 1307)]
    change sig (2547269200245*1307) = 6656588909042688 at partialSum
    rw [partialSum] at hab ⊢
    by_cases hs : s ≤ 3374 <;> omega
  · change 1155*1297^a*1301^b*1307^c*s^d = 2547269200245*s*s at h
    refine extra hw defi cov big wide S (by omega) (dvd_mul_left _ _) h ?_
    rw [h,mul_assoc 2547269200245,← pow_two,sig_mul (cop.pow_right _),sig_sq S,total,pow_two] at hab ⊢
    by_cases hs : s ≤ 3367
    · have := Nat.mul_le_mul_left s hs
      nlinarith only [this]
    by_cases hi : 3369 ≤ s
    · have := Nat.mul_le_mul_left s hi
      nlinarith only [hi,this,hab]
    have fix : s = 3368 := by omega
    subst s
    decide


set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨v0,e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1,e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2,e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3,e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4,a⟩, _, ⟨R, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨v5,b⟩, _, ⟨P, rfl, h5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨q,c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨s,d⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hq, _, Q, _, eq, hs, _, S, _, es, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw defi
  have en : n = 1155 * (1297^a*1301^b*q^c*s^d) := by simp [n]; ring
  rw [en] at hw hn defi
  by_cases gap : 1297+12 ≤ q
  · exact arithmetic (r:=1297) (p:=1301) R P Q S (by decide) (by decide)
      (by omega) (by omega) hs gap h4 h5 eq es hn hw
  have casesQ : q = 1303 ∨ q = 1307 := by
    have upper : q ≤ 1308 := by omega
    have lower : 1303 ≤ q := by omega
    interval_cases q <;> first | omega | norm_num at Q
  rcases casesQ with rfl|rfl
  · apply edge1303 S hs h4 h5 eq es
    · simpa only [mul_assoc] using hn
    · simpa only [mul_assoc] using hw
    · simpa only [mul_assoc] using defi
  · apply edge1307 S hs h4 h5 eq es
    · simpa only [mul_assoc] using hn
    · simpa only [mul_assoc] using hw
    · simpa only [mul_assoc] using defi

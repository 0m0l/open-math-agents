import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
/-
Astra 6.3 Medium. Formal case of the known bound in Fang (arXiv:2207.12906).
Uses the parallel Astra 6.3 Medium worker's maximal subset-sum band and
prime-power estimates. The fourth prime s bridges two ranges: multiply
pairs first by s, then use the global size bound to admit the singletons
scaled by every factor coprime to s. Induction handles further powers of s.
When the first gap is eight, three explicit subset sums finish the seed.
For large q, abundance gives a tight bound for t. Its separation from
q or r+p bridges the gap when adjoining q and t together.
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

private lemma seed {r t : ℕ} (hr : 337 ≤ r) (hr' : r ≤ 379)
    (ht : r+12 ≤ t ∨ t = r+8) (ht' : t ≤ 640) :
    band (insert t (insert r allB)) 318 := by
  have small (x : ℕ) (hx : 337 ≤ x) : x ∉ allB := by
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
  by_cases hole : i < r+318
  · rcases show i = r+315 ∨ i = r+316 ∨ i = t+309 by omega with h|h|h
    · rw [h]; exact old_hit (add_hit nr ⟨{315},by decide,by decide⟩)
    · rw [h]; exact old_hit (add_hit nr ⟨{315,1},by decide,by decide⟩)
    · rw [h]; exact add_hit nt (old_hit ⟨base,by decide,by decide⟩)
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
    (size : 3*m ≤ wt V) (size2 : ∀ u ∈ V, 2*m+u ≤ wt V) (hm : m ∈ V) (lo : 337 ≤ m)
    (hv : ∀ u ∈ V, u ∣ n ∧ m ≤ u ∧ 5*u ≤ 12*m)
    (start : ∀ u ∈ V, u + 636 ≤ wt s)
    (gap : (3*m + 636 ≤ wt V ∧ 3180 ≤ m) ∨ ∀ u ∈ V, 3*u + 636 ≤ wt s) :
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
      have := size2 u hu
      omega
    · exact done u hu
  have w4 := expand {1,3} 4 3 (by decide) (by decide) step
  have w9 := expand {1,3,5} 9 5 (by decide) (by decide)
    (fun u hu => by have := hv u hu; have := size2 u hu; omega)
  have w25 := expand {1,3,5,7,9} 25 9 (by decide) (by decide)
    (fun u hu => by have := hv u hu; have := size2 u hu; omega)
  have w61 := expand {1,3,5,7,9,15,21} 61 21 (by decide) (by decide)
    (fun u hu => by have := hv u hu; have := size2 u hu; omega)
  have w141 := expand {1,3,5,7,9,15,21,35,45} 141 45 (by decide) (by decide)
    (fun u hu => by have := hv u hu; have := size2 u hu; omega)
  have wb := expand base 309 105 (by decide) (by decide)
    (fun u hu => by have := hv u hu; have := size2 u hu; omega)
  exact expand allB 624 315 (by decide) (by decide)
    (fun u hu => by have := hv u hu; have := size2 u hu; omega)

private lemma triple {s : Finset ℕ} {n a b c : ℕ}
    (hc : n.Coprime 315)
    (hs : ∀ d, d ∣ 315 * n → d + 636 ≤ wt s → d ∈ s)
    (ha : a ∣ n) (hb : b ∣ n) (hd : c ∣ n)
    (lo : 337 ≤ a) (ab : a < b) (bc : b < c) (ca : 5*c ≤ 12*a)
    (start : c + 636 ≤ wt s)
    (gap : (3*a + 636 ≤ a+b+c ∧ 3180 ≤ a) ∨ 3*c + 636 ≤ wt s) :
    624 * (a+b+c) ≤ wt s := by
  have eq : wt {a,b,c} = a+b+c := by
    simp [wt,show a ≠ b by omega,show a ≠ c by omega,show b ≠ c by omega]; omega
  rw [← eq]
  refine boost hc hs (m := a) (by omega) (by intro u hu; simp only [mem_insert,mem_singleton] at hu; omega) (by simp) lo ?_ ?_ ?_
  · simp only [mem_insert,mem_singleton]
    rintro u (rfl|rfl|rfl) <;> exact ⟨by assumption,by omega,by omega⟩
  · intro u hu; simp only [mem_insert,mem_singleton] at hu; omega
  · by_cases h : 3*a + 636 ≤ a+b+c ∧ 3180 ≤ a
    · exact Or.inl (by omega)
    right; intro u hu; simp only [mem_insert,mem_singleton] at hu; omega

private lemma promote {z : Finset ℕ} {n r p q v : ℕ}
    (hc : n.Coprime 315)
    (hs : ∀ d, d ∣ 315 * n → d + 636 ≤ wt z → d ∈ z)
    (ha : r*p*v ∣ n) (hb : r*q*v ∣ n) (hd : p*q*v ∣ n)
    (lr : 337 ≤ r) (rp : r < p) (pq : p < q) (qr : q ≤ 800)
    (gap : r+12 ≤ q) (vp : 0 < v)
    (start : q*v + 636 ≤ wt z)
    (alt : 53 ≤ v ∨ 3*(q*v)+636 ≤ wt z) :
    624*(r*p+r*q+p*q)*v ≤ wt z := by
  have vr : r*v ∣ n := (Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_refl v)).trans ha
  have vp' : p*v ∣ n := (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl v)).trans ha
  have vq : q*v ∣ n := (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl v)).trans hb
  have rv := Nat.mul_lt_mul_of_pos_right rp vp
  have pv := Nat.mul_lt_mul_of_pos_right pq vp
  have l := lr.trans (Nat.le_mul_of_pos_right r vp)
  have big := Nat.mul_le_mul_right v gap
  rw [add_mul] at big
  have hq : 5*(q*v) ≤ 12*(r*v) := by
    rw [← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have lv := Nat.mul_le_mul_right v lr
  have first := triple hc hs vr vp' vq l rv pv hq start (by omega)
  have rr := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left pq (by omega : 0 < r)) vp
  have pp := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right rp (by omega : 0 < q)) vp
  have u : 5*(p*q*v) ≤ 12*(r*p*v) := by
    rw [mul_comm p q, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 5*q ≤ 12*r))
  have t : p*q*v + 636 ≤ wt z := by
    have le := Nat.mul_le_mul_left (p*v) qr
    rw [mul_comm _ 800, mul_right_comm p v q] at le
    omega
  have cap : 3*(r*p*v)+636 ≤ r*p*v+r*q*v+p*q*v := by
    have l1 := Nat.mul_le_mul_right v (Nat.mul_le_mul_left r pq)
    have l2 := Nat.mul_le_mul_right v (Nat.mul_le_mul_right q rp)
    rw [Nat.mul_succ,add_mul] at l1
    rw [Nat.succ_mul,add_mul] at l2
    omega
  have ample : 3180 ≤ r*p*v := by
    calc
      _ ≤ 337*337*1 := by decide
      _ ≤ _ := by gcongr <;> omega
  have h := triple hc hs ha hb hd
    (l.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))) rr pp u t (Or.inl ⟨cap,ample⟩)
  simpa only [mul_assoc,add_mul] using h

private lemma climb {z : Finset ℕ} {M r p q s X : ℕ}
    (hc : M.Coprime 315)
    (hs : ∀ d, d ∣ 315 * M → d + 636 ≤ wt z → d ∈ z)
    (hm : M = r*p*q*X) (xp : 0 < X) (sx : s ∣ X) (sp : s.Prime)
    (lr : 337 ≤ r) (rp : r < p) (pq : p < q) (_qs : q < s)
    (qr : q ≤ 800) (su : s ≤ 1750) (lp : 367 ≤ p) (ls : 379 ≤ s) (hr : r ≤ 379)
    (gap : r+12 ≤ q) (start : 3*q + 636 ≤ wt z)
    (top : 315*M < 10^21) : 3*M+318 ≤ wt z := by
  have rpos : 0 < r := by omega
  have ppos : 0 < p := by omega
  have qpos : 0 < q := by omega
  have spos : 0 < s := by omega
  have step (v : ℕ) (vx : v ∣ X) (init : q*v + 636 ≤ wt z)
      (alt : 53 ≤ v ∨ 3*(q*v)+636 ≤ wt z) :
      624*(r*p+r*q+p*q)*v ≤ wt z := by
    apply promote hc hs _ _ _ lr rp pq qr gap (Nat.pos_of_dvd_of_pos vx xp) init alt
    · rw [hm]; exact Nat.mul_dvd_mul (dvd_mul_right _ _) vx
    · rw [hm]; apply Nat.mul_dvd_mul _ vx; exact ⟨p,by ring⟩
    · rw [hm]; apply Nat.mul_dvd_mul _ vx; exact ⟨r,by ring⟩
  have base1 := step 1 (one_dvd _) (by omega) (Or.inr (by omega))
  rw [mul_one] at base1
  have room : q*s+636 ≤ 624*(r*p+r*q+p*q) := by
    have h1 := Nat.mul_le_mul_left q su
    rw [mul_comm _ 1750] at h1
    have h2 := Nat.mul_le_mul_right q lr
    omega
  have mid := step s sx (room.trans base1) (Or.inl (by omega))
  have core : 337*367*379 ≤ r*p*s := by gcongr
  have large : 78000000000 ≤ wt z := by
    have a := Nat.mul_le_mul_right s (Nat.mul_le_mul_left r pq.le)
    have b := Nat.mul_le_mul_right s (Nat.mul_le_mul_right q rp.le)
    rw [mul_assoc 624,add_mul,add_mul] at mid
    omega
  have stepAll (v : ℕ) (vx : v ∣ X) : 624*(r*p+r*q+p*q)*v ≤ wt z := by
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
          have := Nat.mul_le_mul_left 636 wp
          omega
        · have sv := (sp.coprime_iff_not_dvd.mpr dv).mul_dvd_of_dvd_of_dvd sx vx
          have h := Nat.le_of_dvd xp sv
          have ub : 315*(337*367*379)*(q*v) < 10^21 := calc
            _ ≤ 315*(r*p*s)*(q*v) := by gcongr
            _ = 315*(r*p*q*(s*v)) := by ring
            _ ≤ 315*(r*p*q*X) := by gcongr
            _ < _ := by rw [← hm]; exact top
          omega
      · by_cases h : 53 ≤ v
        · exact Or.inl h
        · have := Nat.mul_le_mul qr (show v ≤ 52 by omega)
          omega
  have endX := stepAll X (dvd_refl _)
  have low : 3*(r*p*q)+318 ≤ 624*(r*p+r*q+p*q) := by
    have a := Nat.mul_le_mul_left (r*p) qr
    rw [mul_comm _ 800] at a
    have b := Nat.mul_le_mul_left r pq.le
    have c := Nat.mul_le_mul_right q rp.le
    have d := Nat.mul_le_mul_right (p*q) hr
    rw [← mul_assoc] at d

    have d1 := Nat.mul_le_mul_right (p*q) hr
    rw [← mul_assoc] at d1
    have := Nat.le_mul_of_pos_right r ppos
    omega
  have h := Nat.mul_le_mul_right X low
  rw [add_mul,mul_assoc 3,← hm] at h
  have := Nat.mul_le_mul_left 318 xp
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
    (lr : 337 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qs : q+2 ≤ s) (st : s+2 ≤ t)
    (lp : 367 ≤ p) (er : r = 359) (hw : (315 * (r^a*p^b*q^c*s^d*t^e)).Weird) :
    p ≤ 640 ∧ q ≤ 800 ∧ s ≤ 1750 ∧ (716 ≤ q → t ≤ 800 ∧ p ≤ 378) ∧
    ∀ E, wt (315 * (r^a*p^b*q^c*s^d*t^e)).properDivisors =
      315 * (r^a*p^b*q^c*s^d*t^e) + E →
      6 ∣ E ∧ E%4 = 2 ∧ E ≤ 3*(r^a*p^b*q^c*s^d*t^e) := by
  have cop {x : ℕ} (hx : x.Prime) (hl : 337 ≤ x) : Nat.Coprime 315 x :=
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
  have lq : 373 ≤ q := by
    by_contra! f
    have l : 369 ≤ q := by omega
    interval_cases q <;> norm_num at Q
  have ls : 379 ≤ s := by
    by_contra! f
    have l : 375 ≤ s := by omega
    interval_cases s <;> norm_num at S
  have hip : p ≤ 640 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 336 (by omega))) (bound_pow P b 640 (by omega))) (bound_pow Q c 640 (by omega))) (bound_pow S d 640 (by omega))) (bound_pow T e 640 (by omega)))
    have bound : 56371445760000 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 35501492274304368 * (r^a*p^b*q^c*s^d*t^e) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab
    omega
  have hiq : q ≤ 800 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 336 (by omega))) (bound_pow P b 366 (by omega))) (bound_pow Q c 800 (by omega))) (bound_pow S d 800 (by omega))) (bound_pow T e 800 (by omega)))
    have bound : 62963712000000 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 39662318987166096 * (r^a*p^b*q^c*s^d*t^e) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab
    omega
  have his : s ≤ 1750 := by
    by_contra! h
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 336 (by omega))) (bound_pow P b 366 (by omega))) (bound_pow Q c 372 (by omega))) (bound_pow S d 1750 (by omega))) (bound_pow T e 1750 (by omega)))
    have bound : 140100408000000 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 88259543894662608 * (r^a*p^b*q^c*s^d*t^e) := by
      convert raw using 1 <;> ring
    simp only [mul_assoc] at total bound ab
    omega
  have short : 716 ≤ q → t ≤ 800 ∧ p ≤ 378 := by
    intro hq
    constructor
    · by_contra! h
      have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 358 (by omega))) (bound_pow P b 366 (by omega))) (bound_pow Q c 715 (by omega))) (bound_pow S d 715 (by omega))) (bound_pow T e 800 (by omega)))
      have bound : 53587831440000 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 33760095245989632 * (r^a*p^b*q^c*s^d*t^e) := by
        convert raw using 1 <;> ring
      simp only [mul_assoc] at total bound ab
      omega
    · by_contra! h
      have high : q ≤ 725 := by
        by_contra! g
        have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 358 (by omega))) (bound_pow P b 378 (by omega))) (bound_pow Q c 725 (by omega))) (bound_pow S d 725 (by omega))) (bound_pow T e 725 (by omega)))
        have bound : 51569016187500 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 32488384046811264 * (r^a*p^b*q^c*s^d*t^e) := by
          convert raw using 1 <;> ring
        simp only [mul_assoc] at total bound ab
        omega
      have l : 719 ≤ q := by
        by_contra! g
        interval_cases q <;> norm_num at Q
      by_cases he : q = 719
      · have us : 727 ≤ s := by
          by_contra! hs
          have l : 721 ≤ s := by omega
          interval_cases s <;> norm_num at S
        have ut : 733 ≤ t := by
          by_contra! ht
          have l : 729 ≤ t := by omega
          interval_cases t <;> norm_num at T
        have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 358 (by omega))) (bound_pow P b 378 (by omega))) (bound_pow Q c 718 (by omega))) (bound_pow S d 726 (by omega))) (bound_pow T e 732 (by omega)))
        have bound : 51635331849024 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 32530109420870256 * (r^a*p^b*q^c*s^d*t^e) := by
          convert raw using 1 <;> ring
        simp only [mul_assoc] at total bound ab
        omega
      have l' : 720 ≤ q := by omega
      interval_cases q <;> norm_num at Q
  refine ⟨hip,hiq,his,short,?_⟩
  intro E eq
  have boundE : E ≤ 3*(r^a*p^b*q^c*s^d*t^e) := by
    have raw := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 624) (bound_pow R a 336 (by omega))) (bound_pow P b 366 (by omega))) (bound_pow Q c 372 (by omega))) (bound_pow S d 378 (by omega))) (bound_pow T e 380 (by omega)))
    have bound : 6571109422080 * (624*wt (r^a).divisors*wt (p^b).divisors*wt (q^c).divisors*wt (s^d).divisors*wt (t^e).divisors) ≤ 4156746810860592 * (r^a*p^b*q^c*s^d*t^e) := by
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
private lemma finish {r p q s t X M : ℕ}
    (hc : M.Coprime 315) (hm : M = r*p*q*X)
    (sx : s ∣ X) (sp : s.Prime) (top : 315*M < 10^21)
    (er : r = 359) (lp : 367 ≤ p) (up : p ≤ 640) (ls : 379 ≤ s)
    (gap : p=r+8 ∨ r+12 ≤ p) (lq : 373 ≤ q)
    (dt : t ∣ M) (qt : q < t) (large : 716 ≤ q → t ≤ 800 ∧ (q+11 ≤ t ∨ r+p+11 ≤ t)) (ht : s ≤ 1750)
    (rp : r < p) (pq : p < q) (qs : q < s) (qr : q ≤ 800)
    (dr : r ∣ M) (dp : p ∣ M) (dq : q ∣ M)
    (n : ℕ) (hn : n = 315 * M) (hnp : 0 < n)
    (he : ∀ E, wt n.properDivisors = n+E → 6 ∣ E ∧ E%4 = 2 ∧ E ≤ 3*M)
    (hw : n.Weird) : False := by
  have lr : 337 ≤ r := by omega
  have hr : r ≤ 379 := by omega
  have rt : r+12 ≤ q := by omega
  let a := insert p (insert r allB)
  let b := insert q a
  have sm (x : ℕ) (hx : 337 ≤ x) : x ∉ allB := by
    have h : ∀ j ∈ allB, j ≤ 315 := by decide
    intro hx'; have := h x hx'; omega
  have nr := sm r lr
  have nt : p ∉ insert r allB := by simp [sm p (by omega),show p ≠ r by omega]
  have np : q ∉ a := by simp [a,sm q (by omega)]; omega
  have wa : wt a = p+r+624 := by
    unfold a wt
    rw [sum_insert nt, sum_insert nr,show (∑ x ∈ allB, x)=624 by decide]; omega
  have wb : wt b = q+wt a := sum_insert np
  have ba : band a 318 := seed lr hr (by omega) up
  have sub : b ⊆ n.divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hnp.ne'⟩
    simp only [b,a,mem_insert] at hx
    by_cases ha : x ∈ allB
    · have h : ∀ j ∈ allB, j ∣ 315 := by decide
      rw [hn]; exact dvd_mul_of_dvd_left (h _ ha) _
    · rw [hn]; apply dvd_mul_of_dvd_right
      rcases hx with rfl|rfl|rfl|h <;> first | assumption | contradiction
  classical
  let family := n.divisors.powerset.filter (fun u => band u 318)
  classical
  have d3r : 3*r ∣ 315*M := Nat.mul_dvd_mul (by decide) dr
  have initial : ∃ w ∈ family, wt b ≤ wt w := by
    by_cases short : q + 636 ≤ wt a + 1
    · exact ⟨b,mem_filter.mpr ⟨mem_powerset.mpr sub,add_band np ba short⟩,le_rfl⟩
    obtain ⟨high,spread⟩ := large (by omega)
    let w := insert t b
    have nw : t ∉ b := by simp [b,a,sm t (by omega)]; omega
    have ww : wt w = t+wt b := sum_insert nw
    have subw : w ⊆ n.divisors := by
      apply insert_subset _ sub
      apply Nat.mem_divisors.mpr
      exact ⟨by rw [hn]; exact dvd_mul_of_dvd_right dt _,hnp.ne'⟩
    have half (i : ℕ) (lo : 318 ≤ i) (hi : 2*i ≤ wt w) : hits w i := by
      by_cases h : i + 318 ≤ wt a
      · exact old_hit (old_hit (ba i lo h))
      by_cases h1 : i ≤ t+306
      · rw [show i=t+(i-t) by omega]
        exact add_hit nw (old_hit (old_hit (old_hit (base_hit (by omega)))))
      by_cases h2 : i < q+318
      · rw [show i=p+(r+(i-p-r)) by omega]
        exact old_hit (old_hit (add_hit nt (add_hit nr (base_hit (by omega)))))
      by_cases h3 : i + 318 ≤ q + wt a
      · rw [show i=q+(i-q) by omega]
        exact old_hit (add_hit np (ba _ (by omega) (by omega)))
      rw [show i=t+(i-t) by omega]
      exact add_hit nw (old_hit (ba _ (by omega) (by omega)))
    refine ⟨w,mem_filter.mpr ⟨mem_powerset.mpr subw,?_⟩,by omega⟩
    intro i lo hi
    by_cases h : 2*i ≤ wt w
    · exact half i lo h
    obtain ⟨t,subt,eq⟩ := half (wt w-i) (by omega) (by omega)
    refine ⟨w \ t,sdiff_subset,?_⟩
    have rel : wt (w \ t) + wt t = wt w := sum_sdiff subt
    omega
  obtain ⟨w,hw',largeW⟩ := initial
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨w,hw'⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have mx := largeW.trans (maxz w hw')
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
  have m3 := closed _ d3r (by omega)
  have mb : b ⊆ z := by
    intro x hx
    have hdiv := (Nat.mem_divisors.mp (sub hx)).1
    rw [hn] at hdiv
    apply closed _ hdiv
    simp only [b,a,mem_insert] at hx
    have h : ∀ j ∈ allB, j ≤ 315 := by decide
    rcases hx with h1|h1|h1|h1
    · omega
    · omega
    · omega
    · have := h x h1; omega
  have no : 3*r ∉ b := by simp [b,a,sm (3*r) (by omega)]; omega
  have grow : wt (insert (3*r) b) ≤ wt z := Finset.sum_le_sum_of_subset (insert_subset m3 mb)
  rw [show wt (insert (3*r) b) = 3*r+wt b from sum_insert no] at grow
  have m3p := closed _ (Nat.mul_dvd_mul (show 3 ∣ 315 by decide) dp) (by omega)
  have no3 : 3*p ∉ insert (3*r) b := by simp [b,a,sm (3*p) (by omega)]; omega
  have g : wt (insert (3*p) (insert (3*r) b)) ≤ wt z :=
    Finset.sum_le_sum_of_subset (insert_subset m3p (insert_subset m3 mb))
  rw [show wt (insert (3*p) (insert (3*r) b)) = 3*p+wt (insert (3*r) b) from sum_insert no3,
    show wt (insert (3*r) b) = 3*r+wt b from sum_insert no] at g
  have full := climb hc closed hm pos sx sp lr rp pq qs qr ht lp ls hr rt (by omega) top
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
private lemma arithmetic {r p q s t a b c d e : ℕ}
    (R : r.Prime) (P : p.Prime) (Q : q.Prime) (S : s.Prime) (T : t.Prime)
    (lr : 337 ≤ r) (_hr : r ≤ 379) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qs : q+2 ≤ s) (st : s+2 ≤ t)
    (er : r = 359) (lp : 367 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (het : 0 < e)
    (top : 315*(r^a*p^b*q^c*s^d*t^e) < 10^21)
    (hw : (315 * (r^a*p^b*q^c*s^d*t^e)).Weird) : False := by
  obtain ⟨up,qr,ht,short,he⟩ := estimate R P Q S T lr rp pq qs st lp er hw
  have lq : 373 ≤ q := by
    by_contra! f
    have l : 369 ≤ q := by omega
    interval_cases q <;> norm_num at Q
  have ls : 379 ≤ s := by
    by_contra! f
    have l : 375 ≤ s := by omega
    interval_cases s <;> norm_num at S
  have gap : p=r+8 ∨ r+12 ≤ p := by
    by_contra! h
    have a : 368 ≤ p := by omega
    have b : p ≤ 370 := by omega
    interval_cases p <;> norm_num at P
  have large : 716 ≤ q → t ≤ 800 ∧ (q+11 ≤ t ∨ r+p+11 ≤ t) := by
    intro h
    obtain ⟨ut,up⟩ := short h
    have p' : p ≤ 373 := by
      by_contra! f
      interval_cases p <;> norm_num at P
    have q' : q=719 ∨ q=727 ∨ 733 ≤ q := by
      by_contra! f
      have lo : q ≤ 732 := by omega
      interval_cases q <;> first | omega | norm_num at Q
    have s' : s=727 ∨ s=733 ∨ 739 ≤ s := by
      by_contra! f
      have lo : 721 ≤ s := by omega
      have hi : s ≤ 738 := by omega
      interval_cases s <;> first | omega | norm_num at S
    have t' : t=733 ∨ t=739 ∨ 743 ≤ t := by
      by_contra! f
      have lo : 729 ≤ t := by omega
      have hi : t ≤ 742 := by omega
      interval_cases t <;> first | omega | norm_num at T
    omega
  let M := r^a*p^b*q^c*s^d*t^e
  let X := r^(a-1)*p^(b-1)*q^(c-1)*s^d*t^e
  have hm : M = r*p*q*X := by
    unfold M X
    conv_lhs =>
      rw [← Nat.sub_add_cancel ha,← Nat.sub_add_cancel hb,← Nat.sub_add_cancel hc,pow_succ,pow_succ,pow_succ]
    ring
  have cop {x : ℕ} (hx : x.Prime) (hl : 337 ≤ x) : x.Coprime 315 :=
    hx.coprime_iff_not_dvd.mpr (fun he => by have := Nat.le_of_dvd (by decide : 0 < 315) he; omega)
  have cm : M.Coprime 315 := by
    simp only [M,Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(cop R lr).pow_left _,(cop P (by omega)).pow_left _⟩,
      (cop Q (by omega)).pow_left _⟩,(cop S (by omega)).pow_left _⟩,(cop T (by omega)).pow_left _⟩
  have sx : s ∣ X := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _) _
  refine finish (q:=q) (t:=t) cm hm sx S top er lp up ls gap lq (dvd_mul_of_dvd_right (dvd_pow_self _ het.ne') _) (by omega) large ht (by omega) (by omega) (by omega) qr ?_ ?_ ?_ _ rfl hw.1.pos he hw
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ hc.ne') _) _) _

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  obtain ⟨⟨t,e⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, P, _, hb, hq, _, Q, _, hc, hs, _, S, _, hd, ht, _, T, _, he, _⟩
  intro n hn hw _
  change 1 ≤ a at ha

  have h0 : 2 = e0 := he0 rfl
  have h1 : 1 = e1 := he1 rfl
  have h2 : 1 = e2 := he2 rfl
  subst e0 e1 e2
  have en : n = 315 * (359^a*p^b*q^c*s^d*t^e) := by simp [n]; ring
  rw [en] at hw hn
  have lp : 367 ≤ p := by
    by_contra! f
    have l : 361 ≤ p := by omega
    interval_cases p <;> norm_num at P
  exact arithmetic (r := 359) R P Q S T (by decide) (by decide) (by omega) hq hs ht rfl lp ha hb hc hd he hn hw

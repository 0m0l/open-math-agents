import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2
import Mathlib
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1217,1,false)] 1219 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1223,1,false)] 1225 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1237,1,false)] 1239 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1239 3 (10^21)) →
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1215 3 (10^21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1217,1,false)] 1219 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1223,1,false)] 1225 2 (10^21)
def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1237,1,false)] 1239 2 (10^21)
def H4 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1239 3 (10^21)
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2.H3 := by
  intro connective h1 h2 h3
  rcases h1 with ⟨h1part1, h1part2⟩
  exact connective ⟨h1part1, h1part2, h2, h3⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1
end
section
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
theorem sub_H1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1.H1 := by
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
  by_cases high : 1239 ≤ p
  · refine outer.2.2.2 _ _ ⟨orig.1,?_,orig.2.2⟩ pair
    simp only [List.foldr_cons, List.foldr_nil]
    exact ⟨high,tail⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw _
  have en : n = 1155 * (1201^a*p^b*q^c*s^d) := by simp [n]; ring
  rw [en] at hw hn
  refine arithmetic (r := 1201) R P Q S (by decide) (by decide) (by omega) (by omega) hs ?_ h4 ep eq es hn hw
  omega
end
section
namespace Erdos470Boxes
private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
private def LIMIT : ℕ := 10 ^ 21
private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _
private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _
private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]
private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]
private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring
private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]
private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega
private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3
private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1
private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]
private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t
private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest
private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2
private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse
private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2
private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))
private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega
private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x
private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep
private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs
private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this
private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega
private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega
namespace Box0
private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1200 * 1216 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1201 ^ e * 1217 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1201 * 1217 * b2 * b3) := by
  have hA : sigmaPE 1201 e * 1200 < 1201 ^ e * 1201 :=
    sigmaPE_mul_sub_lt_of_le (b := 1201) (by decide) le_rfl e
  have hB : sigmaPE 1217 a1 * 1216 < 1217 ^ a1 * 1217 :=
    sigmaPE_mul_sub_lt_of_le (b := 1217) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1200 * 1216 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1201 e * 1200) * (sigmaPE 1217 a1 * 1216)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1201 ^ e * 1201) * (1217 ^ a1 * 1217)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1201 ^ e * 1217 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1201 * 1217 * b2 * b3) := by ring
private lemma p2_lt_B2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1201 ^ e * 1217 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 2115 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 2115) (b3 := 2117) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1201 * 1217 * 2115 * 2117 ≤
      2 * (1200 * 1216 * (2115 - 1) * (2117 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ e * 1217 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * 1216 * (2115 - 1) * (2117 - 1)) * 1155) <
      (2 * n) * ((1200 * 1216 * (2115 - 1) * (2117 - 1)) * 1155) := by
    calc s * ((1200 * 1216 * (2115 - 1) * (2117 - 1)) * 1155)
        = s * (1200 * 1216 * (2115 - 1) * (2117 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1217 * 2115 * 2117) := hlt
      _ ≤ n * (2 * (1200 * 1216 * (2115 - 1) * (2117 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * 1216 * (2115 - 1) * (2117 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega
private lemma p3_lt_B3 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1219 ≤ p2)
    (hAb : 2 * (1155 * 1201 ^ e * 1217 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 7996 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1219) (b3 := 7996) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1201 * 1217 * 1219 * 7996 ≤
      2 * (1200 * 1216 * (1219 - 1) * (7996 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ e * 1217 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * 1216 * (1219 - 1) * (7996 - 1)) * 1155) <
      (2 * n) * ((1200 * 1216 * (1219 - 1) * (7996 - 1)) * 1155) := by
    calc s * ((1200 * 1216 * (1219 - 1) * (7996 - 1)) * 1155)
        = s * (1200 * 1216 * (1219 - 1) * (7996 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1217 * 1219 * 7996) := hlt
      _ ≤ n * (2 * (1200 * 1216 * (1219 - 1) * (7996 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * 1216 * (1219 - 1) * (7996 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega
private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1219 ≤ p2) (hp3 : 1219 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1218 < p2 ^ a2 * 1219 :=
    sigmaPE_mul_sub_lt_of_le (b := 1219) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1218 < p3 ^ a3 * 1219 :=
    sigmaPE_mul_sub_lt_of_le (b := 1219) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1218 * 1218) <
      (p2 ^ a2 * p3 ^ a3) * (1219 * 1219) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1218 * 1218)
        = (sigmaPE p2 a2 * 1218) * (sigmaPE p3 a3 * 1218) := by ring
      _ < (p2 ^ a2 * 1219) * (p3 ^ a3 * 1219) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1219 * 1219) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1219 * 1219) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1218 * 1218) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1219 * 1219)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1218 * 1218)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1218 * 1218) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
private def base11 : List ℕ :=
  [
   562722545, 337633527, 241166805, 153469785, 112544509, 80388935, 51156595, 48233361,
   30693957, 21924255, 16077787, 10231319, 7308085, 4384851, 1461617, 1405635,
   1387155, 468545, 462385, 281127, 277431, 200805, 198165, 127785,
   126105, 93709, 92477, 66935, 66055, 42595, 42035, 40161,
   39633, 25557, 25221, 18255, 18015, 13387, 13211, 8519,
   8407, 6085, 6005, 3651, 3603, 1217, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def base21 : List ℕ :=
  [
   675829776545, 405497865927, 289641332805, 184317211785, 135165955309, 96547110935, 61439070595, 57928266561,
   36863442357, 26331030255, 19309422187, 12287814119, 8777010085, 5266206051, 1755402017, 1688167635,
   1665973155, 562722545, 555324385, 337633527, 333194631, 241166805, 237996165, 153469785,
   151452105, 112544509, 111064877, 80388935, 79332055, 51156595, 50484035, 48233361,
   47599233, 30693957, 30290421, 21924255, 21636015, 16077787, 15866411, 10231319,
   10096807, 7308085, 7212005, 4384851, 4327203, 1461617, 1442401, 1405635,
   1387155, 468545, 462385, 281127, 277431, 200805, 198165, 127785,
   126105, 93709, 92477, 66935, 66055, 42595, 42035, 40161,
   39633, 25557, 25221, 18255, 18015, 13387, 13211, 8519,
   8407, 6085, 6005, 3651, 3603, 1217, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def base12 : List ℕ :=
  [
   684833337265, 410900002359, 293500001685, 186772728345, 136966667453, 97833333895, 62257576115, 58700000337,
   37354545669, 26681818335, 19566666779, 12451515223, 8893939445, 5336363667, 1778787889, 1710657795,
   1688167635, 570219265, 562722545, 342131559, 337633527, 244379685, 241166805, 155514345,
   153469785, 114043853, 112544509, 81459895, 80388935, 51838115, 51156595, 48875937,
   48233361, 31102869, 30693957, 22216335, 21924255, 16291979, 16077787, 10367623,
   10231319, 7405445, 7308085, 4443267, 4384851, 1481089, 1461617, 1405635,
   1387155, 468545, 462385, 281127, 277431, 200805, 198165, 127785,
   126105, 93709, 92477, 66935, 66055, 42595, 42035, 40161,
   39633, 25557, 25221, 18255, 18015, 13387, 13211, 8519,
   8407, 6085, 6005, 3651, 3603, 1217, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11
private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1201 ^ e * 1217 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1201 e * sigmaPE 1217 a) &&
  decide (3576 ≤ d1) &&
  decide (1684971309 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3576) && decide (S - 3576 ≤ iv.2)) &&
  ([(6, 1146), (1158, 3558), (1456, 2351)] : List (ℕ × ℕ)).all (fun r => ivs.any (fun iv => decide (iv.1 ≤ r.1) && decide (r.2 ≤ iv.2)))
private lemma ok11 : checkPair 1 1 = true := by decide +kernel
private lemma ok21 : checkPair 2 1 = true := by decide +kernel
private lemma ok12 : checkPair 1 2 = true := by decide +kernel
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  simp only [List.all_cons, List.all_nil, ok11, ok21, ok12, Bool.and_self]
lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1217,1,false)] 1219 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, he_eq⟩
  rcases hB with ⟨_, rfl, ha1_lo, ha1_eq⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_lo, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1201 ^ e * 1217 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1201 e * (sigmaPE 1217 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1201) e
    have h2 := pow_pos (by decide : 0 < 1217) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_lo : 1221 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1201 ^ e * 1217 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1217 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 2115 := p2_lt_B2 hp23 hAb_raw
  have hp3_lt : p3 < 7996 := p3_lt_B3 hp2_lo hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_lo (by omega)
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1201 ≤ 1201 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1201) he_lo
  have hB_le_pow : 1217 ≤ 1217 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1217) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1201 ^ 3 ≤ 1201 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 ^ 3 * 1217 * 1219 * 1221 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 3 * 1217 * 1219 * 1221 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1217 ^ 3 ≤ 1217 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 * 1217 ^ 3 * 1219 * 1221 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 * 1217 ^ 3 * 1219 * 1221 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1201 ^ 2 * 1217 ^ 2 * 1219 * 1221 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1201 ^ 2 * 1217 ^ 2))
        (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 2 * 1217 ^ 2 * 1219 * 1221 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1201))).mul
        (Odd.pow (by decide : Odd 1217))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have hck := List.all_eq_true.mp all_ok (e, a1) hpair
  dsimp only [checkPair] at hck
  set L0 := baseOf e a1
  set S0 := L0.sum
  set d1 := 1155 * 1201 ^ e * 1217 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hreq_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1201 e * sigmaPE 1217 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3576 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1684971309 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3576 ≤ t → t ≤ (∑ d ∈ A0, d) - 3576 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3576 := of_decide_eq_true hcond.1
    have hhi : S0 - 3576 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → 1219 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_lo
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3576 ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3576 + p2 * 3576 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_lo; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1684971309 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 3576 + p3 * 3576 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p3 a3 = S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 3576 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · have hcases : (6 ≤ Δ ∧ Δ ≤ 1146) ∨ (1158 ≤ Δ ∧ Δ ≤ 3558) ∨ (Δ = 3570) := by clear * - hDel_big hDel_mod12; omega
      rcases hcases with hc | hc | hc
      ·
        have hmem : (6, 1146) ∈ ([(6, 1146), (1158, 3558), (1456, 2351)] : List (ℕ × ℕ)) := by decide
        have hcov := List.all_eq_true.mp hreq_all (6, 1146) hmem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      ·
        have hmem : (1158, 3558) ∈ ([(6, 1146), (1158, 3558), (1456, 2351)] : List (ℕ × ℕ)) := by decide
        have hcov := List.all_eq_true.mp hreq_all (1158, 3558) hmem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      ·
        have hD : Δ = 3570 := hc
        have hmid_mem : (1456, 2351) ∈ ([(6, 1146), (1158, 3558), (1456, 2351)] : List (ℕ × ℕ)) := by decide
        have hmid_iv := List.all_eq_true.mp hreq_all (1456, 2351) hmid_mem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 1456 := of_decide_eq_true hcond.1
        have hhi : 2351 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 1456 ≤ Δ - p2 := by clear * - hp2_lt hD; omega
        have hrem_hi : Δ - p2 ≤ 2351 := by clear * - hp2_lo hD; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem => hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)
end Box0
namespace Box1
private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1200 * 1222 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1201 ^ e * 1223 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1201 * 1223 * b2 * b3) := by
  have hA : sigmaPE 1201 e * 1200 < 1201 ^ e * 1201 :=
    sigmaPE_mul_sub_lt_of_le (b := 1201) (by decide) le_rfl e
  have hB : sigmaPE 1223 a1 * 1222 < 1223 ^ a1 * 1223 :=
    sigmaPE_mul_sub_lt_of_le (b := 1223) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1200 * 1222 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1201 e * 1200) * (sigmaPE 1223 a1 * 1222)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1201 ^ e * 1201) * (1223 ^ a1 * 1223)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1201 ^ e * 1223 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1201 * 1223 * b2 * b3) := by ring
private lemma p2_lt_B2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1201 ^ e * 1223 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 2106 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 2106) (b3 := 2108) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1201 * 1223 * 2106 * 2108 ≤
      2 * (1200 * 1222 * (2106 - 1) * (2108 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ e * 1223 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * 1222 * (2106 - 1) * (2108 - 1)) * 1155) <
      (2 * n) * ((1200 * 1222 * (2106 - 1) * (2108 - 1)) * 1155) := by
    calc s * ((1200 * 1222 * (2106 - 1) * (2108 - 1)) * 1155)
        = s * (1200 * 1222 * (2106 - 1) * (2108 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1223 * 2106 * 2108) := hlt
      _ ≤ n * (2 * (1200 * 1222 * (2106 - 1) * (2108 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * 1222 * (2106 - 1) * (2108 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega
private lemma p3_lt_B3 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1225 ≤ p2)
    (hAb : 2 * (1155 * 1201 ^ e * 1223 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 7512 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1225) (b3 := 7512) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1201 * 1223 * 1225 * 7512 ≤
      2 * (1200 * 1222 * (1225 - 1) * (7512 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ e * 1223 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * 1222 * (1225 - 1) * (7512 - 1)) * 1155) <
      (2 * n) * ((1200 * 1222 * (1225 - 1) * (7512 - 1)) * 1155) := by
    calc s * ((1200 * 1222 * (1225 - 1) * (7512 - 1)) * 1155)
        = s * (1200 * 1222 * (1225 - 1) * (7512 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1223 * 1225 * 7512) := hlt
      _ ≤ n * (2 * (1200 * 1222 * (1225 - 1) * (7512 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * 1222 * (1225 - 1) * (7512 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega
private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1225 ≤ p2) (hp3 : 1225 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1224 < p2 ^ a2 * 1225 :=
    sigmaPE_mul_sub_lt_of_le (b := 1225) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1224 < p3 ^ a3 * 1225 :=
    sigmaPE_mul_sub_lt_of_le (b := 1225) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1224 * 1224) <
      (p2 ^ a2 * p3 ^ a3) * (1225 * 1225) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1224 * 1224)
        = (sigmaPE p2 a2 * 1224) * (sigmaPE p3 a3 * 1224) := by ring
      _ < (p2 ^ a2 * 1225) * (p3 ^ a3 * 1225) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1225 * 1225) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1225 * 1225) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1224 * 1224) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1225 * 1225)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1224 * 1224)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1224 * 1224) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
private def base11 : List ℕ :=
  [
   565496855, 339298113, 242355795, 154226415, 113099371, 80785265, 51408805, 48471159,
   30845283, 22032345, 16157053, 10281761, 7344115, 4406469, 1468823, 1412565,
   1387155, 470855, 462385, 282513, 277431, 201795, 198165, 128415,
   126105, 94171, 92477, 67265, 66055, 42805, 42035, 40359,
   39633, 25683, 25221, 18345, 18015, 13453, 13211, 8561,
   8407, 6115, 6005, 3669, 3603, 1223, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def base21 : List ℕ :=
  [
   679161722855, 407497033713, 291069309795, 185225924415, 135832344571, 97023103265, 61741974805, 58213861959,
   37045184883, 26460846345, 19404620653, 12348394961, 8820282115, 5292169269, 1764056423, 1696490565,
   1665973155, 565496855, 555324385, 339298113, 333194631, 242355795, 237996165, 154226415,
   151452105, 113099371, 111064877, 80785265, 79332055, 51408805, 50484035, 48471159,
   47599233, 30845283, 30290421, 22032345, 21636015, 16157053, 15866411, 10281761,
   10096807, 7344115, 7212005, 4406469, 4327203, 1468823, 1442401, 1412565,
   1387155, 470855, 462385, 282513, 277431, 201795, 198165, 128415,
   126105, 94171, 92477, 67265, 66055, 42805, 42035, 40359,
   39633, 25683, 25221, 18345, 18015, 13453, 13211, 8561,
   8407, 6115, 6005, 3669, 3603, 1223, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def base12 : List ℕ :=
  [
   691602653665, 414961592199, 296401137285, 188618905545, 138320530733, 98800379095, 62872968515, 59280227457,
   37723781109, 26945557935, 19760075819, 12574593703, 8981852645, 5389111587, 1796370529, 1727566995,
   1696490565, 575855665, 565496855, 345513399, 339298113, 246795285, 242355795, 157051545,
   154226415, 115171133, 113099371, 82265095, 80785265, 52350515, 51408805, 49359057,
   48471159, 31410309, 30845283, 22435935, 22032345, 16453019, 16157053, 10470103,
   10281761, 7478645, 7344115, 4487187, 4406469, 1495729, 1468823, 1412565,
   1387155, 470855, 462385, 282513, 277431, 201795, 198165, 128415,
   126105, 94171, 92477, 67265, 66055, 42805, 42035, 40359,
   39633, 25683, 25221, 18345, 18015, 13453, 13211, 8561,
   8407, 6115, 6005, 3669, 3603, 1223, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11
private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1201 ^ e * 1223 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1201 e * sigmaPE 1223 a) &&
  decide (3582 ≤ d1) &&
  decide (1693264827 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3582) && decide (S - 3582 ≤ iv.2)) &&
  ([(6, 1146), (1158, 3570)] : List (ℕ × ℕ)).all (fun r => ivs.any (fun iv => decide (iv.1 ≤ r.1) && decide (r.2 ≤ iv.2)))
private lemma ok11 : checkPair 1 1 = true := by decide +kernel
private lemma ok21 : checkPair 2 1 = true := by decide +kernel
private lemma ok12 : checkPair 1 2 = true := by decide +kernel
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  simp only [List.all_cons, List.all_nil, ok11, ok21, ok12, Bool.and_self]
lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1223,1,false)] 1225 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, he_eq⟩
  rcases hB with ⟨_, rfl, ha1_lo, ha1_eq⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_lo, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1201 ^ e * 1223 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1201 e * (sigmaPE 1223 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1201) e
    have h2 := pow_pos (by decide : 0 < 1223) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_lo : 1227 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1201 ^ e * 1223 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1223 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 2106 := p2_lt_B2 hp23 hAb_raw
  have hp3_lt : p3 < 7512 := p3_lt_B3 hp2_lo hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_lo (by omega)
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1201 ≤ 1201 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1201) he_lo
  have hB_le_pow : 1223 ≤ 1223 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1223) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1201 ^ 3 ≤ 1201 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 ^ 3 * 1223 * 1225 * 1227 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 3 * 1223 * 1225 * 1227 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1223 ^ 3 ≤ 1223 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 * 1223 ^ 3 * 1225 * 1227 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 * 1223 ^ 3 * 1225 * 1227 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1201 ^ 2 * 1223 ^ 2 * 1225 * 1227 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1201 ^ 2 * 1223 ^ 2))
        (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 2 * 1223 ^ 2 * 1225 * 1227 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1201))).mul
        (Odd.pow (by decide : Odd 1223))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have hck := List.all_eq_true.mp all_ok (e, a1) hpair
  dsimp only [checkPair] at hck
  set L0 := baseOf e a1
  set S0 := L0.sum
  set d1 := 1155 * 1201 ^ e * 1223 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hreq_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1201 e * sigmaPE 1223 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3582 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1693264827 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3582 ≤ t → t ≤ (∑ d ∈ A0, d) - 3582 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3582 := of_decide_eq_true hcond.1
    have hhi : S0 - 3582 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → 1225 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_lo
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3582 ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3582 + p2 * 3582 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_lo; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1693264827 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 3582 + p3 * 3582 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p3 a3 = S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 3582 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · have hcases : (6 ≤ Δ ∧ Δ ≤ 1146) ∨ (1158 ≤ Δ ∧ Δ ≤ 3570) := by clear * - hDel_big hDel_mod12; omega
      rcases hcases with hc | hc
      ·
        have hmem : (6, 1146) ∈ ([(6, 1146), (1158, 3570)] : List (ℕ × ℕ)) := by decide
        have hcov := List.all_eq_true.mp hreq_all (6, 1146) hmem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      ·
        have hmem : (1158, 3570) ∈ ([(6, 1146), (1158, 3570)] : List (ℕ × ℕ)) := by decide
        have hcov := List.all_eq_true.mp hreq_all (1158, 3570) hmem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)
end Box1
end Erdos470Boxes
theorem sub_H2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1.H2 :=
  And.intro Erdos470Boxes.Box0.box (Erdos470Boxes.Box1.box)
end
section
namespace Erdos470Boxes
namespace BoxCur
private lemma tail_ratio_bound {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1200 * 1236 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1201 ^ e * 1237 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1201 * 1237 * b2 * b3) := by
  have hA : sigmaPE 1201 e * 1200 < 1201 ^ e * 1201 :=
    sigmaPE_mul_sub_lt_of_le (b := 1201) (by decide) le_rfl e
  have hB : sigmaPE 1237 a1 * 1236 < 1237 ^ a1 * 1237 :=
    sigmaPE_mul_sub_lt_of_le (b := 1237) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1200 * 1236 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1201 e * 1200) * (sigmaPE 1237 a1 * 1236)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1201 ^ e * 1201) * (1237 ^ a1 * 1237)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1201 ^ e * 1237 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1201 * 1237 * b2 * b3) := by ring
private lemma p2_lt_B2 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1201 ^ e * 1237 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 2085 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 2085) (b3 := 2087) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1201 * 1237 * 2085 * 2087 ≤
      2 * (1200 * 1236 * (2085 - 1) * (2087 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ e * 1237 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * 1236 * (2085 - 1) * (2087 - 1)) * 1155) <
      (2 * n) * ((1200 * 1236 * (2085 - 1) * (2087 - 1)) * 1155) := by
    calc s * ((1200 * 1236 * (2085 - 1) * (2087 - 1)) * 1155)
        = s * (1200 * 1236 * (2085 - 1) * (2087 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1237 * 2085 * 2087) := hlt
      _ ≤ n * (2 * (1200 * 1236 * (2085 - 1) * (2087 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * 1236 * (2085 - 1) * (2087 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega
private lemma p3_lt_B3 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1239 ≤ p2)
    (hAb : 2 * (1155 * 1201 ^ e * 1237 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 6596 := by
  by_contra hge
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1239) (b3 := 6596) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1201 * 1237 * 1239 * 6596 ≤
      2 * (1200 * 1236 * (1239 - 1) * (6596 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ e * 1237 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * 1236 * (1239 - 1) * (6596 - 1)) * 1155) <
      (2 * n) * ((1200 * 1236 * (1239 - 1) * (6596 - 1)) * 1155) := by
    calc s * ((1200 * 1236 * (1239 - 1) * (6596 - 1)) * 1155)
        = s * (1200 * 1236 * (1239 - 1) * (6596 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1237 * 1239 * 6596) := hlt
      _ ≤ n * (2 * (1200 * 1236 * (1239 - 1) * (6596 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * 1236 * (1239 - 1) * (6596 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega
private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1239 ≤ p2) (hp3 : 1239 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1238 < p2 ^ a2 * 1239 :=
    sigmaPE_mul_sub_lt_of_le (b := 1239) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1238 < p3 ^ a3 * 1239 :=
    sigmaPE_mul_sub_lt_of_le (b := 1239) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1238 * 1238) <
      (p2 ^ a2 * p3 ^ a3) * (1239 * 1239) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1238 * 1238)
        = (sigmaPE p2 a2 * 1238) * (sigmaPE p3 a3 * 1238) := by ring
      _ < (p2 ^ a2 * 1239) * (p3 ^ a3 * 1239) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1239 * 1239) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1239 * 1239) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1238 * 1238) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1239 * 1239)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1238 * 1238)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1238 * 1238) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
private def base11 : List ℕ :=
  [
   571970245, 343182147, 245130105, 155991885, 114394049, 81710035, 51997295, 49026021,
   31198377, 22284555, 16342007, 10399459, 7428185, 4456911, 1485637, 1428735,
   1387155, 476245, 462385, 285747, 277431, 204105, 198165, 129885,
   126105, 95249, 92477, 68035, 66055, 43295, 42035, 40821,
   39633, 25977, 25221, 18555, 18015, 13607, 13211, 8659,
   8407, 6185, 6005, 3711, 3603, 1237, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def base21 : List ℕ :=
  [
   686936264245, 412161758547, 294401256105, 187346253885, 137387252849, 98133752035, 62448751295, 58880251221,
   37469250777, 26763750555, 19626750407, 12489750259, 8921250185, 5352750111, 1784250037, 1715910735,
   1665973155, 571970245, 555324385, 343182147, 333194631, 245130105, 237996165, 155991885,
   151452105, 114394049, 111064877, 81710035, 79332055, 51997295, 50484035, 49026021,
   47599233, 31198377, 30290421, 22284555, 21636015, 16342007, 15866411, 10399459,
   10096807, 7428185, 7212005, 4456911, 4327203, 1485637, 1442401, 1428735,
   1387155, 476245, 462385, 285747, 277431, 204105, 198165, 129885,
   126105, 95249, 92477, 68035, 66055, 43295, 42035, 40821,
   39633, 25977, 25221, 18555, 18015, 13607, 13211, 8659,
   8407, 6185, 6005, 3711, 3603, 1237, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def base12 : List ℕ :=
  [
   707527193065, 424516315839, 303225939885, 192961961745, 141505438613, 101075313295, 64320653915, 60645187977,
   38592392349, 27565994535, 20215062659, 12864130783, 9188664845, 5513198907, 1837732969, 1767345195,
   1715910735, 589115065, 571970245, 353469039, 343182147, 252477885, 245130105, 160667745,
   155991885, 117823013, 114394049, 84159295, 81710035, 53555915, 51997295, 50495577,
   49026021, 32133549, 31198377, 22952535, 22284555, 16831859, 16342007, 10711183,
   10399459, 7650845, 7428185, 4590507, 4456911, 1530169, 1485637, 1428735,
   1387155, 476245, 462385, 285747, 277431, 204105, 198165, 129885,
   126105, 95249, 92477, 68035, 66055, 43295, 42035, 40821,
   39633, 25977, 25221, 18555, 18015, 13607, 13211, 8659,
   8407, 6185, 6005, 3711, 3603, 1237, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11
private def checkPair (e a : ℕ) : Bool :=
  let L := baseOf e a
  let S := L.sum
  let d1 := 1155 * 1201 ^ e * 1237 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1201 e * sigmaPE 1237 a) &&
  decide (3596 ≤ d1) &&
  decide (1712616369 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3596) && decide (S - 3596 ≤ iv.2)) &&
  (List.range 300).all (fun k =>
    let t := 6 + 12 * k
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))
private lemma ok11 : checkPair 1 1 = true := by decide +kernel
private lemma ok21 : checkPair 2 1 = true := by decide +kernel
private lemma ok12 : checkPair 1 2 = true := by decide +kernel
private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  simp only [List.all_cons, List.all_nil, ok11, ok21, ok12, Bool.and_self]
lemma box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1237,1,false)] 1239 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_lo, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1201 ^ e * 1237 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1201 e * (sigmaPE 1237 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1201) e
    have h2 := pow_pos (by decide : 0 < 1237) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_lo : 1241 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1201 ^ e * 1237 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1237 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 2085 := p2_lt_B2 hp23 hAb_raw
  have hp3_lt : p3 < 6596 := p3_lt_B3 hp2_lo hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_lo (by omega)
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1201 ≤ 1201 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1201) he_lo
  have hB_le_pow : 1237 ≤ 1237 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1237) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1201 ^ 3 ≤ 1201 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 ^ 3 * 1237 * 1239 * 1241 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 3 * 1237 * 1239 * 1241 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1237 ^ 3 ≤ 1237 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 * 1237 ^ 3 * 1239 * 1241 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 * 1237 ^ 3 * 1239 * 1241 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1201 ^ 2 * 1237 ^ 2 * 1239 * 1241 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1201 ^ 2 * 1237 ^ 2))
        (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 2 * 1237 ^ 2 * 1239 * 1241 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1201))).mul
        (Odd.pow (by decide : Odd 1237))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have hck := List.all_eq_true.mp all_ok (e, a1) hpair
  dsimp only [checkPair] at hck
  set L0 := baseOf e a1
  set S0 := L0.sum
  set d1 := 1155 * 1201 ^ e * 1237 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1201 e * sigmaPE 1237 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3596 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1712616369 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3596 ≤ t → t ≤ (∑ d ∈ A0, d) - 3596 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3596 := of_decide_eq_true hcond.1
    have hhi : S0 - 3596 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → 1239 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_lo
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3596 ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3596 + p2 * 3596 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_lo; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1712616369 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 3596 + p3 * 3596 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p3 a3 = S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 3596 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 300 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hck_k
      rw [Bool.and_eq_true] at hcond
      obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
      exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)
end BoxCur
end Erdos470Boxes
theorem sub_H3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1.H3 :=
  Erdos470Boxes.BoxCur.box
end
section
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1249,1,false)] 1251 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1259,1,false)] 1261 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1291 3 (10^21)) →
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1239 3 (10^21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1249,1,false)] 1251 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1259,1,false)] 1261 2 (10^21)
def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1289,1,false)] 1291 2 (10^21)
def H4 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1291 3 (10^21)
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1.H4 := by
  intro connective h1 h2 h3
  rcases h1 with ⟨h1part1, h1part2⟩
  exact connective ⟨h1part1, h1part2, h2, h3⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1
end
section
open Finset
set_option maxHeartbeats 1000000 in
theorem sub_H1_0bb488b0 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.H1 := by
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
  by_cases high : 1291 ≤ p
  · refine outer.2.2.2 _ _ ⟨orig.1,?_,orig.2.2⟩ pair
    simp only [List.foldr_cons, List.foldr_nil]
    exact ⟨high,tail⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw _
  have en : n = 1155 * (1201^a*p^b*q^c*s^d) := by simp [n]; ring
  rw [en] at hw hn
  refine arithmetic (r := 1201) R P Q S (by decide) (by decide) (by omega) (by omega) hs ?_ h4 ep eq es hn hw
  omega
end
section
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1249,1,false)] 1251 2 (10^21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1259,1,false)] 1261 2 (10^21)
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1
end
section
namespace Erdos470Boxes
namespace Box0
private lemma tail_ratio_boundHH4 {e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1200 * 1248 * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1201 ^ e * 1249 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1201 * 1249 * b2 * b3) := by
  have hA : sigmaPE 1201 e * 1200 < 1201 ^ e * 1201 :=
    sigmaPE_mul_sub_lt_of_le (b := 1201) (by decide) le_rfl e
  have hB : sigmaPE 1249 a1 * 1248 < 1249 ^ a1 * 1249 :=
    sigmaPE_mul_sub_lt_of_le (b := 1249) (by decide) le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1200 * 1248 * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1201 e * 1200) * (sigmaPE 1249 a1 * 1248)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1201 ^ e * 1201) * (1249 ^ a1 * 1249)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1201 ^ e * 1249 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1201 * 1249 * b2 * b3) := by ring
private lemma p2_lt_B2HH4 {e a1 p2 a2 p3 a3 : ℕ}
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1201 ^ e * 1249 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 2069 := by
  by_contra hge
  have hlt := tail_ratio_boundHH4 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 2069) (b3 := 2071) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1201 * 1249 * 2069 * 2071 ≤
      2 * (1200 * 1248 * (2069 - 1) * (2071 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ e * 1249 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * 1248 * (2069 - 1) * (2071 - 1)) * 1155) <
      (2 * n) * ((1200 * 1248 * (2069 - 1) * (2071 - 1)) * 1155) := by
    calc s * ((1200 * 1248 * (2069 - 1) * (2071 - 1)) * 1155)
        = s * (1200 * 1248 * (2069 - 1) * (2071 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1249 * 2069 * 2071) := hlt
      _ ≤ n * (2 * (1200 * 1248 * (2069 - 1) * (2071 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * 1248 * (2069 - 1) * (2071 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega
private lemma p3_lt_B3HH4 {e a1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1251 ≤ p2)
    (hAb : 2 * (1155 * 1201 ^ e * 1249 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 5984 := by
  by_contra hge
  have hlt := tail_ratio_boundHH4 (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 1251) (b3 := 5984) (by decide) (by decide) hp2 (by omega)
  have hconst : 2304 * 1201 * 1249 * 1251 * 5984 ≤
      2 * (1200 * 1248 * (1251 - 1) * (5984 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ e * 1249 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * 1248 * (1251 - 1) * (5984 - 1)) * 1155) <
      (2 * n) * ((1200 * 1248 * (1251 - 1) * (5984 - 1)) * 1155) := by
    calc s * ((1200 * 1248 * (1251 - 1) * (5984 - 1)) * 1155)
        = s * (1200 * 1248 * (1251 - 1) * (5984 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1249 * 1251 * 5984) := hlt
      _ ≤ n * (2 * (1200 * 1248 * (1251 - 1) * (5984 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * 1248 * (1251 - 1) * (5984 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega
private lemma sigma_tail_lt_twoHH4 {p2 a2 p3 a3 : ℕ} (hp2 : 1251 ≤ p2) (hp3 : 1251 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1250 < p2 ^ a2 * 1251 :=
    sigmaPE_mul_sub_lt_of_le (b := 1251) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1250 < p3 ^ a3 * 1251 :=
    sigmaPE_mul_sub_lt_of_le (b := 1251) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1250 * 1250) <
      (p2 ^ a2 * p3 ^ a3) * (1251 * 1251) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1250 * 1250)
        = (sigmaPE p2 a2 * 1250) * (sigmaPE p3 a3 * 1250) := by ring
      _ < (p2 ^ a2 * 1251) * (p3 ^ a3 * 1251) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1251 * 1251) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1251 * 1251) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1250 * 1250) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1251 * 1251)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1250 * 1250)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1250 * 1250) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
private def base11HH4 : List ℕ :=
  [
   577518865, 346511319, 247508085, 157505145, 115503773, 82502695, 52501715, 49501617,
   31501029, 22500735, 16500539, 10500343, 7500245, 4500147, 1500049, 1442595,
   1387155, 480865, 462385, 288519, 277431, 206085, 198165, 131145,
   126105, 96173, 92477, 68695, 66055, 43715, 42035, 41217,
   39633, 26229, 25221, 18735, 18015, 13739, 13211, 8743,
   8407, 6245, 6005, 3747, 3603, 1249, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def base21HH4 : List ℕ :=
  [
   693600156865, 416160094119, 297257210085, 189163679145, 138720031373, 99085736695, 63054559715, 59451442017,
   37832735829, 27023382735, 19817147339, 12610911943, 9007794245, 5404676547, 1801558849, 1732556595,
   1665973155, 577518865, 555324385, 346511319, 333194631, 247508085, 237996165, 157505145,
   151452105, 115503773, 111064877, 82502695, 79332055, 52501715, 50484035, 49501617,
   47599233, 31501029, 30290421, 22500735, 21636015, 16500539, 15866411, 10500343,
   10096807, 7500245, 7212005, 4500147, 4327203, 1500049, 1442595, 1442401,
   1387155, 480865, 462385, 288519, 277431, 206085, 198165, 131145,
   126105, 96173, 92477, 68695, 66055, 43715, 42035, 41217,
   39633, 26229, 25221, 18735, 18015, 13739, 13211, 8743,
   8407, 6245, 6005, 3747, 3603, 1249, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def base12HH4 : List ℕ :=
  [
   721321062385, 432792637431, 309137598165, 196723926105, 144264212477, 103045866055, 65574642035, 61827519633,
   39344785221, 28103418015, 20609173211, 13114928407, 9367806005, 5620683603, 1873561201, 1801801155,
   1732556595, 600600385, 577518865, 360360231, 346511319, 257400165, 247508085, 163800105,
   157505145, 120120077, 115503773, 85800055, 82502695, 54600035, 52501715, 51480033,
   49501617, 32760021, 31501029, 23400015, 22500735, 17160011, 16500539, 10920007,
   10500343, 7800005, 7500245, 4680003, 4500147, 1560001, 1500049, 1442595,
   1387155, 480865, 462385, 288519, 277431, 206085, 198165, 131145,
   126105, 96173, 92477, 68695, 66055, 43715, 42035, 41217,
   39633, 26229, 25221, 18735, 18015, 13739, 13211, 8743,
   8407, 6245, 6005, 3747, 3603, 1249, 1201, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]
private def baseOfHH4 : ℕ → ℕ → List ℕ
  | 2, _ => base21HH4
  | _, 2 => base12HH4
  | _, _ => base11HH4
private def checkPairHH4 (e a : ℕ) : Bool :=
  let L := baseOfHH4 e a
  let S := L.sum
  let d1 := 1155 * 1201 ^ e * 1249 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1201 e * sigmaPE 1249 a) &&
  decide (3603 ≤ d1) &&
  decide (1729203405 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3603) && decide (S - 3603 ≤ iv.2)) &&
  ([(6, 1146), (1158, 3594)] : List (ℕ × ℕ)).all (fun r => ivs.any (fun iv => decide (iv.1 ≤ r.1) && decide (r.2 ≤ iv.2)))
private lemma ok11HH4 : checkPairHH4 1 1 = true := by decide +kernel
private lemma ok21HH4 : checkPairHH4 2 1 = true := by decide +kernel
private lemma ok12HH4 : checkPairHH4 1 2 = true := by decide +kernel
private lemma all_okHH4 : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPairHH4 q.1 q.2) = true := by
  simp only [List.all_cons, List.all_nil, ok11HH4, ok21HH4, ok12HH4, Bool.and_self]
lemma boxHH4 : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1249,1,false)] 1251 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, he_eq⟩
  rcases hB with ⟨_, rfl, ha1_lo, ha1_eq⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_lo, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1201 ^ e * 1249 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1201 e * (sigmaPE 1249 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1201) e
    have h2 := pow_pos (by decide : 0 < 1249) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_lo : 1253 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1201 ^ e * 1249 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 e * sigmaPE 1249 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 2069 := p2_lt_B2HH4 hp23 hAb_raw
  have hp3_lt : p3 < 5984 := p3_lt_B3HH4 hp2_lo hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_twoHH4 hp2_lo (by omega)
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1201 ≤ 1201 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1201) he_lo
  have hB_le_pow : 1249 ≤ 1249 ^ a1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1249) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1201 ^ 3 ≤ 1201 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 ^ 3 * 1249 * 1251 * 1253 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 3 * 1249 * 1251 * 1253 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : 1249 ^ 3 ≤ 1249 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 * 1249 ^ 3 * 1251 * 1253 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 * 1249 ^ 3 * 1251 * 1253 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1201 ^ 2 * 1249 ^ 2 * 1251 * 1253 ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1201 ^ 2 * 1249 ^ 2))
        (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 2 * 1249 ^ 2 * 1251 * 1253 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1201))).mul
        (Odd.pow (by decide : Odd 1249))).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have hck := List.all_eq_true.mp all_okHH4 (e, a1) hpair
  dsimp only [checkPairHH4] at hck
  set L0 := baseOfHH4 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1201 ^ e * 1249 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hreq_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1201 e * sigmaPE 1249 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 3603 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1729203405 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 3603 ≤ t → t ≤ (∑ d ∈ A0, d) - 3603 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3603 := of_decide_eq_true hcond.1
    have hhi : S0 - 3603 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → 1251 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_lo
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3603 ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3603 + p2 * 3603 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_lo; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1729203405 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 3603 + p3 * 3603 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p3 a3 = S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 3603 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · have hcases : (6 ≤ Δ ∧ Δ ≤ 1146) ∨ (1158 ≤ Δ ∧ Δ ≤ 3594) := by clear * - hDel_big hDel_mod12; omega
      rcases hcases with hc | hc
      ·
        have hmem : (6, 1146) ∈ ([(6, 1146), (1158, 3594)] : List (ℕ × ℕ)) := by decide
        have hcov := List.all_eq_true.mp hreq_all (6, 1146) hmem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      ·
        have hmem : (1158, 3594) ∈ ([(6, 1146), (1158, 3594)] : List (ℕ × ℕ)) := by decide
        have hcov := List.all_eq_true.mp hreq_all (1158, 3594) hmem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)
end Box0
end Erdos470Boxes
theorem sub_H1_f3db7999 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1.H1 :=
  Erdos470Boxes.Box0.boxHH4
end
section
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
private lemma seedHH2 : covers 1746428145 1746428145 1743025935 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ 1746428145 ∧ i < 3777) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches 1746428145 3777 t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (by decide : 1155 ∣ 1746428145), (hs i h).2.trans (by decide)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers 1746428145 3777 8367 1158 := by
    intro t ht
    by_cases e1155 : t ≤ 2301
    · apply patch {1155} (by decide)
      rw [show (∑ i ∈ ({1155} : Finset ℕ), i) = 1155 by decide]; omega
    by_cases e1259 : t ≤ 2405
    · apply patch {1259} (by decide)
      rw [show (∑ i ∈ ({1259} : Finset ℕ), i) = 1259 by decide]; omega
    by_cases e2356 : t ≤ 3502
    · apply patch {1155,1201} (by decide)
      rw [show (∑ i ∈ ({1155,1201} : Finset ℕ), i) = 2356 by decide]; omega
    by_cases e2460 : t ≤ 3606
    · apply patch {1201,1259} (by decide)
      rw [show (∑ i ∈ ({1201,1259} : Finset ℕ), i) = 2460 by decide]; omega
    by_cases e3603 : t ≤ 4749
    · apply patch {3603} (by decide)
      rw [show (∑ i ∈ ({3603} : Finset ℕ), i) = 3603 by decide]; omega
    by_cases e3615 : t ≤ 4761
    · apply patch {1155,1201,1259} (by decide)
      rw [show (∑ i ∈ ({1155,1201,1259} : Finset ℕ), i) = 3615 by decide]; omega
    by_cases e4758 : t ≤ 5904
    · apply patch {1155,3603} (by decide)
      rw [show (∑ i ∈ ({1155,3603} : Finset ℕ), i) = 4758 by decide]; omega
    by_cases e4862 : t ≤ 6008
    · apply patch {1259,3603} (by decide)
      rw [show (∑ i ∈ ({1259,3603} : Finset ℕ), i) = 4862 by decide]; omega
    by_cases e5959 : t ≤ 7105
    · apply patch {1155,1201,3603} (by decide)
      rw [show (∑ i ∈ ({1155,1201,3603} : Finset ℕ), i) = 5959 by decide]; omega
    by_cases e6063 : t ≤ 7209
    · apply patch {1201,1259,3603} (by decide)
      rw [show (∑ i ∈ ({1201,1259,3603} : Finset ℕ), i) = 6063 by decide]; omega
    apply patch {1155,1201,1259,3603} (by decide)
    rw [show (∑ i ∈ ({1155,1201,1259,3603} : Finset ℕ), i) = 7218 by decide]; omega
  have h20 : covers 1746428145 6005 12144 1158 := addCoin h19 (a := 3777) (by decide) (by decide) (by decide) (by decide)
  have h21 : covers 1746428145 6295 18149 1158 := addCoin h20 (a := 6005) (by decide) (by decide) (by decide) (by decide)
  have h22 : covers 1746428145 8407 24444 1158 := addCoin h21 (a := 6295) (by decide) (by decide) (by decide) (by decide)
  have h23 : covers 1746428145 8813 32851 1158 := addCoin h22 (a := 8407) (by decide) (by decide) (by decide) (by decide)
  have h24 : covers 1746428145 13211 41664 1158 := addCoin h23 (a := 8813) (by decide) (by decide) (by decide) (by decide)
  have h25 : covers 1746428145 13849 54875 1158 := addCoin h24 (a := 13211) (by decide) (by decide) (by decide) (by decide)
  have h26 : covers 1746428145 18015 68724 1158 := addCoin h25 (a := 13849) (by decide) (by decide) (by decide) (by decide)
  have h27 : covers 1746428145 18885 86739 1158 := addCoin h26 (a := 18015) (by decide) (by decide) (by decide) (by decide)
  have h28 : covers 1746428145 25221 105624 1158 := addCoin h27 (a := 18885) (by decide) (by decide) (by decide) (by decide)
  have h29 : covers 1746428145 26439 130845 1158 := addCoin h28 (a := 25221) (by decide) (by decide) (by decide) (by decide)
  have h30 : covers 1746428145 39633 157284 1158 := addCoin h29 (a := 26439) (by decide) (by decide) (by decide) (by decide)
  have h31 : covers 1746428145 41547 196917 1158 := addCoin h30 (a := 39633) (by decide) (by decide) (by decide) (by decide)
  have h32 : covers 1746428145 42035 238464 1158 := addCoin h31 (a := 41547) (by decide) (by decide) (by decide) (by decide)
  have h33 : covers 1746428145 44065 280499 1158 := addCoin h32 (a := 42035) (by decide) (by decide) (by decide) (by decide)
  have h34 : covers 1746428145 66055 324564 1158 := addCoin h33 (a := 44065) (by decide) (by decide) (by decide) (by decide)
  have h35 : covers 1746428145 69245 390619 1158 := addCoin h34 (a := 66055) (by decide) (by decide) (by decide) (by decide)
  have h36 : covers 1746428145 92477 459864 1158 := addCoin h35 (a := 69245) (by decide) (by decide) (by decide) (by decide)
  have h37 : covers 1746428145 96943 552341 1158 := addCoin h36 (a := 92477) (by decide) (by decide) (by decide) (by decide)
  have h38 : covers 1746428145 126105 649284 1158 := addCoin h37 (a := 96943) (by decide) (by decide) (by decide) (by decide)
  have h39 : covers 1746428145 132195 775389 1158 := addCoin h38 (a := 126105) (by decide) (by decide) (by decide) (by decide)
  have h40 : covers 1746428145 198165 907584 1158 := addCoin h39 (a := 132195) (by decide) (by decide) (by decide) (by decide)
  have h41 : covers 1746428145 207735 1105749 1158 := addCoin h40 (a := 198165) (by decide) (by decide) (by decide) (by decide)
  have h42 : covers 1746428145 277431 1313484 1158 := addCoin h41 (a := 207735) (by decide) (by decide) (by decide) (by decide)
  have h43 : covers 1746428145 290829 1590915 1158 := addCoin h42 (a := 277431) (by decide) (by decide) (by decide) (by decide)
  have h44 : covers 1746428145 462385 1881744 1158 := addCoin h43 (a := 290829) (by decide) (by decide) (by decide) (by decide)
  have h45 : covers 1746428145 484715 2344129 1158 := addCoin h44 (a := 462385) (by decide) (by decide) (by decide) (by decide)
  have h46 : covers 1746428145 1387155 2828844 1158 := addCoin h45 (a := 484715) (by decide) (by decide) (by decide) (by decide)
  have h47 : covers 1746428145 1454145 4215999 1158 := addCoin h46 (a := 1387155) (by decide) (by decide) (by decide) (by decide)
  have h48 : covers 1746428145 1512059 5670144 1158 := addCoin h47 (a := 1454145) (by decide) (by decide) (by decide) (by decide)
  have h49 : covers 1746428145 4536177 7182203 1158 := addCoin h48 (a := 1512059) (by decide) (by decide) (by decide) (by decide)
  have h50 : covers 1746428145 7560295 11718380 1158 := addCoin h49 (a := 4536177) (by decide) (by decide) (by decide) (by decide)
  have h51 : covers 1746428145 10584413 19278675 1158 := addCoin h50 (a := 7560295) (by decide) (by decide) (by decide) (by decide)
  have h52 : covers 1746428145 16632649 29863088 1158 := addCoin h51 (a := 10584413) (by decide) (by decide) (by decide) (by decide)
  have h53 : covers 1746428145 22680885 46495737 1158 := addCoin h52 (a := 16632649) (by decide) (by decide) (by decide) (by decide)
  have h54 : covers 1746428145 31753239 69176622 1158 := addCoin h53 (a := 22680885) (by decide) (by decide) (by decide) (by decide)
  have h55 : covers 1746428145 49897947 100929861 1158 := addCoin h54 (a := 31753239) (by decide) (by decide) (by decide) (by decide)
  have h56 : covers 1746428145 52922065 150827808 1158 := addCoin h55 (a := 49897947) (by decide) (by decide) (by decide) (by decide)
  have h57 : covers 1746428145 83163245 203749873 1158 := addCoin h56 (a := 52922065) (by decide) (by decide) (by decide) (by decide)
  have h58 : covers 1746428145 116428543 286913118 1158 := addCoin h57 (a := 83163245) (by decide) (by decide) (by decide) (by decide)
  have h59 : covers 1746428145 158766195 403341661 1158 := addCoin h58 (a := 116428543) (by decide) (by decide) (by decide) (by decide)
  have h60 : covers 1746428145 249489735 562107856 1158 := addCoin h59 (a := 158766195) (by decide) (by decide) (by decide) (by decide)
  have h61 : covers 1746428145 349285629 811597591 1158 := addCoin h60 (a := 249489735) (by decide) (by decide) (by decide) (by decide)
  have h62 : covers 1746428145 582142715 1160883220 1158 := addCoin h61 (a := 349285629) (by decide) (by decide) (by decide) (by decide)
  have h63 : covers 1746428145 1746428145 1743025935 1158 := addCoin h62 (a := 582142715) (by decide) (by decide) (by decide) (by decide)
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
private lemma conclude {n N S : ℕ} (hw : n.Weird) (hn : 0 < n) (D : N ∣ n)
    (hnl : 1155 < N) (d0 : 1387155 ∣ N)
    (cover : covers N N S 1158) (small : covers 1155 1155 1149 3)
    (div : 12 ∣ sig n ∧ Odd n ∧ 3 ∣ n) (bound : sig n - 2*n + 1158 ≤ S) : False := by
  let t := sig n - 2*n
  have hsum : sig n = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : n < ∑ i ∈ n.properDivisors, i := hw.1
  have tp : 0 < t := by unfold t; omega
  have rep : reaches N N t := by
    by_cases hl : 1158 ≤ t
    · exact cover t (.inr ⟨hl,bound⟩)
    rcases div with ⟨hd,⟨u,hu⟩,h3⟩
    unfold t at *
    obtain ⟨s,hs,he⟩ := small (sig n - 2*n) (.inr (by omega))
    exact ⟨s, fun i hi => ⟨dvd_trans (hs _ hi).1 (dvd_trans (by decide : 1155 ∣ 1387155) d0),
      (hs _ hi).2.trans hnl⟩,he⟩
  obtain ⟨s,hs,he⟩ := rep
  have sub : s ⊆ n.properDivisors := fun i hi => Nat.mem_properDivisors.mpr
    ⟨dvd_trans (hs i hi).1 D, (hs i hi).2.trans_le (Nat.le_of_dvd hn D)⟩
  refine hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,?_⟩
  have := sum_sdiff sub (f := fun x => x)
  change ∑ i ∈ s, i = sig n - 2*n at he
  omega
private lemma byExcess {N S n : ℕ} (cov : covers N N S 1158) (hw : n.Weird)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (large : 10000 ≤ N) (lower : N ≤ 2*S) (sn : sig N = S + N)
    (d0 : 1387155 ∣ N) (div : 12 ∣ sig n ∧ Odd n ∧ 3 ∣ n)
    (alt : n = N ∨ ∃ p : ℕ, p.Prime ∧ 1201 ≤ p ∧ p ∣ N ∧ n = N*p) : False := by
  rcases alt with rfl|⟨p,hp,hl,dp,rfl⟩
  · exact conclude hw (by omega) (dvd_refl _) (by omega) d0 cov small div (by omega)
  · have hv := excess_bound hp dp (by omega) hd
    have := Nat.mul_le_mul_left (sig (N*p) - 2*(N*p)) hl
    exact conclude hw (Nat.mul_pos (by omega) hp.pos) (dvd_mul_right _ _)
      (by omega) d0 cov small div (by omega)
private lemma extend {N S p : ℕ} (cov : covers N N S 1158) (hp : p.Prime)
    (hc : N.Coprime p) (hn : 10000 ≤ N) (hl : N ≤ 2*S)
    (wide : p * 1158 + 2316 ≤ S) (sn : sig N = S+N) :
    covers (N*p) (N*p) (S+p*S+N) 1158 ∧ N*p ≤ 2*(S+p*S+N) ∧
    sig (N*p) = S+p*S+N+N*p := by
  have h := Nat.mul_le_mul_right S hp.two_le
  have hh := Nat.mul_le_mul_right p hl
  rw [show 2*S*p=2*(p*S) by ring] at hh
  refine ⟨grow cov hp.one_lt hc (by decide) wide (by omega), by omega,?_⟩
  rw [sig_mul hc, sn, sig_prime hp]
  ring
private lemma radical {r p q a b c d : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1203 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hn : 1155 * 1201^a * r^b * p^c * q^d < 10^21) :
    let N := 1387155 * r * p * q
    let n := 1155 * 1201^a * r^b * p^c * q^d
    N < 10^21 ∧ (n = N ∨ ∃ t : ℕ, t.Prime ∧ 1201 ≤ t ∧ t ∣ N ∧ n = N*t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  dsimp only
  let N := 1387155*r*p*q
  have Npos : 0 < N := by dsimp [N]; have := hr.pos; have := hpr.pos; have := hqr.pos; positivity
  have bound : N * 1201^(i+j+k+l) < 10^21 := by
    refine lt_of_le_of_lt ?_ hn
    rw [pow_add, pow_add, pow_add]
    have h := Nat.mul_le_mul_left N
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1201^i)
        (Nat.pow_le_pow_left (show 1201 ≤ r by omega) j))
        (Nat.pow_le_pow_left (show 1201 ≤ p by omega) k))
        (Nat.pow_le_pow_left (show 1201 ≤ q by omega) l))
    apply h.trans
    dsimp [N]; simp only [pow_succ]; exact le_of_eq (by ring)
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right N (by positivity)) bound,?_⟩
  have total : i+j+k+l < 2 := by
    by_contra! ht
    have minN : 1387155*1203*1203*1203 ≤ N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr0) (by omega)) (by omega)
    have bad := Nat.mul_le_mul minN (Nat.pow_le_pow_right (by decide : 0<1201) ht)
    omega
  have modes : (i=0 ∧ j=0 ∧ k=0 ∧ l=0) ∨ (i=1 ∧ j=0 ∧ k=0 ∧ l=0) ∨
      (i=0 ∧ j=1 ∧ k=0 ∧ l=0) ∨ (i=0 ∧ j=0 ∧ k=1 ∧ l=0) ∨
      (i=0 ∧ j=0 ∧ k=0 ∧ l=1) := by omega
  rcases modes with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left; ring
  · right; refine ⟨1201,by norm_num,le_rfl,?_,by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  · right; exact ⟨r,hr,by omega,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,by ring⟩
  · right; exact ⟨p,hpr,by omega,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,by ring⟩
  · right; exact ⟨q,hqr,by omega,dvd_mul_left _ _,by ring⟩
private lemma sig_base : sig 1387155 = 2769408 := by
  change sig (3*5*7*11*1201) = _
  rw [sig_mul (a:=3*5*7*11) (b:=1201) (by decide),
      sig_mul (a:=3*5*7) (b:=11) (by decide), sig_mul (a:=3*5) (b:=7) (by decide),
      sig_mul (a:=3) (b:=5) (by decide), sig_prime (by norm_num : Nat.Prime 3),
      sig_prime (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
      sig_prime (by norm_num : Nat.Prime 11), sig_prime (by norm_num : Nat.Prime 1201)]
private lemma base_coprime {p : ℕ} (hp : p.Prime) (h : 1201 < p) : Nat.Coprime 1387155 p := by
  change Nat.Coprime (3*5*7*11*1201) p
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨(Nat.coprime_primes (by decide) hp).mpr (by omega),
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)⟩
private lemma congruence {r p q a b c d : ℕ} (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1203 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q) :
    let n := 1155 * 1201^a * r^b * p^c * q^d
    12 ∣ sig n ∧ Odd n ∧ 3 ∣ n := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have eq : 1155 * 1201^a * r^b * p^c * q^d = 11 * (105 * 1201^a * r^b * p^c * q^d) := by ring
    have h11 : Nat.Prime 11 := by decide
    have cop : Nat.Coprime 11 (105 * 1201^a * r^b * p^c * q^d) := by
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨⟨by decide, (show Nat.Coprime 11 1201 by decide).pow_right a⟩,
        ((Nat.coprime_primes h11 hr).mpr (by omega)).pow_right b⟩,
        ((Nat.coprime_primes h11 hpr).mpr (by omega)).pow_right c⟩,
        ((Nat.coprime_primes h11 hqr).mpr (by omega)).pow_right d⟩
    rw [eq,sig_mul cop,sig_prime h11]
    exact dvd_mul_right _ _
  · exact ((((show Odd (1155 : ℕ) from ⟨577,rfl⟩).mul ((show Odd (1201 : ℕ) from ⟨600,rfl⟩).pow)).mul
      ((hr.odd_of_ne_two (by omega)).pow)).mul ((hpr.odd_of_ne_two (by omega)).pow)).mul
      ((hqr.odd_of_ne_two (by omega)).pow)
  · exact ⟨385 * 1201^a * r^b * p^c * q^d,by ring⟩
private lemma closeBox {r p q a b c d S : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1203 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (cov : covers (1387155*r) (1387155*r) S 1158)
    (sum : S + 1387155*r = 2769408*(1+r)) :
    let n := 1155 * 1201^a * r^b * p^c * q^d
    n < 10^21 → n.Weird → (∀ j ∈ n.properDivisors, j.Deficient) → False := by
  intro n hn hw hf
  obtain ⟨bound,alt⟩ := radical hr hpr hqr hr0 hp hq ha hb hc hd hn
  have big : 1500000000 ≤ 1387155*r := by omega
  have bigS : 1500000000 ≤ S := by omega
  have pl : 1203 ≤ p := by omega
  have bigP := Nat.mul_le_mul big pl
  have endbig := Nat.mul_le_mul bigP (show 1203 ≤ q by omega)
  have pmax : p ≤ 1000000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul big h.le) (show 1000000 ≤ q by omega)
    omega
  have qmax : q ≤ 1000000000 := by
    by_contra! h
    have := Nat.mul_le_mul bigP h.le
    omega
  have copP := (base_coprime hpr (by omega)).mul_left ((Nat.coprime_primes hr hpr).mpr (by omega))
  have copQ := ((base_coprime hqr (by omega)).mul_left
    ((Nat.coprime_primes hr hqr).mpr (by omega))).mul_left ((Nat.coprime_primes hpr hqr).mpr (by omega))
  have s : sig (1387155*r) = S + 1387155*r := by
    rw [sig_mul (base_coprime hr (by omega)),sig_base,sig_prime hr,sum]
  obtain ⟨covP,leP,sumP⟩ := extend cov hpr copP (by omega) (by omega) (by omega) s
  have bigPS := Nat.mul_le_mul pl bigS
  obtain ⟨covQ,leQ,sumQ⟩ := extend covP hqr copQ (by omega) leP (by omega) sumP
  exact byExcess covQ hw hf (by omega) leQ sumQ
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (congruence hr hpr hqr hr0 hp hq) alt
set_option maxHeartbeats 1800000 in
theorem sub_H2_f3db7999 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨v5, e5⟩, _, ⟨_, rfl, h5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p, c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q, d⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, hpr, _, hc, hq, _, hqr, _, hd, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw hf
  have ne : n = 1155 * 1201^e4 * 1259^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1201^e4 * (1259^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox (r := 1259) (by norm_num) hpr hqr (by decide) hp hq h4 h5 hc hd seedHH2 (by decide) hn hw hf
end
theorem sub_H2_0bb488b0 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1.main sub_H1_f3db7999 sub_H2_f3db7999
end
section
open Finset
private lemma seedHH3 : covers 1788042795 1788042795 1784493525 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ 1788042795 ∧ i < 3867) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches 1788042795 3867 t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (by decide : 1155 ∣ 1788042795), (hs i h).2.trans (by decide)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers 1788042795 3867 8397 1158 := by
    intro t ht
    by_cases e1155 : t ≤ 2301
    · apply patch {1155} (by decide)
      rw [show (∑ i ∈ ({1155} : Finset ℕ), i) = 1155 by decide]; omega
    by_cases e1289 : t ≤ 2435
    · apply patch {1289} (by decide)
      rw [show (∑ i ∈ ({1289} : Finset ℕ), i) = 1289 by decide]; omega
    by_cases e2356 : t ≤ 3502
    · apply patch {1155,1201} (by decide)
      rw [show (∑ i ∈ ({1155,1201} : Finset ℕ), i) = 2356 by decide]; omega
    by_cases e2490 : t ≤ 3636
    · apply patch {1201,1289} (by decide)
      rw [show (∑ i ∈ ({1201,1289} : Finset ℕ), i) = 2490 by decide]; omega
    by_cases e3603 : t ≤ 4749
    · apply patch {3603} (by decide)
      rw [show (∑ i ∈ ({3603} : Finset ℕ), i) = 3603 by decide]; omega
    by_cases e3645 : t ≤ 4791
    · apply patch {1155,1201,1289} (by decide)
      rw [show (∑ i ∈ ({1155,1201,1289} : Finset ℕ), i) = 3645 by decide]; omega
    by_cases e4758 : t ≤ 5904
    · apply patch {1155,3603} (by decide)
      rw [show (∑ i ∈ ({1155,3603} : Finset ℕ), i) = 4758 by decide]; omega
    by_cases e4892 : t ≤ 6038
    · apply patch {1289,3603} (by decide)
      rw [show (∑ i ∈ ({1289,3603} : Finset ℕ), i) = 4892 by decide]; omega
    by_cases e5959 : t ≤ 7105
    · apply patch {1155,1201,3603} (by decide)
      rw [show (∑ i ∈ ({1155,1201,3603} : Finset ℕ), i) = 5959 by decide]; omega
    by_cases e6093 : t ≤ 7239
    · apply patch {1201,1289,3603} (by decide)
      rw [show (∑ i ∈ ({1201,1289,3603} : Finset ℕ), i) = 6093 by decide]; omega
    apply patch {1155,1201,1289,3603} (by decide)
    rw [show (∑ i ∈ ({1155,1201,1289,3603} : Finset ℕ), i) = 7248 by decide]; omega
  have h20 : covers 1788042795 6005 12264 1158 := addCoin h19 (a := 3867) (by decide) (by decide) (by decide) (by decide)
  have h21 : covers 1788042795 6445 18269 1158 := addCoin h20 (a := 6005) (by decide) (by decide) (by decide) (by decide)
  have h22 : covers 1788042795 8407 24714 1158 := addCoin h21 (a := 6445) (by decide) (by decide) (by decide) (by decide)
  have h23 : covers 1788042795 9023 33121 1158 := addCoin h22 (a := 8407) (by decide) (by decide) (by decide) (by decide)
  have h24 : covers 1788042795 13211 42144 1158 := addCoin h23 (a := 9023) (by decide) (by decide) (by decide) (by decide)
  have h25 : covers 1788042795 14179 55355 1158 := addCoin h24 (a := 13211) (by decide) (by decide) (by decide) (by decide)
  have h26 : covers 1788042795 18015 69534 1158 := addCoin h25 (a := 14179) (by decide) (by decide) (by decide) (by decide)
  have h27 : covers 1788042795 19335 87549 1158 := addCoin h26 (a := 18015) (by decide) (by decide) (by decide) (by decide)
  have h28 : covers 1788042795 25221 106884 1158 := addCoin h27 (a := 19335) (by decide) (by decide) (by decide) (by decide)
  have h29 : covers 1788042795 27069 132105 1158 := addCoin h28 (a := 25221) (by decide) (by decide) (by decide) (by decide)
  have h30 : covers 1788042795 39633 159174 1158 := addCoin h29 (a := 27069) (by decide) (by decide) (by decide) (by decide)
  have h31 : covers 1788042795 42035 198807 1158 := addCoin h30 (a := 39633) (by decide) (by decide) (by decide) (by decide)
  have h32 : covers 1788042795 42537 240842 1158 := addCoin h31 (a := 42035) (by decide) (by decide) (by decide) (by decide)
  have h33 : covers 1788042795 45115 283379 1158 := addCoin h32 (a := 42537) (by decide) (by decide) (by decide) (by decide)
  have h34 : covers 1788042795 66055 328494 1158 := addCoin h33 (a := 45115) (by decide) (by decide) (by decide) (by decide)
  have h35 : covers 1788042795 70895 394549 1158 := addCoin h34 (a := 66055) (by decide) (by decide) (by decide) (by decide)
  have h36 : covers 1788042795 92477 465444 1158 := addCoin h35 (a := 70895) (by decide) (by decide) (by decide) (by decide)
  have h37 : covers 1788042795 99253 557921 1158 := addCoin h36 (a := 92477) (by decide) (by decide) (by decide) (by decide)
  have h38 : covers 1788042795 126105 657174 1158 := addCoin h37 (a := 99253) (by decide) (by decide) (by decide) (by decide)
  have h39 : covers 1788042795 135345 783279 1158 := addCoin h38 (a := 126105) (by decide) (by decide) (by decide) (by decide)
  have h40 : covers 1788042795 198165 918624 1158 := addCoin h39 (a := 135345) (by decide) (by decide) (by decide) (by decide)
  have h41 : covers 1788042795 212685 1116789 1158 := addCoin h40 (a := 198165) (by decide) (by decide) (by decide) (by decide)
  have h42 : covers 1788042795 277431 1329474 1158 := addCoin h41 (a := 212685) (by decide) (by decide) (by decide) (by decide)
  have h43 : covers 1788042795 297759 1606905 1158 := addCoin h42 (a := 277431) (by decide) (by decide) (by decide) (by decide)
  have h44 : covers 1788042795 462385 1904664 1158 := addCoin h43 (a := 297759) (by decide) (by decide) (by decide) (by decide)
  have h45 : covers 1788042795 496265 2367049 1158 := addCoin h44 (a := 462385) (by decide) (by decide) (by decide) (by decide)
  have h46 : covers 1788042795 1387155 2863314 1158 := addCoin h45 (a := 496265) (by decide) (by decide) (by decide) (by decide)
  have h47 : covers 1788042795 1488795 4250469 1158 := addCoin h46 (a := 1387155) (by decide) (by decide) (by decide) (by decide)
  have h48 : covers 1788042795 1548089 5739264 1158 := addCoin h47 (a := 1488795) (by decide) (by decide) (by decide) (by decide)
  have h49 : covers 1788042795 4644267 7287353 1158 := addCoin h48 (a := 1548089) (by decide) (by decide) (by decide) (by decide)
  have h50 : covers 1788042795 7740445 11931620 1158 := addCoin h49 (a := 4644267) (by decide) (by decide) (by decide) (by decide)
  have h51 : covers 1788042795 10836623 19672065 1158 := addCoin h50 (a := 7740445) (by decide) (by decide) (by decide) (by decide)
  have h52 : covers 1788042795 17028979 30508688 1158 := addCoin h51 (a := 10836623) (by decide) (by decide) (by decide) (by decide)
  have h53 : covers 1788042795 23221335 47537667 1158 := addCoin h52 (a := 17028979) (by decide) (by decide) (by decide) (by decide)
  have h54 : covers 1788042795 32509869 70759002 1158 := addCoin h53 (a := 23221335) (by decide) (by decide) (by decide) (by decide)
  have h55 : covers 1788042795 51086937 103268871 1158 := addCoin h54 (a := 32509869) (by decide) (by decide) (by decide) (by decide)
  have h56 : covers 1788042795 54183115 154355808 1158 := addCoin h55 (a := 51086937) (by decide) (by decide) (by decide) (by decide)
  have h57 : covers 1788042795 85144895 208538923 1158 := addCoin h56 (a := 54183115) (by decide) (by decide) (by decide) (by decide)
  have h58 : covers 1788042795 119202853 293683818 1158 := addCoin h57 (a := 85144895) (by decide) (by decide) (by decide) (by decide)
  have h59 : covers 1788042795 162549345 412886671 1158 := addCoin h58 (a := 119202853) (by decide) (by decide) (by decide) (by decide)
  have h60 : covers 1788042795 255434685 575436016 1158 := addCoin h59 (a := 162549345) (by decide) (by decide) (by decide) (by decide)
  have h61 : covers 1788042795 357608559 830870701 1158 := addCoin h60 (a := 255434685) (by decide) (by decide) (by decide) (by decide)
  have h62 : covers 1788042795 596014265 1188479260 1158 := addCoin h61 (a := 357608559) (by decide) (by decide) (by decide) (by decide)
  have h63 : covers 1788042795 1788042795 1784493525 1158 := addCoin h62 (a := 596014265) (by decide) (by decide) (by decide) (by decide)
  exact h63
set_option maxHeartbeats 1800000 in
theorem sub_H3_0bb488b0 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.H3 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨v5, e5⟩, _, ⟨_, rfl, h5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p, c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q, d⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, hpr, _, hc, hq, _, hqr, _, hd, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw hf
  have ne : n = 1155 * 1201^e4 * 1289^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1201^e4 * (1289^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox (r := 1289) (by norm_num) hpr hqr (by decide) hp hq h4 h5 hc hd seedHH3 (by decide) hn hw hf
end
section
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1291,1,false)] 1293 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1297,1,false)] 1299 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1321,1,false)] 1323 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1323 3 (10^21)) →
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1291 3 (10^21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1291,1,false)] 1293 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1297,1,false)] 1299 2 (10^21)
def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1321,1,false)] 1323 2 (10^21)
def H4 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1323 3 (10^21)
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.H4 := by
  intro connective h1 h2 h3
  rcases h1 with ⟨h1part1, h1part2⟩
  exact connective ⟨h1part1, h1part2, h2, h3⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1
end
section
open Finset
set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma seedHH4qq (r : ℕ) (hl : 1291 ≤ r) (hh : r ≤ 1322) : covers (1387155*r) (1387155*r) (1382253*r+2769408) 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ (1387155*r) ∧ i < (3*r)) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches (1387155*r) (3*r) t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1387155) r), (hs i h).2.trans (by omega)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers (1387155*r) (3*r) (1*r+7108) 1158 := by
    intro t ht
    by_cases e0 : t ≤ 1155+1146
    · apply patch {1155}
      · intro i hi
        simp only [mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1387155) r),by omega⟩
      · rw [sum_singleton]; omega
    by_cases e1 : t ≤ (1*r)+1146
    · apply patch {(1*r)}
      · intro i hi
        simp only [mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1387155) r),by omega⟩
      · rw [sum_singleton]; omega
    by_cases e2 : t ≤ 2356+1146
    · apply patch {1155,1201}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1201 ∣ 1387155) r),by omega⟩
      · rw [sum_insert (by simp only [mem_singleton] <;> omega : 1155 ∉ ({1201} : Finset ℕ)), sum_singleton]; omega
    by_cases e3 : t ≤ (1*r+1201)+1146
    · apply patch {1201,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1201 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1387155) r),by omega⟩
      · rw [sum_insert (by simp only [mem_singleton] <;> omega : 1201 ∉ ({(1*r)} : Finset ℕ)), sum_singleton]; omega
    by_cases e4 : t ≤ 3603+1146
    · apply patch {3603}
      · intro i hi
        simp only [mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3603 ∣ 1387155) r),by omega⟩
      · rw [sum_singleton]; omega
    by_cases e5 : t ≤ (1*r+2356)+1146
    · apply patch {1155,1201,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1201 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1387155) r),by omega⟩
      · clear e0 e1 e2
        have value : (∑ i ∈ ({1155,1201,(1*r)} : Finset ℕ), i) = 1*r+2356 := by
          rw [sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1155 ∉ ({1201,(1*r)} : Finset ℕ)), sum_insert (by simp only [mem_singleton] <;> omega : 1201 ∉ ({(1*r)} : Finset ℕ)), sum_singleton]
          ring
        rw [value]; omega
    by_cases e6 : t ≤ 4758+1146
    · apply patch {1155,3603}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3603 ∣ 1387155) r),by omega⟩
      · rw [sum_insert (by simp only [mem_singleton] <;> omega : 1155 ∉ ({3603} : Finset ℕ)), sum_singleton]; omega
    by_cases e7 : t ≤ (1*r+3603)+1146
    · apply patch {(1*r),3603}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3603 ∣ 1387155) r),by omega⟩
      · rw [sum_insert (by simp only [mem_singleton] <;> omega : (1*r) ∉ ({3603} : Finset ℕ)), sum_singleton]; omega
    by_cases e8 : t ≤ 5959+1146
    · apply patch {1155,1201,3603}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1201 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3603 ∣ 1387155) r),by omega⟩
      · clear e0 e1 e2
        rw [sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1155 ∉ ({1201,3603} : Finset ℕ)), sum_insert (by simp only [mem_singleton] <;> omega : 1201 ∉ ({3603} : Finset ℕ)), sum_singleton]; omega
    by_cases e9 : t ≤ (1*r+4804)+1146
    · apply patch {1201,(1*r),3603}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1201 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1387155) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3603 ∣ 1387155) r),by omega⟩
      · clear e0 e1 e2
        have value : (∑ i ∈ ({1201,(1*r),3603} : Finset ℕ), i) = 1*r+4804 := by
          rw [sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1201 ∉ ({(1*r),3603} : Finset ℕ)), sum_insert (by simp only [mem_singleton] <;> omega : (1*r) ∉ ({3603} : Finset ℕ)), sum_singleton]
          ring
        rw [value]; omega
    apply patch {1201,1155,(1*r),3603}
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,Nat.mul_dvd_mul_right (by decide) r,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
    · clear e0 e1 e2
      have value : (∑ i ∈ ({1201,1155,(1*r),3603} : Finset ℕ), i) = 1*r+5959 := by
        rw [sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1201 ∉ ({1155,(1*r),3603} : Finset ℕ)), sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1155 ∉ ({(1*r),3603} : Finset ℕ)), sum_insert (by simp only [mem_singleton] <;> omega : (1*r) ∉ ({3603} : Finset ℕ)), sum_singleton]
        ring
      rw [value]; omega
  have h20 : covers (1387155*r) 6005 (4*r+7108) 1158 := by
    have h := addCoin h19 (a := (3*r)) (c := 6005) (Nat.mul_dvd_mul_right (by decide : 3 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (1*r+7108)+(3*r) = (4*r+7108) by omega] at h; exact h
  have h21 : covers (1387155*r) (5*r) (4*r+13113) 1158 := by
    have h := addCoin h20 (a := 6005) (c := (5*r)) (dvd_mul_of_dvd_left (by decide : 6005 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (4*r+7108)+6005 = (4*r+13113) by omega] at h; exact h
  have h22 : covers (1387155*r) 8407 (9*r+13113) 1158 := by
    have h := addCoin h21 (a := (5*r)) (c := 8407) (Nat.mul_dvd_mul_right (by decide : 5 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (4*r+13113)+(5*r) = (9*r+13113) by omega] at h; exact h
  have h23 : covers (1387155*r) (7*r) (9*r+21520) 1158 := by
    have h := addCoin h22 (a := 8407) (c := (7*r)) (dvd_mul_of_dvd_left (by decide : 8407 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (9*r+13113)+8407 = (9*r+21520) by omega] at h; exact h
  have h24 : covers (1387155*r) 13211 (16*r+21520) 1158 := by
    have h := addCoin h23 (a := (7*r)) (c := 13211) (Nat.mul_dvd_mul_right (by decide : 7 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (9*r+21520)+(7*r) = (16*r+21520) by omega] at h; exact h
  have h25 : covers (1387155*r) (11*r) (16*r+34731) 1158 := by
    have h := addCoin h24 (a := 13211) (c := (11*r)) (dvd_mul_of_dvd_left (by decide : 13211 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (16*r+21520)+13211 = (16*r+34731) by omega] at h; exact h
  have h26 : covers (1387155*r) 18015 (27*r+34731) 1158 := by
    have h := addCoin h25 (a := (11*r)) (c := 18015) (Nat.mul_dvd_mul_right (by decide : 11 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (16*r+34731)+(11*r) = (27*r+34731) by omega] at h; exact h
  have h27 : covers (1387155*r) (15*r) (27*r+52746) 1158 := by
    have h := addCoin h26 (a := 18015) (c := (15*r)) (dvd_mul_of_dvd_left (by decide : 18015 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (27*r+34731)+18015 = (27*r+52746) by omega] at h; exact h
  have h28 : covers (1387155*r) 25221 (42*r+52746) 1158 := by
    have h := addCoin h27 (a := (15*r)) (c := 25221) (Nat.mul_dvd_mul_right (by decide : 15 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (27*r+52746)+(15*r) = (42*r+52746) by omega] at h; exact h
  have h29 : covers (1387155*r) (21*r) (42*r+77967) 1158 := by
    have h := addCoin h28 (a := 25221) (c := (21*r)) (dvd_mul_of_dvd_left (by decide : 25221 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (42*r+52746)+25221 = (42*r+77967) by omega] at h; exact h
  have h30 : covers (1387155*r) 39633 (63*r+77967) 1158 := by
    have h := addCoin h29 (a := (21*r)) (c := 39633) (Nat.mul_dvd_mul_right (by decide : 21 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (42*r+77967)+(21*r) = (63*r+77967) by omega] at h; exact h
  have h31 : covers (1387155*r) 42035 (63*r+117600) 1158 := by
    have h := addCoin h30 (a := 39633) (c := 42035) (dvd_mul_of_dvd_left (by decide : 39633 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (63*r+77967)+39633 = (63*r+117600) by omega] at h; exact h
  have h32 : covers (1387155*r) (33*r) (63*r+159635) 1158 := by
    have h := addCoin h31 (a := 42035) (c := (33*r)) (dvd_mul_of_dvd_left (by decide : 42035 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (63*r+117600)+42035 = (63*r+159635) by omega] at h; exact h
  have h33 : covers (1387155*r) (35*r) (96*r+159635) 1158 := by
    have h := addCoin h32 (a := (33*r)) (c := (35*r)) (Nat.mul_dvd_mul_right (by decide : 33 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (63*r+159635)+(33*r) = (96*r+159635) by omega] at h; exact h
  have h34 : covers (1387155*r) 66055 (131*r+159635) 1158 := by
    have h := addCoin h33 (a := (35*r)) (c := 66055) (Nat.mul_dvd_mul_right (by decide : 35 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (96*r+159635)+(35*r) = (131*r+159635) by omega] at h; exact h
  have h35 : covers (1387155*r) (55*r) (131*r+225690) 1158 := by
    have h := addCoin h34 (a := 66055) (c := (55*r)) (dvd_mul_of_dvd_left (by decide : 66055 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (131*r+159635)+66055 = (131*r+225690) by omega] at h; exact h
  have h36 : covers (1387155*r) 92477 (186*r+225690) 1158 := by
    have h := addCoin h35 (a := (55*r)) (c := 92477) (Nat.mul_dvd_mul_right (by decide : 55 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (131*r+225690)+(55*r) = (186*r+225690) by omega] at h; exact h
  have h37 : covers (1387155*r) (77*r) (186*r+318167) 1158 := by
    have h := addCoin h36 (a := 92477) (c := (77*r)) (dvd_mul_of_dvd_left (by decide : 92477 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (186*r+225690)+92477 = (186*r+318167) by omega] at h; exact h
  have h38 : covers (1387155*r) 126105 (263*r+318167) 1158 := by
    have h := addCoin h37 (a := (77*r)) (c := 126105) (Nat.mul_dvd_mul_right (by decide : 77 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (186*r+318167)+(77*r) = (263*r+318167) by omega] at h; exact h
  have h39 : covers (1387155*r) (105*r) (263*r+444272) 1158 := by
    have h := addCoin h38 (a := 126105) (c := (105*r)) (dvd_mul_of_dvd_left (by decide : 126105 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (263*r+318167)+126105 = (263*r+444272) by omega] at h; exact h
  have h40 : covers (1387155*r) 198165 (368*r+444272) 1158 := by
    have h := addCoin h39 (a := (105*r)) (c := 198165) (Nat.mul_dvd_mul_right (by decide : 105 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (263*r+444272)+(105*r) = (368*r+444272) by omega] at h; exact h
  have h41 : covers (1387155*r) (165*r) (368*r+642437) 1158 := by
    have h := addCoin h40 (a := 198165) (c := (165*r)) (dvd_mul_of_dvd_left (by decide : 198165 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (368*r+444272)+198165 = (368*r+642437) by omega] at h; exact h
  have h42 : covers (1387155*r) 277431 (533*r+642437) 1158 := by
    have h := addCoin h41 (a := (165*r)) (c := 277431) (Nat.mul_dvd_mul_right (by decide : 165 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (368*r+642437)+(165*r) = (533*r+642437) by omega] at h; exact h
  have h43 : covers (1387155*r) (231*r) (533*r+919868) 1158 := by
    have h := addCoin h42 (a := 277431) (c := (231*r)) (dvd_mul_of_dvd_left (by decide : 277431 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (533*r+642437)+277431 = (533*r+919868) by omega] at h; exact h
  have h44 : covers (1387155*r) 462385 (764*r+919868) 1158 := by
    have h := addCoin h43 (a := (231*r)) (c := 462385) (Nat.mul_dvd_mul_right (by decide : 231 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (533*r+919868)+(231*r) = (764*r+919868) by omega] at h; exact h
  have h45 : covers (1387155*r) (385*r) (764*r+1382253) 1158 := by
    have h := addCoin h44 (a := 462385) (c := (385*r)) (dvd_mul_of_dvd_left (by decide : 462385 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (764*r+919868)+462385 = (764*r+1382253) by omega] at h; exact h
  have h46 : covers (1387155*r) 1387155 (1149*r+1382253) 1158 := by
    have h := addCoin h45 (a := (385*r)) (c := 1387155) (Nat.mul_dvd_mul_right (by decide : 385 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (764*r+1382253)+(385*r) = (1149*r+1382253) by omega] at h; exact h
  have h47 : covers (1387155*r) (1155*r) (1149*r+2769408) 1158 := by
    have h := addCoin h46 (a := 1387155) (c := (1155*r)) (dvd_mul_of_dvd_left (by decide : 1387155 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+1382253)+1387155 = (1149*r+2769408) by omega] at h; exact h
  have h48 : covers (1387155*r) (1201*r) (2304*r+2769408) 1158 := by
    have h := addCoin h47 (a := (1155*r)) (c := (1201*r)) (Nat.mul_dvd_mul_right (by decide : 1155 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+2769408)+(1155*r) = (2304*r+2769408) by omega] at h; exact h
  have h49 : covers (1387155*r) (3603*r) (3505*r+2769408) 1158 := by
    have h := addCoin h48 (a := (1201*r)) (c := (3603*r)) (Nat.mul_dvd_mul_right (by decide : 1201 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (2304*r+2769408)+(1201*r) = (3505*r+2769408) by omega] at h; exact h
  have h50 : covers (1387155*r) (6005*r) (7108*r+2769408) 1158 := by
    have h := addCoin h49 (a := (3603*r)) (c := (6005*r)) (Nat.mul_dvd_mul_right (by decide : 3603 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (3505*r+2769408)+(3603*r) = (7108*r+2769408) by omega] at h; exact h
  have h51 : covers (1387155*r) (8407*r) (13113*r+2769408) 1158 := by
    have h := addCoin h50 (a := (6005*r)) (c := (8407*r)) (Nat.mul_dvd_mul_right (by decide : 6005 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (7108*r+2769408)+(6005*r) = (13113*r+2769408) by omega] at h; exact h
  have h52 : covers (1387155*r) (13211*r) (21520*r+2769408) 1158 := by
    have h := addCoin h51 (a := (8407*r)) (c := (13211*r)) (Nat.mul_dvd_mul_right (by decide : 8407 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (13113*r+2769408)+(8407*r) = (21520*r+2769408) by omega] at h; exact h
  have h53 : covers (1387155*r) (18015*r) (34731*r+2769408) 1158 := by
    have h := addCoin h52 (a := (13211*r)) (c := (18015*r)) (Nat.mul_dvd_mul_right (by decide : 13211 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (21520*r+2769408)+(13211*r) = (34731*r+2769408) by omega] at h; exact h
  have h54 : covers (1387155*r) (25221*r) (52746*r+2769408) 1158 := by
    have h := addCoin h53 (a := (18015*r)) (c := (25221*r)) (Nat.mul_dvd_mul_right (by decide : 18015 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (34731*r+2769408)+(18015*r) = (52746*r+2769408) by omega] at h; exact h
  have h55 : covers (1387155*r) (39633*r) (77967*r+2769408) 1158 := by
    have h := addCoin h54 (a := (25221*r)) (c := (39633*r)) (Nat.mul_dvd_mul_right (by decide : 25221 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (52746*r+2769408)+(25221*r) = (77967*r+2769408) by omega] at h; exact h
  have h56 : covers (1387155*r) (42035*r) (117600*r+2769408) 1158 := by
    have h := addCoin h55 (a := (39633*r)) (c := (42035*r)) (Nat.mul_dvd_mul_right (by decide : 39633 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (77967*r+2769408)+(39633*r) = (117600*r+2769408) by omega] at h; exact h
  have h57 : covers (1387155*r) (66055*r) (159635*r+2769408) 1158 := by
    have h := addCoin h56 (a := (42035*r)) (c := (66055*r)) (Nat.mul_dvd_mul_right (by decide : 42035 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (117600*r+2769408)+(42035*r) = (159635*r+2769408) by omega] at h; exact h
  have h58 : covers (1387155*r) (92477*r) (225690*r+2769408) 1158 := by
    have h := addCoin h57 (a := (66055*r)) (c := (92477*r)) (Nat.mul_dvd_mul_right (by decide : 66055 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (159635*r+2769408)+(66055*r) = (225690*r+2769408) by omega] at h; exact h
  have h59 : covers (1387155*r) (126105*r) (318167*r+2769408) 1158 := by
    have h := addCoin h58 (a := (92477*r)) (c := (126105*r)) (Nat.mul_dvd_mul_right (by decide : 92477 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (225690*r+2769408)+(92477*r) = (318167*r+2769408) by omega] at h; exact h
  have h60 : covers (1387155*r) (198165*r) (444272*r+2769408) 1158 := by
    have h := addCoin h59 (a := (126105*r)) (c := (198165*r)) (Nat.mul_dvd_mul_right (by decide : 126105 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (318167*r+2769408)+(126105*r) = (444272*r+2769408) by omega] at h; exact h
  have h61 : covers (1387155*r) (277431*r) (642437*r+2769408) 1158 := by
    have h := addCoin h60 (a := (198165*r)) (c := (277431*r)) (Nat.mul_dvd_mul_right (by decide : 198165 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (444272*r+2769408)+(198165*r) = (642437*r+2769408) by omega] at h; exact h
  have h62 : covers (1387155*r) (462385*r) (919868*r+2769408) 1158 := by
    have h := addCoin h61 (a := (277431*r)) (c := (462385*r)) (Nat.mul_dvd_mul_right (by decide : 277431 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (642437*r+2769408)+(277431*r) = (919868*r+2769408) by omega] at h; exact h
  have h63 : covers (1387155*r) (1387155*r) (1382253*r+2769408) 1158 := by
    have h := addCoin h62 (a := (462385*r)) (c := (1387155*r)) (Nat.mul_dvd_mul_right (by decide : 462385 ∣ 1387155) r) le_rfl (by omega) (by omega)
    rw [show (919868*r+2769408)+(462385*r) = (1382253*r+2769408) by omega] at h; exact h
  exact h63
set_option maxHeartbeats 1800000 in
theorem sub_H1_55cc1f7a : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1.H1 := by
  intro terminal xs ys h ord
  obtain ⟨⟨r,e5⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp h.2.2
  by_cases hi : 1323 ≤ r
  · exact terminal.2.2.2 _ _ ⟨h.1,⟨hi,h.2.1.2⟩,h.2.2⟩ ord
  have hs0 := h.1
  have ht := h.2.1
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p, c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨q, d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hr0,_,hr,_,h5,hp, _, hpr, _, hc, hq, _, hqr, _, hd, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw hf
  have ne : n = 1155 * 1201^e4 * r^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1201^e4 * (r^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox hr hpr hqr (by omega) hp hq h4 h5 hc hd (seedHH4qq r hr0 (by omega)) (by omega) hn hw hf
end
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1291,1,false)] 1293 2 (10^21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1297,1,false)] 1299 2 (10^21)
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1
namespace OMACombCase1
namespace ProofErdos470
private def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x
private lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩
private lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩
private lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]
private lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]
private def D1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]
private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)
private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega
private lemma D1155_nodup : D1155.Nodup := by decide
private lemma D1155_subset_divisors : D1155.toFinset ⊆ (1155 : ℕ).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  simp only [D1155, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private def mask1155 : ℕ := subsetMask D1155
private def isSum1155 (x : ℕ) : Bool := mask1155.testBit x
private lemma isSum1155_sound (x : ℕ) (h : isSum1155 x = true) :
    isSubsetSum (1155 : ℕ).divisors x :=
  isSubsetSum_mono D1155_subset_divisors (subsetMask_sound D1155 D1155_nodup x h)
private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)
private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hxeq : x = lo := by omega
    rw [hxeq]; exact h
  | succ k ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)
private def inI (n : ℕ) : Bool :=
  n == 0 || n == 1 || (3 ≤ n && n ≤ 1146) || (1158 ≤ n && n ≤ 2301)
private lemma inI_ok : allPow2 (fun x => !inI x || isSum1155 x) 12 0 = true := by decide
private lemma inI_subsetSum (x : ℕ) (h : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    isSubsetSum (1155 : ℕ).divisors x := by
  have hall := allPow2_sound _ 12 0 inI_ok x (by omega) (by omega)
  have hin : inI x = true := by
    unfold inI
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp only [hin, Bool.not_true, Bool.false_or] at hall
  exact isSum1155_sound x hall
private def S_abc_set (q : ℕ) : Finset ℕ :=
  (1155 : ℕ).divisors ∪
    ((1155 : ℕ).divisors.image (1201 * ·)) ∪
    ((1155 : ℕ).divisors.image (q * ·))
private lemma S_abc_subset_divisors (q : ℕ) (hq : 0 < q) :
    S_abc_set q ⊆ (1155 * 1201 * q).divisors := by
  intro d hd
  simp only [S_abc_set, Finset.mem_union, Finset.mem_image, Nat.mem_divisors] at hd ⊢
  refine ⟨?_, by positivity⟩
  rcases hd with (⟨hd1, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩) | ⟨a, ⟨ha, _⟩, rfl⟩
  · exact dvd_trans hd1 ⟨1201 * q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left 1201 ha) ⟨q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left q ha) ⟨1201, by ring⟩
private lemma S_abc_mem (q : ℕ) (hqprime : q.Prime) (hqgt : 1201 < q)
    {a b c : ℕ}
    (ha : isSubsetSum (1155 : ℕ).divisors a)
    (hb : isSubsetSum (1155 : ℕ).divisors b)
    (hc : isSubsetSum (1155 : ℕ).divisors c) :
    isSubsetSum (S_abc_set q) (a + 1201 * b + q * c) := by
  have hdisj1 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1201 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hdvd : 1201 ∣ 1155 := dvd_trans (dvd_mul_right 1201 y) (Nat.mem_divisors.mp hx1).1
    revert hdvd; decide
  have hdisj2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1201 * ·))
      ((1155 : ℕ).divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hq_dvd : q ∣ q * y := dvd_mul_right q y
    simp only [Finset.mem_union, Finset.mem_image] at hx1
    rcases hx1 with hx1 | ⟨z, hz, hzeq⟩
    · have hle : q * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
      nlinarith
    · have hq_dvd2 : q ∣ 1201 * z := hzeq ▸ hq_dvd
      rcases hqprime.dvd_mul.mp hq_dvd2 with hq1201 | hqz
      · have := Nat.le_of_dvd (by decide) hq1201; omega
      · have hle : q ≤ 1155 := le_trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hz).1 (by decide)) hqz)
          (Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz).1)
        omega
  exact isSubsetSum_add_disj hdisj2
    (isSubsetSum_add_disj hdisj1 ha (isSubsetSum_image_mul (by decide) hb))
    (isSubsetSum_image_mul (by omega) hc)
private lemma prime_1291 : Nat.Prime 1291 := by norm_num
private lemma prime_1297 : Nat.Prime 1297 := by norm_num
private lemma prime_1367 : Nat.Prime 1367 := by norm_num
private lemma S_abc_step (q Δ : ℕ) (hqprime : q.Prime) (hqeq : q = 1201 + Δ)
    (hΔ1 : 80 ≤ Δ) (hΔ2 : Δ ≤ 250) (c0 y : ℕ) (hc0 : c0 = 0 ∨ c0 = 900 ∨ c0 = 1700)
    (hy1 : 4800 ≤ y) (hy2 : y ≤ 1300000) :
    isSubsetSum (S_abc_set q) (y + q * c0) := by
  have hk_eq : y = 1158 + (y - 1158) % 1201 + 1201 * ((y - 1158) / 1201) := by omega
  set k : ℕ := (y - 1158) / 1201
  set r : ℕ := (y - 1158) % 1201
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 1145 := by omega
  have hr2 : r ≤ 1200 := by omega
  have choose_dc : ∃ dc, dc ≤ k ∧ Δ * dc ≤ 1158 + r ∧
      (1158 + r - Δ * dc = 0 ∨ 1158 + r - Δ * dc = 1 ∨
        (3 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 1146) ∨
        (1158 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 2301)) ∧
      (k - dc = 0 ∨ k - dc = 1 ∨ (3 ≤ k - dc ∧ k - dc ≤ 1146) ∨ (1158 ≤ k - dc ∧ k - dc ≤ 2301)) ∧
      (c0 + dc = 0 ∨ c0 + dc = 1 ∨ (3 ≤ c0 + dc ∧ c0 + dc ≤ 1146) ∨ (1158 ≤ c0 + dc ∧ c0 + dc ≤ 2301)) := by
    by_cases hr1143 : r ≤ 1143
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hk5 : k = 5
      · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
  rcases choose_dc with ⟨dc, hdc_k, hdc_r, ha, hb, hc⟩
  have hsum : (1158 + r - Δ * dc) + 1201 * (k - dc) + q * (c0 + dc) = y + q * c0 := by
    zify [hdc_k, hdc_r]
    have hqZ : (q : ℤ) = 1201 + (Δ : ℤ) := by exact_mod_cast hqeq
    have hyZ : (y : ℤ) = 1158 + (r : ℤ) + 1201 * (k : ℤ) := by exact_mod_cast hk_eq
    nlinarith
  rw [← hsum]
  exact S_abc_mem q hqprime (by omega) (inI_subsetSum _ ha) (inI_subsetSum _ hb) (inI_subsetSum _ hc)
private lemma S_abc_covers_range (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 3400000) :
    isSubsetSum (S_abc_set q) x := by
  have hqprime : q.Prime := by
    rcases hq with rfl | rfl | rfl
    · exact prime_1291
    · exact prime_1297
    · exact prime_1367
  by_cases hx13 : x ≤ 1300000
  · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 0 x (Or.inl rfl) hx1 hx13
    simpa using h
  · by_cases hx24 : x ≤ 2400000
    · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 900 (x - 900 * q) (Or.inr (Or.inl rfl))
        (by omega) (by omega)
      have heq : x - 900 * q + q * 900 = x := by omega
      rwa [heq] at h
    · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 1700 (x - 1700 * q) (Or.inr (Or.inr rfl))
        (by omega) (by omega)
      have heq : x - 1700 * q + q * 1700 = x := by omega
      rwa [heq] at h
private def isSmallSum (q x : ℕ) : Bool :=
  isSum1155 x ||
  (1201 ≤ x && isSum1155 (x - 1201)) ||
  (q ≤ x && isSum1155 (x - q)) ||
  (1201 + q ≤ x && isSum1155 (x - 1201 - q)) ||
  (3 * 1201 ≤ x && isSum1155 (x - 3 * 1201)) ||
  (3 * q ≤ x && isSum1155 (x - 3 * q))
private lemma isSmallSum_sound (q : ℕ) (hqprime : q.Prime) (hqgt : 1201 < q)
    (x : ℕ) (h : isSmallSum q x = true) : isSubsetSum (S_abc_set q) x := by
  unfold isSmallSum at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 := isSubsetSum_zero (1155 : ℕ).divisors
  have h1 := inI_subsetSum 1 (Or.inr (Or.inl rfl))
  have h3s := inI_subsetSum 3 (Or.inr (Or.inr (Or.inl ⟨le_rfl, by decide⟩)))
  rcases h with ((((h | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound x h) h0 h0
    simpa using this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1201) h) h1 h0
    rwa [show x - 1201 + 1201 * 1 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - q) h) h0 h1
    rwa [show x - q + 1201 * 0 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1201 - q) h) h1 h1
    rwa [show x - 1201 - q + 1201 * 1 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * 1201) h) h3s h0
    rwa [show x - 3 * 1201 + 1201 * 3 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * q) h) h0 h3s
    rwa [show x - 3 * q + 1201 * 0 + q * 3 = x by omega] at this
private def gap5Pred (q x : ℕ) : Bool :=
  (x ≥ 4800) ||
  isSmallSum q x ||
  (1 ≤ x && isSmallSum q (x - 1)) ||
  (2 ≤ x && isSmallSum q (x - 2)) ||
  (3 ≤ x && isSmallSum q (x - 3)) ||
  (4 ≤ x && isSmallSum q (x - 4)) ||
  (5 ≤ x && isSmallSum q (x - 5))
private def mod3SmallPred (q x : ℕ) : Bool :=
  (x ≥ 4800) || !(x % 3 == 0 && x % 9 != 0 && x % 2 == 0) || isSmallSum q x
private lemma gap5_1291 : allPow2 (gap5Pred 1291) 13 0 = true := by decide
private lemma gap5_1297 : allPow2 (gap5Pred 1297) 13 0 = true := by decide
private lemma gap5_1367 : allPow2 (gap5Pred 1367) 13 0 = true := by decide
private lemma mod3Small_1291 : allPow2 (mod3SmallPred 1291) 13 0 = true := by decide
private lemma mod3Small_1297 : allPow2 (mod3SmallPred 1297) 13 0 = true := by decide
private lemma mod3Small_1367 : allPow2 (mod3SmallPred 1367) 13 0 = true := by decide
private lemma S_abc_small_mod3 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx : x < 4800) (h3 : x % 3 = 0) (h9 : x % 9 ≠ 0) (h2 : x % 2 = 0) :
    isSubsetSum (S_abc_set q) x := by
  have hall : mod3SmallPred q x = true := by
    rcases hq with rfl | rfl | rfl
    · exact allPow2_sound _ 13 0 mod3Small_1291 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1297 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1367 x (by omega) (by omega)
  unfold mod3SmallPred at hall
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_true_eq] at hall
  have hsm : isSmallSum q x = true := by
    rcases hall with (h | ((h | h) | h)) | h
    · omega
    · exact absurd h3 h
    · exact absurd h h9
    · exact absurd h2 h
    · exact h
  rcases hq with rfl | rfl | rfl
  · exact isSmallSum_sound 1291 prime_1291 (by decide) x hsm
  · exact isSmallSum_sound 1297 prime_1297 (by decide) x hsm
  · exact isSmallSum_sound 1367 prime_1367 (by decide) x hsm
private lemma S_abc_gap5 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx : x < 4800) :
    ∃ x', x' ≤ x ∧ x - x' ≤ 5 ∧ isSubsetSum (S_abc_set q) x' := by
  have hall : gap5Pred q x = true := by
    rcases hq with rfl | rfl | rfl
    · exact allPow2_sound _ 13 0 gap5_1291 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1297 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1367 x (by omega) (by omega)
  unfold gap5Pred at hall
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hsound : ∀ y, isSmallSum q y = true → isSubsetSum (S_abc_set q) y := by
    intro y hy
    rcases hq with rfl | rfl | rfl
    · exact isSmallSum_sound 1291 prime_1291 (by decide) y hy
    · exact isSmallSum_sound 1297 prime_1297 (by decide) y hy
    · exact isSmallSum_sound 1367 prime_1367 (by decide) y hy
  rcases hall with ((((((h | h) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩)
  · omega
  · exact ⟨x, le_rfl, by omega, hsound x h⟩
  · exact ⟨x - 1, by omega, by omega, hsound (x - 1) h⟩
  · exact ⟨x - 2, by omega, by omega, hsound (x - 2) h⟩
  · exact ⟨x - 3, by omega, by omega, hsound (x - 3) h⟩
  · exact ⟨x - 4, by omega, by omega, hsound (x - 4) h⟩
  · exact ⟨x - 5, by omega, by omega, hsound (x - 5) h⟩
private lemma S_base_covers (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 1700000000) :
    isSubsetSum (1155 * 1201 * q).divisors x := by
  have hdisj : Disjoint (S_abc_set q) ((1155 : ℕ).divisors.image ((1201 * q) * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz2
    rcases hz2 with ⟨y, hy, rfl⟩
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    have hbig : 1201 * q ≤ 1201 * q * y := Nat.le_mul_of_pos_right _ hy1
    simp only [S_abc_set, Finset.mem_union, Finset.mem_image] at hz1
    rcases hz1 with (hz1 | ⟨w, hw, hweq⟩) | ⟨w, hw, hweq⟩
    · have := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz1).1; omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1201 * q * y ≤ 1201 * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left 1201 hwle
      have h2 : 1201 * 1155 < 1201 * q := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      omega
    · have h1201_dvd : 1201 ∣ w := by
        have h2 : q * (1201 * y) = q * w := by linarith
        have h3 : 1201 * y = w := Nat.eq_of_mul_eq_mul_left (by omega) h2
        exact ⟨y, h3.symm⟩
      have hdvd : 1201 ∣ 1155 := dvd_trans h1201_dvd (Nat.mem_divisors.mp hw).1
      revert hdvd; decide
  have hsub : S_abc_set q ∪ (1155 : ℕ).divisors.image ((1201 * q) * ·) ⊆ (1155 * 1201 * q).divisors := by
    refine Finset.union_subset (S_abc_subset_divisors q (by omega)) ?_
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rw [Nat.mem_divisors] at hy ⊢
    refine ⟨?_, by rcases hq with rfl | rfl | rfl <;> decide⟩
    rcases hy.1 with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  by_cases hsmall : x ≤ 3400000
  · exact isSubsetSum_mono (S_abc_subset_divisors q (by omega))
      (S_abc_covers_range q hq x hx1 hsmall)
  · rcases hq with rfl | rfl | rfl
    · by_cases hd2 : (x - 4800) / (1201 * 1291) = 2
      · have hxeq : (x - 1201 * 1291) + (1201 * 1291) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1291 (Or.inl rfl) (x - 1201 * 1291) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1291)
        have hxeq : (x - (1201 * 1291) * d) + (1201 * 1291) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1291 (Or.inl rfl) (x - (1201 * 1291) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1297) = 2
      · have hxeq : (x - 1201 * 1297) + (1201 * 1297) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1297 (Or.inr (Or.inl rfl)) (x - 1201 * 1297) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1297)
        have hxeq : (x - (1201 * 1297) * d) + (1201 * 1297) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1297 (Or.inr (Or.inl rfl)) (x - (1201 * 1297) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1367) = 2
      · have hxeq : (x - 1201 * 1367) + (1201 * 1367) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1367 (Or.inr (Or.inr rfl)) (x - 1201 * 1367) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1367)
        have hxeq : (x - (1201 * 1367) * d) + (1201 * 1367) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1367 (Or.inr (Or.inr rfl)) (x - (1201 * 1367) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
private lemma isSubsetSum_add_one {S : Finset ℕ} {d U : ℕ} (hdnot : d ∉ S)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 4800) (hU : 4800 ≤ U) :
    ∀ x, 4800 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 4800 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega
private lemma S_base_ext_e1 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1201 ^ 2 * q).divisors x := by
  intro x hx1 hx2
  have hdnot1 : 1201 ^ 2 * 385 ∉ (1155 * 1201 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1201 ∣ 3 * q := by
      have h1 : 1201 * (1201 * 385) ∣ (3 * q) * (1201 * 385) := by
        have heq1 : 1201 ^ 2 * 385 = 1201 * (1201 * 385) := by ring
        have heq2 : 1155 * 1201 * q = (3 * q) * (1201 * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by decide : 1201 * 385 ≠ 0)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqdvd <;> decide
  have hdnot2 : 1201 ^ 2 * 1155 ∉ insert (1201 ^ 2 * 385) (1155 * 1201 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1201 ∣ q := by
      have h1 : 1201 * (1201 * 1155) ∣ q * (1201 * 1155) := by
        simpa [mul_comm, mul_left_comm, mul_assoc, sq] using hdvd
      exact (mul_dvd_mul_iff_right (by decide : 1201 * 1155 ≠ 0)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqdvd <;> decide
  have hcov1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq) (by decide) (by decide)
  have hcov2 := isSubsetSum_add_one hdnot2 hcov1 (by decide) (by decide)
  have hsub : insert (1201 ^ 2 * 1155) (insert (1201 ^ 2 * 385) (1155 * 1201 * q).divisors) ⊆
      (1155 * 1201 ^ 2 * q).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (hcov2 x hx1 (by omega))
private lemma S_base_ext_e2 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1201 * q ^ 2).divisors x := by
  intro x hx1 hx2
  have hdnot1 : q ^ 2 * 385 ∉ (1155 * 1201 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 3 * 1201 := by
      have h1 : q * (q * 385) ∣ (3 * 1201) * (q * 385) := by
        have heq1 : q ^ 2 * 385 = q * (q * 385) := by ring
        have heq2 : 1155 * 1201 * q = (3 * 1201) * (q * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqd <;> decide
  have hdnot2 : q ^ 2 * 1155 ∉ insert (q ^ 2 * 385) (1155 * 1201 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by rcases hq with rfl | rfl | rfl <;> decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 1201 := by
      have h1 : q * (q * 1155) ∣ 1201 * (q * 1155) := by
        have heq1 : q ^ 2 * 1155 = q * (q * 1155) := by ring
        have heq2 : 1155 * 1201 * q = 1201 * (q * 1155) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqd <;> decide
  have h1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq)
    (by rcases hq with rfl | rfl | rfl <;> decide) (by decide)
  have h2 := isSubsetSum_add_one hdnot2 h1
    (by rcases hq with rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl <;> omega)
  have hsub : insert (q ^ 2 * 1155) (insert (q ^ 2 * 385) (1155 * 1201 * q).divisors) ⊆
      (1155 * 1201 * q ^ 2).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * 1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (h2 x hx1 (by rcases hq with rfl | rfl | rfl <;> omega))
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 4800 ≤ U) (hstep : 6 * p ≤ U - 4800 + 1)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 4800 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    intro x hx1 hx2
    have hdisj : Disjoint A.divisors ((A * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : A.divisors ∪ (A * p ^ k).divisors.image (p * ·) ⊆ (A * p ^ (k + 1)).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        refine ⟨?_, Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        rcases hy.1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc A * p ^ (k + 1) = (A * p ^ k) * p := by ring
          _ = (y * c) * p := by rw [hc]
          _ = p * y * c := by ring
    by_cases hxU : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hx1 hxU)
    · have hp_pos : 0 < p := hp.pos
      set Uk : ℕ := U * p ^ k
      have hUk_ge : 4800 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 4800
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 4800) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 4800 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 4800) = p * b0 + (x - 4800) % p := (Nat.div_add_mod (x - 4800) p).symm
      have hmod : (x - 4800) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 4800 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 5 * p := by
          have := Nat.mul_le_mul_left p hbgap; linarith
        omega
      have hxeq : a + p * b = x := by omega
      rw [← hxeq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov a ha1 ha2) (isSubsetSum_image_mul hp_pos hb_sum))
private lemma sigma_prime_pow_bound (p e : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ e) < p * p ^ e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul, show p * p ^ (k + 1) = p ^ (k + 2) by ring]
      have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [hmul]
      change (p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i + (p ^ (k + 2) - p ^ (k + 1)) + 1 = p ^ (k + 2)
      omega
  have : p ^ (e + 1) = p * p ^ e := by ring
  omega
private lemma sigma_1155 : ArithmeticFunction.sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    show ArithmeticFunction.sigma 1 3 = 4 by decide,
    show ArithmeticFunction.sigma 1 5 = 6 by decide,
    show ArithmeticFunction.sigma 1 7 = 8 by decide,
    show ArithmeticFunction.sigma 1 11 = 12 by decide]
  rfl
private lemma properDivisors_sum_add (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have h1 : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (by omega)
  have hnot : n ∉ n.properDivisors := by rw [Nat.mem_properDivisors]; omega
  rw [← h1, Finset.sum_insert hnot, add_comm]
private lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := properDivisors_sum_add n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega
private lemma main_core (q next : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) (hnext : next = q + 2)
    (e1 e2 p3 e3 p4 e4 : ℕ)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hnext_le : next ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbound : 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hweird : (1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) : False := by
  set n : ℕ := 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4
  have h1201 : Nat.Prime 1201 := by norm_num
  have hqp : q.Prime := by
    rcases hq with rfl | rfl | rfl
    · exact prime_1291
    · exact prime_1297
    · exact prime_1367
  have hq_ge : 1291 ≤ q := by omega
  have hp3_ge : 1293 ≤ p3 := by omega
  have hp4_ge : 1295 ≤ p4 := by omega
  have hn_pos : 0 < n := by positivity
  have hcop1 : Nat.Coprime 1155 (1201 ^ e1) :=
    (h1201.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right e1
  have hcop2 : Nat.Coprime (1155 * 1201 ^ e1) (q ^ e2) := by
    refine Nat.Coprime.pow_right e2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (hqp.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl | rfl <;> decide)).symm
    · exact ((h1201.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl | rfl <;> decide)).pow_left e1)
  have hcop3 : Nat.Coprime (1155 * 1201 ^ e1 * q ^ e2) (p3 ^ e3) := by
    refine Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact (hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
  have hcop4 : Nat.Coprime (1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := by
    refine Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact (hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e3
  have hsig_eq : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 (1201 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
      ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4) := by
    have h1 : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1]
    dsimp [n]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop4,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
        sigma_1155]
  have hb1 := sigma_prime_pow_bound 1201 e1 h1201
  have hb2 := sigma_prime_pow_bound q e2 hqp
  have hb3 := sigma_prime_pow_bound p3 e3 hp3
  have hb4 := sigma_prime_pow_bound p4 e4 hp4
  have hsig_ub : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * (∑ i ∈ n.divisors, i) <
      2304 * 1201 * q * p3 * p4 * n := by
    rw [hsig_eq]
    have hmul : (1200 * ArithmeticFunction.sigma 1 (1201 ^ e1)) *
        ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
        ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
        ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4)) <
        (1201 * 1201 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      exact Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt hb1 hb2) hb3) hb4
    have hmul2 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 1155 * 2304)
    have hL : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) *
        (2304 * ArithmeticFunction.sigma 1 (1201 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
          ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4)) =
        1155 * 2304 * ((1200 * ArithmeticFunction.sigma 1 (1201 ^ e1)) *
          ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
          ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
          ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4))) := by ring
    have hR : 2304 * 1201 * q * p3 * p4 * n =
        1155 * 2304 * ((1201 * 1201 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) := by
      dsimp [n]; ring
    rw [hL, hR]; exact hmul2
  have h2n_lt : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have hdiv := properDivisors_sum_add n hn_pos
    omega
  have hden_pos : 0 < 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hp4_lt : p4 < 7300 := by
    have h1 : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
        2304 * 1201 * q * p3 * p4 * n :=
      lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
    have h2 : 2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) < 2304 * 1201 * q * p3 * p4 := by
      have h1' : (2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * n <
          (2304 * 1201 * q * p3 * p4) * n := by linarith
      exact Nat.lt_of_mul_lt_mul_right h1'
    have h4 : 2 * 1155 * 1200 * (q - 1) * (1292 * p3) * (p4 - 1) ≤
        1293 * (2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have : 1292 * p3 ≤ 1293 * (p3 - 1) := by omega
      have := Nat.mul_le_mul_left (2 * 1155 * 1200 * (q - 1) * (p4 - 1)) this
      linarith
    have h5 : 2 * 1155 * 1200 * (q - 1) * 1292 * (p4 - 1) * p3 <
        1293 * 2304 * 1201 * q * p4 * p3 := by
      have h2' := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 1293)
      linarith
    have h6 : 2 * 1155 * 1200 * (q - 1) * 1292 * (p4 - 1) < 1293 * 2304 * 1201 * q * p4 :=
      Nat.lt_of_mul_lt_mul_right h5
    rcases hq with rfl | rfl | rfl <;> omega
  have he12 : e1 + e2 ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ e1 + e2 := by omega
    have hpow : 1201 ^ 4 ≤ 1201 ^ e1 * q ^ e2 := by
      calc 1201 ^ 4 ≤ 1201 ^ (e1 + e2) := Nat.pow_le_pow_right (by decide) h4
        _ = 1201 ^ e1 * 1201 ^ e2 := pow_add 1201 e1 e2
        _ ≤ 1201 ^ e1 * q ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e2)
    have hp3p4 : 1293 * 1295 ≤ p3 ^ e3 * p4 ^ e4 := by
      have h1 : 1293 ≤ p3 ^ e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have h2 : 1295 ≤ p4 ^ e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      exact Nat.mul_le_mul h1 h2
    have hbig : 1155 * 1201 ^ 4 * (1293 * 1295) ≤ n := by
      dsimp [n]
      calc 1155 * 1201 ^ 4 * (1293 * 1295)
          ≤ 1155 * (1201 ^ e1 * q ^ e2) * (p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow) hp3p4
        _ = 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h10 : 10 ^ 21 < 1155 * 1201 ^ 4 * (1293 * 1295) := by decide
    omega
  set R : ℕ := (∑ i ∈ n.divisors, i) - 2 * n
  have hR_tight : 10000 * R < 14 * n := by
    have hp3' : 1292 * p3 ≤ 1293 * (p3 - 1) := by omega
    have hp4' : 1294 * p4 ≤ 1295 * (p4 - 1) := by omega
    have hprod : 1292 * 1294 * (p3 * p4) ≤ 1293 * 1295 * ((p3 - 1) * (p4 - 1)) := by
      have := Nat.mul_le_mul hp3' hp4'; linarith
    have hc : 10000 * (2304 * 1201 * q) * (1293 * 1295) ≤
        20014 * (1155 * 1200 * (q - 1)) * (1292 * 1294) := by
      rcases hq with rfl | rfl | rfl <;> decide
    have hcoeff : 10000 * (2304 * 1201 * q * p3 * p4) ≤
        20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have hmul : (10000 * (2304 * 1201 * q * p3 * p4)) * (1292 * 1294) ≤
          (20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1))) * (1292 * 1294) := by
        calc _ = (10000 * (2304 * 1201 * q)) * (1292 * 1294 * (p3 * p4)) := by ring
          _ ≤ (10000 * (2304 * 1201 * q)) * (1293 * 1295 * ((p3 - 1) * (p4 - 1))) :=
              Nat.mul_le_mul_left _ hprod
          _ = (10000 * (2304 * 1201 * q) * (1293 * 1295)) * ((p3 - 1) * (p4 - 1)) := by ring
          _ ≤ (20014 * (1155 * 1200 * (q - 1)) * (1292 * 1294)) * ((p3 - 1) * (p4 - 1)) :=
              Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)
    have hlt : (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i) <
        (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20014 * n) := by
      have h10000 := Nat.mul_lt_mul_of_pos_left hsig_ub (by decide : 0 < 10000)
      calc (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i)
          = 10000 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * ∑ i ∈ n.divisors, i) := by ring
        _ < 10000 * (2304 * 1201 * q * p3 * p4 * n) := h10000
        _ = (10000 * (2304 * 1201 * q * p3 * p4)) * n := by ring
        _ ≤ (20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1))) * n := Nat.mul_le_mul_right n hcoeff
        _ = (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20014 * n) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig_3n : ∑ i ∈ n.divisors, i < 3 * n := by omega
  have hR_mod3 : R % 3 = 0 := by
    have hsig3 : 3 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨768 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hn3 : 3 ∣ n := by dsimp [n]; exact ⟨385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩
    omega
  have hR_mod9 : R % 9 ≠ 0 := by
    have hsig9 : 9 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨256 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have h3not : ¬ 3 ∣ 385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp3_3 : ¬ 3 ∣ p3 := fun h => by
        rcases (Nat.dvd_prime hp3).mp h with h1 | h1 <;> omega
      have hp4_3 : ¬ 3 ∣ p4 := fun h => by
        rcases (Nat.dvd_prime hp4).mp h with h1 | h1 <;> omega
      have h3p : Nat.Prime 3 := by decide
      intro h
      rcases h3p.dvd_mul.mp h with h | h
      · rcases h3p.dvd_mul.mp h with h | h
        · rcases h3p.dvd_mul.mp h with h | h
          · rcases h3p.dvd_mul.mp h with h | h
            · revert h; decide
            · exact absurd (h3p.dvd_of_dvd_pow h) (by decide)
          · exact absurd (h3p.dvd_of_dvd_pow h) (by rcases hq with rfl | rfl | rfl <;> decide)
        · exact hp3_3 (h3p.dvd_of_dvd_pow h)
      · exact hp4_3 (h3p.dvd_of_dvd_pow h)
    have hn9 : ¬ 9 ∣ 2 * n := by
      intro h9
      have h1 : 3 * 3 ∣ 3 * (2 * (385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
        have heq : 2 * n = 3 * (2 * (385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
          dsimp [n]; ring
        rwa [← heq]
      have h2 := (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp h1
      have h3p : Nat.Prime 3 := by decide
      rcases h3p.dvd_mul.mp h2 with h | h
      · revert h; decide
      · exact h3not h
    intro hR9
    have h9dvdR : 9 ∣ R := Nat.dvd_of_mod_eq_zero hR9
    have h9dvd2n : 9 ∣ 2 * n := by
      have heq : 2 * n = (∑ i ∈ n.divisors, i) - R := by omega
      rw [heq]
      exact Nat.dvd_sub hsig9 h9dvdR
    exact hn9 h9dvd2n
  apply not_weird_of_subsetSum_excess n hn_pos hweird hsig_3n
  set A : ℕ := 1155 * 1201 ^ e1 * q ^ e2
  have hA_pos : 0 < A := by positivity
  have hA_sub : (1155 * 1201 * q).divisors ⊆ A.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    refine ⟨dvd_trans hz.1 ?_, by omega⟩
    dsimp [A]
    have h1 : 1201 ∣ 1201 ^ e1 := dvd_pow_self 1201 (by omega)
    have h2 : q ∣ q ^ e2 := dvd_pow_self q (by omega)
    have := mul_dvd_mul (mul_dvd_mul_left 1155 h1) h2
    simpa [mul_assoc] using this
  have hAn_sub : A.divisors ⊆ n.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    exact ⟨dvd_trans hz.1 ⟨p3 ^ e3 * p4 ^ e4, by dsimp [n, A]; ring⟩, by omega⟩
  have hR_even : R % 2 = 0 := by
    have hsig2 : 2 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨1152 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    omega
  by_cases hR_small : R < 4800
  · exact isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans (hA_sub.trans hAn_sub))
      (S_abc_small_mod3 q hq R hR_small hR_mod3 hR_mod9 hR_even)
  · have hA_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b' := by
      intro b hb
      rcases S_abc_gap5 q hq b hb with ⟨b', h1, h2, h3⟩
      exact ⟨b', h1, h2, isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) h3⟩
    have hp3_ndvd : ¬ p3 ∣ A := by
      intro hd
      have h1 : p3 ∣ Nat.gcd A (p3 ^ e3) := Nat.dvd_gcd hd (dvd_pow_self p3 (by omega))
      rw [hcop3.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hp4_ndvd : ¬ p4 ∣ A * p3 ^ e3 := by
      intro hd
      have h1 : p4 ∣ Nat.gcd (A * p3 ^ e3) (p4 ^ e4) := Nat.dvd_gcd hd (dvd_pow_self p4 (by omega))
      rw [hcop4.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hAp3_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p3 ^ e3).divisors b' := by
      intro b hb
      rcases hA_gap b hb with ⟨b', h1, h2, h3⟩
      refine ⟨b', h1, h2, isSubsetSum_mono ?_ h3⟩
      intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp3.ne_zero)⟩
    have hn_eq : n = A * p3 ^ e3 * p4 ^ e4 := rfl
    have hp3_pow1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
    rw [hn_eq]
    have hcases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 1700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_covers q hq
      have h1 := prop_prime_pow A p3 e3 1700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 1700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 1700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 1700000000 ≤ 1700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (1700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 1700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 1700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 1700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 1700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (1700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e1 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e2 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
lemma solve_closes_1201 (q next : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) (hnext : next = q + 2) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(q,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, hx6e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5, x6] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
      1155 * 1201 ^ x5.2 * q ^ x6.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact main_core q next hq hnext x5.2 x6.2 y1.1 y1.2 y2.1 y2.2
    hx5e hx6e hy1e hy2e hy1p hy2p hy1c hy2c hbound hweird
end ProofErdos470
theorem Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_case1Proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1.H1 :=
  ProofErdos470.solve_closes_1201 1291 1293 (Or.inl rfl) rfl
end OMACombCase1
namespace OMACombCase2
namespace ProofErdos470
private def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x
private lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩
private lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩
private lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]
private lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]
private def D1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]
private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)
private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega
private lemma D1155_nodup : D1155.Nodup := by decide
private lemma D1155_subset_divisors : D1155.toFinset ⊆ (1155 : ℕ).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  simp only [D1155, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private def mask1155 : ℕ := subsetMask D1155
private def isSum1155 (x : ℕ) : Bool := mask1155.testBit x
private lemma isSum1155_sound (x : ℕ) (h : isSum1155 x = true) :
    isSubsetSum (1155 : ℕ).divisors x :=
  isSubsetSum_mono D1155_subset_divisors (subsetMask_sound D1155 D1155_nodup x h)
private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)
private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hxeq : x = lo := by omega
    rw [hxeq]; exact h
  | succ k ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)
private def inI (n : ℕ) : Bool :=
  n == 0 || n == 1 || (3 ≤ n && n ≤ 1146) || (1158 ≤ n && n ≤ 2301)
private lemma inI_ok : allPow2 (fun x => !inI x || isSum1155 x) 12 0 = true := by decide
private lemma inI_subsetSum (x : ℕ) (h : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    isSubsetSum (1155 : ℕ).divisors x := by
  have hall := allPow2_sound _ 12 0 inI_ok x (by omega) (by omega)
  have hin : inI x = true := by
    unfold inI
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp only [hin, Bool.not_true, Bool.false_or] at hall
  exact isSum1155_sound x hall
private def S_abc_set (q : ℕ) : Finset ℕ :=
  (1155 : ℕ).divisors ∪
    ((1155 : ℕ).divisors.image (1201 * ·)) ∪
    ((1155 : ℕ).divisors.image (q * ·))
private lemma S_abc_subset_divisors (q : ℕ) (hq : 0 < q) :
    S_abc_set q ⊆ (1155 * 1201 * q).divisors := by
  intro d hd
  simp only [S_abc_set, Finset.mem_union, Finset.mem_image, Nat.mem_divisors] at hd ⊢
  refine ⟨?_, by positivity⟩
  rcases hd with (⟨hd1, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩) | ⟨a, ⟨ha, _⟩, rfl⟩
  · exact dvd_trans hd1 ⟨1201 * q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left 1201 ha) ⟨q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left q ha) ⟨1201, by ring⟩
private lemma S_abc_mem (q : ℕ) (hqprime : q.Prime) (hqgt : 1201 < q)
    {a b c : ℕ}
    (ha : isSubsetSum (1155 : ℕ).divisors a)
    (hb : isSubsetSum (1155 : ℕ).divisors b)
    (hc : isSubsetSum (1155 : ℕ).divisors c) :
    isSubsetSum (S_abc_set q) (a + 1201 * b + q * c) := by
  have hdisj1 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1201 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hdvd : 1201 ∣ 1155 := dvd_trans (dvd_mul_right 1201 y) (Nat.mem_divisors.mp hx1).1
    revert hdvd; decide
  have hdisj2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1201 * ·))
      ((1155 : ℕ).divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hq_dvd : q ∣ q * y := dvd_mul_right q y
    simp only [Finset.mem_union, Finset.mem_image] at hx1
    rcases hx1 with hx1 | ⟨z, hz, hzeq⟩
    · have hle : q * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
      nlinarith
    · have hq_dvd2 : q ∣ 1201 * z := hzeq ▸ hq_dvd
      rcases hqprime.dvd_mul.mp hq_dvd2 with hq1201 | hqz
      · have := Nat.le_of_dvd (by decide) hq1201; omega
      · have hle : q ≤ 1155 := le_trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hz).1 (by decide)) hqz)
          (Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz).1)
        omega
  exact isSubsetSum_add_disj hdisj2
    (isSubsetSum_add_disj hdisj1 ha (isSubsetSum_image_mul (by decide) hb))
    (isSubsetSum_image_mul (by omega) hc)
private lemma prime_1291 : Nat.Prime 1291 := by norm_num
private lemma prime_1297 : Nat.Prime 1297 := by norm_num
private lemma prime_1367 : Nat.Prime 1367 := by norm_num
private lemma S_abc_step (q Δ : ℕ) (hqprime : q.Prime) (hqeq : q = 1201 + Δ)
    (hΔ1 : 80 ≤ Δ) (hΔ2 : Δ ≤ 250) (c0 y : ℕ) (hc0 : c0 = 0 ∨ c0 = 900 ∨ c0 = 1700)
    (hy1 : 4800 ≤ y) (hy2 : y ≤ 1300000) :
    isSubsetSum (S_abc_set q) (y + q * c0) := by
  have hk_eq : y = 1158 + (y - 1158) % 1201 + 1201 * ((y - 1158) / 1201) := by omega
  set k : ℕ := (y - 1158) / 1201
  set r : ℕ := (y - 1158) % 1201
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 1145 := by omega
  have hr2 : r ≤ 1200 := by omega
  have choose_dc : ∃ dc, dc ≤ k ∧ Δ * dc ≤ 1158 + r ∧
      (1158 + r - Δ * dc = 0 ∨ 1158 + r - Δ * dc = 1 ∨
        (3 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 1146) ∨
        (1158 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 2301)) ∧
      (k - dc = 0 ∨ k - dc = 1 ∨ (3 ≤ k - dc ∧ k - dc ≤ 1146) ∨ (1158 ≤ k - dc ∧ k - dc ≤ 2301)) ∧
      (c0 + dc = 0 ∨ c0 + dc = 1 ∨ (3 ≤ c0 + dc ∧ c0 + dc ≤ 1146) ∨ (1158 ≤ c0 + dc ∧ c0 + dc ≤ 2301)) := by
    by_cases hr1143 : r ≤ 1143
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hk5 : k = 5
      · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
  rcases choose_dc with ⟨dc, hdc_k, hdc_r, ha, hb, hc⟩
  have hsum : (1158 + r - Δ * dc) + 1201 * (k - dc) + q * (c0 + dc) = y + q * c0 := by
    zify [hdc_k, hdc_r]
    have hqZ : (q : ℤ) = 1201 + (Δ : ℤ) := by exact_mod_cast hqeq
    have hyZ : (y : ℤ) = 1158 + (r : ℤ) + 1201 * (k : ℤ) := by exact_mod_cast hk_eq
    nlinarith
  rw [← hsum]
  exact S_abc_mem q hqprime (by omega) (inI_subsetSum _ ha) (inI_subsetSum _ hb) (inI_subsetSum _ hc)
private lemma S_abc_covers_range (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 3400000) :
    isSubsetSum (S_abc_set q) x := by
  have hqprime : q.Prime := by
    rcases hq with rfl | rfl | rfl
    · exact prime_1291
    · exact prime_1297
    · exact prime_1367
  by_cases hx13 : x ≤ 1300000
  · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 0 x (Or.inl rfl) hx1 hx13
    simpa using h
  · by_cases hx24 : x ≤ 2400000
    · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 900 (x - 900 * q) (Or.inr (Or.inl rfl))
        (by omega) (by omega)
      have heq : x - 900 * q + q * 900 = x := by omega
      rwa [heq] at h
    · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 1700 (x - 1700 * q) (Or.inr (Or.inr rfl))
        (by omega) (by omega)
      have heq : x - 1700 * q + q * 1700 = x := by omega
      rwa [heq] at h
private def isSmallSum (q x : ℕ) : Bool :=
  isSum1155 x ||
  (1201 ≤ x && isSum1155 (x - 1201)) ||
  (q ≤ x && isSum1155 (x - q)) ||
  (1201 + q ≤ x && isSum1155 (x - 1201 - q)) ||
  (3 * 1201 ≤ x && isSum1155 (x - 3 * 1201)) ||
  (3 * q ≤ x && isSum1155 (x - 3 * q))
private lemma isSmallSum_sound (q : ℕ) (hqprime : q.Prime) (hqgt : 1201 < q)
    (x : ℕ) (h : isSmallSum q x = true) : isSubsetSum (S_abc_set q) x := by
  unfold isSmallSum at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 := isSubsetSum_zero (1155 : ℕ).divisors
  have h1 := inI_subsetSum 1 (Or.inr (Or.inl rfl))
  have h3s := inI_subsetSum 3 (Or.inr (Or.inr (Or.inl ⟨le_rfl, by decide⟩)))
  rcases h with ((((h | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound x h) h0 h0
    simpa using this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1201) h) h1 h0
    rwa [show x - 1201 + 1201 * 1 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - q) h) h0 h1
    rwa [show x - q + 1201 * 0 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1201 - q) h) h1 h1
    rwa [show x - 1201 - q + 1201 * 1 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * 1201) h) h3s h0
    rwa [show x - 3 * 1201 + 1201 * 3 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * q) h) h0 h3s
    rwa [show x - 3 * q + 1201 * 0 + q * 3 = x by omega] at this
private def gap5Pred (q x : ℕ) : Bool :=
  (x ≥ 4800) ||
  isSmallSum q x ||
  (1 ≤ x && isSmallSum q (x - 1)) ||
  (2 ≤ x && isSmallSum q (x - 2)) ||
  (3 ≤ x && isSmallSum q (x - 3)) ||
  (4 ≤ x && isSmallSum q (x - 4)) ||
  (5 ≤ x && isSmallSum q (x - 5))
private def mod3SmallPred (q x : ℕ) : Bool :=
  (x ≥ 4800) || !(x % 3 == 0 && x % 9 != 0 && x % 2 == 0) || isSmallSum q x
private lemma gap5_1291 : allPow2 (gap5Pred 1291) 13 0 = true := by decide
private lemma gap5_1297 : allPow2 (gap5Pred 1297) 13 0 = true := by decide
private lemma gap5_1367 : allPow2 (gap5Pred 1367) 13 0 = true := by decide
private lemma mod3Small_1291 : allPow2 (mod3SmallPred 1291) 13 0 = true := by decide
private lemma mod3Small_1297 : allPow2 (mod3SmallPred 1297) 13 0 = true := by decide
private lemma mod3Small_1367 : allPow2 (mod3SmallPred 1367) 13 0 = true := by decide
private lemma S_abc_small_mod3 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx : x < 4800) (h3 : x % 3 = 0) (h9 : x % 9 ≠ 0) (h2 : x % 2 = 0) :
    isSubsetSum (S_abc_set q) x := by
  have hall : mod3SmallPred q x = true := by
    rcases hq with rfl | rfl | rfl
    · exact allPow2_sound _ 13 0 mod3Small_1291 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1297 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1367 x (by omega) (by omega)
  unfold mod3SmallPred at hall
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_true_eq] at hall
  have hsm : isSmallSum q x = true := by
    rcases hall with (h | ((h | h) | h)) | h
    · omega
    · exact absurd h3 h
    · exact absurd h h9
    · exact absurd h2 h
    · exact h
  rcases hq with rfl | rfl | rfl
  · exact isSmallSum_sound 1291 prime_1291 (by decide) x hsm
  · exact isSmallSum_sound 1297 prime_1297 (by decide) x hsm
  · exact isSmallSum_sound 1367 prime_1367 (by decide) x hsm
private lemma S_abc_gap5 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx : x < 4800) :
    ∃ x', x' ≤ x ∧ x - x' ≤ 5 ∧ isSubsetSum (S_abc_set q) x' := by
  have hall : gap5Pred q x = true := by
    rcases hq with rfl | rfl | rfl
    · exact allPow2_sound _ 13 0 gap5_1291 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1297 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1367 x (by omega) (by omega)
  unfold gap5Pred at hall
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hsound : ∀ y, isSmallSum q y = true → isSubsetSum (S_abc_set q) y := by
    intro y hy
    rcases hq with rfl | rfl | rfl
    · exact isSmallSum_sound 1291 prime_1291 (by decide) y hy
    · exact isSmallSum_sound 1297 prime_1297 (by decide) y hy
    · exact isSmallSum_sound 1367 prime_1367 (by decide) y hy
  rcases hall with ((((((h | h) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩)
  · omega
  · exact ⟨x, le_rfl, by omega, hsound x h⟩
  · exact ⟨x - 1, by omega, by omega, hsound (x - 1) h⟩
  · exact ⟨x - 2, by omega, by omega, hsound (x - 2) h⟩
  · exact ⟨x - 3, by omega, by omega, hsound (x - 3) h⟩
  · exact ⟨x - 4, by omega, by omega, hsound (x - 4) h⟩
  · exact ⟨x - 5, by omega, by omega, hsound (x - 5) h⟩
private lemma S_base_covers (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 1700000000) :
    isSubsetSum (1155 * 1201 * q).divisors x := by
  have hdisj : Disjoint (S_abc_set q) ((1155 : ℕ).divisors.image ((1201 * q) * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz2
    rcases hz2 with ⟨y, hy, rfl⟩
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    have hbig : 1201 * q ≤ 1201 * q * y := Nat.le_mul_of_pos_right _ hy1
    simp only [S_abc_set, Finset.mem_union, Finset.mem_image] at hz1
    rcases hz1 with (hz1 | ⟨w, hw, hweq⟩) | ⟨w, hw, hweq⟩
    · have := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz1).1; omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1201 * q * y ≤ 1201 * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left 1201 hwle
      have h2 : 1201 * 1155 < 1201 * q := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      omega
    · have h1201_dvd : 1201 ∣ w := by
        have h2 : q * (1201 * y) = q * w := by linarith
        have h3 : 1201 * y = w := Nat.eq_of_mul_eq_mul_left (by omega) h2
        exact ⟨y, h3.symm⟩
      have hdvd : 1201 ∣ 1155 := dvd_trans h1201_dvd (Nat.mem_divisors.mp hw).1
      revert hdvd; decide
  have hsub : S_abc_set q ∪ (1155 : ℕ).divisors.image ((1201 * q) * ·) ⊆ (1155 * 1201 * q).divisors := by
    refine Finset.union_subset (S_abc_subset_divisors q (by omega)) ?_
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rw [Nat.mem_divisors] at hy ⊢
    refine ⟨?_, by rcases hq with rfl | rfl | rfl <;> decide⟩
    rcases hy.1 with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  by_cases hsmall : x ≤ 3400000
  · exact isSubsetSum_mono (S_abc_subset_divisors q (by omega))
      (S_abc_covers_range q hq x hx1 hsmall)
  · rcases hq with rfl | rfl | rfl
    · by_cases hd2 : (x - 4800) / (1201 * 1291) = 2
      · have hxeq : (x - 1201 * 1291) + (1201 * 1291) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1291 (Or.inl rfl) (x - 1201 * 1291) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1291)
        have hxeq : (x - (1201 * 1291) * d) + (1201 * 1291) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1291 (Or.inl rfl) (x - (1201 * 1291) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1297) = 2
      · have hxeq : (x - 1201 * 1297) + (1201 * 1297) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1297 (Or.inr (Or.inl rfl)) (x - 1201 * 1297) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1297)
        have hxeq : (x - (1201 * 1297) * d) + (1201 * 1297) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1297 (Or.inr (Or.inl rfl)) (x - (1201 * 1297) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1367) = 2
      · have hxeq : (x - 1201 * 1367) + (1201 * 1367) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1367 (Or.inr (Or.inr rfl)) (x - 1201 * 1367) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1367)
        have hxeq : (x - (1201 * 1367) * d) + (1201 * 1367) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1367 (Or.inr (Or.inr rfl)) (x - (1201 * 1367) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
private lemma isSubsetSum_add_one {S : Finset ℕ} {d U : ℕ} (hdnot : d ∉ S)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 4800) (hU : 4800 ≤ U) :
    ∀ x, 4800 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 4800 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega
private lemma S_base_ext_e1 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1201 ^ 2 * q).divisors x := by
  intro x hx1 hx2
  have hdnot1 : 1201 ^ 2 * 385 ∉ (1155 * 1201 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1201 ∣ 3 * q := by
      have h1 : 1201 * (1201 * 385) ∣ (3 * q) * (1201 * 385) := by
        have heq1 : 1201 ^ 2 * 385 = 1201 * (1201 * 385) := by ring
        have heq2 : 1155 * 1201 * q = (3 * q) * (1201 * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by decide : 1201 * 385 ≠ 0)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqdvd <;> decide
  have hdnot2 : 1201 ^ 2 * 1155 ∉ insert (1201 ^ 2 * 385) (1155 * 1201 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1201 ∣ q := by
      have h1 : 1201 * (1201 * 1155) ∣ q * (1201 * 1155) := by
        simpa [mul_comm, mul_left_comm, mul_assoc, sq] using hdvd
      exact (mul_dvd_mul_iff_right (by decide : 1201 * 1155 ≠ 0)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqdvd <;> decide
  have hcov1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq) (by decide) (by decide)
  have hcov2 := isSubsetSum_add_one hdnot2 hcov1 (by decide) (by decide)
  have hsub : insert (1201 ^ 2 * 1155) (insert (1201 ^ 2 * 385) (1155 * 1201 * q).divisors) ⊆
      (1155 * 1201 ^ 2 * q).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (hcov2 x hx1 (by omega))
private lemma S_base_ext_e2 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1201 * q ^ 2).divisors x := by
  intro x hx1 hx2
  have hdnot1 : q ^ 2 * 385 ∉ (1155 * 1201 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 3 * 1201 := by
      have h1 : q * (q * 385) ∣ (3 * 1201) * (q * 385) := by
        have heq1 : q ^ 2 * 385 = q * (q * 385) := by ring
        have heq2 : 1155 * 1201 * q = (3 * 1201) * (q * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqd <;> decide
  have hdnot2 : q ^ 2 * 1155 ∉ insert (q ^ 2 * 385) (1155 * 1201 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by rcases hq with rfl | rfl | rfl <;> decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 1201 := by
      have h1 : q * (q * 1155) ∣ 1201 * (q * 1155) := by
        have heq1 : q ^ 2 * 1155 = q * (q * 1155) := by ring
        have heq2 : 1155 * 1201 * q = 1201 * (q * 1155) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqd <;> decide
  have h1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq)
    (by rcases hq with rfl | rfl | rfl <;> decide) (by decide)
  have h2 := isSubsetSum_add_one hdnot2 h1
    (by rcases hq with rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl <;> omega)
  have hsub : insert (q ^ 2 * 1155) (insert (q ^ 2 * 385) (1155 * 1201 * q).divisors) ⊆
      (1155 * 1201 * q ^ 2).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * 1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (h2 x hx1 (by rcases hq with rfl | rfl | rfl <;> omega))
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 4800 ≤ U) (hstep : 6 * p ≤ U - 4800 + 1)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 4800 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    intro x hx1 hx2
    have hdisj : Disjoint A.divisors ((A * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : A.divisors ∪ (A * p ^ k).divisors.image (p * ·) ⊆ (A * p ^ (k + 1)).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        refine ⟨?_, Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        rcases hy.1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc A * p ^ (k + 1) = (A * p ^ k) * p := by ring
          _ = (y * c) * p := by rw [hc]
          _ = p * y * c := by ring
    by_cases hxU : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hx1 hxU)
    · have hp_pos : 0 < p := hp.pos
      set Uk : ℕ := U * p ^ k
      have hUk_ge : 4800 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 4800
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 4800) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 4800 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 4800) = p * b0 + (x - 4800) % p := (Nat.div_add_mod (x - 4800) p).symm
      have hmod : (x - 4800) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 4800 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 5 * p := by
          have := Nat.mul_le_mul_left p hbgap; linarith
        omega
      have hxeq : a + p * b = x := by omega
      rw [← hxeq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov a ha1 ha2) (isSubsetSum_image_mul hp_pos hb_sum))
private lemma sigma_prime_pow_bound (p e : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ e) < p * p ^ e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul, show p * p ^ (k + 1) = p ^ (k + 2) by ring]
      have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [hmul]
      change (p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i + (p ^ (k + 2) - p ^ (k + 1)) + 1 = p ^ (k + 2)
      omega
  have : p ^ (e + 1) = p * p ^ e := by ring
  omega
private lemma sigma_1155 : ArithmeticFunction.sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    show ArithmeticFunction.sigma 1 3 = 4 by decide,
    show ArithmeticFunction.sigma 1 5 = 6 by decide,
    show ArithmeticFunction.sigma 1 7 = 8 by decide,
    show ArithmeticFunction.sigma 1 11 = 12 by decide]
  rfl
private lemma properDivisors_sum_add (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have h1 : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (by omega)
  have hnot : n ∉ n.properDivisors := by rw [Nat.mem_properDivisors]; omega
  rw [← h1, Finset.sum_insert hnot, add_comm]
private lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := properDivisors_sum_add n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega
private lemma main_core (q next : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) (hnext : next = q + 2)
    (e1 e2 p3 e3 p4 e4 : ℕ)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hnext_le : next ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbound : 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hweird : (1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) : False := by
  set n : ℕ := 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4
  have h1201 : Nat.Prime 1201 := by norm_num
  have hqp : q.Prime := by
    rcases hq with rfl | rfl | rfl
    · exact prime_1291
    · exact prime_1297
    · exact prime_1367
  have hq_ge : 1291 ≤ q := by omega
  have hp3_ge : 1293 ≤ p3 := by omega
  have hp4_ge : 1295 ≤ p4 := by omega
  have hn_pos : 0 < n := by positivity
  have hcop1 : Nat.Coprime 1155 (1201 ^ e1) :=
    (h1201.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right e1
  have hcop2 : Nat.Coprime (1155 * 1201 ^ e1) (q ^ e2) := by
    refine Nat.Coprime.pow_right e2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (hqp.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl | rfl <;> decide)).symm
    · exact ((h1201.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl | rfl <;> decide)).pow_left e1)
  have hcop3 : Nat.Coprime (1155 * 1201 ^ e1 * q ^ e2) (p3 ^ e3) := by
    refine Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact (hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
  have hcop4 : Nat.Coprime (1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := by
    refine Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact (hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e3
  have hsig_eq : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 (1201 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
      ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4) := by
    have h1 : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1]
    dsimp [n]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop4,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
        sigma_1155]
  have hb1 := sigma_prime_pow_bound 1201 e1 h1201
  have hb2 := sigma_prime_pow_bound q e2 hqp
  have hb3 := sigma_prime_pow_bound p3 e3 hp3
  have hb4 := sigma_prime_pow_bound p4 e4 hp4
  have hsig_ub : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * (∑ i ∈ n.divisors, i) <
      2304 * 1201 * q * p3 * p4 * n := by
    rw [hsig_eq]
    have hmul : (1200 * ArithmeticFunction.sigma 1 (1201 ^ e1)) *
        ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
        ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
        ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4)) <
        (1201 * 1201 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      exact Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt hb1 hb2) hb3) hb4
    have hmul2 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 1155 * 2304)
    have hL : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) *
        (2304 * ArithmeticFunction.sigma 1 (1201 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
          ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4)) =
        1155 * 2304 * ((1200 * ArithmeticFunction.sigma 1 (1201 ^ e1)) *
          ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
          ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
          ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4))) := by ring
    have hR : 2304 * 1201 * q * p3 * p4 * n =
        1155 * 2304 * ((1201 * 1201 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) := by
      dsimp [n]; ring
    rw [hL, hR]; exact hmul2
  have h2n_lt : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have hdiv := properDivisors_sum_add n hn_pos
    omega
  have hden_pos : 0 < 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hp4_lt : p4 < 7300 := by
    have h1 : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
        2304 * 1201 * q * p3 * p4 * n :=
      lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
    have h2 : 2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) < 2304 * 1201 * q * p3 * p4 := by
      have h1' : (2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * n <
          (2304 * 1201 * q * p3 * p4) * n := by linarith
      exact Nat.lt_of_mul_lt_mul_right h1'
    have h4 : 2 * 1155 * 1200 * (q - 1) * (1292 * p3) * (p4 - 1) ≤
        1293 * (2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have : 1292 * p3 ≤ 1293 * (p3 - 1) := by omega
      have := Nat.mul_le_mul_left (2 * 1155 * 1200 * (q - 1) * (p4 - 1)) this
      linarith
    have h5 : 2 * 1155 * 1200 * (q - 1) * 1292 * (p4 - 1) * p3 <
        1293 * 2304 * 1201 * q * p4 * p3 := by
      have h2' := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 1293)
      linarith
    have h6 : 2 * 1155 * 1200 * (q - 1) * 1292 * (p4 - 1) < 1293 * 2304 * 1201 * q * p4 :=
      Nat.lt_of_mul_lt_mul_right h5
    rcases hq with rfl | rfl | rfl <;> omega
  have he12 : e1 + e2 ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ e1 + e2 := by omega
    have hpow : 1201 ^ 4 ≤ 1201 ^ e1 * q ^ e2 := by
      calc 1201 ^ 4 ≤ 1201 ^ (e1 + e2) := Nat.pow_le_pow_right (by decide) h4
        _ = 1201 ^ e1 * 1201 ^ e2 := pow_add 1201 e1 e2
        _ ≤ 1201 ^ e1 * q ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e2)
    have hp3p4 : 1293 * 1295 ≤ p3 ^ e3 * p4 ^ e4 := by
      have h1 : 1293 ≤ p3 ^ e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have h2 : 1295 ≤ p4 ^ e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      exact Nat.mul_le_mul h1 h2
    have hbig : 1155 * 1201 ^ 4 * (1293 * 1295) ≤ n := by
      dsimp [n]
      calc 1155 * 1201 ^ 4 * (1293 * 1295)
          ≤ 1155 * (1201 ^ e1 * q ^ e2) * (p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow) hp3p4
        _ = 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h10 : 10 ^ 21 < 1155 * 1201 ^ 4 * (1293 * 1295) := by decide
    omega
  set R : ℕ := (∑ i ∈ n.divisors, i) - 2 * n
  have hR_tight : 10000 * R < 14 * n := by
    have hp3' : 1292 * p3 ≤ 1293 * (p3 - 1) := by omega
    have hp4' : 1294 * p4 ≤ 1295 * (p4 - 1) := by omega
    have hprod : 1292 * 1294 * (p3 * p4) ≤ 1293 * 1295 * ((p3 - 1) * (p4 - 1)) := by
      have := Nat.mul_le_mul hp3' hp4'; linarith
    have hc : 10000 * (2304 * 1201 * q) * (1293 * 1295) ≤
        20014 * (1155 * 1200 * (q - 1)) * (1292 * 1294) := by
      rcases hq with rfl | rfl | rfl <;> decide
    have hcoeff : 10000 * (2304 * 1201 * q * p3 * p4) ≤
        20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have hmul : (10000 * (2304 * 1201 * q * p3 * p4)) * (1292 * 1294) ≤
          (20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1))) * (1292 * 1294) := by
        calc _ = (10000 * (2304 * 1201 * q)) * (1292 * 1294 * (p3 * p4)) := by ring
          _ ≤ (10000 * (2304 * 1201 * q)) * (1293 * 1295 * ((p3 - 1) * (p4 - 1))) :=
              Nat.mul_le_mul_left _ hprod
          _ = (10000 * (2304 * 1201 * q) * (1293 * 1295)) * ((p3 - 1) * (p4 - 1)) := by ring
          _ ≤ (20014 * (1155 * 1200 * (q - 1)) * (1292 * 1294)) * ((p3 - 1) * (p4 - 1)) :=
              Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)
    have hlt : (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i) <
        (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20014 * n) := by
      have h10000 := Nat.mul_lt_mul_of_pos_left hsig_ub (by decide : 0 < 10000)
      calc (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i)
          = 10000 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * ∑ i ∈ n.divisors, i) := by ring
        _ < 10000 * (2304 * 1201 * q * p3 * p4 * n) := h10000
        _ = (10000 * (2304 * 1201 * q * p3 * p4)) * n := by ring
        _ ≤ (20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1))) * n := Nat.mul_le_mul_right n hcoeff
        _ = (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20014 * n) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig_3n : ∑ i ∈ n.divisors, i < 3 * n := by omega
  have hR_mod3 : R % 3 = 0 := by
    have hsig3 : 3 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨768 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hn3 : 3 ∣ n := by dsimp [n]; exact ⟨385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩
    omega
  have hR_mod9 : R % 9 ≠ 0 := by
    have hsig9 : 9 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨256 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have h3not : ¬ 3 ∣ 385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp3_3 : ¬ 3 ∣ p3 := fun h => by
        rcases (Nat.dvd_prime hp3).mp h with h1 | h1 <;> omega
      have hp4_3 : ¬ 3 ∣ p4 := fun h => by
        rcases (Nat.dvd_prime hp4).mp h with h1 | h1 <;> omega
      have h3p : Nat.Prime 3 := by decide
      intro h
      rcases h3p.dvd_mul.mp h with h | h
      · rcases h3p.dvd_mul.mp h with h | h
        · rcases h3p.dvd_mul.mp h with h | h
          · rcases h3p.dvd_mul.mp h with h | h
            · revert h; decide
            · exact absurd (h3p.dvd_of_dvd_pow h) (by decide)
          · exact absurd (h3p.dvd_of_dvd_pow h) (by rcases hq with rfl | rfl | rfl <;> decide)
        · exact hp3_3 (h3p.dvd_of_dvd_pow h)
      · exact hp4_3 (h3p.dvd_of_dvd_pow h)
    have hn9 : ¬ 9 ∣ 2 * n := by
      intro h9
      have h1 : 3 * 3 ∣ 3 * (2 * (385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
        have heq : 2 * n = 3 * (2 * (385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
          dsimp [n]; ring
        rwa [← heq]
      have h2 := (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp h1
      have h3p : Nat.Prime 3 := by decide
      rcases h3p.dvd_mul.mp h2 with h | h
      · revert h; decide
      · exact h3not h
    intro hR9
    have h9dvdR : 9 ∣ R := Nat.dvd_of_mod_eq_zero hR9
    have h9dvd2n : 9 ∣ 2 * n := by
      have heq : 2 * n = (∑ i ∈ n.divisors, i) - R := by omega
      rw [heq]
      exact Nat.dvd_sub hsig9 h9dvdR
    exact hn9 h9dvd2n
  apply not_weird_of_subsetSum_excess n hn_pos hweird hsig_3n
  set A : ℕ := 1155 * 1201 ^ e1 * q ^ e2
  have hA_pos : 0 < A := by positivity
  have hA_sub : (1155 * 1201 * q).divisors ⊆ A.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    refine ⟨dvd_trans hz.1 ?_, by omega⟩
    dsimp [A]
    have h1 : 1201 ∣ 1201 ^ e1 := dvd_pow_self 1201 (by omega)
    have h2 : q ∣ q ^ e2 := dvd_pow_self q (by omega)
    have := mul_dvd_mul (mul_dvd_mul_left 1155 h1) h2
    simpa [mul_assoc] using this
  have hAn_sub : A.divisors ⊆ n.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    exact ⟨dvd_trans hz.1 ⟨p3 ^ e3 * p4 ^ e4, by dsimp [n, A]; ring⟩, by omega⟩
  have hR_even : R % 2 = 0 := by
    have hsig2 : 2 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨1152 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    omega
  by_cases hR_small : R < 4800
  · exact isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans (hA_sub.trans hAn_sub))
      (S_abc_small_mod3 q hq R hR_small hR_mod3 hR_mod9 hR_even)
  · have hA_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b' := by
      intro b hb
      rcases S_abc_gap5 q hq b hb with ⟨b', h1, h2, h3⟩
      exact ⟨b', h1, h2, isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) h3⟩
    have hp3_ndvd : ¬ p3 ∣ A := by
      intro hd
      have h1 : p3 ∣ Nat.gcd A (p3 ^ e3) := Nat.dvd_gcd hd (dvd_pow_self p3 (by omega))
      rw [hcop3.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hp4_ndvd : ¬ p4 ∣ A * p3 ^ e3 := by
      intro hd
      have h1 : p4 ∣ Nat.gcd (A * p3 ^ e3) (p4 ^ e4) := Nat.dvd_gcd hd (dvd_pow_self p4 (by omega))
      rw [hcop4.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hAp3_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p3 ^ e3).divisors b' := by
      intro b hb
      rcases hA_gap b hb with ⟨b', h1, h2, h3⟩
      refine ⟨b', h1, h2, isSubsetSum_mono ?_ h3⟩
      intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp3.ne_zero)⟩
    have hn_eq : n = A * p3 ^ e3 * p4 ^ e4 := rfl
    have hp3_pow1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
    rw [hn_eq]
    have hcases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 1700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_covers q hq
      have h1 := prop_prime_pow A p3 e3 1700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 1700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 1700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 1700000000 ≤ 1700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (1700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 1700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 1700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 1700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 1700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (1700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e1 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e2 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
lemma solve_closes_1201 (q next : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) (hnext : next = q + 2) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(q,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, hx6e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5, x6] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
      1155 * 1201 ^ x5.2 * q ^ x6.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact main_core q next hq hnext x5.2 x6.2 y1.1 y1.2 y2.1 y2.2
    hx5e hx6e hy1e hy2e hy1p hy2p hy1c hy2c hbound hweird
end ProofErdos470
theorem Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_case2Proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1.H2 :=
  ProofErdos470.solve_closes_1201 1297 1299 (Or.inr (Or.inl rfl)) rfl
end OMACombCase2
theorem sub_H2_55cc1f7a : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1.main OMACombCase1.Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_case1Proof OMACombCase2.Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_case2Proof
end
section
open Finset
private lemma seedHH3b : covers 1832431755 1832431755 1828725621 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ 1832431755 ∧ i < 3963) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches 1832431755 3963 t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (by decide : 1155 ∣ 1832431755), (hs i h).2.trans (by decide)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers 1832431755 3963 8429 1158 := by
    intro t ht
    by_cases e1155 : t ≤ 2301
    · apply patch {1155} (by decide)
      rw [show (∑ i ∈ ({1155} : Finset ℕ), i) = 1155 by decide]; omega
    by_cases e1321 : t ≤ 2467
    · apply patch {1321} (by decide)
      rw [show (∑ i ∈ ({1321} : Finset ℕ), i) = 1321 by decide]; omega
    by_cases e2356 : t ≤ 3502
    · apply patch {1155,1201} (by decide)
      rw [show (∑ i ∈ ({1155,1201} : Finset ℕ), i) = 2356 by decide]; omega
    by_cases e2522 : t ≤ 3668
    · apply patch {1201,1321} (by decide)
      rw [show (∑ i ∈ ({1201,1321} : Finset ℕ), i) = 2522 by decide]; omega
    by_cases e3603 : t ≤ 4749
    · apply patch {3603} (by decide)
      rw [show (∑ i ∈ ({3603} : Finset ℕ), i) = 3603 by decide]; omega
    by_cases e3677 : t ≤ 4823
    · apply patch {1155,1201,1321} (by decide)
      rw [show (∑ i ∈ ({1155,1201,1321} : Finset ℕ), i) = 3677 by decide]; omega
    by_cases e4804 : t ≤ 5950
    · apply patch {1201,3603} (by decide)
      rw [show (∑ i ∈ ({1201,3603} : Finset ℕ), i) = 4804 by decide]; omega
    by_cases e4924 : t ≤ 6070
    · apply patch {1321,3603} (by decide)
      rw [show (∑ i ∈ ({1321,3603} : Finset ℕ), i) = 4924 by decide]; omega
    by_cases e5959 : t ≤ 7105
    · apply patch {1155,1201,3603} (by decide)
      rw [show (∑ i ∈ ({1155,1201,3603} : Finset ℕ), i) = 5959 by decide]; omega
    by_cases e6125 : t ≤ 7271
    · apply patch {1201,1321,3603} (by decide)
      rw [show (∑ i ∈ ({1201,1321,3603} : Finset ℕ), i) = 6125 by decide]; omega
    apply patch {1155,1201,1321,3603} (by decide)
    rw [show (∑ i ∈ ({1155,1201,1321,3603} : Finset ℕ), i) = 7280 by decide]; omega
  have h20 : covers 1832431755 6005 12392 1158 := addCoin h19 (a := 3963) (by decide) (by decide) (by decide) (by decide)
  have h21 : covers 1832431755 6605 18397 1158 := addCoin h20 (a := 6005) (by decide) (by decide) (by decide) (by decide)
  have h22 : covers 1832431755 8407 25002 1158 := addCoin h21 (a := 6605) (by decide) (by decide) (by decide) (by decide)
  have h23 : covers 1832431755 9247 33409 1158 := addCoin h22 (a := 8407) (by decide) (by decide) (by decide) (by decide)
  have h24 : covers 1832431755 13211 42656 1158 := addCoin h23 (a := 9247) (by decide) (by decide) (by decide) (by decide)
  have h25 : covers 1832431755 14531 55867 1158 := addCoin h24 (a := 13211) (by decide) (by decide) (by decide) (by decide)
  have h26 : covers 1832431755 18015 70398 1158 := addCoin h25 (a := 14531) (by decide) (by decide) (by decide) (by decide)
  have h27 : covers 1832431755 19815 88413 1158 := addCoin h26 (a := 18015) (by decide) (by decide) (by decide) (by decide)
  have h28 : covers 1832431755 25221 108228 1158 := addCoin h27 (a := 19815) (by decide) (by decide) (by decide) (by decide)
  have h29 : covers 1832431755 27741 133449 1158 := addCoin h28 (a := 25221) (by decide) (by decide) (by decide) (by decide)
  have h30 : covers 1832431755 39633 161190 1158 := addCoin h29 (a := 27741) (by decide) (by decide) (by decide) (by decide)
  have h31 : covers 1832431755 42035 200823 1158 := addCoin h30 (a := 39633) (by decide) (by decide) (by decide) (by decide)
  have h32 : covers 1832431755 43593 242858 1158 := addCoin h31 (a := 42035) (by decide) (by decide) (by decide) (by decide)
  have h33 : covers 1832431755 46235 286451 1158 := addCoin h32 (a := 43593) (by decide) (by decide) (by decide) (by decide)
  have h34 : covers 1832431755 66055 332686 1158 := addCoin h33 (a := 46235) (by decide) (by decide) (by decide) (by decide)
  have h35 : covers 1832431755 72655 398741 1158 := addCoin h34 (a := 66055) (by decide) (by decide) (by decide) (by decide)
  have h36 : covers 1832431755 92477 471396 1158 := addCoin h35 (a := 72655) (by decide) (by decide) (by decide) (by decide)
  have h37 : covers 1832431755 101717 563873 1158 := addCoin h36 (a := 92477) (by decide) (by decide) (by decide) (by decide)
  have h38 : covers 1832431755 126105 665590 1158 := addCoin h37 (a := 101717) (by decide) (by decide) (by decide) (by decide)
  have h39 : covers 1832431755 138705 791695 1158 := addCoin h38 (a := 126105) (by decide) (by decide) (by decide) (by decide)
  have h40 : covers 1832431755 198165 930400 1158 := addCoin h39 (a := 138705) (by decide) (by decide) (by decide) (by decide)
  have h41 : covers 1832431755 217965 1128565 1158 := addCoin h40 (a := 198165) (by decide) (by decide) (by decide) (by decide)
  have h42 : covers 1832431755 277431 1346530 1158 := addCoin h41 (a := 217965) (by decide) (by decide) (by decide) (by decide)
  have h43 : covers 1832431755 305151 1623961 1158 := addCoin h42 (a := 277431) (by decide) (by decide) (by decide) (by decide)
  have h44 : covers 1832431755 462385 1929112 1158 := addCoin h43 (a := 305151) (by decide) (by decide) (by decide) (by decide)
  have h45 : covers 1832431755 508585 2391497 1158 := addCoin h44 (a := 462385) (by decide) (by decide) (by decide) (by decide)
  have h46 : covers 1832431755 1387155 2900082 1158 := addCoin h45 (a := 508585) (by decide) (by decide) (by decide) (by decide)
  have h47 : covers 1832431755 1525755 4287237 1158 := addCoin h46 (a := 1387155) (by decide) (by decide) (by decide) (by decide)
  have h48 : covers 1832431755 1586521 5812992 1158 := addCoin h47 (a := 1525755) (by decide) (by decide) (by decide) (by decide)
  have h49 : covers 1832431755 4759563 7399513 1158 := addCoin h48 (a := 1586521) (by decide) (by decide) (by decide) (by decide)
  have h50 : covers 1832431755 7932605 12159076 1158 := addCoin h49 (a := 4759563) (by decide) (by decide) (by decide) (by decide)
  have h51 : covers 1832431755 11105647 20091681 1158 := addCoin h50 (a := 7932605) (by decide) (by decide) (by decide) (by decide)
  have h52 : covers 1832431755 17451731 31197328 1158 := addCoin h51 (a := 11105647) (by decide) (by decide) (by decide) (by decide)
  have h53 : covers 1832431755 23797815 48649059 1158 := addCoin h52 (a := 17451731) (by decide) (by decide) (by decide) (by decide)
  have h54 : covers 1832431755 33316941 72446874 1158 := addCoin h53 (a := 23797815) (by decide) (by decide) (by decide) (by decide)
  have h55 : covers 1832431755 52355193 105763815 1158 := addCoin h54 (a := 33316941) (by decide) (by decide) (by decide) (by decide)
  have h56 : covers 1832431755 55528235 158119008 1158 := addCoin h55 (a := 52355193) (by decide) (by decide) (by decide) (by decide)
  have h57 : covers 1832431755 87258655 213647243 1158 := addCoin h56 (a := 55528235) (by decide) (by decide) (by decide) (by decide)
  have h58 : covers 1832431755 122162117 300905898 1158 := addCoin h57 (a := 87258655) (by decide) (by decide) (by decide) (by decide)
  have h59 : covers 1832431755 166584705 423068015 1158 := addCoin h58 (a := 122162117) (by decide) (by decide) (by decide) (by decide)
  have h60 : covers 1832431755 261775965 589652720 1158 := addCoin h59 (a := 166584705) (by decide) (by decide) (by decide) (by decide)
  have h61 : covers 1832431755 366486351 851428685 1158 := addCoin h60 (a := 261775965) (by decide) (by decide) (by decide) (by decide)
  have h62 : covers 1832431755 610810585 1217915036 1158 := addCoin h61 (a := 366486351) (by decide) (by decide) (by decide) (by decide)
  have h63 : covers 1832431755 1832431755 1828725621 1158 := addCoin h62 (a := 610810585) (by decide) (by decide) (by decide) (by decide)
  exact h63
set_option maxHeartbeats 1800000 in
theorem sub_H3_55cc1f7a : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1.H3 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨v5, e5⟩, _, ⟨_, rfl, h5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p, c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q, d⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, hpr, _, hc, hq, _, hqr, _, hd, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw hf
  have ne : n = 1155 * 1201^e4 * 1321^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1201^e4 * (1321^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox (r := 1321) (by norm_num) hpr hqr (by decide) hp hq h4 h5 hc hd seedHH3b (by decide) hn hw hf
end
section
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1327,1,false)] 1329 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1361,1,false)] 1363 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1367,1,false)] 1369 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1435 3 (10^21)) →
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1323 3 (10^21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1327,1,false)] 1329 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1361,1,false)] 1363 2 (10^21)
def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1367,1,false)] 1369 2 (10^21)
def H4 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1435 3 (10^21)
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1.H4 := by
  intro connective h1 h2 h3
  rcases h1 with ⟨h1part1, h1part2⟩
  exact connective ⟨h1part1, h1part2, h2, h3⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1
end
section
namespace ProofErdos470
private def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x
private lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩
private lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩
private lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]
private lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]
private def D1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]
private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)
private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega
private lemma D1155_nodup : D1155.Nodup := by decide
private lemma D1155_subset_divisors : D1155.toFinset ⊆ (1155 : ℕ).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  simp only [D1155, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private def mask1155 : ℕ := subsetMask D1155
private def isSum1155 (x : ℕ) : Bool := mask1155.testBit x
private lemma isSum1155_sound (x : ℕ) (h : isSum1155 x = true) :
    isSubsetSum (1155 : ℕ).divisors x :=
  isSubsetSum_mono D1155_subset_divisors (subsetMask_sound D1155 D1155_nodup x h)
private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)
private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hxeq : x = lo := by omega
    rw [hxeq]; exact h
  | succ k ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)
private def inI (n : ℕ) : Bool :=
  n == 0 || n == 1 || (3 ≤ n && n ≤ 1146) || (1158 ≤ n && n ≤ 2301)
private lemma inI_ok : allPow2 (fun x => !inI x || isSum1155 x) 12 0 = true := by decide
private lemma inI_subsetSum (x : ℕ) (h : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    isSubsetSum (1155 : ℕ).divisors x := by
  have hall := allPow2_sound _ 12 0 inI_ok x (by omega) (by omega)
  have hin : inI x = true := by
    unfold inI
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp only [hin, Bool.not_true, Bool.false_or] at hall
  exact isSum1155_sound x hall
private def S_abc_set (q : ℕ) : Finset ℕ :=
  (1155 : ℕ).divisors ∪
    ((1155 : ℕ).divisors.image (1201 * ·)) ∪
    ((1155 : ℕ).divisors.image (q * ·))
private lemma S_abc_subset_divisors (q : ℕ) (hq : 0 < q) :
    S_abc_set q ⊆ (1155 * 1201 * q).divisors := by
  intro d hd
  simp only [S_abc_set, Finset.mem_union, Finset.mem_image, Nat.mem_divisors] at hd ⊢
  refine ⟨?_, by positivity⟩
  rcases hd with (⟨hd1, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩) | ⟨a, ⟨ha, _⟩, rfl⟩
  · exact dvd_trans hd1 ⟨1201 * q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left 1201 ha) ⟨q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left q ha) ⟨1201, by ring⟩
private lemma S_abc_mem (q : ℕ) (hqprime : q.Prime) (hqgt : 1201 < q)
    {a b c : ℕ}
    (ha : isSubsetSum (1155 : ℕ).divisors a)
    (hb : isSubsetSum (1155 : ℕ).divisors b)
    (hc : isSubsetSum (1155 : ℕ).divisors c) :
    isSubsetSum (S_abc_set q) (a + 1201 * b + q * c) := by
  have hdisj1 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1201 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hdvd : 1201 ∣ 1155 := dvd_trans (dvd_mul_right 1201 y) (Nat.mem_divisors.mp hx1).1
    revert hdvd; decide
  have hdisj2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1201 * ·))
      ((1155 : ℕ).divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hq_dvd : q ∣ q * y := dvd_mul_right q y
    simp only [Finset.mem_union, Finset.mem_image] at hx1
    rcases hx1 with hx1 | ⟨z, hz, hzeq⟩
    · have hle : q * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
      nlinarith
    · have hq_dvd2 : q ∣ 1201 * z := hzeq ▸ hq_dvd
      rcases hqprime.dvd_mul.mp hq_dvd2 with hq1201 | hqz
      · have := Nat.le_of_dvd (by decide) hq1201; omega
      · have hle : q ≤ 1155 := le_trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hz).1 (by decide)) hqz)
          (Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz).1)
        omega
  exact isSubsetSum_add_disj hdisj2
    (isSubsetSum_add_disj hdisj1 ha (isSubsetSum_image_mul (by decide) hb))
    (isSubsetSum_image_mul (by omega) hc)
private lemma prime_1373 : Nat.Prime 1373 := by norm_num
private lemma prime_1381 : Nat.Prime 1381 := by norm_num
private lemma prime_1399 : Nat.Prime 1399 := by norm_num
private lemma prime_1409 : Nat.Prime 1409 := by norm_num
private lemma prime_1423 : Nat.Prime 1423 := by norm_num
private lemma prime_1427 : Nat.Prime 1427 := by norm_num
private lemma prime_1429 : Nat.Prime 1429 := by norm_num
private lemma prime_1433 : Nat.Prime 1433 := by norm_num
private lemma S_abc_step (q Δ : ℕ) (hqprime : q.Prime) (hqeq : q = 1201 + Δ)
    (hΔ1 : 80 ≤ Δ) (hΔ2 : Δ ≤ 250) (c0 y : ℕ) (hc0 : c0 = 0 ∨ c0 = 900 ∨ c0 = 1650)
    (hy1 : 4800 ≤ y) (hy2 : y ≤ 1300000) :
    isSubsetSum (S_abc_set q) (y + q * c0) := by
  have hk_eq : y = 1158 + (y - 1158) % 1201 + 1201 * ((y - 1158) / 1201) := by omega
  set k : ℕ := (y - 1158) / 1201
  set r : ℕ := (y - 1158) % 1201
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 1145 := by omega
  have hr2 : r ≤ 1200 := by omega
  have choose_dc : ∃ dc, dc ≤ k ∧ Δ * dc ≤ 1158 + r ∧
      (1158 + r - Δ * dc = 0 ∨ 1158 + r - Δ * dc = 1 ∨
        (3 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 1146) ∨
        (1158 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 2301)) ∧
      (k - dc = 0 ∨ k - dc = 1 ∨ (3 ≤ k - dc ∧ k - dc ≤ 1146) ∨ (1158 ≤ k - dc ∧ k - dc ≤ 2301)) ∧
      (c0 + dc = 0 ∨ c0 + dc = 1 ∨ (3 ≤ c0 + dc ∧ c0 + dc ≤ 1146) ∨ (1158 ≤ c0 + dc ∧ c0 + dc ≤ 2301)) := by
    by_cases hr1143 : r ≤ 1143
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hk5 : k = 5
      · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
  rcases choose_dc with ⟨dc, hdc_k, hdc_r, ha, hb, hc⟩
  have hsum : (1158 + r - Δ * dc) + 1201 * (k - dc) + q * (c0 + dc) = y + q * c0 := by
    zify [hdc_k, hdc_r]
    have hqZ : (q : ℤ) = 1201 + (Δ : ℤ) := by exact_mod_cast hqeq
    have hyZ : (y : ℤ) = 1158 + (r : ℤ) + 1201 * (k : ℤ) := by exact_mod_cast hk_eq
    nlinarith
  rw [← hsum]
  exact S_abc_mem q hqprime (by omega) (inI_subsetSum _ ha) (inI_subsetSum _ hb) (inI_subsetSum _ hc)
private lemma S_abc_covers_range (q : ℕ) (hq : q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 3500000) :
    isSubsetSum (S_abc_set q) x := by
  have hqprime : q.Prime := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_1373
    · exact prime_1381
    · exact prime_1399
    · exact prime_1409
    · exact prime_1423
    · exact prime_1427
    · exact prime_1429
    · exact prime_1433
  by_cases hx13 : x ≤ 1300000
  · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 0 x (Or.inl rfl) hx1 hx13
    simpa using h
  · by_cases hx24 : x ≤ 2400000
    · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 900 (x - 900 * q) (Or.inr (Or.inl rfl))
        (by omega) (by omega)
      have heq : x - 900 * q + q * 900 = x := by omega
      rwa [heq] at h
    · have h := S_abc_step q (q - 1201) hqprime (by omega) (by omega) (by omega) 1650 (x - 1650 * q) (Or.inr (Or.inr rfl))
        (by omega) (by omega)
      have heq : x - 1650 * q + q * 1650 = x := by omega
      rwa [heq] at h
private def isSmallSum (q x : ℕ) : Bool :=
  isSum1155 x ||
  (1201 ≤ x && isSum1155 (x - 1201)) ||
  (q ≤ x && isSum1155 (x - q)) ||
  (1201 + q ≤ x && isSum1155 (x - 1201 - q)) ||
  (3 * 1201 ≤ x && isSum1155 (x - 3 * 1201)) ||
  (3 * q ≤ x && isSum1155 (x - 3 * q))
private lemma isSmallSum_sound (q : ℕ) (hqprime : q.Prime) (hqgt : 1201 < q)
    (x : ℕ) (h : isSmallSum q x = true) : isSubsetSum (S_abc_set q) x := by
  unfold isSmallSum at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 := isSubsetSum_zero (1155 : ℕ).divisors
  have h1 := inI_subsetSum 1 (Or.inr (Or.inl rfl))
  have h3s := inI_subsetSum 3 (Or.inr (Or.inr (Or.inl ⟨le_rfl, by decide⟩)))
  rcases h with ((((h | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩) | ⟨hle, h⟩
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound x h) h0 h0
    simpa using this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1201) h) h1 h0
    rwa [show x - 1201 + 1201 * 1 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - q) h) h0 h1
    rwa [show x - q + 1201 * 0 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 1201 - q) h) h1 h1
    rwa [show x - 1201 - q + 1201 * 1 + q * 1 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * 1201) h) h3s h0
    rwa [show x - 3 * 1201 + 1201 * 3 + q * 0 = x by omega] at this
  · have := S_abc_mem q hqprime hqgt (isSum1155_sound (x - 3 * q) h) h0 h3s
    rwa [show x - 3 * q + 1201 * 0 + q * 3 = x by omega] at this
private def gap5Pred (q x : ℕ) : Bool :=
  (x ≥ 4800) ||
  isSmallSum q x ||
  (1 ≤ x && isSmallSum q (x - 1)) ||
  (2 ≤ x && isSmallSum q (x - 2)) ||
  (3 ≤ x && isSmallSum q (x - 3)) ||
  (4 ≤ x && isSmallSum q (x - 4)) ||
  (5 ≤ x && isSmallSum q (x - 5))
private def mod3SmallPred (q x : ℕ) : Bool :=
  (x ≥ 4800) || !(x % 3 == 0 && x % 9 != 0 && x % 2 == 0) || isSmallSum q x
private lemma gap5_1373 : allPow2 (gap5Pred 1373) 13 0 = true := by decide
private lemma gap5_1381 : allPow2 (gap5Pred 1381) 13 0 = true := by decide
private lemma gap5_1399 : allPow2 (gap5Pred 1399) 13 0 = true := by decide
private lemma gap5_1409 : allPow2 (gap5Pred 1409) 13 0 = true := by decide
private lemma gap5_1423 : allPow2 (gap5Pred 1423) 13 0 = true := by decide
private lemma gap5_1427 : allPow2 (gap5Pred 1427) 13 0 = true := by decide
private lemma gap5_1429 : allPow2 (gap5Pred 1429) 13 0 = true := by decide
private lemma gap5_1433 : allPow2 (gap5Pred 1433) 13 0 = true := by decide
private lemma mod3Small_1373 : allPow2 (mod3SmallPred 1373) 13 0 = true := by decide
private lemma mod3Small_1381 : allPow2 (mod3SmallPred 1381) 13 0 = true := by decide
private lemma mod3Small_1399 : allPow2 (mod3SmallPred 1399) 13 0 = true := by decide
private lemma mod3Small_1409 : allPow2 (mod3SmallPred 1409) 13 0 = true := by decide
private lemma mod3Small_1423 : allPow2 (mod3SmallPred 1423) 13 0 = true := by decide
private lemma mod3Small_1427 : allPow2 (mod3SmallPred 1427) 13 0 = true := by decide
private lemma mod3Small_1429 : allPow2 (mod3SmallPred 1429) 13 0 = true := by decide
private lemma mod3Small_1433 : allPow2 (mod3SmallPred 1433) 13 0 = true := by decide
private lemma S_abc_small_mod3 (q : ℕ) (hq : q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433)
    (x : ℕ) (hx : x < 4800) (h3 : x % 3 = 0) (h9 : x % 9 ≠ 0) (h2 : x % 2 = 0) :
    isSubsetSum (S_abc_set q) x := by
  have hall : mod3SmallPred q x = true := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact allPow2_sound _ 13 0 mod3Small_1373 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1381 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1399 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1409 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1423 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1427 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1429 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1433 x (by omega) (by omega)
  unfold mod3SmallPred at hall
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_true_eq] at hall
  have hsm : isSmallSum q x = true := by
    rcases hall with (h | ((h | h) | h)) | h
    · omega
    · exact absurd h3 h
    · exact absurd h h9
    · exact absurd h2 h
    · exact h
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isSmallSum_sound 1373 prime_1373 (by decide) x hsm
  · exact isSmallSum_sound 1381 prime_1381 (by decide) x hsm
  · exact isSmallSum_sound 1399 prime_1399 (by decide) x hsm
  · exact isSmallSum_sound 1409 prime_1409 (by decide) x hsm
  · exact isSmallSum_sound 1423 prime_1423 (by decide) x hsm
  · exact isSmallSum_sound 1427 prime_1427 (by decide) x hsm
  · exact isSmallSum_sound 1429 prime_1429 (by decide) x hsm
  · exact isSmallSum_sound 1433 prime_1433 (by decide) x hsm
private lemma S_abc_gap5 (q : ℕ) (hq : q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433)
    (x : ℕ) (hx : x < 4800) :
    ∃ x', x' ≤ x ∧ x - x' ≤ 5 ∧ isSubsetSum (S_abc_set q) x' := by
  have hall : gap5Pred q x = true := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact allPow2_sound _ 13 0 gap5_1373 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1381 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1399 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1409 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1423 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1427 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1429 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1433 x (by omega) (by omega)
  unfold gap5Pred at hall
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hsound : ∀ y, isSmallSum q y = true → isSubsetSum (S_abc_set q) y := by
    intro y hy
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isSmallSum_sound 1373 prime_1373 (by decide) y hy
    · exact isSmallSum_sound 1381 prime_1381 (by decide) y hy
    · exact isSmallSum_sound 1399 prime_1399 (by decide) y hy
    · exact isSmallSum_sound 1409 prime_1409 (by decide) y hy
    · exact isSmallSum_sound 1423 prime_1423 (by decide) y hy
    · exact isSmallSum_sound 1427 prime_1427 (by decide) y hy
    · exact isSmallSum_sound 1429 prime_1429 (by decide) y hy
    · exact isSmallSum_sound 1433 prime_1433 (by decide) y hy
  rcases hall with ((((((h | h) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩)
  · omega
  · exact ⟨x, le_rfl, by omega, hsound x h⟩
  · exact ⟨x - 1, by omega, by omega, hsound (x - 1) h⟩
  · exact ⟨x - 2, by omega, by omega, hsound (x - 2) h⟩
  · exact ⟨x - 3, by omega, by omega, hsound (x - 3) h⟩
  · exact ⟨x - 4, by omega, by omega, hsound (x - 4) h⟩
  · exact ⟨x - 5, by omega, by omega, hsound (x - 5) h⟩
private lemma S_base_covers (q : ℕ) (hq : q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 1650000000) :
    isSubsetSum (1155 * 1201 * q).divisors x := by
  have hdisj : Disjoint (S_abc_set q) ((1155 : ℕ).divisors.image ((1201 * q) * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz2
    rcases hz2 with ⟨y, hy, rfl⟩
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    have hbig : 1201 * q ≤ 1201 * q * y := Nat.le_mul_of_pos_right _ hy1
    simp only [S_abc_set, Finset.mem_union, Finset.mem_image] at hz1
    rcases hz1 with (hz1 | ⟨w, hw, hweq⟩) | ⟨w, hw, hweq⟩
    · have := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz1).1; omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1201 * q * y ≤ 1201 * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left 1201 hwle
      have h2 : 1201 * 1155 < 1201 * q := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      omega
    · have h1201_dvd : 1201 ∣ w := by
        have h2 : q * (1201 * y) = q * w := by linarith
        have h3 : 1201 * y = w := Nat.eq_of_mul_eq_mul_left (by omega) h2
        exact ⟨y, h3.symm⟩
      have hdvd : 1201 ∣ 1155 := dvd_trans h1201_dvd (Nat.mem_divisors.mp hw).1
      revert hdvd; decide
  have hsub : S_abc_set q ∪ (1155 : ℕ).divisors.image ((1201 * q) * ·) ⊆ (1155 * 1201 * q).divisors := by
    refine Finset.union_subset (S_abc_subset_divisors q (by omega)) ?_
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rw [Nat.mem_divisors] at hy ⊢
    refine ⟨?_, by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
    rcases hy.1 with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  by_cases hsmall : x ≤ 3500000
  · exact isSubsetSum_mono (S_abc_subset_divisors q (by omega))
      (S_abc_covers_range q hq x hx1 hsmall)
  · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hd2 : (x - 4800) / (1201 * 1373) = 2
      · have hxeq : (x - 1201 * 1373) + (1201 * 1373) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1373 (Or.inl rfl) (x - 1201 * 1373) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1373)
        have hxeq : (x - (1201 * 1373) * d) + (1201 * 1373) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1373 (Or.inl rfl) (x - (1201 * 1373) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1381) = 2
      · have hxeq : (x - 1201 * 1381) + (1201 * 1381) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1381 (Or.inr (Or.inl rfl)) (x - 1201 * 1381) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1381)
        have hxeq : (x - (1201 * 1381) * d) + (1201 * 1381) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1381 (Or.inr (Or.inl rfl)) (x - (1201 * 1381) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1399) = 2
      · have hxeq : (x - 1201 * 1399) + (1201 * 1399) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1399 (Or.inr (Or.inr (Or.inl rfl))) (x - 1201 * 1399) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1399)
        have hxeq : (x - (1201 * 1399) * d) + (1201 * 1399) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1399 (Or.inr (Or.inr (Or.inl rfl))) (x - (1201 * 1399) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1409) = 2
      · have hxeq : (x - 1201 * 1409) + (1201 * 1409) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1409 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (x - 1201 * 1409) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1409)
        have hxeq : (x - (1201 * 1409) * d) + (1201 * 1409) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1409 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (x - (1201 * 1409) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1423) = 2
      · have hxeq : (x - 1201 * 1423) + (1201 * 1423) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1423 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (x - 1201 * 1423) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1423)
        have hxeq : (x - (1201 * 1423) * d) + (1201 * 1423) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1423 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (x - (1201 * 1423) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1427) = 2
      · have hxeq : (x - 1201 * 1427) + (1201 * 1427) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1427 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (x - 1201 * 1427) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1427)
        have hxeq : (x - (1201 * 1427) * d) + (1201 * 1427) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1427 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (x - (1201 * 1427) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1429) = 2
      · have hxeq : (x - 1201 * 1429) + (1201 * 1429) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1429 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (x - 1201 * 1429) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1429)
        have hxeq : (x - (1201 * 1429) * d) + (1201 * 1429) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1429 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (x - (1201 * 1429) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1433) = 2
      · have hxeq : (x - 1201 * 1433) + (1201 * 1433) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1433 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))) (x - 1201 * 1433) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1433)
        have hxeq : (x - (1201 * 1433) * d) + (1201 * 1433) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_range 1433 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))) (x - (1201 * 1433) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
private lemma isSubsetSum_add_one {S : Finset ℕ} {d U : ℕ} (hdnot : d ∉ S)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 4800) (hU : 4800 ≤ U) :
    ∀ x, 4800 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 4800 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega
private lemma S_base_ext_e1 (q : ℕ) (hq : q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1201 ^ 2 * q).divisors x := by
  intro x hx1 hx2
  have hdnot1 : 1201 ^ 2 * 385 ∉ (1155 * 1201 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1201 ∣ 3 * q := by
      have h1 : 1201 * (1201 * 385) ∣ (3 * q) * (1201 * 385) := by
        have heq1 : 1201 ^ 2 * 385 = 1201 * (1201 * 385) := by ring
        have heq2 : 1155 * 1201 * q = (3 * q) * (1201 * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by decide : 1201 * 385 ≠ 0)).mp h1
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hqdvd <;> decide
  have hdnot2 : 1201 ^ 2 * 1155 ∉ insert (1201 ^ 2 * 385) (1155 * 1201 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1201 ∣ q := by
      have h1 : 1201 * (1201 * 1155) ∣ q * (1201 * 1155) := by
        simpa [mul_comm, mul_left_comm, mul_assoc, sq] using hdvd
      exact (mul_dvd_mul_iff_right (by decide : 1201 * 1155 ≠ 0)).mp h1
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hqdvd <;> decide
  have hcov1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq) (by decide) (by decide)
  have hcov2 := isSubsetSum_add_one hdnot2 hcov1 (by decide) (by decide)
  have hsub : insert (1201 ^ 2 * 1155) (insert (1201 ^ 2 * 385) (1155 * 1201 * q).divisors) ⊆
      (1155 * 1201 ^ 2 * q).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨q, by ring⟩, by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * q, by ring⟩, by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨1201, by ring⟩, by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (hcov2 x hx1 (by omega))
private lemma S_base_ext_e2 (q : ℕ) (hq : q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1201 * q ^ 2).divisors x := by
  intro x hx1 hx2
  have hdnot1 : q ^ 2 * 385 ∉ (1155 * 1201 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 3 * 1201 := by
      have h1 : q * (q * 385) ∣ (3 * 1201) * (q * 385) := by
        have heq1 : q ^ 2 * 385 = q * (q * 385) := by ring
        have heq2 : 1155 * 1201 * q = (3 * 1201) * (q * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hqd <;> decide
  have hdnot2 : q ^ 2 * 1155 ∉ insert (q ^ 2 * 385) (1155 * 1201 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 1201 := by
      have h1 : q * (q * 1155) ∣ 1201 * (q * 1155) := by
        have heq1 : q ^ 2 * 1155 = q * (q * 1155) := by ring
        have heq2 : 1155 * 1201 * q = 1201 * (q * 1155) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hqd <;> decide
  have h1 := isSubsetSum_add_one hdnot1 (S_base_covers q hq)
    (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have h2 := isSubsetSum_add_one hdnot2 h1
    (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hsub : insert (q ^ 2 * 1155) (insert (q ^ 2 * 385) (1155 * 1201 * q).divisors) ⊆
      (1155 * 1201 * q ^ 2).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨1201, by ring⟩, by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * 1201, by ring⟩, by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨q, by ring⟩, by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (h2 x hx1 (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 4800 ≤ U) (hstep : 6 * p ≤ U - 4800 + 1)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 4800 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    intro x hx1 hx2
    have hdisj : Disjoint A.divisors ((A * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : A.divisors ∪ (A * p ^ k).divisors.image (p * ·) ⊆ (A * p ^ (k + 1)).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        refine ⟨?_, Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        rcases hy.1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc A * p ^ (k + 1) = (A * p ^ k) * p := by ring
          _ = (y * c) * p := by rw [hc]
          _ = p * y * c := by ring
    by_cases hxU : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hx1 hxU)
    · have hp_pos : 0 < p := hp.pos
      set Uk : ℕ := U * p ^ k
      have hUk_ge : 4800 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 4800
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 4800) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 4800 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 4800) = p * b0 + (x - 4800) % p := (Nat.div_add_mod (x - 4800) p).symm
      have hmod : (x - 4800) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 4800 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 5 * p := by
          have := Nat.mul_le_mul_left p hbgap; linarith
        omega
      have hxeq : a + p * b = x := by omega
      rw [← hxeq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov a ha1 ha2) (isSubsetSum_image_mul hp_pos hb_sum))
private lemma sigma_prime_pow_bound (p e : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ e) < p * p ^ e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul, show p * p ^ (k + 1) = p ^ (k + 2) by ring]
      have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [hmul]
      change (p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i + (p ^ (k + 2) - p ^ (k + 1)) + 1 = p ^ (k + 2)
      omega
  have : p ^ (e + 1) = p * p ^ e := by ring
  omega
private lemma sigma_1155 : ArithmeticFunction.sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    show ArithmeticFunction.sigma 1 3 = 4 by decide,
    show ArithmeticFunction.sigma 1 5 = 6 by decide,
    show ArithmeticFunction.sigma 1 7 = 8 by decide,
    show ArithmeticFunction.sigma 1 11 = 12 by decide]
  rfl
private lemma properDivisors_sum_add (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have h1 : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (by omega)
  have hnot : n ∉ n.properDivisors := by rw [Nat.mem_properDivisors]; omega
  rw [← h1, Finset.sum_insert hnot, add_comm]
private lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := properDivisors_sum_add n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega
private lemma main_core (q next : ℕ) (hq : q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433) (hnext : next = q + 2)
    (e1 e2 p3 e3 p4 e4 : ℕ)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hnext_le : next ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbound : 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hweird : (1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) : False := by
  set n : ℕ := 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4
  have h1201 : Nat.Prime 1201 := by norm_num
  have hqp : q.Prime := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_1373
    · exact prime_1381
    · exact prime_1399
    · exact prime_1409
    · exact prime_1423
    · exact prime_1427
    · exact prime_1429
    · exact prime_1433
  have hq_ge : 1373 ≤ q := by omega
  have hp3_ge : 1375 ≤ p3 := by omega
  have hp4_ge : 1377 ≤ p4 := by omega
  have hn_pos : 0 < n := by positivity
  have hcop1 : Nat.Coprime 1155 (1201 ^ e1) :=
    (h1201.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right e1
  have hcop2 : Nat.Coprime (1155 * 1201 ^ e1) (q ^ e2) := by
    refine Nat.Coprime.pow_right e2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (hqp.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).symm
    · exact ((h1201.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).pow_left e1)
  have hcop3 : Nat.Coprime (1155 * 1201 ^ e1 * q ^ e2) (p3 ^ e3) := by
    refine Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact (hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
  have hcop4 : Nat.Coprime (1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := by
    refine Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact (hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e3
  have hsig_eq : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 (1201 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
      ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4) := by
    have h1 : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1]
    dsimp [n]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop4,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
        sigma_1155]
  have hb1 := sigma_prime_pow_bound 1201 e1 h1201
  have hb2 := sigma_prime_pow_bound q e2 hqp
  have hb3 := sigma_prime_pow_bound p3 e3 hp3
  have hb4 := sigma_prime_pow_bound p4 e4 hp4
  have hsig_ub : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * (∑ i ∈ n.divisors, i) <
      2304 * 1201 * q * p3 * p4 * n := by
    rw [hsig_eq]
    have hmul : (1200 * ArithmeticFunction.sigma 1 (1201 ^ e1)) *
        ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
        ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
        ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4)) <
        (1201 * 1201 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      exact Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt hb1 hb2) hb3) hb4
    have hmul2 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 1155 * 2304)
    have hL : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) *
        (2304 * ArithmeticFunction.sigma 1 (1201 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
          ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4)) =
        1155 * 2304 * ((1200 * ArithmeticFunction.sigma 1 (1201 ^ e1)) *
          ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
          ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
          ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4))) := by ring
    have hR : 2304 * 1201 * q * p3 * p4 * n =
        1155 * 2304 * ((1201 * 1201 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) := by
      dsimp [n]; ring
    rw [hL, hR]; exact hmul2
  have h2n_lt : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have hdiv := properDivisors_sum_add n hn_pos
    omega
  have hden_pos : 0 < 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hp4_lt : p4 < 7300 := by
    have h1 : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
        2304 * 1201 * q * p3 * p4 * n :=
      lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
    have h2 : 2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) < 2304 * 1201 * q * p3 * p4 := by
      have h1' : (2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * n <
          (2304 * 1201 * q * p3 * p4) * n := by linarith
      exact Nat.lt_of_mul_lt_mul_right h1'
    have h4 : 2 * 1155 * 1200 * (q - 1) * (1374 * p3) * (p4 - 1) ≤
        1375 * (2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have : 1374 * p3 ≤ 1375 * (p3 - 1) := by omega
      have := Nat.mul_le_mul_left (2 * 1155 * 1200 * (q - 1) * (p4 - 1)) this
      linarith
    have h5 : 2 * 1155 * 1200 * (q - 1) * 1374 * (p4 - 1) * p3 <
        1375 * 2304 * 1201 * q * p4 * p3 := by
      have h2' := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 1375)
      linarith
    have h6 : 2 * 1155 * 1200 * (q - 1) * 1374 * (p4 - 1) < 1375 * 2304 * 1201 * q * p4 :=
      Nat.lt_of_mul_lt_mul_right h5
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have he12 : e1 + e2 ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ e1 + e2 := by omega
    have hpow : 1201 ^ 4 ≤ 1201 ^ e1 * q ^ e2 := by
      calc 1201 ^ 4 ≤ 1201 ^ (e1 + e2) := Nat.pow_le_pow_right (by decide) h4
        _ = 1201 ^ e1 * 1201 ^ e2 := pow_add 1201 e1 e2
        _ ≤ 1201 ^ e1 * q ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e2)
    have hp3p4 : 1375 * 1377 ≤ p3 ^ e3 * p4 ^ e4 := by
      have h1 : 1375 ≤ p3 ^ e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have h2 : 1377 ≤ p4 ^ e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      exact Nat.mul_le_mul h1 h2
    have hbig : 1155 * 1201 ^ 4 * (1375 * 1377) ≤ n := by
      dsimp [n]
      calc 1155 * 1201 ^ 4 * (1375 * 1377)
          ≤ 1155 * (1201 ^ e1 * q ^ e2) * (p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow) hp3p4
        _ = 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h10 : 10 ^ 21 < 1155 * 1201 ^ 4 * (1375 * 1377) := by decide
    omega
  set R : ℕ := (∑ i ∈ n.divisors, i) - 2 * n
  have hR_tight : 10000 * R < 11 * n := by
    have hp3' : 1374 * p3 ≤ 1375 * (p3 - 1) := by omega
    have hp4' : 1376 * p4 ≤ 1377 * (p4 - 1) := by omega
    have hprod : 1374 * 1376 * (p3 * p4) ≤ 1375 * 1377 * ((p3 - 1) * (p4 - 1)) := by
      have := Nat.mul_le_mul hp3' hp4'; linarith
    have hc : 10000 * (2304 * 1201 * q) * (1375 * 1377) ≤
        20011 * (1155 * 1200 * (q - 1)) * (1374 * 1376) := by
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hcoeff : 10000 * (2304 * 1201 * q * p3 * p4) ≤
        20011 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have hmul : (10000 * (2304 * 1201 * q * p3 * p4)) * (1374 * 1376) ≤
          (20011 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1))) * (1374 * 1376) := by
        calc _ = (10000 * (2304 * 1201 * q)) * (1374 * 1376 * (p3 * p4)) := by ring
          _ ≤ (10000 * (2304 * 1201 * q)) * (1375 * 1377 * ((p3 - 1) * (p4 - 1))) :=
              Nat.mul_le_mul_left _ hprod
          _ = (10000 * (2304 * 1201 * q) * (1375 * 1377)) * ((p3 - 1) * (p4 - 1)) := by ring
          _ ≤ (20011 * (1155 * 1200 * (q - 1)) * (1374 * 1376)) * ((p3 - 1) * (p4 - 1)) :=
              Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)
    have hlt : (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i) <
        (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20011 * n) := by
      have h10000 := Nat.mul_lt_mul_of_pos_left hsig_ub (by decide : 0 < 10000)
      calc (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i)
          = 10000 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * ∑ i ∈ n.divisors, i) := by ring
        _ < 10000 * (2304 * 1201 * q * p3 * p4 * n) := h10000
        _ = (10000 * (2304 * 1201 * q * p3 * p4)) * n := by ring
        _ ≤ (20011 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1))) * n := Nat.mul_le_mul_right n hcoeff
        _ = (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20011 * n) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig_3n : ∑ i ∈ n.divisors, i < 3 * n := by omega
  have hR_mod3 : R % 3 = 0 := by
    have hsig3 : 3 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨768 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hn3 : 3 ∣ n := by dsimp [n]; exact ⟨385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩
    omega
  have hR_mod9 : R % 9 ≠ 0 := by
    have hsig9 : 9 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨256 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have h3not : ¬ 3 ∣ 385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp3_3 : ¬ 3 ∣ p3 := fun h => by
        rcases (Nat.dvd_prime hp3).mp h with h1 | h1 <;> omega
      have hp4_3 : ¬ 3 ∣ p4 := fun h => by
        rcases (Nat.dvd_prime hp4).mp h with h1 | h1 <;> omega
      have h3p : Nat.Prime 3 := by decide
      intro h
      rcases h3p.dvd_mul.mp h with h | h
      · rcases h3p.dvd_mul.mp h with h | h
        · rcases h3p.dvd_mul.mp h with h | h
          · rcases h3p.dvd_mul.mp h with h | h
            · revert h; decide
            · exact absurd (h3p.dvd_of_dvd_pow h) (by decide)
          · exact absurd (h3p.dvd_of_dvd_pow h) (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        · exact hp3_3 (h3p.dvd_of_dvd_pow h)
      · exact hp4_3 (h3p.dvd_of_dvd_pow h)
    have hn9 : ¬ 9 ∣ 2 * n := by
      intro h9
      have h1 : 3 * 3 ∣ 3 * (2 * (385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
        have heq : 2 * n = 3 * (2 * (385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
          dsimp [n]; ring
        rwa [← heq]
      have h2 := (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp h1
      have h3p : Nat.Prime 3 := by decide
      rcases h3p.dvd_mul.mp h2 with h | h
      · revert h; decide
      · exact h3not h
    intro hR9
    have h9dvdR : 9 ∣ R := Nat.dvd_of_mod_eq_zero hR9
    have h9dvd2n : 9 ∣ 2 * n := by
      have heq : 2 * n = (∑ i ∈ n.divisors, i) - R := by omega
      rw [heq]
      exact Nat.dvd_sub hsig9 h9dvdR
    exact hn9 h9dvd2n
  apply not_weird_of_subsetSum_excess n hn_pos hweird hsig_3n
  set A : ℕ := 1155 * 1201 ^ e1 * q ^ e2
  have hA_pos : 0 < A := by positivity
  have hA_sub : (1155 * 1201 * q).divisors ⊆ A.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    refine ⟨dvd_trans hz.1 ?_, by omega⟩
    dsimp [A]
    have h1 : 1201 ∣ 1201 ^ e1 := dvd_pow_self 1201 (by omega)
    have h2 : q ∣ q ^ e2 := dvd_pow_self q (by omega)
    have := mul_dvd_mul (mul_dvd_mul_left 1155 h1) h2
    simpa [mul_assoc] using this
  have hAn_sub : A.divisors ⊆ n.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    exact ⟨dvd_trans hz.1 ⟨p3 ^ e3 * p4 ^ e4, by dsimp [n, A]; ring⟩, by omega⟩
  have hR_even : R % 2 = 0 := by
    have hsig2 : 2 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨1152 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    omega
  by_cases hR_small : R < 4800
  · exact isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans (hA_sub.trans hAn_sub))
      (S_abc_small_mod3 q hq R hR_small hR_mod3 hR_mod9 hR_even)
  · have hA_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b' := by
      intro b hb
      rcases S_abc_gap5 q hq b hb with ⟨b', h1, h2, h3⟩
      exact ⟨b', h1, h2, isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) h3⟩
    have hp3_ndvd : ¬ p3 ∣ A := by
      intro hd
      have h1 : p3 ∣ Nat.gcd A (p3 ^ e3) := Nat.dvd_gcd hd (dvd_pow_self p3 (by omega))
      rw [hcop3.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hp4_ndvd : ¬ p4 ∣ A * p3 ^ e3 := by
      intro hd
      have h1 : p4 ∣ Nat.gcd (A * p3 ^ e3) (p4 ^ e4) := Nat.dvd_gcd hd (dvd_pow_self p4 (by omega))
      rw [hcop4.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hAp3_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p3 ^ e3).divisors b' := by
      intro b hb
      rcases hA_gap b hb with ⟨b', h1, h2, h3⟩
      refine ⟨b', h1, h2, isSubsetSum_mono ?_ h3⟩
      intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp3.ne_zero)⟩
    have hn_eq : n = A * p3 ^ e3 * p4 ^ e4 := rfl
    have hp3_pow1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
    rw [hn_eq]
    have hcases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 1650000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_covers q hq
      have h1 := prop_prime_pow A p3 e3 1650000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 1650000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 1650000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 1650000000 ≤ 1650000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (1650000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 1650000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 11 * A ≤ 10000 * 1650000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 1650000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 11 * n := hR_tight
            _ = (11 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 1650000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (1650000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e1 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 11 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 11 * n := hR_tight
            _ = (11 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e2 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 11 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 11 * n := hR_tight
            _ = (11 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
lemma solve_closes_1201 (q next : ℕ) (hq : q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433) (hnext : next = q + 2) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(q,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, hx6e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5, x6] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
      1155 * 1201 ^ x5.2 * q ^ x6.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact main_core q next hq hnext x5.2 x6.2 y1.1 y1.2 y2.1 y2.2
    hx5e hx6e hy1e hy2e hy1p hy2p hy1c hy2c hbound hweird
lemma prime_in_range (p : ℕ) (hp : p.Prime) (h1 : 1323 ≤ p) (h2 : p ≤ 1434) :
    p = 1327 ∨ p = 1361 ∨ p = 1367 ∨ p = 1373 ∨ p = 1381 ∨ p = 1399 ∨ p = 1409 ∨ p = 1423 ∨ p = 1427 ∨ p = 1429 ∨ p = 1433 := by
  interval_cases p <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))
    | (exfalso; revert hp; norm_num)
end ProofErdos470
theorem sub_H1_2db31b67 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro ⟨h1327, h1361, h1367, h1435⟩ xs ys ⟨hxs, hys, hlen⟩ hpw
  dsimp only
  intro hbound hweird hdef
  rcases ys with _ | ⟨y1, ys'⟩; · simp at hlen
  have hlen' : ys'.length = 2 := by simpa using hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, hy1gt2, hy1p, hy1odd, hy1e, hys'⟩
  by_cases hge : 1435 ≤ y1.1
  · exact h1435 xs (y1 :: ys') ⟨hxs, ⟨hge, hy1gt2, hy1p, hy1odd, hy1e, hys'⟩, hlen⟩ hpw hbound hweird hdef
  · have hcases := ProofErdos470.prime_in_range y1.1 hy1p hy1c (by omega)
    have hxs_ext : ∀ q : ℕ, y1.1 = q →
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
          ([(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] ++ [(q,1,false)]) (xs ++ [y1]) := by
      intro q hqeq
      have f2_app : ∀ {l1 l2 : List (ℕ × ℕ × Bool)} {m1 m2 : List (ℕ × ℕ)},
          List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) l1 m1 →
          List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) l2 m2 →
          List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (l1 ++ l2) (m1 ++ m2) := by
        intro l1 l2 m1 m2 h1 h2
        induction h1 with
        | nil => exact h2
        | cons ha _ ih => exact List.Forall₂.cons ha ih
      exact f2_app hxs (List.Forall₂.cons ⟨hy1p, hqeq.symm, hy1e, fun h => by cases h⟩ List.Forall₂.nil)
    have happ : xs ++ (y1 :: ys') = (xs ++ [y1]) ++ ys' := by simp
    rw [happ] at hpw hbound hweird hdef
    rcases hcases with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1329 := by rwa [hq] at hys'
      exact h1327 (xs ++ [y1]) ys' ⟨hxs_ext 1327 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1363 := by rwa [hq] at hys'
      exact h1361 (xs ++ [y1]) ys' ⟨hxs_ext 1361 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1369 := by rwa [hq] at hys'
      exact h1367 (xs ++ [y1]) ys' ⟨hxs_ext 1367 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1375 := by rwa [hq] at hys'
      exact ProofErdos470.solve_closes_1201 1373 1375 (Or.inl rfl) rfl
        (xs ++ [y1]) ys' ⟨hxs_ext 1373 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1383 := by rwa [hq] at hys'
      exact ProofErdos470.solve_closes_1201 1381 1383 (Or.inr (Or.inl rfl)) rfl
        (xs ++ [y1]) ys' ⟨hxs_ext 1381 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1401 := by rwa [hq] at hys'
      exact ProofErdos470.solve_closes_1201 1399 1401 (Or.inr (Or.inr (Or.inl rfl))) rfl
        (xs ++ [y1]) ys' ⟨hxs_ext 1399 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1411 := by rwa [hq] at hys'
      exact ProofErdos470.solve_closes_1201 1409 1411 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl
        (xs ++ [y1]) ys' ⟨hxs_ext 1409 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1425 := by rwa [hq] at hys'
      exact ProofErdos470.solve_closes_1201 1423 1425 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl
        (xs ++ [y1]) ys' ⟨hxs_ext 1423 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1429 := by rwa [hq] at hys'
      exact ProofErdos470.solve_closes_1201 1427 1429 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) rfl
        (xs ++ [y1]) ys' ⟨hxs_ext 1427 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1431 := by rwa [hq] at hys'
      exact ProofErdos470.solve_closes_1201 1429 1431 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) rfl
        (xs ++ [y1]) ys' ⟨hxs_ext 1429 hq, hys'', hlen'⟩ hpw hbound hweird hdef
    · have hys'' : List.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ => True) ys' 1435 := by rwa [hq] at hys'
      exact ProofErdos470.solve_closes_1201 1433 1435 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))) rfl
        (xs ++ [y1]) ys' ⟨hxs_ext 1433 hq, hys'', hlen'⟩ hpw hbound hweird hdef
end
section
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1327,1,false)] 1329 2 (10^21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1361,1,false)] 1363 2 (10^21)
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
end
section
open Finset
private lemma seedHH4q : covers 1840754685 1840754685 1837019139 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ 1840754685 ∧ i < 3981) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches 1840754685 3981 t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (by decide : 1155 ∣ 1840754685), (hs i h).2.trans (by decide)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers 1840754685 3981 8435 1158 := by
    intro t ht
    by_cases e1155 : t ≤ 2301
    · apply patch {1155} (by decide)
      rw [show (∑ i ∈ ({1155} : Finset ℕ), i) = 1155 by decide]; omega
    by_cases e1327 : t ≤ 2473
    · apply patch {1327} (by decide)
      rw [show (∑ i ∈ ({1327} : Finset ℕ), i) = 1327 by decide]; omega
    by_cases e2356 : t ≤ 3502
    · apply patch {1155,1201} (by decide)
      rw [show (∑ i ∈ ({1155,1201} : Finset ℕ), i) = 2356 by decide]; omega
    by_cases e2528 : t ≤ 3674
    · apply patch {1201,1327} (by decide)
      rw [show (∑ i ∈ ({1201,1327} : Finset ℕ), i) = 2528 by decide]; omega
    by_cases e3603 : t ≤ 4749
    · apply patch {3603} (by decide)
      rw [show (∑ i ∈ ({3603} : Finset ℕ), i) = 3603 by decide]; omega
    by_cases e3683 : t ≤ 4829
    · apply patch {1155,1201,1327} (by decide)
      rw [show (∑ i ∈ ({1155,1201,1327} : Finset ℕ), i) = 3683 by decide]; omega
    by_cases e4804 : t ≤ 5950
    · apply patch {1201,3603} (by decide)
      rw [show (∑ i ∈ ({1201,3603} : Finset ℕ), i) = 4804 by decide]; omega
    by_cases e4930 : t ≤ 6076
    · apply patch {1327,3603} (by decide)
      rw [show (∑ i ∈ ({1327,3603} : Finset ℕ), i) = 4930 by decide]; omega
    by_cases e5959 : t ≤ 7105
    · apply patch {1155,1201,3603} (by decide)
      rw [show (∑ i ∈ ({1155,1201,3603} : Finset ℕ), i) = 5959 by decide]; omega
    by_cases e6131 : t ≤ 7277
    · apply patch {1201,1327,3603} (by decide)
      rw [show (∑ i ∈ ({1201,1327,3603} : Finset ℕ), i) = 6131 by decide]; omega
    apply patch {1155,1201,1327,3603} (by decide)
    rw [show (∑ i ∈ ({1155,1201,1327,3603} : Finset ℕ), i) = 7286 by decide]; omega
  have h20 : covers 1840754685 6005 12416 1158 := addCoin h19 (a := 3981) (by decide) (by decide) (by decide) (by decide)
  have h21 : covers 1840754685 6635 18421 1158 := addCoin h20 (a := 6005) (by decide) (by decide) (by decide) (by decide)
  have h22 : covers 1840754685 8407 25056 1158 := addCoin h21 (a := 6635) (by decide) (by decide) (by decide) (by decide)
  have h23 : covers 1840754685 9289 33463 1158 := addCoin h22 (a := 8407) (by decide) (by decide) (by decide) (by decide)
  have h24 : covers 1840754685 13211 42752 1158 := addCoin h23 (a := 9289) (by decide) (by decide) (by decide) (by decide)
  have h25 : covers 1840754685 14597 55963 1158 := addCoin h24 (a := 13211) (by decide) (by decide) (by decide) (by decide)
  have h26 : covers 1840754685 18015 70560 1158 := addCoin h25 (a := 14597) (by decide) (by decide) (by decide) (by decide)
  have h27 : covers 1840754685 19905 88575 1158 := addCoin h26 (a := 18015) (by decide) (by decide) (by decide) (by decide)
  have h28 : covers 1840754685 25221 108480 1158 := addCoin h27 (a := 19905) (by decide) (by decide) (by decide) (by decide)
  have h29 : covers 1840754685 27867 133701 1158 := addCoin h28 (a := 25221) (by decide) (by decide) (by decide) (by decide)
  have h30 : covers 1840754685 39633 161568 1158 := addCoin h29 (a := 27867) (by decide) (by decide) (by decide) (by decide)
  have h31 : covers 1840754685 42035 201201 1158 := addCoin h30 (a := 39633) (by decide) (by decide) (by decide) (by decide)
  have h32 : covers 1840754685 43791 243236 1158 := addCoin h31 (a := 42035) (by decide) (by decide) (by decide) (by decide)
  have h33 : covers 1840754685 46445 287027 1158 := addCoin h32 (a := 43791) (by decide) (by decide) (by decide) (by decide)
  have h34 : covers 1840754685 66055 333472 1158 := addCoin h33 (a := 46445) (by decide) (by decide) (by decide) (by decide)
  have h35 : covers 1840754685 72985 399527 1158 := addCoin h34 (a := 66055) (by decide) (by decide) (by decide) (by decide)
  have h36 : covers 1840754685 92477 472512 1158 := addCoin h35 (a := 72985) (by decide) (by decide) (by decide) (by decide)
  have h37 : covers 1840754685 102179 564989 1158 := addCoin h36 (a := 92477) (by decide) (by decide) (by decide) (by decide)
  have h38 : covers 1840754685 126105 667168 1158 := addCoin h37 (a := 102179) (by decide) (by decide) (by decide) (by decide)
  have h39 : covers 1840754685 139335 793273 1158 := addCoin h38 (a := 126105) (by decide) (by decide) (by decide) (by decide)
  have h40 : covers 1840754685 198165 932608 1158 := addCoin h39 (a := 139335) (by decide) (by decide) (by decide) (by decide)
  have h41 : covers 1840754685 218955 1130773 1158 := addCoin h40 (a := 198165) (by decide) (by decide) (by decide) (by decide)
  have h42 : covers 1840754685 277431 1349728 1158 := addCoin h41 (a := 218955) (by decide) (by decide) (by decide) (by decide)
  have h43 : covers 1840754685 306537 1627159 1158 := addCoin h42 (a := 277431) (by decide) (by decide) (by decide) (by decide)
  have h44 : covers 1840754685 462385 1933696 1158 := addCoin h43 (a := 306537) (by decide) (by decide) (by decide) (by decide)
  have h45 : covers 1840754685 510895 2396081 1158 := addCoin h44 (a := 462385) (by decide) (by decide) (by decide) (by decide)
  have h46 : covers 1840754685 1387155 2906976 1158 := addCoin h45 (a := 510895) (by decide) (by decide) (by decide) (by decide)
  have h47 : covers 1840754685 1532685 4294131 1158 := addCoin h46 (a := 1387155) (by decide) (by decide) (by decide) (by decide)
  have h48 : covers 1840754685 1593727 5826816 1158 := addCoin h47 (a := 1532685) (by decide) (by decide) (by decide) (by decide)
  have h49 : covers 1840754685 4781181 7420543 1158 := addCoin h48 (a := 1593727) (by decide) (by decide) (by decide) (by decide)
  have h50 : covers 1840754685 7968635 12201724 1158 := addCoin h49 (a := 4781181) (by decide) (by decide) (by decide) (by decide)
  have h51 : covers 1840754685 11156089 20170359 1158 := addCoin h50 (a := 7968635) (by decide) (by decide) (by decide) (by decide)
  have h52 : covers 1840754685 17530997 31326448 1158 := addCoin h51 (a := 11156089) (by decide) (by decide) (by decide) (by decide)
  have h53 : covers 1840754685 23905905 48857445 1158 := addCoin h52 (a := 17530997) (by decide) (by decide) (by decide) (by decide)
  have h54 : covers 1840754685 33468267 72763350 1158 := addCoin h53 (a := 23905905) (by decide) (by decide) (by decide) (by decide)
  have h55 : covers 1840754685 52592991 106231617 1158 := addCoin h54 (a := 33468267) (by decide) (by decide) (by decide) (by decide)
  have h56 : covers 1840754685 55780445 158824608 1158 := addCoin h55 (a := 52592991) (by decide) (by decide) (by decide) (by decide)
  have h57 : covers 1840754685 87654985 214605053 1158 := addCoin h56 (a := 55780445) (by decide) (by decide) (by decide) (by decide)
  have h58 : covers 1840754685 122716979 302260038 1158 := addCoin h57 (a := 87654985) (by decide) (by decide) (by decide) (by decide)
  have h59 : covers 1840754685 167341335 424977017 1158 := addCoin h58 (a := 122716979) (by decide) (by decide) (by decide) (by decide)
  have h60 : covers 1840754685 262964955 592318352 1158 := addCoin h59 (a := 167341335) (by decide) (by decide) (by decide) (by decide)
  have h61 : covers 1840754685 368150937 855283307 1158 := addCoin h60 (a := 262964955) (by decide) (by decide) (by decide) (by decide)
  have h62 : covers 1840754685 613584895 1223434244 1158 := addCoin h61 (a := 368150937) (by decide) (by decide) (by decide) (by decide)
  have h63 : covers 1840754685 1840754685 1837019139 1158 := addCoin h62 (a := 613584895) (by decide) (by decide) (by decide) (by decide)
  exact h63
set_option maxHeartbeats 1800000 in
theorem sub_H1_2fd87472 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨v5, e5⟩, _, ⟨_, rfl, h5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p, c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q, d⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, hpr, _, hc, hq, _, hqr, _, hd, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw hf
  have ne : n = 1155 * 1201^e4 * 1327^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1201^e4 * (1327^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox (r := 1327) (by norm_num) hpr hqr (by decide) hp hq h4 h5 hc hd seedHH4q (by decide) hn hw hf
end
section
open Finset
private lemma seedHH2b : covers 1887917955 1887917955 1884015741 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ 1887917955 ∧ i < 4083) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches 1887917955 4083 t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (by decide : 1155 ∣ 1887917955), (hs i h).2.trans (by decide)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers 1887917955 4083 8469 1158 := by
    intro t ht
    by_cases e1155 : t ≤ 2301
    · apply patch {1155} (by decide)
      rw [show (∑ i ∈ ({1155} : Finset ℕ), i) = 1155 by decide]; omega
    by_cases e1361 : t ≤ 2507
    · apply patch {1361} (by decide)
      rw [show (∑ i ∈ ({1361} : Finset ℕ), i) = 1361 by decide]; omega
    by_cases e2356 : t ≤ 3502
    · apply patch {1155,1201} (by decide)
      rw [show (∑ i ∈ ({1155,1201} : Finset ℕ), i) = 2356 by decide]; omega
    by_cases e2562 : t ≤ 3708
    · apply patch {1201,1361} (by decide)
      rw [show (∑ i ∈ ({1201,1361} : Finset ℕ), i) = 2562 by decide]; omega
    by_cases e3603 : t ≤ 4749
    · apply patch {3603} (by decide)
      rw [show (∑ i ∈ ({3603} : Finset ℕ), i) = 3603 by decide]; omega
    by_cases e3717 : t ≤ 4863
    · apply patch {1155,1201,1361} (by decide)
      rw [show (∑ i ∈ ({1155,1201,1361} : Finset ℕ), i) = 3717 by decide]; omega
    by_cases e4804 : t ≤ 5950
    · apply patch {1201,3603} (by decide)
      rw [show (∑ i ∈ ({1201,3603} : Finset ℕ), i) = 4804 by decide]; omega
    by_cases e4964 : t ≤ 6110
    · apply patch {1361,3603} (by decide)
      rw [show (∑ i ∈ ({1361,3603} : Finset ℕ), i) = 4964 by decide]; omega
    by_cases e5959 : t ≤ 7105
    · apply patch {1155,1201,3603} (by decide)
      rw [show (∑ i ∈ ({1155,1201,3603} : Finset ℕ), i) = 5959 by decide]; omega
    by_cases e6165 : t ≤ 7311
    · apply patch {1201,1361,3603} (by decide)
      rw [show (∑ i ∈ ({1201,1361,3603} : Finset ℕ), i) = 6165 by decide]; omega
    apply patch {1155,1201,1361,3603} (by decide)
    rw [show (∑ i ∈ ({1155,1201,1361,3603} : Finset ℕ), i) = 7320 by decide]; omega
  have h20 : covers 1887917955 6005 12552 1158 := addCoin h19 (a := 4083) (by decide) (by decide) (by decide) (by decide)
  have h21 : covers 1887917955 6805 18557 1158 := addCoin h20 (a := 6005) (by decide) (by decide) (by decide) (by decide)
  have h22 : covers 1887917955 8407 25362 1158 := addCoin h21 (a := 6805) (by decide) (by decide) (by decide) (by decide)
  have h23 : covers 1887917955 9527 33769 1158 := addCoin h22 (a := 8407) (by decide) (by decide) (by decide) (by decide)
  have h24 : covers 1887917955 13211 43296 1158 := addCoin h23 (a := 9527) (by decide) (by decide) (by decide) (by decide)
  have h25 : covers 1887917955 14971 56507 1158 := addCoin h24 (a := 13211) (by decide) (by decide) (by decide) (by decide)
  have h26 : covers 1887917955 18015 71478 1158 := addCoin h25 (a := 14971) (by decide) (by decide) (by decide) (by decide)
  have h27 : covers 1887917955 20415 89493 1158 := addCoin h26 (a := 18015) (by decide) (by decide) (by decide) (by decide)
  have h28 : covers 1887917955 25221 109908 1158 := addCoin h27 (a := 20415) (by decide) (by decide) (by decide) (by decide)
  have h29 : covers 1887917955 28581 135129 1158 := addCoin h28 (a := 25221) (by decide) (by decide) (by decide) (by decide)
  have h30 : covers 1887917955 39633 163710 1158 := addCoin h29 (a := 28581) (by decide) (by decide) (by decide) (by decide)
  have h31 : covers 1887917955 42035 203343 1158 := addCoin h30 (a := 39633) (by decide) (by decide) (by decide) (by decide)
  have h32 : covers 1887917955 44913 245378 1158 := addCoin h31 (a := 42035) (by decide) (by decide) (by decide) (by decide)
  have h33 : covers 1887917955 47635 290291 1158 := addCoin h32 (a := 44913) (by decide) (by decide) (by decide) (by decide)
  have h34 : covers 1887917955 66055 337926 1158 := addCoin h33 (a := 47635) (by decide) (by decide) (by decide) (by decide)
  have h35 : covers 1887917955 74855 403981 1158 := addCoin h34 (a := 66055) (by decide) (by decide) (by decide) (by decide)
  have h36 : covers 1887917955 92477 478836 1158 := addCoin h35 (a := 74855) (by decide) (by decide) (by decide) (by decide)
  have h37 : covers 1887917955 104797 571313 1158 := addCoin h36 (a := 92477) (by decide) (by decide) (by decide) (by decide)
  have h38 : covers 1887917955 126105 676110 1158 := addCoin h37 (a := 104797) (by decide) (by decide) (by decide) (by decide)
  have h39 : covers 1887917955 142905 802215 1158 := addCoin h38 (a := 126105) (by decide) (by decide) (by decide) (by decide)
  have h40 : covers 1887917955 198165 945120 1158 := addCoin h39 (a := 142905) (by decide) (by decide) (by decide) (by decide)
  have h41 : covers 1887917955 224565 1143285 1158 := addCoin h40 (a := 198165) (by decide) (by decide) (by decide) (by decide)
  have h42 : covers 1887917955 277431 1367850 1158 := addCoin h41 (a := 224565) (by decide) (by decide) (by decide) (by decide)
  have h43 : covers 1887917955 314391 1645281 1158 := addCoin h42 (a := 277431) (by decide) (by decide) (by decide) (by decide)
  have h44 : covers 1887917955 462385 1959672 1158 := addCoin h43 (a := 314391) (by decide) (by decide) (by decide) (by decide)
  have h45 : covers 1887917955 523985 2422057 1158 := addCoin h44 (a := 462385) (by decide) (by decide) (by decide) (by decide)
  have h46 : covers 1887917955 1387155 2946042 1158 := addCoin h45 (a := 523985) (by decide) (by decide) (by decide) (by decide)
  have h47 : covers 1887917955 1571955 4333197 1158 := addCoin h46 (a := 1387155) (by decide) (by decide) (by decide) (by decide)
  have h48 : covers 1887917955 1634561 5905152 1158 := addCoin h47 (a := 1571955) (by decide) (by decide) (by decide) (by decide)
  have h49 : covers 1887917955 4903683 7539713 1158 := addCoin h48 (a := 1634561) (by decide) (by decide) (by decide) (by decide)
  have h50 : covers 1887917955 8172805 12443396 1158 := addCoin h49 (a := 4903683) (by decide) (by decide) (by decide) (by decide)
  have h51 : covers 1887917955 11441927 20616201 1158 := addCoin h50 (a := 8172805) (by decide) (by decide) (by decide) (by decide)
  have h52 : covers 1887917955 17980171 32058128 1158 := addCoin h51 (a := 11441927) (by decide) (by decide) (by decide) (by decide)
  have h53 : covers 1887917955 24518415 50038299 1158 := addCoin h52 (a := 17980171) (by decide) (by decide) (by decide) (by decide)
  have h54 : covers 1887917955 34325781 74556714 1158 := addCoin h53 (a := 24518415) (by decide) (by decide) (by decide) (by decide)
  have h55 : covers 1887917955 53940513 108882495 1158 := addCoin h54 (a := 34325781) (by decide) (by decide) (by decide) (by decide)
  have h56 : covers 1887917955 57209635 162823008 1158 := addCoin h55 (a := 53940513) (by decide) (by decide) (by decide) (by decide)
  have h57 : covers 1887917955 89900855 220032643 1158 := addCoin h56 (a := 57209635) (by decide) (by decide) (by decide) (by decide)
  have h58 : covers 1887917955 125861197 309933498 1158 := addCoin h57 (a := 89900855) (by decide) (by decide) (by decide) (by decide)
  have h59 : covers 1887917955 171628905 435794695 1158 := addCoin h58 (a := 125861197) (by decide) (by decide) (by decide) (by decide)
  have h60 : covers 1887917955 269702565 607423600 1158 := addCoin h59 (a := 171628905) (by decide) (by decide) (by decide) (by decide)
  have h61 : covers 1887917955 377583591 877126165 1158 := addCoin h60 (a := 269702565) (by decide) (by decide) (by decide) (by decide)
  have h62 : covers 1887917955 629305985 1254709756 1158 := addCoin h61 (a := 377583591) (by decide) (by decide) (by decide) (by decide)
  have h63 : covers 1887917955 1887917955 1884015741 1158 := addCoin h62 (a := 629305985) (by decide) (by decide) (by decide) (by decide)
  exact h63
set_option maxHeartbeats 1800000 in
theorem sub_H2_2fd87472 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨v5, e5⟩, _, ⟨_, rfl, h5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p, c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q, d⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, hpr, _, hc, hq, _, hqr, _, hd, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw hf
  have ne : n = 1155 * 1201^e4 * 1361^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1201^e4 * (1361^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox (r := 1361) (by norm_num) hpr hqr (by decide) hp hq h4 h5 hc hd seedHH2b (by decide) hn hw hf
end
theorem sub_H2_2db31b67 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.main sub_H1_2fd87472 sub_H2_2fd87472
end
section
namespace ProofErdos470
private lemma prime_1291 : Nat.Prime 1291 := by norm_num
private lemma prime_1297 : Nat.Prime 1297 := by norm_num
private lemma prime_1367 : Nat.Prime 1367 := by norm_num
private lemma S_abc_stepHH3 (q Δ : ℕ) (hqprime : q.Prime) (hqeq : q = 1201 + Δ)
    (hΔ1 : 80 ≤ Δ) (hΔ2 : Δ ≤ 250) (c0 y : ℕ) (hc0 : c0 = 0 ∨ c0 = 900 ∨ c0 = 1700)
    (hy1 : 4800 ≤ y) (hy2 : y ≤ 1300000) :
    isSubsetSum (S_abc_set q) (y + q * c0) := by
  have hk_eq : y = 1158 + (y - 1158) % 1201 + 1201 * ((y - 1158) / 1201) := by omega
  set k : ℕ := (y - 1158) / 1201
  set r : ℕ := (y - 1158) % 1201
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 1145 := by omega
  have hr2 : r ≤ 1200 := by omega
  have choose_dc : ∃ dc, dc ≤ k ∧ Δ * dc ≤ 1158 + r ∧
      (1158 + r - Δ * dc = 0 ∨ 1158 + r - Δ * dc = 1 ∨
        (3 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 1146) ∨
        (1158 ≤ 1158 + r - Δ * dc ∧ 1158 + r - Δ * dc ≤ 2301)) ∧
      (k - dc = 0 ∨ k - dc = 1 ∨ (3 ≤ k - dc ∧ k - dc ≤ 1146) ∨ (1158 ≤ k - dc ∧ k - dc ≤ 2301)) ∧
      (c0 + dc = 0 ∨ c0 + dc = 1 ∨ (3 ≤ c0 + dc ∧ c0 + dc ≤ 1146) ∨ (1158 ≤ c0 + dc ∧ c0 + dc ≤ 2301)) := by
    by_cases hr1143 : r ≤ 1143
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hk5 : k = 5
      · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
  rcases choose_dc with ⟨dc, hdc_k, hdc_r, ha, hb, hc⟩
  have hsum : (1158 + r - Δ * dc) + 1201 * (k - dc) + q * (c0 + dc) = y + q * c0 := by
    zify [hdc_k, hdc_r]
    have hqZ : (q : ℤ) = 1201 + (Δ : ℤ) := by exact_mod_cast hqeq
    have hyZ : (y : ℤ) = 1158 + (r : ℤ) + 1201 * (k : ℤ) := by exact_mod_cast hk_eq
    nlinarith
  rw [← hsum]
  exact S_abc_mem q hqprime (by omega) (inI_subsetSum _ ha) (inI_subsetSum _ hb) (inI_subsetSum _ hc)
private lemma S_abc_covers_rangeHH3 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 3400000) :
    isSubsetSum (S_abc_set q) x := by
  have hqprime : q.Prime := by
    rcases hq with rfl | rfl | rfl
    · exact prime_1291
    · exact prime_1297
    · exact prime_1367
  by_cases hx13 : x ≤ 1300000
  · have h := S_abc_stepHH3 q (q - 1201) hqprime (by omega) (by omega) (by omega) 0 x (Or.inl rfl) hx1 hx13
    simpa using h
  · by_cases hx24 : x ≤ 2400000
    · have h := S_abc_stepHH3 q (q - 1201) hqprime (by omega) (by omega) (by omega) 900 (x - 900 * q) (Or.inr (Or.inl rfl))
        (by omega) (by omega)
      have heq : x - 900 * q + q * 900 = x := by omega
      rwa [heq] at h
    · have h := S_abc_stepHH3 q (q - 1201) hqprime (by omega) (by omega) (by omega) 1700 (x - 1700 * q) (Or.inr (Or.inr rfl))
        (by omega) (by omega)
      have heq : x - 1700 * q + q * 1700 = x := by omega
      rwa [heq] at h
private lemma gap5_1291 : allPow2 (gap5Pred 1291) 13 0 = true := by decide
private lemma gap5_1297 : allPow2 (gap5Pred 1297) 13 0 = true := by decide
private lemma gap5_1367 : allPow2 (gap5Pred 1367) 13 0 = true := by decide
private lemma mod3Small_1291 : allPow2 (mod3SmallPred 1291) 13 0 = true := by decide
private lemma mod3Small_1297 : allPow2 (mod3SmallPred 1297) 13 0 = true := by decide
private lemma mod3Small_1367 : allPow2 (mod3SmallPred 1367) 13 0 = true := by decide
private lemma S_abc_small_mod3HH3 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx : x < 4800) (h3 : x % 3 = 0) (h9 : x % 9 ≠ 0) (h2 : x % 2 = 0) :
    isSubsetSum (S_abc_set q) x := by
  have hall : mod3SmallPred q x = true := by
    rcases hq with rfl | rfl | rfl
    · exact allPow2_sound _ 13 0 mod3Small_1291 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1297 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 mod3Small_1367 x (by omega) (by omega)
  unfold mod3SmallPred at hall
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_true_eq] at hall
  have hsm : isSmallSum q x = true := by
    rcases hall with (h | ((h | h) | h)) | h
    · omega
    · exact absurd h3 h
    · exact absurd h h9
    · exact absurd h2 h
    · exact h
  rcases hq with rfl | rfl | rfl
  · exact isSmallSum_sound 1291 prime_1291 (by decide) x hsm
  · exact isSmallSum_sound 1297 prime_1297 (by decide) x hsm
  · exact isSmallSum_sound 1367 prime_1367 (by decide) x hsm
private lemma S_abc_gap5HH3 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx : x < 4800) :
    ∃ x', x' ≤ x ∧ x - x' ≤ 5 ∧ isSubsetSum (S_abc_set q) x' := by
  have hall : gap5Pred q x = true := by
    rcases hq with rfl | rfl | rfl
    · exact allPow2_sound _ 13 0 gap5_1291 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1297 x (by omega) (by omega)
    · exact allPow2_sound _ 13 0 gap5_1367 x (by omega) (by omega)
  unfold gap5Pred at hall
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hsound : ∀ y, isSmallSum q y = true → isSubsetSum (S_abc_set q) y := by
    intro y hy
    rcases hq with rfl | rfl | rfl
    · exact isSmallSum_sound 1291 prime_1291 (by decide) y hy
    · exact isSmallSum_sound 1297 prime_1297 (by decide) y hy
    · exact isSmallSum_sound 1367 prime_1367 (by decide) y hy
  rcases hall with ((((((h | h) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩)
  · omega
  · exact ⟨x, le_rfl, by omega, hsound x h⟩
  · exact ⟨x - 1, by omega, by omega, hsound (x - 1) h⟩
  · exact ⟨x - 2, by omega, by omega, hsound (x - 2) h⟩
  · exact ⟨x - 3, by omega, by omega, hsound (x - 3) h⟩
  · exact ⟨x - 4, by omega, by omega, hsound (x - 4) h⟩
  · exact ⟨x - 5, by omega, by omega, hsound (x - 5) h⟩
private lemma S_base_coversHH3 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367)
    (x : ℕ) (hx1 : 4800 ≤ x) (hx2 : x ≤ 1700000000) :
    isSubsetSum (1155 * 1201 * q).divisors x := by
  have hdisj : Disjoint (S_abc_set q) ((1155 : ℕ).divisors.image ((1201 * q) * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz2
    rcases hz2 with ⟨y, hy, rfl⟩
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    have hbig : 1201 * q ≤ 1201 * q * y := Nat.le_mul_of_pos_right _ hy1
    simp only [S_abc_set, Finset.mem_union, Finset.mem_image] at hz1
    rcases hz1 with (hz1 | ⟨w, hw, hweq⟩) | ⟨w, hw, hweq⟩
    · have := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz1).1; omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1201 * q * y ≤ 1201 * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left 1201 hwle
      have h2 : 1201 * 1155 < 1201 * q := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      omega
    · have h1201_dvd : 1201 ∣ w := by
        have h2 : q * (1201 * y) = q * w := by linarith
        have h3 : 1201 * y = w := Nat.eq_of_mul_eq_mul_left (by omega) h2
        exact ⟨y, h3.symm⟩
      have hdvd : 1201 ∣ 1155 := dvd_trans h1201_dvd (Nat.mem_divisors.mp hw).1
      revert hdvd; decide
  have hsub : S_abc_set q ∪ (1155 : ℕ).divisors.image ((1201 * q) * ·) ⊆ (1155 * 1201 * q).divisors := by
    refine Finset.union_subset (S_abc_subset_divisors q (by omega)) ?_
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rw [Nat.mem_divisors] at hy ⊢
    refine ⟨?_, by rcases hq with rfl | rfl | rfl <;> decide⟩
    rcases hy.1 with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  by_cases hsmall : x ≤ 3400000
  · exact isSubsetSum_mono (S_abc_subset_divisors q (by omega))
      (S_abc_covers_rangeHH3 q hq x hx1 hsmall)
  · rcases hq with rfl | rfl | rfl
    · by_cases hd2 : (x - 4800) / (1201 * 1291) = 2
      · have hxeq : (x - 1201 * 1291) + (1201 * 1291) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_rangeHH3 1291 (Or.inl rfl) (x - 1201 * 1291) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1291)
        have hxeq : (x - (1201 * 1291) * d) + (1201 * 1291) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_rangeHH3 1291 (Or.inl rfl) (x - (1201 * 1291) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1297) = 2
      · have hxeq : (x - 1201 * 1297) + (1201 * 1297) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_rangeHH3 1297 (Or.inr (Or.inl rfl)) (x - 1201 * 1297) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1297)
        have hxeq : (x - (1201 * 1297) * d) + (1201 * 1297) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_rangeHH3 1297 (Or.inr (Or.inl rfl)) (x - (1201 * 1297) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
    · by_cases hd2 : (x - 4800) / (1201 * 1367) = 2
      · have hxeq : (x - 1201 * 1367) + (1201 * 1367) * 1 = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_rangeHH3 1367 (Or.inr (Or.inr rfl)) (x - 1201 * 1367) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum 1 (Or.inr (Or.inl rfl)))))
      · set d : ℕ := (x - 4800) / (1201 * 1367)
        have hxeq : (x - (1201 * 1367) * d) + (1201 * 1367) * d = x := by omega
        rw [← hxeq]
        exact isSubsetSum_mono hsub
          (isSubsetSum_add_disj hdisj
            (S_abc_covers_rangeHH3 1367 (Or.inr (Or.inr rfl)) (x - (1201 * 1367) * d) (by omega) (by omega))
            (isSubsetSum_image_mul (by decide) (inI_subsetSum d (by omega))))
private lemma S_base_ext_e1HH3 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1201 ^ 2 * q).divisors x := by
  intro x hx1 hx2
  have hdnot1 : 1201 ^ 2 * 385 ∉ (1155 * 1201 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1201 ∣ 3 * q := by
      have h1 : 1201 * (1201 * 385) ∣ (3 * q) * (1201 * 385) := by
        have heq1 : 1201 ^ 2 * 385 = 1201 * (1201 * 385) := by ring
        have heq2 : 1155 * 1201 * q = (3 * q) * (1201 * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by decide : 1201 * 385 ≠ 0)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqdvd <;> decide
  have hdnot2 : 1201 ^ 2 * 1155 ∉ insert (1201 ^ 2 * 385) (1155 * 1201 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqdvd : 1201 ∣ q := by
      have h1 : 1201 * (1201 * 1155) ∣ q * (1201 * 1155) := by
        simpa [mul_comm, mul_left_comm, mul_assoc, sq] using hdvd
      exact (mul_dvd_mul_iff_right (by decide : 1201 * 1155 ≠ 0)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqdvd <;> decide
  have hcov1 := isSubsetSum_add_one hdnot1 (S_base_coversHH3 q hq) (by decide) (by decide)
  have hcov2 := isSubsetSum_add_one hdnot2 hcov1 (by decide) (by decide)
  have hsub : insert (1201 ^ 2 * 1155) (insert (1201 ^ 2 * 385) (1155 * 1201 * q).divisors) ⊆
      (1155 * 1201 ^ 2 * q).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (hcov2 x hx1 (by omega))
private lemma S_base_ext_e2HH3 (q : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) :
    ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum (1155 * 1201 * q ^ 2).divisors x := by
  intro x hx1 hx2
  have hdnot1 : q ^ 2 * 385 ∉ (1155 * 1201 * q).divisors := by
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 3 * 1201 := by
      have h1 : q * (q * 385) ∣ (3 * 1201) * (q * 385) := by
        have heq1 : q ^ 2 * 385 = q * (q * 385) := by ring
        have heq2 : 1155 * 1201 * q = (3 * 1201) * (q * 385) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqd <;> decide
  have hdnot2 : q ^ 2 * 1155 ∉ insert (q ^ 2 * 385) (1155 * 1201 * q).divisors := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by rcases hq with rfl | rfl | rfl <;> decide, ?_⟩
    rw [Nat.mem_divisors]
    rintro ⟨hdvd, _⟩
    have hqd : q ∣ 1201 := by
      have h1 : q * (q * 1155) ∣ 1201 * (q * 1155) := by
        have heq1 : q ^ 2 * 1155 = q * (q * 1155) := by ring
        have heq2 : 1155 * 1201 * q = 1201 * (q * 1155) := by ring
        rwa [← heq1, ← heq2]
      exact (mul_dvd_mul_iff_right (by rcases hq with rfl | rfl | rfl <;> decide)).mp h1
    rcases hq with rfl | rfl | rfl <;> revert hqd <;> decide
  have h1 := isSubsetSum_add_one hdnot1 (S_base_coversHH3 q hq)
    (by rcases hq with rfl | rfl | rfl <;> decide) (by decide)
  have h2 := isSubsetSum_add_one hdnot2 h1
    (by rcases hq with rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl <;> omega)
  have hsub : insert (q ^ 2 * 1155) (insert (q ^ 2 * 385) (1155 * 1201 * q).divisors) ⊆
      (1155 * 1201 * q ^ 2).divisors := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_)
    · rw [Nat.mem_divisors]; exact ⟨⟨1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · rw [Nat.mem_divisors]; exact ⟨⟨3 * 1201, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
    · intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 ⟨q, by ring⟩, by rcases hq with rfl | rfl | rfl <;> decide⟩
  exact isSubsetSum_mono hsub (h2 x hx1 (by rcases hq with rfl | rfl | rfl <;> omega))
private lemma main_coreHH3 (q next : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) (hnext : next = q + 2)
    (e1 e2 p3 e3 p4 e4 : ℕ)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hnext_le : next ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbound : 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hweird : (1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) : False := by
  set n : ℕ := 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4
  have h1201 : Nat.Prime 1201 := by norm_num
  have hqp : q.Prime := by
    rcases hq with rfl | rfl | rfl
    · exact prime_1291
    · exact prime_1297
    · exact prime_1367
  have hq_ge : 1291 ≤ q := by omega
  have hp3_ge : 1293 ≤ p3 := by omega
  have hp4_ge : 1295 ≤ p4 := by omega
  have hn_pos : 0 < n := by positivity
  have hcop1 : Nat.Coprime 1155 (1201 ^ e1) :=
    (h1201.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right e1
  have hcop2 : Nat.Coprime (1155 * 1201 ^ e1) (q ^ e2) := by
    refine Nat.Coprime.pow_right e2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (hqp.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl | rfl <;> decide)).symm
    · exact ((h1201.coprime_iff_not_dvd.mpr (by rcases hq with rfl | rfl | rfl <;> decide)).pow_left e1)
  have hcop3 : Nat.Coprime (1155 * 1201 ^ e1 * q ^ e2) (p3 ^ e3) := by
    refine Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact (hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
  have hcop4 : Nat.Coprime (1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := by
    refine Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact (hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e3
  have hsig_eq : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 (1201 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
      ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4) := by
    have h1 : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1]
    dsimp [n]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop4,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
        sigma_1155]
  have hb1 := sigma_prime_pow_bound 1201 e1 h1201
  have hb2 := sigma_prime_pow_bound q e2 hqp
  have hb3 := sigma_prime_pow_bound p3 e3 hp3
  have hb4 := sigma_prime_pow_bound p4 e4 hp4
  have hsig_ub : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * (∑ i ∈ n.divisors, i) <
      2304 * 1201 * q * p3 * p4 * n := by
    rw [hsig_eq]
    have hmul : (1200 * ArithmeticFunction.sigma 1 (1201 ^ e1)) *
        ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
        ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
        ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4)) <
        (1201 * 1201 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      exact Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt hb1 hb2) hb3) hb4
    have hmul2 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 1155 * 2304)
    have hL : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) *
        (2304 * ArithmeticFunction.sigma 1 (1201 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
          ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4)) =
        1155 * 2304 * ((1200 * ArithmeticFunction.sigma 1 (1201 ^ e1)) *
          ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
          ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
          ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4))) := by ring
    have hR : 2304 * 1201 * q * p3 * p4 * n =
        1155 * 2304 * ((1201 * 1201 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) := by
      dsimp [n]; ring
    rw [hL, hR]; exact hmul2
  have h2n_lt : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have hdiv := properDivisors_sum_add n hn_pos
    omega
  have hden_pos : 0 < 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hp4_lt : p4 < 7300 := by
    have h1 : 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
        2304 * 1201 * q * p3 * p4 * n :=
      lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
    have h2 : 2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) < 2304 * 1201 * q * p3 * p4 := by
      have h1' : (2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * n <
          (2304 * 1201 * q * p3 * p4) * n := by linarith
      exact Nat.lt_of_mul_lt_mul_right h1'
    have h4 : 2 * 1155 * 1200 * (q - 1) * (1292 * p3) * (p4 - 1) ≤
        1293 * (2 * 1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have : 1292 * p3 ≤ 1293 * (p3 - 1) := by omega
      have := Nat.mul_le_mul_left (2 * 1155 * 1200 * (q - 1) * (p4 - 1)) this
      linarith
    have h5 : 2 * 1155 * 1200 * (q - 1) * 1292 * (p4 - 1) * p3 <
        1293 * 2304 * 1201 * q * p4 * p3 := by
      have h2' := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 1293)
      linarith
    have h6 : 2 * 1155 * 1200 * (q - 1) * 1292 * (p4 - 1) < 1293 * 2304 * 1201 * q * p4 :=
      Nat.lt_of_mul_lt_mul_right h5
    rcases hq with rfl | rfl | rfl <;> omega
  have he12 : e1 + e2 ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ e1 + e2 := by omega
    have hpow : 1201 ^ 4 ≤ 1201 ^ e1 * q ^ e2 := by
      calc 1201 ^ 4 ≤ 1201 ^ (e1 + e2) := Nat.pow_le_pow_right (by decide) h4
        _ = 1201 ^ e1 * 1201 ^ e2 := pow_add 1201 e1 e2
        _ ≤ 1201 ^ e1 * q ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e2)
    have hp3p4 : 1293 * 1295 ≤ p3 ^ e3 * p4 ^ e4 := by
      have h1 : 1293 ≤ p3 ^ e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have h2 : 1295 ≤ p4 ^ e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      exact Nat.mul_le_mul h1 h2
    have hbig : 1155 * 1201 ^ 4 * (1293 * 1295) ≤ n := by
      dsimp [n]
      calc 1155 * 1201 ^ 4 * (1293 * 1295)
          ≤ 1155 * (1201 ^ e1 * q ^ e2) * (p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow) hp3p4
        _ = 1155 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h10 : 10 ^ 21 < 1155 * 1201 ^ 4 * (1293 * 1295) := by decide
    omega
  set R : ℕ := (∑ i ∈ n.divisors, i) - 2 * n
  have hR_tight : 10000 * R < 14 * n := by
    have hp3' : 1292 * p3 ≤ 1293 * (p3 - 1) := by omega
    have hp4' : 1294 * p4 ≤ 1295 * (p4 - 1) := by omega
    have hprod : 1292 * 1294 * (p3 * p4) ≤ 1293 * 1295 * ((p3 - 1) * (p4 - 1)) := by
      have := Nat.mul_le_mul hp3' hp4'; linarith
    have hc : 10000 * (2304 * 1201 * q) * (1293 * 1295) ≤
        20014 * (1155 * 1200 * (q - 1)) * (1292 * 1294) := by
      rcases hq with rfl | rfl | rfl <;> decide
    have hcoeff : 10000 * (2304 * 1201 * q * p3 * p4) ≤
        20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have hmul : (10000 * (2304 * 1201 * q * p3 * p4)) * (1292 * 1294) ≤
          (20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1))) * (1292 * 1294) := by
        calc _ = (10000 * (2304 * 1201 * q)) * (1292 * 1294 * (p3 * p4)) := by ring
          _ ≤ (10000 * (2304 * 1201 * q)) * (1293 * 1295 * ((p3 - 1) * (p4 - 1))) :=
              Nat.mul_le_mul_left _ hprod
          _ = (10000 * (2304 * 1201 * q) * (1293 * 1295)) * ((p3 - 1) * (p4 - 1)) := by ring
          _ ≤ (20014 * (1155 * 1200 * (q - 1)) * (1292 * 1294)) * ((p3 - 1) * (p4 - 1)) :=
              Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)
    have hlt : (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i) <
        (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20014 * n) := by
      have h10000 := Nat.mul_lt_mul_of_pos_left hsig_ub (by decide : 0 < 10000)
      calc (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i)
          = 10000 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1) * ∑ i ∈ n.divisors, i) := by ring
        _ < 10000 * (2304 * 1201 * q * p3 * p4 * n) := h10000
        _ = (10000 * (2304 * 1201 * q * p3 * p4)) * n := by ring
        _ ≤ (20014 * (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1))) * n := Nat.mul_le_mul_right n hcoeff
        _ = (1155 * 1200 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20014 * n) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig_3n : ∑ i ∈ n.divisors, i < 3 * n := by omega
  have hR_mod3 : R % 3 = 0 := by
    have hsig3 : 3 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨768 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hn3 : 3 ∣ n := by dsimp [n]; exact ⟨385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩
    omega
  have hR_mod9 : R % 9 ≠ 0 := by
    have hsig9 : 9 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨256 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have h3not : ¬ 3 ∣ 385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp3_3 : ¬ 3 ∣ p3 := fun h => by
        rcases (Nat.dvd_prime hp3).mp h with h1 | h1 <;> omega
      have hp4_3 : ¬ 3 ∣ p4 := fun h => by
        rcases (Nat.dvd_prime hp4).mp h with h1 | h1 <;> omega
      have h3p : Nat.Prime 3 := by decide
      intro h
      rcases h3p.dvd_mul.mp h with h | h
      · rcases h3p.dvd_mul.mp h with h | h
        · rcases h3p.dvd_mul.mp h with h | h
          · rcases h3p.dvd_mul.mp h with h | h
            · revert h; decide
            · exact absurd (h3p.dvd_of_dvd_pow h) (by decide)
          · exact absurd (h3p.dvd_of_dvd_pow h) (by rcases hq with rfl | rfl | rfl <;> decide)
        · exact hp3_3 (h3p.dvd_of_dvd_pow h)
      · exact hp4_3 (h3p.dvd_of_dvd_pow h)
    have hn9 : ¬ 9 ∣ 2 * n := by
      intro h9
      have h1 : 3 * 3 ∣ 3 * (2 * (385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
        have heq : 2 * n = 3 * (2 * (385 * 1201 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
          dsimp [n]; ring
        rwa [← heq]
      have h2 := (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp h1
      have h3p : Nat.Prime 3 := by decide
      rcases h3p.dvd_mul.mp h2 with h | h
      · revert h; decide
      · exact h3not h
    intro hR9
    have h9dvdR : 9 ∣ R := Nat.dvd_of_mod_eq_zero hR9
    have h9dvd2n : 9 ∣ 2 * n := by
      have heq : 2 * n = (∑ i ∈ n.divisors, i) - R := by omega
      rw [heq]
      exact Nat.dvd_sub hsig9 h9dvdR
    exact hn9 h9dvd2n
  apply not_weird_of_subsetSum_excess n hn_pos hweird hsig_3n
  set A : ℕ := 1155 * 1201 ^ e1 * q ^ e2
  have hA_pos : 0 < A := by positivity
  have hA_sub : (1155 * 1201 * q).divisors ⊆ A.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    refine ⟨dvd_trans hz.1 ?_, by omega⟩
    dsimp [A]
    have h1 : 1201 ∣ 1201 ^ e1 := dvd_pow_self 1201 (by omega)
    have h2 : q ∣ q ^ e2 := dvd_pow_self q (by omega)
    have := mul_dvd_mul (mul_dvd_mul_left 1155 h1) h2
    simpa [mul_assoc] using this
  have hAn_sub : A.divisors ⊆ n.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    exact ⟨dvd_trans hz.1 ⟨p3 ^ e3 * p4 ^ e4, by dsimp [n, A]; ring⟩, by omega⟩
  have hR_even : R % 2 = 0 := by
    have hsig2 : 2 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨1152 * ArithmeticFunction.sigma 1 (1201 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    omega
  by_cases hR_small : R < 4800
  · exact isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans (hA_sub.trans hAn_sub))
      (S_abc_small_mod3HH3 q hq R hR_small hR_mod3 hR_mod9 hR_even)
  · have hA_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b' := by
      intro b hb
      rcases S_abc_gap5HH3 q hq b hb with ⟨b', h1, h2, h3⟩
      exact ⟨b', h1, h2, isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) h3⟩
    have hp3_ndvd : ¬ p3 ∣ A := by
      intro hd
      have h1 : p3 ∣ Nat.gcd A (p3 ^ e3) := Nat.dvd_gcd hd (dvd_pow_self p3 (by omega))
      rw [hcop3.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hp4_ndvd : ¬ p4 ∣ A * p3 ^ e3 := by
      intro hd
      have h1 : p4 ∣ Nat.gcd (A * p3 ^ e3) (p4 ^ e4) := Nat.dvd_gcd hd (dvd_pow_self p4 (by omega))
      rw [hcop4.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hAp3_gap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p3 ^ e3).divisors b' := by
      intro b hb
      rcases hA_gap b hb with ⟨b', h1, h2, h3⟩
      refine ⟨b', h1, h2, isSubsetSum_mono ?_ h3⟩
      intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp3.ne_zero)⟩
    have hn_eq : n = A * p3 ^ e3 * p4 ^ e4 := rfl
    have hp3_pow1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
    rw [hn_eq]
    have hcases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 1700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_coversHH3 q hq
      have h1 := prop_prime_pow A p3 e3 1700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 1700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 1700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 1700000000 ≤ 1700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (1700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 1700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 1700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 1700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 1700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (1700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e1HH3 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
    · have hA_cov : ∀ x, 4800 ≤ x → x ≤ 3700000000 → isSubsetSum A.divisors x := by
        simpa [A] using S_base_ext_e2HH3 q hq
      have h1 := prop_prime_pow A p3 e3 3700000000 hA_pos hp3 hp3_ndvd (by decide) (by omega) hA_cov hA_gap
      have hU1 : 4800 ≤ 3700000000 * p3 ^ e3 := le_trans (by decide) (Nat.le_mul_of_pos_right _ hp3_pow1)
      have hS1 : 6 * p4 ≤ 3700000000 * p3 ^ e3 - 4800 + 1 := by
        have hle : 3700000000 ≤ 3700000000 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
        omega
      have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (3700000000 * p3 ^ e3) (by positivity) hp4 hp4_ndvd hU1 hS1 h1 hAp3_gap
      have hR_le : R ≤ 3700000000 * p3 ^ e3 * p4 ^ e4 := by
        have hA_le : 14 * A ≤ 10000 * 3700000000 := by dsimp [A]; rcases hq with rfl | rfl | rfl <;> decide
        have h1' : 10000 * R < (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := by
          calc 10000 * R < 14 * n := hR_tight
            _ = (14 * A) * (p3 ^ e3 * p4 ^ e4) := by rw [hn_eq]; ring
            _ ≤ (10000 * 3700000000) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hA_le
        have h2' : 10000 * R < 10000 * (3700000000 * p3 ^ e3 * p4 ^ e4) := by linarith
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2')
      exact h2 R (by omega) hR_le
lemma solve_closes_1201HH3 (q next : ℕ) (hq : q = 1291 ∨ q = 1297 ∨ q = 1367) (hnext : next = q + 2) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(q,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, hx6e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5, x6] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
      1155 * 1201 ^ x5.2 * q ^ x6.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact main_coreHH3 q next hq hnext x5.2 x6.2 y1.1 y1.2 y2.1 y2.2
    hx5e hx6e hy1e hy2e hy1p hy2p hy1c hy2c hbound hweird
end ProofErdos470
theorem sub_H3_2db31b67 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1.H3 :=
  ProofErdos470.solve_closes_1201HH3 1367 1369 (Or.inr (Or.inr rfl)) rfl
end
section
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1495 3 (10^21)) →
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1435 3 (10^21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1495 3 (10^21)
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1.H4 := fun connective covered => connective covered
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
end
section
open Finset
private lemma seedHH4 {r t : ℕ} (hr : 1193 ≤ r) (hr' : r ≤ 1367)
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
set_option maxHeartbeats 1400000 in
private lemma finishHH4 {r p q s X M : ℕ}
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
  have ba : band a 1158 := seedHH4 lr hr rt qr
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
private lemma arithmeticHH4 {r p q s a b c d : ℕ}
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
  refine finishHH4 (q:=q) cm hm sx S top lr hr gap ht (by omega) (by omega) (by omega) qr ?_ ?_ ?_ _ rfl hw.1.pos he hw
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hc.ne') _) _
set_option maxHeartbeats 1000000 in
theorem sub_H1_3f50b932 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  by_cases high : 1495 ≤ p
  · refine outer _ _ ⟨orig.1,?_,orig.2.2⟩ pair
    simp only [List.foldr_cons, List.foldr_nil]
    exact ⟨high,tail⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw _
  have en : n = 1155 * (1201^a*p^b*q^c*s^d) := by simp [n]; ring
  rw [en] at hw hn
  refine arithmeticHH4 (r := 1201) R P Q S (by decide) (by decide) (by omega) (by omega) hs ?_ h4 ep eq es hn hw
  omega
end
section
open Finset
set_option maxHeartbeats 1000000 in
theorem sub_H2_3f50b932 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro xs ys h _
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
  rcases ht with ⟨hp, _, P, _, ep, hq, _, Q, _, eq, hs, _, S, _, es, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw _
  have en : n = 1155 * (1201^a*p^b*q^c*s^d) := by simp [n]; ring
  rw [en] at hw hn
  refine arithmeticHH4 (r := 1201) R P Q S (by decide) (by decide) (by omega) (by omega) hs ?_ h4 ep eq es hn hw
  omega
end
theorem sub_H4_2db31b67 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1.H4 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.main sub_H1_3f50b932 sub_H2_3f50b932
end
theorem sub_H4_55cc1f7a : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1.H4 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1.main sub_H1_2db31b67 sub_H2_2db31b67 sub_H3_2db31b67 sub_H4_2db31b67
end
theorem sub_H4_0bb488b0 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.H4 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1.main sub_H1_55cc1f7a sub_H2_55cc1f7a sub_H3_55cc1f7a sub_H4_55cc1f7a
end
theorem sub_H4 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1.H4 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.main sub_H1_0bb488b0 sub_H2_0bb488b0 sub_H3_0bb488b0 sub_H4_0bb488b0
end
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2.H3 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1.main sub_H1 sub_H2 sub_H3 sub_H4

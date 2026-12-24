import OMAReductions.R_oeis_a228947_R2_H3_R1_H2_R1

-- Credit: @chaselario
open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.sigma

private def ratio (p e : ℕ) : ℚ := ((p : ℚ) ^ (2 * e + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ (2 * e))

private lemma ratio_geom (p e : ℕ) (hp : 2 ≤ p) :
    ratio p e = (∑ i ∈ Finset.range (2 * e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ (2 * e) := by
  have hP : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hD : 0 < (p : ℚ) ^ (2 * e) := pow_pos (by linarith) _
  unfold ratio
  rw [← geom_sum_mul (p : ℚ) (2 * e + 1)]
  field_simp [sub_ne_zero.mpr hP.ne', hD.ne'] <;> ring

private lemma ratio_pos (p e : ℕ) (hp : 2 ≤ p) : 0 < ratio p e := by
  have hP : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [ratio_geom p e hp]
  exact div_pos (Finset.sum_pos (fun i _ => pow_pos hP i)
    ⟨0, Finset.mem_range.mpr (by omega)⟩) (pow_pos hP _)

private lemma ratio_alt (p e : ℕ) (hp : 2 ≤ p) :
    ratio p e = ((p : ℚ) - 1 / (p : ℚ) ^ (2 * e)) / ((p : ℚ) - 1) := by
  have hP : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hD : 0 < (p : ℚ) ^ (2 * e) := pow_pos (by linarith) _
  unfold ratio
  rw [pow_succ (p : ℚ) (2 * e)]
  field_simp [sub_ne_zero.mpr hP.ne', hD.ne'] <;> ring

private lemma ratio_mono (p : ℕ) (hp : 2 ≤ p) {e f : ℕ} (hef : e ≤ f) : ratio p e ≤ ratio p f := by
  have hP : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hD : 0 < (p : ℚ) ^ (2 * e) := pow_pos (by linarith) _
  have hpow : (p : ℚ) ^ (2 * e) ≤ (p : ℚ) ^ (2 * f) := pow_le_pow_right₀ hP.le (by omega)
  have hrec := one_div_le_one_div_of_le hD hpow
  rw [ratio_alt p e hp, ratio_alt p f hp]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hrec _) (by linarith)

private lemma ratio_upper (p e : ℕ) (hp : 2 ≤ p) : ratio p e ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hP : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  rw [ratio_alt p e hp]
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact sub_le_self _ (by positivity)

private theorem ratio_bound (p q u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hup : u ≤ p) (hvq : v ≤ q)
    (hbig : (35*u*v)^2 ≤ (24*(u-1)*(v-1))*(35*u*v)+(24*(u-1)*(v-1))^2) :
    (35*p*q)^2 ≤ (24*(p-1)*(q-1))*(35*p*q)+(24*(p-1)*(q-1))^2 := by
  have hp : 1 ≤ p := hu.trans hup
  have hq : 1 ≤ q := hv.trans hvq
  have hpu : (u-1)*p ≤ (p-1)*u := by
    have h1 : (u-1)*p + p = u*p := calc
      _ = ((u-1)+1)*p := by ring
      _ = _ := by rw [Nat.sub_add_cancel hu]
    have h2 : (p-1)*u + u = u*p := calc
      _ = ((p-1)+1)*u := by ring
      _ = _ := by rw [Nat.sub_add_cancel hp, Nat.mul_comm p u]
    omega
  have hqv : (v-1)*q ≤ (q-1)*v := by
    have h1 : (v-1)*q + q = v*q := calc
      _ = ((v-1)+1)*q := by ring
      _ = _ := by rw [Nat.sub_add_cancel hv]
    have h2 : (q-1)*v + v = v*q := calc
      _ = ((q-1)+1)*v := by ring
      _ = _ := by rw [Nat.sub_add_cancel hq, Nat.mul_comm q v]
    omega
  let N := 24*(p-1)*(q-1)
  let D := 35*p*q
  let A := 24*(u-1)*(v-1)
  let B := 35*u*v
  change B^2 ≤ A*B+A^2 at hbig
  change D^2 ≤ N*D+N^2
  have hcross : A*D ≤ N*B := by
    calc A*D = 840 * (((u-1)*p)*((v-1)*q)) := by dsimp [A,D]; ring
      _ ≤ 840 * (((p-1)*u)*((q-1)*v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hpu hqv)
      _ = N*B := by dsimp [N,B]; ring
  have hscaled : D^2*B^2 ≤ (N*D+N^2)*B^2 := calc
    D^2*B^2 ≤ D^2*(A*B+A^2) := Nat.mul_le_mul_left _ hbig
    _ = (A*D)*(B*D)+(A*D)*(A*D) := by ring
    _ ≤ (N*B)*(B*D)+(N*B)*(N*B) := Nat.add_le_add (Nat.mul_le_mul_right _ hcross) (Nat.mul_le_mul hcross hcross)
    _ = (N*D+N^2)*B^2 := by ring
  have hB : 0 < B := by dsimp [B]; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact le_of_not_gt (fun hh => (not_lt_of_ge hscaled) (Nat.mul_lt_mul_of_pos_right hh (pow_pos hB 2)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem support_bound (m : ℕ) (hodd : Odd m) (hcard : m.primeFactors.card = 4)
    (h3 : ¬ 3 ∣ m) (h5 : 5 ∣ m) (h7 : 7 ∣ m)
    (hgold : m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ p < q ∧ p < 18 ∧ q < 120 ∧
      m.primeFactors = {5,7,p,q} ∧
      let N := 24*(p-1)*(q-1); let D := 35*p*q; N*D+N*N < D*D := by
  have hm : m ≠ 0 := by
    rintro rfl
    norm_num at hodd
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have h2 : ¬ 2 ∣ m := by
    rintro ⟨a,ha⟩
    rcases hodd with ⟨b,hb⟩
    omega
  have h5m : 5 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hm⟩
  have h7m : 7 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h7,hm⟩
  have h7e : 7 ∈ m.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by norm_num,h7m⟩
  have hecard : ((m.primeFactors.erase 5).erase 7).card = 2 := by
    rw [Finset.card_erase_of_mem h7e, Finset.card_erase_of_mem h5m, hcard]
  obtain ⟨x,y,hxy,hxyset⟩ := Finset.card_eq_two.mp hecard
  let p := min x y
  let q := max x y
  have hpq : p < q := by
    dsimp [p,q]
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]; omega
    · rw [min_eq_right h,max_eq_left h]; omega
  have hpair : (m.primeFactors.erase 5).erase 7 = {p,q} := by
    rw [hxyset]
    dsimp [p,q]
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,Finset.pair_comm]
  have hpE : p ∈ (m.primeFactors.erase 5).erase 7 := by rw [hpair]; simp
  have hqE : q ∈ (m.primeFactors.erase 5).erase 7 := by rw [hpair]; simp
  have hlarge (r : ℕ) (hr : r ∈ (m.primeFactors.erase 5).erase 7) : r.Prime ∧ 11 ≤ r := by
    obtain ⟨hne7,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨hne5,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨hrP,hrD,_⟩ := Nat.mem_primeFactors.mp hr
    refine ⟨hrP,?_⟩
    have hne2 : r ≠ 2 := by intro h; exact h2 (h ▸ hrD)
    have hne3 : r ≠ 3 := by intro h; exact h3 (h ▸ hrD)
    have hr2 := hrP.two_le
    by_contra hsmall
    have hr10 : r ≤ 10 := by omega
    interval_cases r <;> first | omega | exact absurd hrP (by decide)
  obtain ⟨hp,hp11⟩ := hlarge p hpE
  obtain ⟨hq,hq11⟩ := hlarge q hqE
  have hS : m.primeFactors = {5,7,p,q} := calc
    m.primeFactors = insert 5 (m.primeFactors.erase 5) := (Finset.insert_erase h5m).symm
    _ = insert 5 (insert 7 ((m.primeFactors.erase 5).erase 7)) := congrArg (insert 5) (Finset.insert_erase h7e).symm
    _ = _ := by rw [hpair]
  have h5rest : 5 ∉ ({7,p,q} : Finset ℕ) := by
    simp [show 5 ≠ p by omega,show 5 ≠ q by omega]
  have h7rest : 7 ∉ ({p,q} : Finset ℕ) := by
    simp [show 7 ≠ p by omega,show 7 ≠ q by omega]
  have hprest : p ∉ ({q} : Finset ℕ) := by simp [ne_of_lt hpq]
  have hform := Nat.totient_mul_prod_primeFactors m
  simp only [hS,Finset.prod_insert h5rest,Finset.prod_insert h7rest,Finset.prod_insert hprest,Finset.prod_singleton] at hform
  let N := 24*(p-1)*(q-1)
  let D := 35*p*q
  have hrel : m.totient * D = m * N := by
    dsimp [D,N]
    norm_num at hform
    first | linear_combination hform | nlinarith only [hform]
  have hD : 0 < D := by dsimp [D]; exact Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos
  have hscaled : (m*m)*(N*D+N*N) < (m*m)*(D*D) := calc
    (m*m)*(N*D+N*N) = (m*D)*(m*N)+(m*N)*(m*N) := by ring
    _ = (m*D)*(m.totient*D)+(m.totient*D)*(m.totient*D) := by rw [← hrel]
    _ = (m*m.totient+m.totient^2)*(D*D) := by ring
    _ < m^2*(D*D) := Nat.mul_lt_mul_of_pos_right hgold (Nat.mul_pos hD hD)
    _ = (m*m)*(D*D) := by ring
  have hND : N*D+N*N < D*D := by
    by_contra hn
    have hc := Nat.mul_le_mul_left (m*m) (le_of_not_gt hn)
    exact (not_lt_of_ge hc) hscaled
  have hp18 : p < 18 := by
    by_contra h
    have hp19 : 19 ≤ p := by
      by_contra hh
      have he : p = 18 := by omega
      rw [he] at hp
      norm_num at hp
    have hq21 : 21 ≤ q := by
      by_contra hh
      have he : q = 20 := by omega
      rw [he] at hq
      norm_num at hq
    have hb := ratio_bound p q 19 21 (by norm_num) (by norm_num) hp19 hq21 (by norm_num)
    change D^2 ≤ N*D+N^2 at hb
    simp only [pow_two] at hb
    exact (not_lt_of_ge hb) hND
  have hq120 : q < 120 := by
    by_contra h
    have hb := ratio_bound p q 11 120 (by norm_num) (by norm_num) hp11 (by omega) (by norm_num)
    change D^2 ≤ N*D+N^2 at hb
    simp only [pow_two] at hb
    exact (not_lt_of_ge hb) hND
  exact ⟨p,q,hp,hq,hp11,hpq,hp18,hq120,hS,hND⟩

private def loN (p : ℕ) (i : Fin 3) : ℕ := p ^ (2 * (i.val + 1) + 1) - 1
private def loD (p : ℕ) (i : Fin 3) : ℕ := (p - 1) * p ^ (2 * (i.val + 1))
private def hiN (p : ℕ) (i : Fin 3) : ℕ := if i.val = 2 then p else loN p i
private def hiD (p : ℕ) (i : Fin 3) : ℕ := if i.val = 2 then p - 1 else loD p i

private def numR (p q : ℕ) : ℕ := 24 * (p - 1) * (q - 1)
private def denR (p q : ℕ) : ℕ := 35 * p * q
private def prod4 {R : Type*} [Mul R] (a b c d : R) : R := a * b * c * d

private abbrev box (p q : ℕ) (a b c d : Fin 3) : Prop :=
  (denR p q + numR p q) * prod4 (loD 5 a) (loD 7 b) (loD p c) (loD q d) <
    denR p q * prod4 (loN 5 a) (loN 7 b) (loN p c) (loN q d) ∨
  denR p q * prod4 (hiN 5 a) (hiN 7 b) (hiN p c) (hiN q d) <
    (denR p q + numR p q) * prod4 (hiD 5 a) (hiD 7 b) (hiD p c) (hiD q d)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem supports11 (q : ℕ) (hq : q < 120) (hprime : q.Prime) (hlt : 11 < q)
    (hgold : numR 11 q * denR 11 q + numR 11 q ^ 2 < denR 11 q ^ 2) :
    q ∈ ({13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  have hc : ∀ t : Fin 120, t.val.Prime → 11 < t.val →
      numR 11 t.val * denR 11 t.val + numR 11 t.val ^ 2 < denR 11 t.val ^ 2 →
      t.val ∈ ({13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
    decide +kernel
  exact hc ⟨q, hq⟩ hprime hlt hgold

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem supports13 (q : ℕ) (hq : q < 120) (hprime : q.Prime) (hlt : 13 < q)
    (hgold : numR 13 q * denR 13 q + numR 13 q ^ 2 < denR 13 q ^ 2) :
    q ∈ ({17, 19, 23, 29, 31, 37, 41} : Finset ℕ) := by
  have hc : ∀ t : Fin 120, t.val.Prime → 13 < t.val →
      numR 13 t.val * denR 13 t.val + numR 13 t.val ^ 2 < denR 13 t.val ^ 2 →
      t.val ∈ ({17, 19, 23, 29, 31, 37, 41} : Finset ℕ) := by
    decide +kernel
  exact hc ⟨q, hq⟩ hprime hlt hgold

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem supports17 (q : ℕ) (hq : q < 120) (hprime : q.Prime) (hlt : 17 < q)
    (hgold : numR 17 q * denR 17 q + numR 17 q ^ 2 < denR 17 q ^ 2) :
    q ∈ ({19, 23} : Finset ℕ) := by
  have hc : ∀ t : Fin 120, t.val.Prime → 17 < t.val →
      numR 17 t.val * denR 17 t.val + numR 17 t.val ^ 2 < denR 17 t.val ^ 2 →
      t.val ∈ ({19, 23} : Finset ℕ) := by
    decide +kernel
  exact hc ⟨q, hq⟩ hprime hlt hgold

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem all_boxes (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp11 : 11 ≤ p) (hp18 : p < 18) (hpq : p < q) (hq120 : q < 120)
    (hgold : numR p q * denR p q + numR p q ^ 2 < denR p q ^ 2) :
    ∀ a b c d : Fin 3, box p q a b c d := by
  have hp' : p = 11 ∨ p = 13 ∨ p = 17 := by
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  rcases hp' with rfl | rfl | rfl
  · have hmem := supports11 q hq120 hq hpq hgold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have hmem := supports13 q hq120 hq hpq hgold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have hmem := supports17 q hq120 hq hpq hgold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> decide +kernel

private lemma lod_pos (p : ℕ) (hp : 2 ≤ p) (i : Fin 3) : 0 < loD p i := by
  unfold loD
  exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

private lemma hid_pos (p : ℕ) (hp : 2 ≤ p) (i : Fin 3) : 0 < hiD p i := by
  unfold hiD
  split
  · omega
  · exact lod_pos p hp i

private lemma lo_eq_ratio (p : ℕ) (hp : 2 ≤ p) (i : Fin 3) :
    (loN p i : ℚ) / (loD p i : ℚ) = ratio p (i.val + 1) := by
  have hp1 : 1 ≤ p := by omega
  have hpow : 0 < p ^ (2 * (i.val + 1) + 1) := pow_pos (by omega) _
  have hpw : 1 ≤ p ^ (2 * (i.val + 1) + 1) := by omega
  simp only [loN, loD, ratio, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_sub hpw, Nat.cast_one]

private lemma box_bounds (p e : ℕ) (hp : 2 ≤ p) (he : 0 < e) :
    ∃ i : Fin 3, (loN p i : ℚ) / (loD p i : ℚ) ≤ ratio p e ∧
      ratio p e ≤ (hiN p i : ℚ) / (hiD p i : ℚ) := by
  by_cases h : e < 3
  · let i : Fin 3 := ⟨e - 1, by omega⟩
    have heq : i.val + 1 = e := by dsimp [i]; omega
    have hi : i.val ≠ 2 := by dsimp [i]; omega
    refine ⟨i, ?_, ?_⟩
    · rw [lo_eq_ratio p hp i, heq] <;> exact le_rfl
    · rw [hiN, hiD, if_neg hi, if_neg hi, lo_eq_ratio p hp i, heq] <;> exact le_rfl
  · let i : Fin 3 := 2
    refine ⟨i, ?_, ?_⟩
    · rw [lo_eq_ratio p hp i]
      exact ratio_mono p hp (by change 3 ≤ e; omega)
    · simpa only [hiN, hiD, show i.val = 2 by rfl, if_true, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        using ratio_upper p e hp

private lemma prod4_le {a b c d A B C D : ℚ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) :
    prod4 a b c d ≤ prod4 A B C D := by
  unfold prod4
  have hA := ha0.trans ha
  have hB := hb0.trans hb
  have hC := hc0.trans hc
  exact mul_le_mul (mul_le_mul (mul_le_mul ha hb hb0 hA) hc hc0 (mul_nonneg hA hB))
    hd hd0 (mul_nonneg (mul_nonneg hA hB) hC)

private lemma box_impossible (p q e f g h : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hcert : ∀ a b c d : Fin 3, box p q a b c d) :
    prod4 (ratio 5 e) (ratio 7 f) (ratio p g) (ratio q h) ≠
      ((denR p q + numR p q : ℕ) : ℚ) / (denR p q : ℚ) := by
  obtain ⟨a, ha, ha'⟩ := box_bounds 5 e (by omega) he
  obtain ⟨b, hb, hb'⟩ := box_bounds 7 f (by omega) hf
  obtain ⟨c, hc, hc'⟩ := box_bounds p g hp hg
  obtain ⟨d, hd, hd'⟩ := box_bounds q h hq hh
  have hD : 0 < denR p q := by unfold denR; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hL := prod4_le (by positivity) (by positivity) (by positivity) (by positivity) ha hb hc hd
  have hU := prod4_le (ratio_pos 5 e (by omega)).le (ratio_pos 7 f (by omega)).le
    (ratio_pos p g hp).le (ratio_pos q h hq).le ha' hb' hc' hd'
  intro heq
  rw [heq] at hL hU
  have hld : 0 < prod4 (loD 5 a) (loD 7 b) (loD p c) (loD q d) := by
    unfold prod4
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (lod_pos 5 (by omega) a) (lod_pos 7 (by omega) b))
      (lod_pos p hp c)) (lod_pos q hq d)
  have hud : 0 < prod4 (hiD 5 a) (hiD 7 b) (hiD p c) (hiD q d) := by
    unfold prod4
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hid_pos 5 (by omega) a) (hid_pos 7 (by omega) b))
      (hid_pos p hp c)) (hid_pos q hq d)
  have hL' : ((prod4 (loN 5 a) (loN 7 b) (loN p c) (loN q d) : ℕ) : ℚ) /
      ((prod4 (loD 5 a) (loD 7 b) (loD p c) (loD q d) : ℕ) : ℚ) ≤
      ((denR p q + numR p q : ℕ) : ℚ) / (denR p q : ℚ) := by
    simpa only [prod4, Nat.cast_mul, div_mul_div_comm] using hL
  have hU' : ((denR p q + numR p q : ℕ) : ℚ) / (denR p q : ℚ) ≤
      ((prod4 (hiN 5 a) (hiN 7 b) (hiN p c) (hiN q d) : ℕ) : ℚ) /
      ((prod4 (hiD 5 a) (hiD 7 b) (hiD p c) (hiD q d) : ℕ) : ℚ) := by
    simpa only [prod4, Nat.cast_mul, div_mul_div_comm] using hU
  have hl := (div_le_div_iff₀ (by exact_mod_cast hld) (by exact_mod_cast hD)).mp hL'
  have hu := (div_le_div_iff₀ (by exact_mod_cast hD) (by exact_mod_cast hud)).mp hU'
  have hlN : prod4 (loN 5 a) (loN 7 b) (loN p c) (loN q d) * denR p q ≤
      (denR p q + numR p q) * prod4 (loD 5 a) (loD 7 b) (loD p c) (loD q d) := by exact_mod_cast hl
  have huN : (denR p q + numR p q) * prod4 (hiD 5 a) (hiD 7 b) (hiD p c) (hiD q d) ≤
      prod4 (hiN 5 a) (hiN 7 b) (hiN p c) (hiN q d) * denR p q := by exact_mod_cast hu
  rcases hcert a b c d with hlt | hlt
  · rw [Nat.mul_comm (denR p q)] at hlt
    exact (not_lt_of_ge hlN) hlt
  · rw [Nat.mul_comm (denR p q)] at hlt
    exact (not_lt_of_ge huN) hlt

private lemma sigma_ratio_product (m : ℕ) (hm : 0 < m) :
    (ArithmeticFunction.sigma 1 (m ^ 2) : ℚ) / (m : ℚ) ^ 2 =
      ∏ p ∈ m.primeFactors, ratio p (m.factorization p) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm.ne'
  have hs : (ArithmeticFunction.sigma 1 (m ^ 2) : ℚ) =
      ∏ p ∈ m.primeFactors, ∑ k ∈ Finset.range (2 * m.factorization p + 1), (p : ℚ) ^ k := by
    have h := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hm2
    simp only [mul_one, one_mul, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
      Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0)] at h
    exact_mod_cast h
  have hdNat : m ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
    calc
      m ^ 2 = ∏ p ∈ (m ^ 2).primeFactors, p ^ ((m ^ 2).factorization p) :=
        Nat.prod_primeFactors_pow_factorization hm2
      _ = _ := by
        rw [Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0)]
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hd : (m : ℚ) ^ 2 = ∏ p ∈ m.primeFactors, (p : ℚ) ^ (2 * m.factorization p) := by
    exact_mod_cast hdNat
  rw [hs, hd, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  exact (ratio_geom p (m.factorization p) (Nat.prime_of_mem_primeFactors hp).two_le).symm

private lemma totient_ratio_product (m : ℕ) (hm : 0 < m) :
    (Nat.totient m : ℚ) / (m : ℚ) = ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Nat.totient_eq_mul_prod_factors m, mul_div_cancel_left₀ _ hq]

private lemma totient_ratio_sq (m : ℕ) (hm : 0 < m) :
    (Nat.totient (m ^ 2) : ℚ) / (m : ℚ) ^ 2 = (Nat.totient m : ℚ) / (m : ℚ) := by
  have h := totient_ratio_product (m ^ 2) (pow_pos hm 2)
  rw [Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0)] at h
  rw [totient_ratio_product m hm]
  simpa only [Nat.cast_pow] using h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a228947_R2_H3_R1_H2_R1.H1 := by
  intro m hodd hcard h3 h5 h7 _ hgold heq
  have hm : 0 < m := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨p, q, hp, hq, hp11, hpq, hp18, hq120, hS, hN⟩ :=
    support_bound m hodd hcard h3 h5 h7 hgold
  have hpp : 2 ≤ p := hp.two_le
  have hqq : 2 ≤ q := hq.two_le
  have hN' : numR p q * denR p q + numR p q ^ 2 < denR p q ^ 2 := by
    simpa only [numR, denR, pow_two] using hN
  have hcert := all_boxes p q hp hq hp11 hp18 hpq hq120 hN'
  have hProd (F : ℕ → ℚ) : ∏ r ∈ m.primeFactors, F r =
      prod4 (F 5) (F 7) (F p) (F q) := by
    rw [hS]
    simp [Finset.prod_insert, prod4, show (5 : ℕ) ≠ 7 by decide,
      show 5 ≠ p by omega, show 5 ≠ q by omega,
      show 7 ≠ p by omega, show 7 ≠ q by omega, ne_of_lt hpq] <;> ring
  have hExp (r : ℕ) (hr : r ∈ m.primeFactors) : 0 < m.factorization r :=
    Nat.pos_of_ne_zero (by rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
  have e5 := hExp 5 (by rw [hS]; simp)
  have e7 := hExp 7 (by rw [hS]; simp)
  have ep := hExp p (by rw [hS]; simp)
  have eq' := hExp q (by rw [hS]; simp)
  have ht := totient_ratio_product m hm
  rw [hProd] at ht
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hDnat : 0 < denR p q := by unfold denR; exact Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos
  have hD : (denR p q : ℚ) ≠ 0 := by exact_mod_cast hDnat.ne'
  have ht' : (Nat.totient m : ℚ) / (m : ℚ) = (numR p q : ℚ) / (denR p q : ℚ) := by
    rw [ht]
    unfold numR denR prod4
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
    field_simp [hp0, hq0] <;> ring
  have hc : (ArithmeticFunction.sigma 1 (m ^ 2) : ℚ) =
      (m : ℚ) ^ 2 + (Nat.totient (m ^ 2) : ℚ) := by exact_mod_cast heq
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hEq : (ArithmeticFunction.sigma 1 (m ^ 2) : ℚ) / (m : ℚ) ^ 2 =
      1 + (Nat.totient m : ℚ) / (m : ℚ) := by
    rw [hc, add_div, div_self (pow_ne_zero _ hmq), totient_ratio_sq m hm]
  rw [sigma_ratio_product m hm, hProd, ht'] at hEq
  have hfinal : prod4 (ratio 5 (m.factorization 5)) (ratio 7 (m.factorization 7))
      (ratio p (m.factorization p)) (ratio q (m.factorization q)) =
      ((denR p q + numR p q : ℕ) : ℚ) / (denR p q : ℚ) := by
    rw [hEq]
    push_cast
    field_simp [hD] <;> ring
  exact box_impossible p q _ _ _ _ hpp hqq e5 e7 ep eq' hcert hfinal


import FormalConjectures.ErdosProblems.«319»

open Finset Filter Real Chebyshev
open scoped BigOperators Topology

private def prs (u v : ℕ) := (Ioc u v).filter Nat.Prime
private noncomputable def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, 1 / (p : ℝ)
private def spanQ (S : Finset ℕ) (r : ℚ) : Prop := ∃ z : ℕ → ℤ, r = ∑ d ∈ S, (z d : ℚ) / d
private def halfT (N p q : ℕ) := N / (8 * (p * q))
private def cof (N p q j : ℕ) := 2 * (halfT N p q + j) + 1
private def oddPool (L : ℕ) := (Icc 2 L).filter Odd
private def pkt (j K u : ℕ) : Finset ℕ := u.bitIndices.toFinset.image fun b => j * 2 ^ (K - b)
private def isMin (B : Finset ℕ) : Prop :=
  ∃ δ : ℕ → ℤˣ, (∑ n ∈ B, (δ n : ℚ) / n) = 0 ∧ ∀ B' ⊂ B, B'.Nonempty → (∑ n ∈ B', (δ n : ℚ) / n) ≠ 0

private lemma cut_prs {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : prs a c = prs a b ∪ prs b c := by
  ext x; simp only [prs, mem_filter, mem_Ioc, mem_union]; by_cases hp : x.Prime <;> simp [hp]; omega

private lemma sep_prs (a b c : ℕ) : Disjoint (prs a b) (prs b c) := by
  rw [disjoint_left]; simp [prs]; omega

private lemma shell : ∀ᶠ j : ℕ in atTop, 1 ≤ 64 * ((j : ℝ) + 1) * mass (prs (16 ^ j) (16 ^ (j + 1))) := by
  have hth : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ theta n := by
    obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
    filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * (|C| + 4)),
      eventually_ge_atTop 1] with n hn _
    change 4 * (|C| + 4) ≤ √(n : ℝ) at hn
    have h := psi_ge n; have h' := hC n; have hnn : 0 ≤ (n : ℝ) := by positivity
    have e := sq_sqrt hnn; have ep := sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
    have hp := sqrt_nonneg (n : ℝ); have hpp := sqrt_nonneg ((n : ℝ) + 1)
    have hl := log_le_sub_one_of_pos (sqrt_pos.2 (show 0 < (n : ℝ) + 1 by positivity))
    rw [log_sqrt (by positivity)] at hl
    nlinarith [log_two_gt_d9, mul_le_mul_of_nonneg_right (le_abs_self C) hp,
      mul_le_mul_of_nonneg_right hn hp, mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ log 2 by linarith [log_two_gt_d9]) hnn]
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 16)).comp (tendsto_add_atTop_nat 1)).eventually hth] with j hj
  let x : ℕ := 16 ^ j; let y : ℕ := 16 ^ (j + 1)
  change (y : ℝ) / 4 ≤ theta y at hj
  have hye : (y : ℝ) = 16 * x := by exact_mod_cast (show y = 16 * x by dsimp [x, y]; ring)
  have hpos : 0 < x := by positivity
  have hxy' : x ≤ y := by dsimp [x, y]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx := theta_le_log4_mul_x (x := (x : ℝ)) (by positivity)
  have h4 : log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num; linarith [log_two_lt_d9]
  have e (n : ℕ) : theta n = ∑ p ∈ prs 0 n, log p := by simp [theta, prs]
  rw [e, cut_prs (Nat.zero_le x) hxy', sum_union (sep_prs ..)] at hj; rw [e] at hx
  have hlo : (x : ℝ) ≤ ∑ p ∈ prs x y, log p := by
    rw [hye] at hj; nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ (x : ℝ) by positivity)]
  have hup : ∑ p ∈ prs x y, log p ≤ (y : ℝ) * log y * mass (prs x y) := by
    rw [mass, mul_sum]; refine sum_le_sum fun p hp => ?_
    obtain ⟨hp', hpr⟩ := mem_filter.1 hp; have hpy := (mem_Ioc.1 hp').2
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    have hyp : (p : ℝ) ≤ y := by exact_mod_cast hpy
    rw [mul_one_div, le_div_iff₀ hp0]
    exact (mul_le_mul_of_nonneg_right (log_le_log hp0 hyp) hp0.le).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hyp (log_nonneg (by exact_mod_cast hpr.one_le.trans hpy)))
  have hylog : log y ≤ 4 * ((j : ℝ) + 1) := by
    dsimp [y]; push_cast; rw [log_pow]
    have h16 : log 16 ≤ 4 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num; linarith [log_two_lt_d9]
    push_cast; nlinarith [mul_le_mul_of_nonneg_right h16 (show 0 ≤ (j : ℝ) + 1 by positivity)]
  have hm : 0 ≤ mass (prs x y) := sum_nonneg fun _ _ => by positivity
  have htot := hlo.trans (hup.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hylog (Nat.cast_nonneg y)) hm))
  rw [hye] at htot
  exact le_of_mul_le_mul_left (a := (x : ℝ)) (by convert htot using 1 <;> ring) (by positivity)

private lemma window {k b : ℕ} (hk : 0 < k) (hb : 1 ≤ b) (hb' : b ≤ 8)
    (hj : ∀ j ≥ k, 1 ≤ 64 * ((j : ℝ) + 1) * mass (prs (16 ^ j) (16 ^ (j + 1)))) :
    (1 : ℝ) / 576 ≤ mass (prs (16 ^ (b * k)) (16 ^ ((b + 1) * k))) := by
  let a := b * k
  have hind : ∀ l ≤ k, (l : ℝ) ≤ 576 * k * mass (prs (16 ^ a) (16 ^ (a + l))) := by
    intro l; induction l with
    | zero => intro _; simp [mass, prs]
    | succ l ih =>
      intro hl
      have hstep := hj (a + l) (by dsimp [a]; nlinarith)
      have hnon : 0 ≤ mass (prs (16 ^ (a + l)) (16 ^ (a + l + 1))) := sum_nonneg fun _ _ => by positivity
      have hreal : 64 * ((a + l : ℕ) + 1 : ℝ) ≤ 576 * k := by
        exact_mod_cast (show 64 * (a + l + 1) ≤ 576 * k by dsimp [a]; nlinarith)
      change ((l + 1 : ℕ) : ℝ) ≤ 576 * k * mass (prs (16 ^ a) (16 ^ (a + l + 1)))
      rw [cut_prs (b := 16 ^ (a + l)) (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)),
        mass, sum_union (sep_prs ..)]
      change (l + 1 : ℕ) ≤ 576 * k * (mass _ + mass _)
      have hg := mul_le_mul_of_nonneg_right hreal hnon
      push_cast at hstep hg ⊢; nlinarith [ih (by omega)]
  rw [show (b + 1) * k = a + k by dsimp [a]; ring]
  exact le_of_mul_le_mul_left (a := (k : ℝ))
    (by convert mul_le_mul_of_nonneg_left (hind k le_rfl) (by positivity : (0 : ℝ) ≤ 1 / 576) using 1 <;> ring) (by positivity)

private lemma rep_comb {S : Finset ℕ} {r s : ℚ} (hr : spanQ S r) (hs : spanQ S s) (a b : ℤ) :
    spanQ S (a * r + b * s) := by
  obtain ⟨u, rfl⟩ := hr; obtain ⟨v, rfl⟩ := hs
  exact ⟨fun n => a * u n + b * v n, by rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by push_cast; ring⟩

private lemma rep_coprime {S : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b)
    (ra : spanQ S (1 / a)) (rb : spanQ S (1 / b)) : spanQ S (1 / ((a * b : ℕ) : ℚ)) := by
  have e := Nat.gcd_eq_gcd_ab a b; rw [h] at e
  have e' : (1 : ℚ) = a * a.gcdA b + b * a.gcdB b := by exact_mod_cast e
  convert rep_comb ra rb (a.gcdB b) (a.gcdA b) using 1
  push_cast; field_simp; all_goals linarith

private lemma cof_bds {T p q j : ℕ} (hT : 16 ≤ T) (hp : T ^ 6 < p ∧ p ≤ T ^ 7) (hq : T ^ 8 < q ∧ q ≤ T ^ 9)
    (hj : j < halfT (T ^ 18) p q) :
    0 < cof (T ^ 18) p q j ∧ cof (T ^ 18) p q j < T ^ 6 ∧
    T ^ 18 ≤ 8 * (p * q * cof (T ^ 18) p q j) ∧ p * q * cof (T ^ 18) p q j ≤ T ^ 18 := by
  let N := T ^ 18; let h := halfT N p q
  have hg : 8 * (p * q) ≤ N := calc
    _ ≤ 8 * (T ^ 7 * T ^ 9) := by gcongr <;> omega
    _ ≤ T ^ 2 * (T ^ 7 * T ^ 9) := by gcongr; nlinarith
    _ = N := by dsimp [N]; ring
  have hdiv := Nat.div_mul_le_self N (8 * (p * q))
  have hrem := Nat.lt_div_mul_add (a := N) (by have := Nat.mul_pos (show 0 < p by omega) (show 0 < q by omega); omega : 0 < 8 * (p * q))
  change h * (8 * (p * q)) ≤ N at hdiv; change N < h * (8 * (p * q)) + 8 * (p * q) at hrem; change j < h at hj
  change 0 < 2 * (h + j) + 1 ∧ 2 * (h + j) + 1 < T ^ 6 ∧ N ≤ 8 * (p * q * (2 * (h + j) + 1)) ∧ p * q * (2 * (h + j) + 1) ≤ N
  have he : p * q * (2 * (h + j) + 1) ≤ N := by nlinarith [Nat.mul_le_mul_left (p * q) (show 2 * (h + j) + 1 ≤ 8 * h by omega)]
  refine ⟨by omega, ?_, by nlinarith [Nat.zero_le (p * q * j)], he⟩
  by_contra! hn
  have bad : T ^ 20 ≤ T ^ 18 := (show T ^ 20 = T ^ 6 * T ^ 8 * T ^ 6 by ring).symm ▸
    (Nat.mul_le_mul (Nat.mul_le_mul hp.1.le hq.1.le) hn).trans he
  exact (Nat.pow_lt_pow_right (by omega : 1 < T) (by decide : 18 < 20)).not_ge bad

private lemma many {T : ℕ} (ht : 16 ≤ T) (hP : 1 / 576 ≤ mass (prs (T ^ 6) (T ^ 7))) (hQ : 1 / 576 ≤ mass (prs (T ^ 8) (T ^ 9))) :
    ∃ A : Finset ℕ, (T ^ 18 : ℝ) / (16 * 576 ^ 2) ≤ A.card ∧
      ∀ n ∈ A, 2 ≤ n ∧ Odd n ∧ n ≤ T ^ 18 ∧ T ^ 18 ≤ 8 * n ∧ spanQ (oddPool (T ^ 9)) (1 / n) := by
  classical
  let P := prs (T ^ 6) (T ^ 7); let Q := prs (T ^ 8) (T ^ 9); let N := T ^ 18
  let D := (P ×ˢ Q).sigma fun pq => range (halfT N pq.1 pq.2)
  let f (d : Σ _ : ℕ × ℕ, ℕ) := d.1.1 * d.1.2 * cof N d.1.1 d.1.2 d.2
  have pSp {p} (hp : p ∈ P) := And.intro (mem_Ioc.1 (mem_filter.1 hp).1) (mem_filter.1 hp).2
  have qSp {q} (hq : q ∈ Q) := And.intro (mem_Ioc.1 (mem_filter.1 hq).1) (mem_filter.1 hq).2
  have pqG : T ^ 7 < T ^ 8 := Nat.pow_lt_pow_right (by omega) (by decide)
  have dSp {p q j} (hd : (⟨(p, q), j⟩ : Σ _ : ℕ × ℕ, ℕ) ∈ D) : p ∈ P ∧ q ∈ Q ∧ j < halfT N p q := by simpa [D, and_assoc] using hd
  have inj : Set.InjOn f D := by
    rintro ⟨⟨p, q⟩, j⟩ hd ⟨⟨p', q'⟩, j'⟩ hd' he
    rcases dSp hd with ⟨hp, hq, hj⟩; rcases dSp hd' with ⟨hp', hq', hj'⟩
    rcases pSp hp with ⟨hp, pr⟩; rcases pSp hp' with ⟨hp', pr'⟩
    rcases qSp hq with ⟨hq, qr⟩; rcases qSp hq' with ⟨hq', qr'⟩
    have c' := cof_bds ht hp' hq' hj'
    change p * q * cof N p q j = p' * q' * cof N p' q' j' at he
    have hqD : q ∣ p' * q' * cof N p' q' j' := he ▸ dvd_mul_of_dvd_left (dvd_mul_left q p) _
    have hqq : q = q' := by
      rcases qr.dvd_mul.1 hqD with h | h
      · rcases qr.dvd_mul.1 h with h | h
        · exact False.elim ((show p' < q by omega).not_ge (Nat.le_of_dvd pr'.pos h))
        · exact (Nat.prime_dvd_prime_iff_eq qr qr').1 h
      · exact False.elim ((show cof N p' q' j' < q by dsimp [N]; omega).not_ge (Nat.le_of_dvd c'.1 h))
    subst q'
    have he' : p * cof N p q j = p' * cof N p' q j' := Nat.eq_of_mul_eq_mul_left qr.pos (by convert he using 1 <;> ring)
    have hpp : p = p' := by
      rcases pr.dvd_mul.1 (he' ▸ dvd_mul_right _ _) with h | h
      · exact (Nat.prime_dvd_prime_iff_eq pr pr').1 h
      · exact False.elim ((show cof N p' q j' < p by dsimp [N]; omega).not_ge (Nat.le_of_dvd c'.1 h))
    subst p'; have := Nat.eq_of_mul_eq_mul_left pr.pos he'; simp only [cof] at this; congr 2; omega
  refine ⟨D.image f, ?_, ?_⟩
  · rw [card_image_of_injOn inj, card_sigma, sum_product]; simp only [card_range, Nat.cast_sum]
    have bd (p q : ℕ) (hp : p ∈ P) (hq : q ∈ Q) : (N : ℝ) / (16 * (p * q)) ≤ halfT N p q := by
      rcases pSp hp with ⟨hp, pr⟩; rcases qSp hq with ⟨hq, qr⟩
      have hd : 8 * (p * q) ≤ N := calc
        _ ≤ 8 * (T ^ 7 * T ^ 9) := by gcongr <;> omega
        _ ≤ T ^ 2 * (T ^ 7 * T ^ 9) := by gcongr; nlinarith
        _ = N := by dsimp [N]; ring
      have hpos := Nat.mul_pos pr.pos qr.pos
      have hh : 0 < halfT N p q := Nat.div_pos hd (by positivity)
      have hrem := Nat.lt_div_mul_add (a := N) (by positivity : 0 < 8 * (p * q))
      change N < halfT N p q * (8 * (p * q)) + 8 * (p * q) at hrem
      have hp0 := pr.pos; have hq0 := qr.pos
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (p * q))]
      exact_mod_cast (show N ≤ halfT N p q * (16 * (p * q)) by nlinarith [Nat.mul_le_mul_left (p * q) hh])
    calc _ ≤ (N : ℝ) / 16 * (mass P * mass Q) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul hP hQ (by norm_num) (by linarith)) (by positivity : 0 ≤ (N : ℝ) / 16)
          dsimp [N] at this ⊢; push_cast at this ⊢; linarith
      _ = ∑ p ∈ P, ∑ q ∈ Q, (N : ℝ) / (16 * (p * q)) := by
          simp only [mass, sum_mul, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp [div_eq_mul_inv]; ring
      _ ≤ _ := sum_le_sum fun p hp => sum_le_sum fun q hq => bd p q hp hq
  · intro n hn; obtain ⟨⟨⟨p, q⟩, j⟩, hd, rfl⟩ := mem_image.1 hn
    rcases dSp hd with ⟨hp, hq, hj⟩; rcases pSp hp with ⟨hp, pr⟩; rcases qSp hq with ⟨hq, qr⟩
    obtain ⟨hc, hc', hlo, hhi⟩ := cof_bds ht hp hq hj; let i := cof N p q j
    have h6 : T ≤ T ^ 6 := Nat.le_self_pow (by decide) T
    have hpo := pr.odd_of_ne_two (by omega); have hqo := qr.odd_of_ne_two (by omega)
    have hio : Odd i := ⟨_, rfl⟩
    have r1 (d : ℕ) (h1 : 2 ≤ d) (h2 : d ≤ T ^ 9) (ho : Odd d) : spanQ (oddPool (T ^ 9)) (1 / d) :=
      ⟨fun x => if x = d then 1 else 0, by simp [ite_div, apply_ite, oddPool, h1, h2, ho]⟩
    have h79 : T ^ 7 ≤ T ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    have h69 : T ^ 6 ≤ T ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    have hcp : p.Coprime i := pr.coprime_iff_not_dvd.2 fun h => (show i < p by dsimp [i, N]; omega).not_ge (Nat.le_of_dvd hc h)
    have hcq : q.Coprime i := qr.coprime_iff_not_dvd.2 fun h => (show i < q by dsimp [i, N]; omega).not_ge (Nat.le_of_dvd hc h)
    have hpqr : p.Coprime q := pr.coprime_iff_not_dvd.2 fun h => (show p < q by omega).ne ((Nat.prime_dvd_prime_iff_eq pr qr).1 h)
    change 2 ≤ p * q * i ∧ _ ∧ _ ∧ _ ∧ _
    exact ⟨by nlinarith [Nat.mul_pos pr.pos qr.pos], (hpo.mul hqo).mul hio, hhi, hlo,
      rep_coprime (Nat.mul_pos pr.pos qr.pos) hc (hcp.mul_left hcq)
        (rep_coprime pr.pos qr.pos hpqr (r1 p (by omega) (by omega) hpo) (r1 q (by omega) hq.2 hqo))
        (r1 i (by dsimp [i, cof]; omega) (by dsimp [i, N]; omega) hio)⟩

private lemma bits_lt {b K u : ℕ} (hu : u < 2 ^ K) (hb : b ∈ u.bitIndices.toFinset) : b < K :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hb)) hu)

private lemma pkt_sum {j K u : ℕ} (hj : 0 < j) (hu : u < 2 ^ K) : ∑ n ∈ pkt j K u, (1 : ℚ) / n = u / (j * (2 : ℚ) ^ K) := by
  rw [pkt, sum_image]
  · have ht (b : ℕ) (hb : b ∈ u.bitIndices.toFinset) : (1 : ℚ) / (j * 2 ^ (K - b) : ℕ) = (2 : ℚ) ^ b / (j * 2 ^ K) := by
      have := bits_lt hu hb; push_cast
      rw [show (2 : ℚ) ^ K = 2 ^ b * 2 ^ (K - b) by rw [← pow_add]; congr 1; omega]; field_simp
    rw [sum_congr rfl ht, ← sum_div]
    have hs : ∑ b ∈ u.bitIndices.toFinset, 2 ^ b = u := by
      rw [List.sum_toFinset _ Nat.bitIndices_sorted.nodup, Nat.sum_map_two_pow_bitIndices]
    exact congrArg (· / (j * (2 : ℚ) ^ K)) (by exact_mod_cast hs)
  · intro b hb c hc he
    have := Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_left hj he)
    have := bits_lt hu hb; have := bits_lt hu hc; omega

private lemma pkt_sep {j j' K u u' : ℕ} (hj : Odd j) (hj' : Odd j') (hne : j ≠ j') :
    Disjoint (pkt j K u) (pkt j' K u') := by
  rw [disjoint_left]; intro n hn hm
  obtain ⟨_, _, rfl⟩ := mem_image.1 hn; obtain ⟨_, _, he⟩ := mem_image.1 hm
  exact hne (Nat.dvd_antisymm ((hj.coprime_two_right.pow_right _).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ _))
    ((hj'.coprime_two_right.pow_right _).dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)))

private lemma pkt_prop {j K u n : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2 ^ K) (hu : u < 2 ^ K) (hn : n ∈ pkt j K u) :
    Even n ∧ 2 ≤ n ∧ n ≤ (2 ^ K) ^ 2 := by
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hn; have := bits_lt hu hb
  refine ⟨by rw [show K - b = (K - b - 1) + 1 by omega, pow_succ]; exact (even_two.mul_left _).mul_left _,
    (show 2 = 1 * 2 ^ 1 by norm_num) ▸ Nat.mul_le_mul hj (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)),
    (pow_two (2 ^ K)).symm ▸ Nat.mul_le_mul hj' (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le ..))⟩

private lemma res (j : ℕ) (hj : 0 < j) (a : ℤ) : ∃ u : ℕ, u < j ∧ ∃ b : ℤ, a + u = b * j := by
  let r := (-a) % (j : ℤ)
  have h0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hj.ne')
  have h1 : r < j := Int.emod_lt_of_pos _ (by exact_mod_cast hj)
  exact ⟨r.toNat, by omega, -((-a) / (j : ℤ)), by rw [Int.toNat_of_nonneg h0]; dsimp [r]; rw [Int.emod_def]; ring⟩

private lemma correct {K : ℕ} {r : ℚ} (hr : spanQ (oddPool (2 ^ K)) r) (hr0 : 0 < r) (hr8 : r ≤ 8) :
    ∃ D : Finset ℕ, (∀ n ∈ D, Even n ∧ 2 ≤ n ∧ n ≤ (2 ^ K) ^ 2) ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 10 ∧ r + ∑ n ∈ D, (1 : ℚ) / n = d := by
  classical
  let L : ℕ := 2 ^ K; let S := oddPool L; obtain ⟨z, hz⟩ := hr
  have hL : 0 < L := by dsimp [L]; positivity
  have hLq : (L : ℚ) = 2 ^ K := by simp [L]
  have hS {j} (hj : j ∈ S) : (2 ≤ j ∧ j ≤ L) ∧ Odd j := ⟨mem_Icc.1 (mem_filter.1 hj).1, (mem_filter.1 hj).2⟩
  have ex : ∀ j : ℕ, ∃ u : ℕ, ∃ b : ℤ, j ∈ S → u < j ∧ (L : ℤ) * z j + u = b * j := fun j => by
    by_cases hj : j ∈ S
    · obtain ⟨u, hu, b, hb⟩ := res j (by have := (hS hj).1; omega) ((L : ℤ) * z j); exact ⟨u, b, fun _ => ⟨hu, hb⟩⟩
    · exact ⟨0, 0, by simp [hj]⟩
  choose u b hub using ex
  let C := S.biUnion fun j => pkt j K (u j)
  have hult {j} (hj : j ∈ S) : u j < 2 ^ K := (hub j hj).1.trans_le (hS hj).1.2
  have hsum : ∑ n ∈ C, (1 : ℚ) / n = ∑ j ∈ S, (u j : ℚ) / (j * L) := by
    rw [sum_biUnion fun j hj j' hj' hne => pkt_sep (hS hj).2 (hS hj').2 hne]
    exact sum_congr rfl fun j hj => by rw [pkt_sum (by have := (hS hj).1; omega) (hult hj), hLq]
  have hsB : ∑ n ∈ C, (1 : ℚ) / n ≤ 1 := by
    rw [hsum]
    have hc : S.card ≤ L := (card_le_card (t := Icc 1 L) fun j hj => mem_Icc.2 ⟨by have := (hS hj).1; omega, (hS hj).1.2⟩).trans (by simp)
    calc _ ≤ ∑ _j ∈ S, (1 : ℚ) / L := sum_le_sum fun j hj => by
          have hj0 : 0 < j := by have := (hS hj).1; omega
          rw [← div_div]; exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by exact_mod_cast (hub j hj).1.le)) (by positivity)
      _ = S.card / (L : ℚ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hc)
  let B := ∑ j ∈ S, b j
  have eqB : r + ∑ n ∈ C, (1 : ℚ) / n = (B : ℚ) / L := by
    rw [hz, hsum, ← sum_add_distrib, Int.cast_sum, sum_div]
    exact sum_congr rfl fun j hj => by
      have hj0 : 0 < j := by have := (hS hj).1; omega
      have hb : (L : ℚ) * z j + u j = b j * j := by exact_mod_cast (hub j hj).2
      field_simp; all_goals nlinarith
  obtain ⟨v, hv, d, hd⟩ := res L hL B; let V := pkt 1 K v
  have hV : ∑ n ∈ V, (1 : ℚ) / n = v / (L : ℚ) := by simpa [V, hLq] using pkt_sum (j := 1) (by decide) hv
  have disj : Disjoint C V := disjoint_left.2 fun n hn hnv => by
    obtain ⟨j, hj, hnj⟩ := mem_biUnion.1 hn
    exact disjoint_left.1 (pkt_sep (hS hj).2 (by decide : Odd 1) (by have := (hS hj).1; omega)) hnj hnv
  have hD : r + ∑ n ∈ C ∪ V, (1 : ℚ) / n = d := by
    rw [sum_union disj, ← add_assoc, eqB, hV, ← add_div, div_eq_iff (by positivity)]; exact_mod_cast hd
  have hd0 : 0 < d := by
    have : 0 ≤ ∑ n ∈ C ∪ V, (1 : ℚ) / n := sum_nonneg fun _ _ => by positivity
    exact_mod_cast (show (0 : ℚ) < d by linarith)
  have hd10 : d ≤ 10 := by
    have : (v : ℚ) / L ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hv.le)
    rw [sum_union disj, hV] at hD; exact_mod_cast (show (d : ℚ) ≤ 10 by linarith)
  refine ⟨C ∪ V, fun n hn => (mem_union.1 hn).elim
    (fun hc => by obtain ⟨j, hj, hnj⟩ := mem_biUnion.1 hc; exact pkt_prop (by have := (hS hj).1; omega) (hS hj).1.2 (hult hj) hnj)
    (fun hv' => pkt_prop (by decide) hL hv hv'),
    d.toNat, by omega, by omega, by rw [hD]; exact_mod_cast (Int.toNat_of_nonneg hd0.le).symm⟩

private lemma min_of_one {S : Finset ℕ} (hm : ∀ n ∈ S, 2 ≤ n) (h : ∑ n ∈ S, (1 : ℚ) / n = 1) : isMin (insert 1 S) := by
  let δ (n : ℕ) : ℤˣ := if n = 1 then -1 else 1
  have hs : 1 ∉ S := fun hn => by have := hm 1 hn; omega
  have val {n} (hn : n ≠ 1) : (δ n : ℚ) = 1 := by simp [δ, hn]
  have good {n} (hn : n ∈ insert 1 S) (h' : n ≠ 1) : 0 < (δ n : ℚ) / n := by
    rw [val h']; have := hm n (mem_of_mem_insert_of_ne hn h'); positivity
  have tot : ∑ n ∈ insert 1 S, (δ n : ℚ) / n = 0 := by
    rw [sum_insert hs, sum_congr rfl fun n hn => by rw [val fun h => hs (h ▸ hn)], h]; norm_num [δ]
  refine ⟨δ, tot, fun B hB hne => ?_⟩
  by_cases h1 : 1 ∈ B
  · have hpos : 0 < ∑ n ∈ insert 1 S \ B, (δ n : ℚ) / n :=
      sum_pos (fun n hn => good (mem_sdiff.1 hn).1 (by rintro rfl; exact (mem_sdiff.1 hn).2 h1)) (sdiff_nonempty.2 hB.not_ge)
    have he := sum_sdiff hB.subset (f := fun n => (δ n : ℚ) / n); rw [tot] at he; linarith
  · exact (sum_pos (fun n hn => good (hB.subset hn) (by rintro rfl; exact h1 hn)) hne).ne'

private lemma scaled {k : ℕ} (hk : 1 ≤ k) (hj : ∀ j ≥ k, 1 ≤ 64 * ((j : ℝ) + 1) * mass (prs (16 ^ j) (16 ^ (j + 1)))) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 (10 * (16 ^ 18) ^ k) ∧ isMin B ∧ (((16 ^ 18) ^ k : ℕ) : ℝ) / (16 * 576 ^ 2) ≤ B.card := by
  let T : ℕ := 16 ^ k; let N := T ^ 18; let K := 36 * k
  have hT : 16 ≤ T := (Nat.pow_le_pow_right (by decide : 0 < 16) hk : 16 ^ 1 ≤ 16 ^ k)
  have eL : 2 ^ K = T ^ 9 := by dsimp [K, T]; rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]; congr 1; ring
  have eN : (16 ^ 18) ^ k = N := by change ((16 : ℕ) ^ 18) ^ k = (16 ^ k) ^ 18; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have eN' : (2 ^ K) ^ 2 = N := by rw [eL, ← pow_mul]
  have win (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 8) : 1 / 576 ≤ mass (prs (T ^ b) (T ^ (b + 1))) := by
    convert window hk hb hb' hj using 2; dsimp [T]; simp only [← pow_mul]; ring_nf
  obtain ⟨A, hcard, hA⟩ := many hT (win 6 (by decide) (by decide)) (win 8 (by decide) (by decide))
  have hlo : 0 < N := by dsimp [N]; positivity
  have hpA : A.Nonempty := by
    by_contra! h; rw [h, card_empty, Nat.cast_zero] at hcard; linarith [show (0 : ℝ) < T ^ 18 / (16 * 576 ^ 2) by positivity]
  have hcN : A.card ≤ N := (card_le_card (t := Icc 1 N) fun a ha => mem_Icc.2 ⟨by have := (hA a ha).1; omega, (hA a ha).2.2.1⟩).trans (by simp)
  let r : ℚ := ∑ n ∈ A, 1 / (n : ℚ)
  have hr0 : 0 < r := sum_pos (fun n hn => by have := (hA n hn).1; positivity) hpA
  have hr8 : r ≤ 8 := calc
    _ ≤ ∑ _n ∈ A, (8 : ℚ) / N := sum_le_sum fun n hn => by
      have := (hA n hn).1; rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < n) (by positivity)]
      simpa using (show (N : ℚ) ≤ 8 * n by exact_mod_cast (hA n hn).2.2.2.1)
    _ = A.card * (8 : ℚ) / N := by simp [nsmul_eq_mul, mul_div_assoc]
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; nlinarith [show (A.card : ℚ) ≤ N by exact_mod_cast hcN]
  have hr : spanQ (oddPool (2 ^ K)) r := by
    rw [eL]
    have rep_sum : ∀ {B : Finset ℕ}, (∀ n ∈ B, spanQ (oddPool (T ^ 9)) (1 / n)) → spanQ (oddPool (T ^ 9)) (∑ n ∈ B, (1 : ℚ) / n) := by
      intro B; induction B using Finset.induction_on with
      | empty => intro _; exact ⟨fun _ => 0, by simp⟩
      | @insert a B ha ih => intro hB; rw [sum_insert ha]; simpa using rep_comb (hB a (by simp)) (ih fun n hn => hB n (by simp [hn])) 1 1
    exact rep_sum fun n hn => (hA n hn).2.2.2.2
  obtain ⟨D, hD, d, hd, hd10, he⟩ := correct hr hr0 hr8
  have ad : Disjoint A D := disjoint_left.2 fun n hn hm => (Nat.not_even_iff_odd.2 (hA n hn).2.1) (hD n hm).1
  let X := A ∪ D
  have hx {n} (hn : n ∈ X) : 2 ≤ n ∧ n ≤ N := (mem_union.1 hn).elim (fun h => ⟨(hA n h).1, (hA n h).2.2.1⟩) (fun h => ⟨(hD n h).2.1, eN' ▸ (hD n h).2.2⟩)
  let f : ℕ ↪ ℕ := ⟨(d * ·), fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h⟩; let S := X.map f
  have hs {n} (hn : n ∈ S) : 2 ≤ n ∧ n ≤ 10 * N := by
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hn; have := hx ha
    exact ⟨by change 2 ≤ d * a; nlinarith [Nat.mul_le_mul_right a hd], Nat.mul_le_mul hd10 this.2⟩
  have hs1 : ∑ n ∈ S, (1 : ℚ) / n = 1 := by
    rw [sum_map]; change ∑ n ∈ X, (1 : ℚ) / (d * n : ℕ) = 1
    simp only [Nat.cast_mul, one_div, mul_inv_rev, ← sum_mul]
    have hsum : ∑ n ∈ X, (n : ℚ)⁻¹ = d := by simpa [one_div] using (sum_union ad).trans he
    rw [hsum]; simp [hd.ne']
  rw [eN]
  refine ⟨insert 1 S, fun n hn => (mem_insert.1 hn).elim (fun h => h ▸ mem_Icc.2 ⟨le_rfl, by omega⟩)
    (fun h => mem_Icc.2 ⟨by have := (hs h).1; omega, (hs h).2⟩), min_of_one (fun _ hn => (hs hn).1) hs1, ?_⟩
  have hcard' : (N : ℝ) / (16 * 576 ^ 2) ≤ A.card := by simpa [N] using hcard
  exact hcard'.trans (Nat.cast_le.2
    ((card_le_card subset_union_left : A.card ≤ X.card).trans ((by simp [S] : X.card ≤ S.card).trans (card_le_card (subset_insert ..)))))

theorem OMA.solution : type_of% @Erdos319.erdos_319.variants.isTheta := by
  intro _ c h
  have bas (N : ℕ) : 0 ≤ c N ∧ c N ≤ N := by
    obtain ⟨A, hA, _, e⟩ := (h N).1; rw [← e]
    exact ⟨by positivity, by exact_mod_cast (card_le_card hA).trans (by simp : (Icc 1 N).card ≤ N)⟩
  refine ⟨Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun N => by
    simpa [Erdos319.erdos_319.variants.isTheta.answer, norm_eq_abs, abs_of_nonneg (bas N).1] using (bas N).2), ?_⟩
  let b : ℕ := 16 ^ 18; have hb : 1 < b := by decide
  obtain ⟨J, hJ⟩ := eventually_atTop.1 shell
  refine Asymptotics.IsBigO.of_bound (20 * (b : ℝ) * (16 * 576 ^ 2)) ?_
  filter_upwards [eventually_ge_atTop (10 * b ^ (J + 1))] with n hn
  let k := Nat.log b (n / 10)
  have hk : J + 1 ≤ k := Nat.le_log_of_pow_le hb ((Nat.le_div_iff_mul_le (by decide)).2 (by omega))
  have hpow : 0 < b ^ (J + 1) := pow_pos (by omega) _
  have hNk : 10 * b ^ k ≤ n := by have : b ^ k ≤ n / 10 := Nat.pow_log_le_self b (by omega); omega
  have nbd : n ≤ 20 * b * b ^ k := by
    have e : n / 10 < b ^ (k + 1) := Nat.lt_pow_succ_log_self hb (n / 10); rw [pow_succ] at e
    nlinarith [Nat.div_add_mod n 10, Nat.mod_lt n (by decide : 0 < 10)]
  obtain ⟨B, hB, hmin, hcard⟩ := scaled (by omega : 1 ≤ k) fun j hj => hJ j (by omega)
  have hBc : (B.card : ℝ) ≤ c n := (h n).2 ⟨B, fun x hx => mem_Icc.2 ⟨(mem_Icc.1 (hB hx)).1, (mem_Icc.1 (hB hx)).2.trans hNk⟩, hmin, rfl⟩
  change ((b ^ k : ℕ) : ℝ) / (16 * 576 ^ 2) ≤ B.card at hcard
  have sBd : ((b ^ k : ℕ) : ℝ) ≤ 16 * 576 ^ 2 * c n := by
    simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 16 * 576 ^ 2)).1 (hcard.trans hBc)
  have nn : (n : ℝ) ≤ 20 * (b : ℝ) * (b ^ k : ℕ) := by exact_mod_cast nbd
  have mult := mul_le_mul_of_nonneg_left sBd (show 0 ≤ 20 * (b : ℝ) by positivity)
  simp only [Erdos319.erdos_319.variants.isTheta.answer, norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n (α := ℝ)), abs_of_nonneg (bas n).1]
  linarith

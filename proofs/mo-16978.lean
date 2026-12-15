import OMAStatements.S_mo_16978

open OMA.S_mo_16978

namespace OMA.Mo16978

open Finset

lemma fermat {p : ℕ} (hp : p.Prime) (x : ℤ) :
    x ^ p ≡ x [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simpa only [Int.cast_pow] using ZMod.pow_card (x : ZMod p)

lemma fermat_iter {p : ℕ} (hp : p.Prime) (x : ℤ) (r : ℕ) :
    x ^ (p ^ r) ≡ x [ZMOD (p : ℤ)] := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ p, pow_mul]
    exact (fermat hp _).trans ih

lemma geom_dvd {p : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (p : ℤ)]) :
    (p : ℤ) ∣ ∑ i ∈ range p, x ^ i * y ^ (p - 1 - i) := by
  have he := (ZMod.intCast_eq_intCast_iff x y p).mpr h
  have hz : ((∑ i ∈ range p, x ^ i * y ^ (p - 1 - i) : ℤ) : ZMod p) = (0 : ℤ) := by
    push_cast
    simp only [he]
    calc
      _ = ∑ i ∈ range p, (y : ZMod p) ^ (p - 1) := by
        apply sum_congr rfl
        intro i hi
        rw [← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hi; omega)]
      _ = 0 := by simp
  simpa [Int.modEq_iff_dvd] using (ZMod.intCast_eq_intCast_iff 0 _ p).mp hz.symm

lemma lift_pow {p k : ℕ} {x y : ℤ} (hk : 0 < k)
    (h : x ≡ y [ZMOD (p : ℤ)^k]) :
    x ^ p ≡ y ^ p [ZMOD (p : ℤ)^(k+1)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have hxy : y ≡ x [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have hd := (pow_dvd_pow (p : ℤ) (show 1 ≤ k by omega)).trans h
    simpa only [pow_one, neg_sub] using (dvd_neg.mpr hd)
  rw [← geom_sum₂_mul, pow_succ, mul_comm ((p : ℤ)^k)]
  exact mul_dvd_mul (geom_dvd hxy) h

lemma lift_iter {p : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (p : ℤ)]) (r : ℕ) :
    x ^ (p ^ r) ≡ y ^ (p ^ r) [ZMOD (p : ℤ)^(r+1)] := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ p, pow_mul, pow_mul]
    exact lift_pow (by omega) ih

lemma telescope {p : ℕ} (hp : p.Prime) (f : ℕ → ℤ) (k : ℕ) :
    (∑ j ∈ range (k+1), ((p^j : ℕ).totient : ℤ) * f j) =
      (p : ℤ)^k * f k +
      ∑ j ∈ range k, (p : ℤ)^j * (f j - f (j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, Nat.totient_prime_pow hp (Nat.succ_pos k)]
    simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
      Nat.cast_one, pow_succ (p : ℤ) k]
    ring

def column (p k : ℕ) (a : ℕ → ℤ) (u : ℕ) : ℤ :=
  ∑ j ∈ range (k+1), ((p^j : ℕ).totient : ℤ) * a j ^ (p^(k-j)*u)

lemma term_dvd {p k j u : ℕ} {a : ℕ → ℤ} (hp : p.Prime) (hj : j < k)
    (h : a j ≡ a (j+1) [ZMOD (p : ℤ)]) :
    (p : ℤ)^k ∣ (p : ℤ)^j *
      (a j ^ (p^(k-j)*u) - a (j+1) ^ (p^(k-(j+1))*u)) := by
  have he : k - j = (k - (j+1)) + 1 := by omega
  have hm := (lift_iter ((fermat hp (a j)).trans h) (k-(j+1))).pow u
  rw [← he] at hm
  have hm' := Int.modEq_iff_dvd.mp hm.symm
  have hpw : p ^ (k-j) = p * p ^ (k-(j+1)) := by rw [he, pow_succ']
  have hd : (p : ℤ)^(k-j) ∣
      a j ^ (p^(k-j)*u) - a (j+1) ^ (p^(k-(j+1))*u) := by
    simpa only [← pow_mul, hpw, Nat.mul_assoc] using hm'
  have he' : (p : ℤ)^k = (p : ℤ)^j * (p : ℤ)^(k-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj.le]
  rw [he']
  exact mul_dvd_mul_left _ hd

lemma column_dvd {p : ℕ} (hp : p.Prime) (a : ℕ → ℤ)
    (ha : ∀ j, a j ≡ a (j+1) [ZMOD (p : ℤ)]) (k u : ℕ) :
    (p : ℤ)^k ∣ column p k a u := by
  rw [column, telescope hp]
  apply dvd_add (dvd_mul_right _ _)
  exact Finset.dvd_sum fun j hj => term_dvd hp (mem_range.mp hj) (ha j)

lemma burnside_sum_split (b : ℕ → ℤ) {p m : ℕ} (hp : p.Prime)
    (hc : p.Coprime m) (k : ℕ) :
    (∑ d ∈ (p^k*m).divisors, (d.totient : ℤ) * b d ^ (p^k*m/d)) =
      ∑ t ∈ m.divisors, (t.totient : ℤ) * column p k (fun j => b (p^j*t)) (m/t) := by
  classical
  rw [(hc.pow_left k).divisors_mul]
  rw [sum_map]
  let f := fun y : ℕ × ℕ => ((y.1*y.2).totient : ℤ) * b (y.1*y.2) ^ (p^k*m/(y.1*y.2))
  change (∑ x ∈ ((p^k).divisors ×ˢ m.divisors).attach, f x.val) = _
  rw [sum_attach _ f, sum_product _ _ f, sum_comm]
  apply sum_congr rfl
  intro t ht
  have ht' := (Nat.mem_divisors.mp ht).1
  rw [Nat.divisors_prime_pow hp, column, mul_sum, sum_map]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k := by have := mem_range.mp hj; omega
  have hd : p^j ∣ p^k := pow_dvd_pow _ hj'
  have hg := (hc.pow_left j).coprime_dvd_right ht'
  change ((p^j*t).totient : ℤ) * b (p^j*t) ^ (p^k*m/(p^j*t)) = _
  rw [Nat.totient_mul hg, Nat.cast_mul, Nat.mul_div_mul_comm hd ht']
  have hdiv : p^k / p^j = p^(k-j) := by
    apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
    rw [← pow_add, Nat.sub_add_cancel hj']
  rw [hdiv]
  ring

lemma strip_totient {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (r : ℕ) (z : ℤ)
    (h : (p : ℤ)^(r + m.totient.factorization p) ∣ (m.totient : ℤ) * z) :
    (p : ℤ)^r ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  have hpos := Nat.totient_pos.mpr hm
  have hza : z.natAbs ≠ 0 := by simpa using hz
  have h' : p^(r + m.totient.factorization p) ∣ m.totient * z.natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] using
      Int.natAbs_dvd_natAbs.mpr h
  have hl := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hpos.ne' hza)).mp h'
  rw [Nat.factorization_mul hpos.ne' hza, Finsupp.add_apply] at hl
  have hd := (hp.pow_dvd_iff_le_factorization hza).mpr (show r ≤ z.natAbs.factorization p by omega)
  exact_mod_cast (Int.natCast_dvd.mpr hd)

lemma column_adjacent {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (a : ℕ → ℤ)
    (ha : ∀ k, (p : ℤ)^k ∣ (m.totient : ℤ) * column p k a 1) :
    ∀ j, a j ≡ a (j+1) [ZMOD (p : ℤ)] := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let k := j+1+m.totient.factorization p
    have hjk : j < k := by dsimp [k]; omega
    have hd : (p : ℤ)^(j+1) ∣ column p k a 1 := strip_totient hp hm (j+1) _ (ha k)
    rw [column, telescope hp] at hd
    let f := fun i => a i ^ (p^(k-i)*1)
    change (p : ℤ)^(j+1) ∣ (p : ℤ)^k * f k +
      ∑ i ∈ range k, (p : ℤ)^i * (f i - f (i+1)) at hd
    have hpow := pow_dvd_pow (p : ℤ) (show j+1 ≤ k by omega)
    have hsum := (dvd_add_right (hpow.trans (dvd_mul_right _ (f k)))).mp hd
    have hjmem : j ∈ range k := mem_range.mpr hjk
    have hrest : (p : ℤ)^(j+1) ∣ ∑ i ∈ (range k).erase j,
        (p : ℤ)^i * (f i - f (i+1)) := by
      apply Finset.dvd_sum
      intro i hi
      have hne := (mem_erase.mp hi).1
      have hik := mem_range.mp (mem_erase.mp hi).2
      by_cases hij : i < j
      · exact hpow.trans (term_dvd hp hik (ih i hij))
      · exact (pow_dvd_pow (p : ℤ) (show j+1 ≤ i by omega)).trans (dvd_mul_right _ _)
    rw [← sum_erase_add _ _ hjmem] at hsum
    have hs := (dvd_add_right hrest).mp hsum
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [pow_succ] at hs
    have hdiff := (Int.mul_dvd_mul_iff_left (pow_ne_zero j hpz)).mp hs
    have hmod := (Int.modEq_iff_dvd.mpr hdiff).symm
    change f j ≡ f (j+1) [ZMOD (p : ℤ)] at hmod
    dsimp [f] at hmod
    simp only [mul_one] at hmod
    exact (fermat_iter hp (a j) _).symm.trans (hmod.trans (fermat_iter hp _ _))

def Adjacent (b : ℕ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m → p.Coprime m →
    ∀ j : ℕ, b (p^j*m) ≡ b (p^(j+1)*m) [ZMOD (p : ℤ)]

lemma adjacent_of_ghost {b : ℕ → ℤ} (hb : IsGhostBurnside b) : Adjacent b := by
  intro p hp m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hc
    apply column_adjacent hp hm (fun j => b (p^j*m))
    intro k
    have hg := hb (p^k*m) (mul_pos (pow_pos hp.pos _) hm)
    rw [burnside_sum_split b hp hc k] at hg
    have hd : (p : ℤ)^k ∣
        ∑ t ∈ m.divisors, (t.totient : ℤ) * column p k (fun j => b (p^j*t)) (m/t) := by
      exact (dvd_mul_right _ (m : ℤ)).trans (by simpa only [Nat.cast_mul, Nat.cast_pow] using hg)
    have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩
    rw [← sum_erase_add _ _ hmem] at hd
    have hr : (p : ℤ)^k ∣ ∑ t ∈ m.divisors.erase m,
        (t.totient : ℤ) * column p k (fun j => b (p^j*t)) (m/t) := by
      apply Finset.dvd_sum
      intro t ht
      obtain ⟨htm, ht⟩ := mem_erase.mp ht
      have htd := (Nat.mem_divisors.mp ht).1
      have htp := Nat.pos_of_dvd_of_pos htd hm
      have hlt : t < m := lt_of_le_of_ne (Nat.le_of_dvd hm htd) htm
      exact dvd_mul_of_dvd_right
        (column_dvd hp _ (ih t hlt htp (hc.coprime_dvd_right htd)) _ _) _
    simpa only [Nat.div_self hm] using (dvd_add_right hr).mp hd

lemma ghost_of_adjacent {b : ℕ → ℤ} (hb : Adjacent b) : IsGhostBurnside b := by
  intro n hn
  let z : ℤ := ∑ d ∈ n.divisors, (d.totient : ℤ) * b d ^ (n / d)
  change (n : ℤ) ∣ z
  by_cases hz : z = 0
  · simp [hz]
  apply Int.natCast_dvd.mpr
  have hza : z.natAbs ≠ 0 := by simpa using hz
  apply (Nat.factorization_le_iff_dvd hn.ne' hza).mp
  intro p
  by_cases hp : p.Prime
  · let k := n.factorization p
    have hpdiv : p^k ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
    obtain ⟨m, hm⟩ := hpdiv
    have hmp : 0 < m := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hm
      omega
    have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr (by
      intro h
      have hd : p^(k+1) ∣ n := by
        rw [hm, pow_succ]
        exact Nat.mul_dvd_mul_left _ h
      have hle : k+1 ≤ k := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
      omega)
    have hd : (p : ℤ)^k ∣ z := by
      dsimp only [z]
      rw [hm, burnside_sum_split b hp hc k]
      apply Finset.dvd_sum
      intro t ht
      have htd := (Nat.mem_divisors.mp ht).1
      exact dvd_mul_of_dvd_right
        (column_dvd hp _ (hb p hp t (Nat.pos_of_dvd_of_pos htd hmp)
          (hc.coprime_dvd_right htd)) _ _) _
    apply (hp.pow_dvd_iff_le_factorization hza).mp
    apply Int.natCast_dvd.mp
    push_cast
    exact hd
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _

end OMA.Mo16978

theorem OMA.solution : type_of% @OMA.S_mo_16978.main := by
  intro b c hb hc
  have h₁ := OMA.Mo16978.adjacent_of_ghost hb
  have h₂ := OMA.Mo16978.adjacent_of_ghost hc
  constructor
  · apply OMA.Mo16978.ghost_of_adjacent
    intro p hp m hm hcop j
    exact (h₁ p hp m hm hcop j).add (h₂ p hp m hm hcop j)
  · apply OMA.Mo16978.ghost_of_adjacent
    intro p hp m hm hcop j
    exact (h₁ p hp m hm hcop j).mul (h₂ p hp m hm hcop j)

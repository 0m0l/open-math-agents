import OMAStatements.S_mo_68595

open Finset Polynomial

namespace OMA.S_mo_68595.Aux

/-- integer valued -/
def IntV (g : ℤ → ℚ) : Prop := ∀ n, ∃ z : ℤ, g n = z

lemma IntV.add {g h : ℤ → ℚ} (hg : IntV g) (hh : IntV h) : IntV (g + h) := by
  intro n; obtain ⟨a, ha⟩ := hg n; obtain ⟨b, hb⟩ := hh n
  exact ⟨a + b, by simp [ha, hb]⟩

lemma IntV.sub {g h : ℤ → ℚ} (hg : IntV g) (hh : IntV h) : IntV (g - h) := by
  intro n; obtain ⟨a, ha⟩ := hg n; obtain ⟨b, hb⟩ := hh n
  exact ⟨a - b, by simp [ha, hb]⟩

lemma IntV.zsmul {g : ℤ → ℚ} (hg : IntV g) (c : ℤ) : IntV ((c : ℚ) • g) := by
  intro n; obtain ⟨a, ha⟩ := hg n
  exact ⟨c * a, by simp [ha]⟩

lemma IntV.nsmul {g : ℤ → ℚ} (hg : IntV g) (c : ℕ) : IntV ((c : ℚ) • g) := by
  have := hg.zsmul c; simpa using this

lemma IntV.sum {ι : Type*} (s : Finset ι) {g : ι → ℤ → ℚ} (hg : ∀ i ∈ s, IntV (g i)) :
    IntV (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (by simp)).add (ih fun i hi => hg i (by simp [hi]))

lemma IntV.fdiff {g : ℤ → ℚ} (hg : IntV g) : IntV (fwdDiff 1 g) := by
  intro n; obtain ⟨a, ha⟩ := hg (n + 1); obtain ⟨b, hb⟩ := hg n
  exact ⟨a - b, by simp [fwdDiff, ha, hb]⟩

lemma IntV.fdiff_iter {g : ℤ → ℚ} (hg : IntV g) (r : ℕ) : IntV ((fwdDiff 1)^[r] g) := by
  induction r with
  | zero => simpa using hg
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.fdiff

/-- forward difference as a linear endomorphism -/
noncomputable def dL : Module.End ℚ (ℤ → ℚ) where
  toFun g := fwdDiff 1 g
  map_add' g h := fwdDiff_add 1 g h
  map_smul' c g := by funext n; simp only [fwdDiff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub]

lemma dL_pow_apply (r : ℕ) (g : ℤ → ℚ) : (dL ^ r) g = (fwdDiff 1)^[r] g := by
  rw [Module.End.pow_apply]; rfl

noncomputable def avgL (p : ℕ) : Module.End ℚ (ℤ → ℚ) where
  toFun g := avg p g
  map_add' g h := by funext n; simp [avg, Finset.sum_add_distrib, add_div]
  map_smul' c g := by
    funext n; simp only [avg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum, mul_div_assoc]

lemma sum_range_choose_eq (p r : ℕ) : ∑ i ∈ range p, i.choose r = p.choose (r + 1) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

lemma sum_shift_eq (p : ℕ) (g : ℤ → ℚ) (n : ℤ) :
    ∑ i ∈ range p, g (n + i) = ∑ r ∈ range p, (p.choose (r+1) : ℚ) * (fwdDiff 1)^[r] g n := by
  have h1 : ∀ i ∈ range p, g (n + i) = ∑ r ∈ range p, (i.choose r : ℚ) * (fwdDiff 1)^[r] g n := by
    intro i hi
    have := shift_eq_sum_fwdDiff_iter (h := (1:ℤ)) g i n
    simp only [nsmul_eq_mul, mul_one] at this
    rw [this]
    have hi' : i + 1 ≤ p := by simpa using hi
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hi')]
    · intro r _ hr
      simp at hr
      simp [Nat.choose_eq_zero_of_lt (by omega : i < r)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [← Finset.sum_mul, ← sum_range_choose_eq]; push_cast; rfl


lemma IntV.nsmul' {g : ℤ → ℚ} (hg : IntV g) (c : ℕ) : IntV (c • g) := by
  intro n; obtain ⟨a, ha⟩ := hg n
  exact ⟨c * a, by simp [ha, nsmul_eq_mul]⟩

def cQ (p r : ℕ) : ℕ := p.choose (r + 1) / p

noncomputable def Dop (p : ℕ) : Module.End ℚ (ℤ → ℚ) := (1 / (p : ℚ)) • dL ^ (p - 1)

noncomputable def Qop (p : ℕ) : Module.End ℚ (ℤ → ℚ) := ∑ r ∈ range (p - 1), (cQ p r : ℚ) • dL ^ r

lemma Qop_apply (p : ℕ) (g : ℤ → ℚ) :
    Qop p g = ∑ r ∈ range (p - 1), (cQ p r : ℚ) • (fwdDiff 1)^[r] g := by
  simp [Qop, LinearMap.sum_apply, dL_pow_apply]

lemma avgL_eq {p : ℕ} (hp : p.Prime) : avgL p = Dop p + Qop p := by
  apply LinearMap.ext; intro g; funext n
  show avg p g n = _
  rw [LinearMap.add_apply, Qop_apply]
  simp only [avg, Dop, LinearMap.smul_apply, dL_pow_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply]
  rw [sum_shift_eq]
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  subst hq
  have hq0 : ((q + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hs : ∑ r ∈ range q, ((q+1).choose (r+1) : ℚ) * (fwdDiff 1)^[r] g n / ((q+1 : ℕ) : ℚ)
      = ∑ r ∈ range q, (cQ (q+1) r : ℚ) * (fwdDiff 1)^[r] g n := by
    apply Finset.sum_congr rfl; intro r hr
    simp at hr
    have hdvd : q + 1 ∣ (q+1).choose (r + 1) := hp.dvd_choose_self (by omega) (by omega)
    unfold cQ
    rw [Nat.cast_div hdvd hq0]
    field_simp
  rw [Finset.sum_range_succ, add_div, Finset.sum_div, hs]
  simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul]
  ring

lemma Dop_Qop_comm (p : ℕ) : Commute (Dop p) (Qop p) := by
  unfold Dop Qop
  apply Commute.smul_left
  apply Commute.sum_right; intro r _
  apply Commute.smul_right
  exact Commute.pow_pow_self dL _ _

lemma IntV_Qop {p : ℕ} {g : ℤ → ℚ} (hg : IntV g) : IntV (Qop p g) := by
  rw [Qop_apply]
  apply IntV.sum; intro r _
  exact (hg.fdiff_iter r).nsmul _

lemma IntV_Qop_pow {p : ℕ} {g : ℤ → ℚ} (hg : IntV g) (m : ℕ) : IntV ((Qop p ^ m) g) := by
  induction m with
  | zero => simpa using hg
  | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact IntV_Qop ih

lemma avgL_pow_expand {p : ℕ} (hp : p.Prime) (n : ℕ) (v : ℤ → ℚ) :
    (avgL p ^ n) v = (Dop p ^ n) v +
      ∑ m ∈ range n, (n.choose (m+1)) • (Qop p ^ (m+1)) ((Dop p ^ (n - (m+1))) v) := by
  rw [avgL_eq hp, add_comm, (Dop_Qop_comm p).symm.add_pow, Finset.sum_range_succ']
  rw [add_comm]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.natCast_apply, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, Module.End.one_apply, map_nsmul]

lemma intV_cast (f : ℤ → ℤ) : IntV (fun m => (f m : ℚ)) := fun n => ⟨f n, rfl⟩

lemma key_equiv {p : ℕ} (hp : p.Prime) (f : ℤ → ℤ) (k : ℕ) :
    (∀ i ≤ k, IntV ((Dop p ^ i) (fun m => (f m : ℚ)))) ↔
      (∀ i ≤ k, IntV ((avgL p ^ i) (fun m => (f m : ℚ)))) := by
  induction k with
  | zero =>
    constructor <;> intro _ i hi <;> obtain rfl : i = 0 := by omega
    all_goals simpa using intV_cast f
  | succ k ih =>
    have hS : (∀ j ≤ k, IntV ((Dop p ^ j) (fun m => (f m : ℚ)))) →
        IntV (∑ m ∈ range (k+1), ((k+1).choose (m+1)) • (Qop p ^ (m+1))
          ((Dop p ^ (k + 1 - (m+1))) (fun m => (f m : ℚ)))) := by
      intro h
      apply IntV.sum; intro m hm
      simp at hm
      exact (IntV_Qop_pow (h _ (by omega)) _).nsmul' _
    constructor
    · intro h i hi
      rcases Nat.lt_or_ge i (k+1) with hik | hik
      · exact (ih.mp (fun j hj => h j (by omega))) i (by omega)
      · obtain rfl : i = k + 1 := by omega
        rw [avgL_pow_expand hp]
        exact (h _ le_rfl).add (hS (fun j hj => h j (by omega)))
    · intro h i hi
      rcases Nat.lt_or_ge i (k+1) with hik | hik
      · exact (ih.mpr (fun j hj => h j (by omega))) i (by omega)
      · obtain rfl : i = k + 1 := by omega
        have hD := ih.mpr (fun j hj => h j (by omega))
        have e := avgL_pow_expand hp (k+1) (fun m => (f m : ℚ))
        have : (Dop p ^ (k+1)) (fun m => (f m : ℚ)) = (avgL p ^ (k+1)) (fun m => (f m : ℚ)) -
          ∑ m ∈ range (k+1), ((k+1).choose (m+1)) • (Qop p ^ (m+1))
            ((Dop p ^ (k + 1 - (m+1))) (fun m => (f m : ℚ))) := by rw [e]; abel
        rw [this]
        exact (h _ le_rfl).sub (hS hD)

lemma fwdDiff_iter_cast (f : ℤ → ℤ) (r : ℕ) :
    (fwdDiff 1)^[r] (fun m => (f m : ℚ)) = fun m => (((fwdDiff 1)^[r] f m : ℤ) : ℚ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext m; simp [fwdDiff]

lemma Dop_pow_apply (p : ℕ) (i : ℕ) (f : ℤ → ℤ) :
    (Dop p ^ i) (fun m => (f m : ℚ)) =
      fun n => (((fwdDiff 1)^[(p-1)*i] f n : ℤ) : ℚ) / (p : ℚ) ^ i := by
  unfold Dop
  rw [_root_.smul_pow, ← pow_mul, LinearMap.smul_apply, dL_pow_apply, fwdDiff_iter_cast]
  funext n; simp [div_eq_inv_mul]

lemma intV_div_iff {p : ℕ} (hp : p.Prime) (i : ℕ) (g : ℤ → ℤ) :
    IntV (fun n => ((g n : ℤ) : ℚ) / (p : ℚ) ^ i) ↔ ∀ n, (p : ℤ) ^ i ∣ g n := by
  have hp0 : ((p : ℚ) ^ i) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  constructor
  · intro h n; obtain ⟨z, hz⟩ := h n
    refine ⟨z, ?_⟩
    rw [div_eq_iff hp0] at hz
    exact_mod_cast (by rw [hz]; ring : ((g n : ℤ) : ℚ) = ((p:ℚ)^i * z))
  · intro h n; obtain ⟨z, hz⟩ := h n
    refine ⟨z, ?_⟩
    show ((g n : ℤ) : ℚ) / _ = _
    rw [hz]; push_cast; field_simp

theorem avgIntegral_iff {p : ℕ} (hp : p.Prime) (l : ℕ) (f : ℤ → ℤ) :
    AvgIntegral p l f ↔ ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ (fwdDiff 1)^[(p-1)*k] f n := by
  have e := key_equiv hp f l
  have h1 : AvgIntegral p l f ↔ ∀ i ≤ l, IntV ((avgL p ^ i) (fun m => (f m : ℚ))) := by
    unfold AvgIntegral IntV
    apply forall_congr'; intro i; apply imp_congr_right; intro _
    rw [Module.End.pow_apply]; rfl
  rw [h1, ← e]
  apply forall_congr'; intro i; apply imp_congr_right; intro _
  rw [Dop_pow_apply, intV_div_iff hp]

/-! ## Part II -/

def dd (m : ℕ) (φ : ℕ → ℤ) : ℤ := ∑ i ∈ range (m+1), (-1 : ℤ)^(m-i) * (m.choose i : ℤ) * φ i

lemma dd_add (m : ℕ) (φ ψ : ℕ → ℤ) : dd m (fun i => φ i + ψ i) = dd m φ + dd m ψ := by
  simp [dd, mul_add, Finset.sum_add_distrib]

lemma dd_mul (m : ℕ) (c : ℤ) (φ : ℕ → ℤ) : dd m (fun i => c * φ i) = c * dd m φ := by
  simp only [dd, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

lemma dd_sum {ι : Type*} (s : Finset ι) (m : ℕ) (φ : ι → ℕ → ℤ) :
    dd m (fun i => ∑ x ∈ s, φ x i) = ∑ x ∈ s, dd m (φ x) := by
  simp only [dd, Finset.mul_sum]; rw [Finset.sum_comm]

lemma dd_congr (m : ℕ) {φ ψ : ℕ → ℤ} (h : ∀ i ≤ m, φ i = ψ i) : dd m φ = dd m ψ := by
  apply Finset.sum_congr rfl; intro i hi; simp at hi; rw [h i (by omega)]

lemma dd_dvd (m : ℕ) {d : ℤ} {φ : ℕ → ℤ} (h : ∀ i ≤ m, d ∣ φ i) : d ∣ dd m φ := by
  apply Finset.dvd_sum; intro i hi; simp at hi
  exact Dvd.dvd.mul_left (h i (by omega)) _

lemma dd_eq_nat (m : ℕ) (φ : ℕ → ℤ) : dd m φ = (fwdDiff 1)^[m] φ 0 := by
  rw [fwdDiff_iter_eq_sum_shift]; unfold dd
  apply Finset.sum_congr rfl; intro i _; simp

lemma dd_eq_int (m : ℕ) (φ : ℤ → ℤ) (n : ℤ) : dd m (fun i => φ (n + i)) = (fwdDiff 1)^[m] φ n := by
  rw [fwdDiff_iter_eq_sum_shift]; unfold dd
  apply Finset.sum_congr rfl; intro i _; simp

lemma dd_desc (m d : ℕ) : dd m (fun i => (descPochhammer ℤ d).eval (i : ℤ)) =
    if d = m then (m.factorial : ℤ) else 0 := by
  have : (fun i : ℕ => (descPochhammer ℤ d).eval (i : ℤ)) =
      fun i => (d.factorial : ℤ) * ((fun x : ℕ => (x.choose d : ℤ)) i) := by
    funext i; rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; rfl
  rw [this, dd_mul, dd_eq_nat, fwdDiff_iter_choose_zero]
  split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all

lemma dd_poly_dvd (m : ℕ) (h : ℤ[X]) : (m.factorial : ℤ) ∣ dd m (fun i => h.eval (i : ℤ)) := by
  induction hN : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ N ih =>
  by_cases h0 : h = 0
  · subst h0; simp [dd]
  set q := h - C h.leadingCoeff * descPochhammer ℤ N with hq
  have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
  have hsplit : dd m (fun i => h.eval (i : ℤ)) =
      h.leadingCoeff * dd m (fun i => (descPochhammer ℤ N).eval (i : ℤ)) +
        dd m (fun i => q.eval (i : ℤ)) := by
    rw [← dd_mul, ← dd_add]; apply dd_congr; intro i _; simp [hq]
  rw [hsplit]
  apply dvd_add
  · apply Dvd.dvd.mul_left; rw [dd_desc]; split_ifs <;> simp
  · by_cases hq0 : q = 0
    · rw [hq0]; simp [dd]
    · have hdeg : q.degree < h.degree := by
        apply degree_sub_lt_left
        · rw [degree_C_mul hlc, degree_eq_natDegree h0, hN,
            degree_eq_natDegree (monic_descPochhammer ℤ N).ne_zero, descPochhammer_natDegree]
        · exact h0
        · rw [leadingCoeff_mul, leadingCoeff_C, (monic_descPochhammer ℤ N).leadingCoeff, mul_one]
      have := natDegree_lt_natDegree hq0 hdeg
      exact ih _ (by omega) q rfl

lemma dd_poly_zero (m : ℕ) (h : ℤ[X]) (hd : h.natDegree < m) :
    dd m (fun i => h.eval (i : ℤ)) = 0 := by
  have := dd_eq_int m h.eval 0
  simp only [zero_add] at this
  rw [this, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd]; rfl

lemma desc_zmod_p (p : ℕ) [hp : Fact p.Prime] :
    descPochhammer (ZMod p) p = X ^ p - X := by
  have h1 : 1 < p := hp.out.one_lt
  have hm : (X ^ p - X : (ZMod p)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  have hdX : (X ^ p - X : (ZMod p)[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq _ h1
  rw [← sub_eq_zero]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id
  · intro a
    simp only [id, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self, sub_zero]
    rw [descPochhammer_eval_eq_prod_range]
    apply Finset.prod_eq_zero (i := a.val) (by simpa using a.val_lt)
    simp
  · rw [ZMod.card]
    by_cases h0 : descPochhammer (ZMod p) p - (X ^ p - X) = 0
    · rw [h0]; simp; omega
    have hdeg : (descPochhammer (ZMod p) p - (X ^ p - X)).degree < (descPochhammer (ZMod p) p).degree := by
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree (monic_descPochhammer _ p).ne_zero, degree_eq_natDegree hm.ne_zero,
          descPochhammer_natDegree, hdX]
      · exact (monic_descPochhammer _ p).ne_zero
      · rw [(monic_descPochhammer _ p).leadingCoeff, hm.leadingCoeff]
    have := natDegree_lt_natDegree h0 hdeg
    rwa [descPochhammer_natDegree] at this

lemma desc_zmod_pa (p : ℕ) [hp : Fact p.Prime] (a : ℕ) :
    descPochhammer (ZMod p) (p * a) = (X ^ p - X) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, ← descPochhammer_mul, ih, desc_zmod_p, pow_succ]
    have : ((p * a : ℕ) : (ZMod p)[X]) = 0 := by
      rw [Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
    rw [this, sub_zero, comp_X]

lemma pow_dvd_fact (p a : ℕ) (hpos : 0 < p) : p ^ a ∣ (p * a).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Nat.mul_succ]
    have h1 : (p * a).factorial * (p * a + p) ∣ (p * a + p).factorial := by
      obtain ⟨t, ht⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
      rw [ht, ← add_assoc, Nat.factorial_succ, mul_comm]
      exact Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))
    exact (Nat.mul_dvd_mul ih (Dvd.intro_left (a+1) (by ring))).trans h1

lemma pk_dvd {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    (p : ℤ) ^ k ∣ p * (((p - 1) * k).factorial : ℕ) := by
  have h1 : p ^ (k - 1) ∣ ((p - 1) * k).factorial :=
    (pow_dvd_fact p (k-1) (by omega)).trans (Nat.factorial_dvd_factorial (by
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : t + 1 ≤ p := hkp
      rcases Nat.eq_zero_or_pos p with h | h
      · omega
      obtain ⟨u, rfl⟩ : ∃ u, p = u + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith))
  have : (p : ℤ) ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this]
  exact mul_dvd_mul_left _ (by exact_mod_cast h1)

def Good (p k : ℕ) (h : ℤ[X]) : Prop := (p : ℤ) ^ k ∣ dd ((p - 1) * k) (fun i => h.eval (i : ℤ))

lemma Good.add {p k : ℕ} {h h' : ℤ[X]} (a : Good p k h) (b : Good p k h') : Good p k (h + h') := by
  unfold Good at *; simp only [eval_add]; rw [dd_add]; exact dvd_add a b

lemma Good.zero (p k : ℕ) : Good p k 0 := by unfold Good; simp [dd]

lemma Good.sum {p k : ℕ} {ι : Type*} (s : Finset ι) {h : ι → ℤ[X]} (hh : ∀ i ∈ s, Good p k (h i)) :
    Good p k (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hh a (by simp)).add (ih fun i hi => hh i (by simp [hi]))

lemma Good.Cmul {p k : ℕ} {h : ℤ[X]} (a : Good p k h) (c : ℤ) : Good p k (C c * h) := by
  unfold Good at *; simp only [eval_mul, eval_C]; rw [dd_mul]; exact Dvd.dvd.mul_left a c

lemma Good_of_map {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) {h h' : ℤ[X]}
    (hmap : h.map (Int.castRingHom (ZMod p)) = h'.map (Int.castRingHom (ZMod p)))
    (hg : Good p k h') : Good p k h := by
  have hc : ∀ i, (p : ℤ) ∣ (h - h').coeff i := by
    intro i
    have : ((h - h').map (Int.castRingHom (ZMod p))).coeff i = 0 := by
      rw [Polynomial.map_sub, hmap, sub_self, coeff_zero]
    rw [coeff_map] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  obtain ⟨R, hR⟩ := (C_dvd_iff_dvd_coeff _ _).mpr hc
  have hh : h = h' + C (p : ℤ) * R := by rw [← hR]; ring
  unfold Good at *
  rw [hh]
  simp only [eval_add, eval_mul, eval_C]
  rw [dd_add, dd_mul]
  refine dvd_add hg ((pk_dvd hk1 hkp).trans (mul_dvd_mul_left _ (dd_poly_dvd _ R)))

lemma Good_term {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) {a b : ℕ} (hab : a + b ≤ p - 2)
    (r : ℤ[X]) (hr : r.natDegree ≤ b) : Good p k (descPochhammer ℤ (p * a) * r) := by
  unfold Good
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge ((p - 1) * k) (p * a) with hlt | hge
  · rw [dd_congr _ (ψ := fun _ => 0)]
    · simp [dd]
    · intro i hi
      simp only [eval_mul]
      rw [descPochhammer_eval_coe_nat_of_lt (by omega), zero_mul]
  · rw [dd_poly_zero]
    · simp
    · calc (descPochhammer ℤ (p * a) * r).natDegree ≤ p * a + b := by
            refine (natDegree_mul_le).trans ?_
            rw [descPochhammer_natDegree]; omega
        _ < (p - 1) * k := by
            obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
            simp only [Nat.add_sub_cancel, show q + 2 - 1 = q + 1 by omega] at hge hab ⊢
            have hak : a + 1 ≤ k := by
              by_contra hc; rw [not_le] at hc; nlinarith
            nlinarith

lemma Good_Xps {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) {s : ℕ} (hs : s ≤ p - 2) :
    Good p k (X ^ (p * s)) := by
  have := Fact.mk hp
  let h' : ℤ[X] := ∑ a ∈ range (s + 1), descPochhammer ℤ (p * a) * (X ^ (s - a) * C (s.choose a : ℤ))
  apply Good_of_map hk1 hkp (h' := h')
  · simp only [h', Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      descPochhammer_map, desc_zmod_pa]
    rw [pow_mul, show (X ^ p : (ZMod p)[X]) = (X ^ p - X) + X by ring, add_pow]
    apply Finset.sum_congr rfl; intro a _
    simp; ring
  · apply Good.sum; intro a ha
    simp at ha
    apply Good_term hp hk1 (a := a) (b := s - a) (by omega)
    calc (X ^ (s - a) * C (s.choose a : ℤ)).natDegree ≤ (X ^ (s - a) : ℤ[X]).natDegree + (C (s.choose a : ℤ)).natDegree := natDegree_mul_le
      _ ≤ s - a := by simp

lemma Good_descpow {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) {j : ℕ} (hj : j ≤ p - 2) :
    Good p k ((descPochhammer ℤ j) ^ p) := by
  have := Fact.mk hp
  let h' : ℤ[X] := ∑ s ∈ range (j + 1), C ((descPochhammer ℤ j).coeff s) * X ^ (p * s)
  apply Good_of_map hk1 hkp (h' := h')
  · simp only [h', Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      descPochhammer_map]
    rw [← ZMod.expand_card]
    conv_lhs => rw [as_sum_range_C_mul_X_pow' (descPochhammer (ZMod p) j)
      (n := j + 1) (by rw [descPochhammer_natDegree]; omega)]
    simp only [map_sum, map_mul, expand_C, map_pow, expand_X, pow_mul]
    apply Finset.sum_congr rfl; intro s _
    rw [← descPochhammer_map (Int.castRingHom (ZMod p)), coeff_map]
  · apply Good.sum; intro s hs
    simp at hs
    exact (Good_Xps hp hk1 hkp (s := s) (by omega)).Cmul _

lemma fwd_pres {d : ℤ} {g : ℤ → ℤ} (h : ∀ n, d ∣ g n) (r : ℕ) : ∀ n, d ∣ (fwdDiff 1)^[r] g n := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    intro n; rw [Function.iterate_succ_apply']
    exact dvd_sub (ih (n + 1)) (ih n)

lemma exists_e {p : ℕ} (hp : p.Prime) {j m : ℕ} (hj : j ≤ m) :
    ∃ e : ℕ, e * j.factorial = (m.factorial / p ^ (m.factorial.factorization p)) * p ^ (j / (p - 1)) := by
  have := Fact.mk hp
  set v := j.factorial.factorization p with hv
  have hv' : (p - 1) * v ≤ j := by
    rw [hv, Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]; omega
  have hvw : v ≤ j / (p - 1) := (Nat.le_div_iff_mul_le (by have := hp.two_le; omega)).mpr
    (by rw [mul_comm]; exact hv')
  obtain ⟨t, ht⟩ := Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.factorial_dvd_factorial hj) p
  refine ⟨t * p ^ (j / (p - 1) - v), ?_⟩
  have hj' := Nat.ordProj_mul_ordCompl_eq_self j.factorial p
  rw [ht]
  conv_lhs => rw [← hj']
  rw [← hv]
  have : p ^ (j / (p - 1)) = p ^ (j / (p - 1) - v) * p ^ v := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

lemma partII {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) (f : ℤ → ℤ)
    (hf : ∀ i ≤ k, ∀ n, (p : ℤ) ^ i ∣ (fwdDiff 1)^[(p - 1) * i] f n) (n : ℤ) :
    (p : ℤ) ^ k ∣ (fwdDiff 1)^[(p - 1) * k] (fun x => f x ^ p) n := by
  have := Fact.mk hp
  have hp2 := hp.two_le
  set m := (p - 1) * k with hm
  set w : ℕ → ℕ := fun j => j / (p - 1) with hw
  set x : ℕ → ℤ := fun j => (fwdDiff 1)^[j] f n with hx
  have hxd : ∀ j ≤ m, (p : ℤ) ^ (w j) ∣ x j := by
    intro j hj
    have hwk : w j ≤ k := Nat.div_le_of_le_mul (by rw [hm] at hj; linarith)
    have hsplit : j = j % (p - 1) + (p - 1) * w j := by
      simp only [hw]; rw [add_comm, Nat.div_add_mod]
    have hit : (fwdDiff 1)^[j] f n = (fwdDiff 1)^[j % (p - 1)] ((fwdDiff 1)^[(p - 1) * w j] f) n := by
      rw [← Function.iterate_add_apply, ← hsplit]
    simp only [hx]
    rw [hit]
    exact fwd_pres (hf _ hwk) _ n
  set y : ℕ → ℤ := fun j => x j / (p : ℤ) ^ (w j) with hy
  have hxy : ∀ j ≤ m, x j = (p : ℤ) ^ (w j) * y j := by
    intro j hj; simp only [hy]; rw [Int.mul_ediv_cancel' (hxd j hj)]
  set L : ℕ := m.factorial / p ^ (m.factorial.factorization p) with hL
  have hLcop : Nat.Coprime p L := Nat.coprime_ordCompl hp (Nat.factorial_ne_zero m)
  have he : ∀ j, ∃ e : ℕ, j ≤ m → e * j.factorial = L * p ^ (w j) := by
    intro j
    by_cases hj : j ≤ m
    · obtain ⟨e, he⟩ := exists_e hp hj; exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using he
  set G : ℤ[X] := ∑ j ∈ range (m + 1), C (y j * e j) * descPochhammer ℤ j with hG
  have hGe : ∀ i ≤ m, G.eval (i : ℤ) = L * f (n + i) := by
    intro i hi
    have hsh := shift_eq_sum_fwdDiff_iter (h := (1 : ℤ)) f i n
    simp only [nsmul_eq_mul, mul_one] at hsh
    have hext : ∑ x ∈ range (i + 1), (i.choose x : ℤ) * (fwdDiff 1)^[x] f n =
        ∑ x ∈ range (m + 1), (i.choose x : ℤ) * (fwdDiff 1)^[x] f n := by
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega : i + 1 ≤ m + 1))
      intro j _ hj; simp at hj
      simp [Nat.choose_eq_zero_of_lt (by omega : i < j)]
    rw [hsh, hext]
    · rw [hG, eval_finsetSum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      simp at hj
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose]
      have h1 := he j (by omega)
      have h2 := hxy j (by omega)
      simp only [hx] at h2
      rw [h2]
      have h1' : (e j : ℤ) * (j.factorial : ℤ) = (L : ℤ) * (p : ℤ) ^ (w j) := by exact_mod_cast h1
      push_cast
      linear_combination (y j * (i.choose j : ℤ)) * h1'
  have hmain : (L : ℤ) ^ p * (fwdDiff 1)^[m] (fun x => f x ^ p) n =
      dd m (fun i => (G ^ p).eval (i : ℤ)) := by
    rw [← dd_eq_int, ← dd_mul]
    apply dd_congr; intro i hi
    rw [eval_pow, hGe i hi, mul_pow]
  have hgood : Good p k (G ^ p) := by
    apply Good_of_map hk1 hkp (h' := ∑ j ∈ range (m + 1), (C (y j * e j) * descPochhammer ℤ j) ^ p)
    · rw [hG, Polynomial.map_pow, Polynomial.map_sum, sum_pow_char, Polynomial.map_sum]
      simp only [Polynomial.map_pow]
    · apply Good.sum; intro j hj
      simp at hj
      rcases Nat.lt_or_ge j (p - 1) with hjp | hjp
      · rw [mul_pow, ← C_pow]
        exact (Good_descpow hp hk1 hkp (by omega)).Cmul _
      · unfold Good
        apply dd_dvd; intro i _
        rw [eval_pow]
        have hw1 : 1 ≤ w j := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hpd : (p : ℤ) ∣ (C (y j * e j) * descPochhammer ℤ j).eval (i : ℤ) := by
          rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
            Nat.descFactorial_eq_factorial_mul_choose]
          have h1' : (e j : ℤ) * (j.factorial : ℤ) = (L : ℤ) * (p : ℤ) ^ (w j) := by
            exact_mod_cast he j (by omega)
          have : y j * (e j : ℤ) * ((j.factorial * i.choose j : ℕ) : ℤ) =
              (p : ℤ) * (y j * L * p ^ (w j - 1) * i.choose j) := by
            push_cast
            have hpw : (p : ℤ) ^ (w j) = p * p ^ (w j - 1) := by
              rw [← pow_succ']; congr 1; omega
            linear_combination (y j * (i.choose j : ℤ)) * h1' + (y j * L * (i.choose j : ℤ)) * hpw
          rw [this]; exact dvd_mul_right _ _
        exact (pow_dvd_pow (p : ℤ) hkp).trans (pow_dvd_pow_of_dvd hpd p)
  unfold Good at hgood
  rw [← hm, ← hmain] at hgood
  have hcop : IsCoprime ((p : ℤ) ^ k) ((L : ℤ) ^ p) := by
    rw [show ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) by push_cast; rfl,
      show ((L : ℤ) ^ p) = ((L ^ p : ℕ) : ℤ) by push_cast; rfl, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow k p hLcop
  exact hcop.dvd_of_dvd_mul_left hgood

end OMA.S_mo_68595.Aux

theorem OMA.solution : type_of% @OMA.S_mo_68595.main := by
  intro p hp l hl f hf
  rw [OMA.S_mo_68595.Aux.avgIntegral_iff hp] at hf ⊢
  intro k hk n
  rcases Nat.eq_zero_or_pos k with h0 | hk1
  · subst h0; simp
  exact OMA.S_mo_68595.Aux.partII hp hk1 (by omega) f (fun i hi => hf i (by omega)) n

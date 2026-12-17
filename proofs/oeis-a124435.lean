import OMAStatements.S_oeis_a124435

namespace OMA.S_oeis_a124435

namespace Proof

open Finset BigOperators

/-! ### Part 1: Elementary p-adic divisibility in ℚ -/

-- Note: removed DivP.neg, DivP.sub, DivP.pow, DivP.of_int_dvd, DivP.to_nat_modEq,
-- DivP.div_nat_of_padic, DivP.unit_inv, DivP.prod_one_add, DivP.of_prod_eq_of_unit,
-- five_mul_padicValNat_le, padicValNat_le_pred and padicValNat_pow_sub_one_le; added DivP.of_PDiv (Part 3).

private def DivP (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ 0 < b ∧ q * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ)

private lemma DivP.zero (p k : ℕ) (hp : p.Prime) : DivP p k 0 :=
  ⟨0, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : k₁ ≤ k₂) (hq : DivP p k₂ q) :
    DivP p k₁ q := by
  rcases hq with ⟨a, b, hpb, hb, heq⟩
  refine ⟨(p : ℤ) ^ (k₂ - k₁) * a, b, hpb, hb, ?_⟩
  rw [heq]; push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private lemma DivP.add {p k : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k x) (hy : DivP p k y) : DivP p k (x + y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    Nat.mul_pos hb₁ hb₂, ?_⟩
  push_cast
  calc (x + y) * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (b₂ : ℚ) + (y * (b₂ : ℚ)) * (b₁ : ℚ) := by ring
    _ = (p : ℚ) ^ k * (a₁ : ℚ) * (b₂ : ℚ) + (p : ℚ) ^ k * (a₂ : ℚ) * (b₁ : ℚ) := by
          rw [heq₁, heq₂]
    _ = (p : ℚ) ^ k * ((a₁ : ℚ) * (b₂ : ℚ) + (a₂ : ℚ) * (b₁ : ℚ)) := by ring

private lemma DivP.mul {p k₁ k₂ : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k₁ x) (hy : DivP p k₂ y) : DivP p (k₁ + k₂) (x * y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    Nat.mul_pos hb₁ hb₂, ?_⟩
  push_cast
  calc x * y * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (y * (b₂ : ℚ)) := by ring
    _ = ((p : ℚ) ^ k₁ * (a₁ : ℚ)) * ((p : ℚ) ^ k₂ * (a₂ : ℚ)) := by rw [heq₁, heq₂]
    _ = (p : ℚ) ^ (k₁ + k₂) * ((a₁ : ℚ) * (a₂ : ℚ)) := by rw [pow_add]; ring

private lemma DivP.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, DivP p k (f i)) : DivP p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DivP.zero p k hp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hp
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma DivP.int_zero (p : ℕ) (hp : p.Prime) (a : ℤ) : DivP p 0 (a : ℚ) :=
  ⟨a, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.nat_zero (p : ℕ) (hp : p.Prime) (n : ℕ) : DivP p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.of_nat_dvd {p k : ℕ} (hp : p.Prime) {n : ℕ}
    (h : p ^ k ∣ n) : DivP p k (n : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨(c : ℤ), 1, by simpa using hp.not_dvd_one, Nat.one_pos, by push_cast; ring⟩

private lemma DivP.to_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : DivP p k (a : ℚ)) : ((p : ℤ) ^ k) ∣ a := by
  rcases h with ⟨c, b, hpb, _, heq⟩
  have hz : a * (b : ℤ) = (p : ℤ) ^ k * c := by exact_mod_cast heq
  have hdvd : ((p : ℤ) ^ k) ∣ a * (b : ℤ) := ⟨c, hz⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have h1 : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    exact_mod_cast (h1.pow_left k).isCoprime
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma DivP.inv_nat {p : ℕ} {n : ℕ} (hpn : ¬ p ∣ n) (hn : 0 < n) :
    DivP p 0 ((n : ℚ)⁻¹) := by
  refine ⟨1, n, hpn, hn, ?_⟩
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hne]

/-! ### Part 2: Power sums mod p and Wolstenholme's theorem -/

-- Note: this part was removed entirely (zmod_sum_pow_eq_zero, sum_range_pow_dvd, sum_inv_sq_divP,
-- wolstenholme_half); Wolstenholme-type power-sum congruences now come from the reused Part 3 code.

/-! ### Part 3: Elementary Proof of Kazandzidis's Theorem -/

-- Note: removed bernoulli_mul_p_divP, odd_pow_sub_dvd, faulhaberPoly, faulhaberPoly_eval,
-- faulhaberPoly_coeff, sdPoly, sdPoly_eval, sdPoly_odd, coeff_comp_C_mul_X, sdPoly_coeff_even,
-- sdPoly_natDegree_le, sdPoly_diff_divP, expPoly, logPoly, expPoly_eval_add_sub_mul, expPoly_eval_sum,
-- expPoly_comp_logPoly_coeff, expPoly_logPoly_divP, kazandzidis_aux_phi and factorial_mul_p_eq.
-- The PDiv code below is a selection of declarations (PDiv through kazandzidis_choose_pdiv), each reused verbatim; added DivP.of_PDiv;
-- rewrote kazandzidis (statement now uses padicValNat p a + padicValNat p b + padicValNat p (a - b);
-- new proof derives it from kazandzidis_choose_pdiv instead of the exp/log polynomial argument).
-- Credit for the construction: @draonbioetl (proofs/oeis-a376458.lean, PR 67759)

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.pow_p (p k : ℕ) : PDiv p k ((p : ℚ) ^ k) :=
  ⟨1, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.of_int_eq {p : ℕ} {q : ℚ} (a : ℤ) (h : q = (a : ℚ)) : PDiv p 0 q :=
  h ▸ PDiv.intCast p a

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.natCast_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨(m : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

private lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add hp h₂.neg

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma PDiv.mul_zero {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k q₁) (h₂ : PDiv p 0 q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

private lemma PDiv.zero_mul {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p 0 q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

private lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) : ∀ n : ℕ, PDiv p (n * k) (q ^ n)
  | 0 => by simpa using PDiv.intCast p 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (h.pow n).mul h

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.prod_zero {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p 0 (f i)) : PDiv p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.intCast p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_zero
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma PDiv.of_mul_nat_coprime {p k d : ℕ} {q : ℚ} (hd0 : d ≠ 0)
    (hd : Nat.Coprime d p) (h : PDiv p k ((d : ℚ) * q)) : PDiv p k q := by
  have hdiv := h.div_nat_coprime hd
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have heq : (d : ℚ) * q / (d : ℚ) = q := by field_simp [hdq]
  rwa [heq] at hdiv

private lemma PDiv.prod_sub_prod {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, PDiv p 0 (f i)) (hg : ∀ i ∈ s, PDiv p 0 (g i))
    (hfg : ∀ i ∈ s, PDiv p k (f i - g i)) :
    PDiv p k ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    have h1 : PDiv p k ((f a - g a) * ∏ i ∈ s, f i) :=
      (hfg a (Finset.mem_insert_self a s)).mul_zero
        (PDiv.prod_zero s f fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 : PDiv p k (g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)) :=
      (hg a (Finset.mem_insert_self a s)).zero_mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hg i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
    exact h1.add hp h2

private lemma prod_one_add_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  have h1 : ∀ i ∈ s, PDiv p 0 (1 + f i) := fun i hi =>
    (PDiv.intCast p 1).add hp ((hf i hi).mono (Nat.zero_le k))
  have h2 : ∀ i ∈ s, PDiv p 0 (1 : ℚ) := fun _ _ => PDiv.intCast p 1
  have h3 : ∀ i ∈ s, PDiv p k ((1 + f i) - 1) := fun i hi => by simpa using hf i hi
  simpa using PDiv.prod_sub_prod hp s (fun i => 1 + f i) (fun _ => 1) h1 h2 h3

private lemma prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := prod_one_add_sub_one hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma prod_one_add_sub_quad {ι : Type*} {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (3 * k) ((∏ i ∈ s, (1 + f i)) - 1 - (∑ i ∈ s, f i) -
      ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2) / 2) := by
  classical
  have _ := hp3
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (3 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hlin := prod_one_add_sub_linear hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) -
        ((f a + ∑ i ∈ s, f i) ^ 2 - (f a ^ 2 + ∑ i ∈ s, f i ^ 2)) / 2 =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i -
          ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) / 2) +
        f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by ring
    rw [hrew]
    have hmul : PDiv p (3 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i)) := by
      have hm := hfa.mul hlin
      rwa [show k + 2 * k = 3 * k by omega] at hm
    exact hih.add hp hmul

private lemma coprime_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : Nat.Coprime n p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma coprime_two_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

private lemma coprime_three_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

private def USet (p m e : ℕ) : Finset ℕ :=
  (Finset.range (m * p ^ e)).filter (fun t => ¬ p ∣ t)

private lemma mem_USet {p m e t : ℕ} : t ∈ USet p m e ↔ t < m * p ^ e ∧ ¬ p ∣ t := by
  simp [USet]

private lemma pos_of_mem_USet {p m e t : ℕ} (ht : t ∈ USet p m e) : 1 ≤ t := by
  have h := (mem_USet.mp ht).2
  by_contra h0
  have ht0 : t = 0 := by omega
  subst ht0
  exact h (dvd_zero p)

private lemma USet_one_eq_Ico {p : ℕ} (_hp : p.Prime) :
    USet p 1 1 = Finset.Ico 1 p := by
  ext t
  simp only [USet, one_mul, pow_one, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨ht, hnd⟩
    refine ⟨?_, ht⟩
    by_contra h0
    have : t = 0 := by omega
    subst this
    exact hnd (dvd_zero p)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega

private lemma sum_USet_split_blocks {R : Type*} [AddCommMonoid R] (p m e : ℕ) (he : 1 ≤ e)
    (f : ℕ → R) :
    (∑ t ∈ USet p m e, f t) =
      ∑ q ∈ Finset.range m, ∑ s ∈ USet p 1 e, f (q * p ^ e + s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ => (t / p ^ e, t % p ^ e)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet] at ht
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul]
    have hpe : 0 < p ^ e := by
      by_contra h0
      have : p ^ e = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), Nat.mod_lt t hpe, ?_⟩
    intro hd
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hdiv : t = p ^ e * (t / p ^ e) + t % p ^ e := (Nat.div_add_mod t (p ^ e)).symm
    exact ht.2 (by rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_left hpe_dvd _) hd)
  · intro a _ b _ hab
    have h1 : a / p ^ e = b / p ^ e := congrArg Prod.fst hab
    have h2 : a % p ^ e = b % p ^ e := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a (p ^ e), ← Nat.div_add_mod b (p ^ e), h1, h2]
  · intro ⟨q, s⟩ hqs
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul] at hqs
    refine ⟨q * p ^ e + s, ?_, ?_⟩
    · rw [mem_USet]
      refine ⟨?_, ?_⟩
      · calc q * p ^ e + s < q * p ^ e + p ^ e := by omega
          _ = (q + 1) * p ^ e := by ring
          _ ≤ m * p ^ e := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hmul : p ∣ q * p ^ e := dvd_mul_of_dvd_right hpe_dvd q
        exact hqs.2.2 ((Nat.dvd_add_right hmul).mp hd)
    · have hpe : 0 < p ^ e := by omega
      ext
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_div hpe, Nat.div_eq_of_lt hqs.2.1, add_zero]
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_mod, Nat.mod_eq_of_lt hqs.2.1]
  · intro t _
    dsimp
    rw [mul_comm (t / p ^ e) (p ^ e), Nat.div_add_mod]

private lemma sum_USet_inv_pow_odd {p m e d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hd : Odd d) :
    PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) := by
  have hpair : (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab
      rw [mem_USet] at ha hb
      omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht
      rw [mem_USet] at ht
      have hsub : m * p ^ e - (m * p ^ e - t) = t := Nat.sub_sub_self (by omega)
      rw [hsub]
  have h2 : (2 : ℚ) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, h2]
  apply PDiv.sum hp
  intro t ht
  have htm := mem_USet.mp ht
  have hcop_t : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
  have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
  have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
    intro hsub
    have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
    exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
  have hcop_sub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
  have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d =
      (((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d) /
        (((t ^ d * (m * p ^ e - t) ^ d : ℕ) : ℚ)) := by
    rw [inv_pow, inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    field_simp [ht0, hsub0]
  rw [hrew]
  have hdvd_nat : (m * p ^ e : ℤ) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d := by
    have hsum : ((m * p ^ e - t : ℕ) : ℤ) + (t : ℤ) = (m * p ^ e : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
    rw [← hsum]
    exact hd.add_dvd_pow_add_pow _ _
  have hpe_dvd_z : ((p : ℤ) ^ e) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d :=
    dvd_trans ⟨(m : ℤ), by ring⟩ hdvd_nat
  have hnum : PDiv p e ((((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d)) := by
    have := PDiv.intCast_pow_dvd hpe_dvd_z
    simpa using this
  exact hnum.div_nat_coprime ((hcop_t.pow_left d).mul_left (hcop_sub.pow_left d))

private lemma sum_USet_inv_pow_zmod {p e d : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    (hz : (∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d)) = 0) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ d) := by
  let S := USet p 1 e
  let D : ℕ := ∏ s ∈ S, s ^ d
  have hcop_s : ∀ s ∈ S, Nat.Coprime s p := fun s hs => coprime_of_not_dvd hp (mem_USet.mp hs).2
  have hcop_D : Nat.Coprime D p := by
    change Nat.Coprime (∏ s ∈ S, s ^ d) p
    exact Nat.Coprime.prod_left fun s hs => (hcop_s s hs).pow_left d
  have hD_pos : ∀ s ∈ S, s ^ d ∣ D := fun s hs => Finset.dvd_prod_of_mem _ hs
  let A : ℕ := ∑ s ∈ S, D / s ^ d
  have hsum_eq : (∑ s ∈ S, ((s : ℚ)⁻¹) ^ d) = (A : ℚ) / (D : ℚ) := by
    have hD0 : (D : ℚ) ≠ 0 := by
      intro h0
      have : D = 0 := by exact_mod_cast h0
      rw [this] at hcop_D
      exact hp.ne_one (by simpa using hcop_D)
    rw [eq_div_iff hD0, Finset.sum_mul]
    simp only [A, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hmul : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
    have hmulq : ((D / s ^ d : ℕ) : ℚ) * (s : ℚ) ^ d = (D : ℚ) := by exact_mod_cast hmul
    rw [inv_pow, ← hmulq]
    field_simp [hs0]
  rw [hsum_eq]
  have hA_zmod : (A : ZMod (p ^ e)) = 0 := by
    have hbij : (A : ZMod (p ^ e)) =
        (D : ZMod (p ^ e)) *
          ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
      rw [Finset.mul_sum]
      simp only [A, Nat.cast_sum]
      refine Finset.sum_bij (fun s hs =>
          ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have hval : (a : ZMod (p ^ e)) = (b : ZMod (p ^ e)) := by
          have := congrArg Units.val hab
          simpa [ZMod.coe_unitOfCoprime] using this
        have ha_lt : a < p ^ e := by simpa [S, USet] using (mem_USet.mp ha).1
        have hb_lt : b < p ^ e := by simpa [S, USet] using (mem_USet.mp hb).1
        have hmod : a % p ^ e = b % p ^ e := by
          have := (ZMod.natCast_eq_natCast_iff' a b (p ^ e)).mp hval
          exact this
        rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
      · intro u _
        let s : ℕ := (u : ZMod (p ^ e)).val
        have hs_lt : s < p ^ e := ZMod.val_lt _
        have hs_cast : (s : ZMod (p ^ e)) = (u : ZMod (p ^ e)) := ZMod.natCast_zmod_val _
        have hs_cop : Nat.Coprime s (p ^ e) := by
          have h1 : IsUnit (s : ZMod (p ^ e)) := by rw [hs_cast]; exact u.isUnit
          rwa [ZMod.isUnit_iff_coprime] at h1
        have hs_nd : ¬ p ∣ s := by
          intro hd
          have h1 : p ∣ Nat.gcd s (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
          rw [hs_cop.gcd_eq_one] at h1
          exact hp.not_dvd_one h1
        refine ⟨s, mem_USet.mpr ⟨by simpa using hs_lt, hs_nd⟩, ?_⟩
        ext
        simp [ZMod.coe_unitOfCoprime, hs_cast]
      · intro s hs
        set u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)
        have hu_val : (u : ZMod (p ^ e)) = (s : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime _ _
        have hmul_nat : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
        have hmul_z : ((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d =
            (D : ZMod (p ^ e)) := by
          rw [hu_val]
          have hcast : (((D / s ^ d) * s ^ d : ℕ) : ZMod (p ^ e)) = (D : ZMod (p ^ e)) := by
            rw [hmul_nat]
          simpa [Nat.cast_mul, Nat.cast_pow] using hcast
        calc ((D / s ^ d : ℕ) : ZMod (p ^ e))
            = ((D / s ^ d : ℕ) : ZMod (p ^ e)) * ((u : ZMod (p ^ e)) ^ d *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
                rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
          _ = (((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d) *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by ring
          _ = (D : ZMod (p ^ e)) * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by
                rw [hmul_z]
    rw [hbij, hz, mul_zero]
  have hdvd : p ^ e ∣ A := (ZMod.natCast_eq_zero_iff A (p ^ e)).mp hA_zmod
  exact (PDiv.natCast_pow_dvd hdvd).div_nat_coprime hcop_D

private lemma sum_USet_inv_sq {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  apply sum_USet_inv_pow_zmod hp he
  have hcop2 : Nat.Coprime 2 (p ^ e) := (coprime_two_of_ge_five hp hp5).pow_right e
  have hcop3 : Nat.Coprime 3 (p ^ e) := (coprime_three_of_ge_five hp hp5).pow_right e
  let u2 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 2 hcop2
  let u3 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 3 hcop3
  set S : ZMod (p ^ e) :=
    ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2)
  have hshift : ((u2 : ZMod (p ^ e)) ^ 2) * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u2⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by exact mul_left_cancel h)
      (fun u _ => ⟨u2 * u, Finset.mem_univ _, by group⟩) ?_
    intro u _
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have h4 : (u2 : ZMod (p ^ e)) ^ 2 = (4 : ZMod (p ^ e)) := by
    have : (u2 : ZMod (p ^ e)) = (2 : ZMod (p ^ e)) := by
      simp [u2]
    rw [this]; norm_num
  have h3S : (u3 : ZMod (p ^ e)) * S = 0 := by
    have hu3 : (u3 : ZMod (p ^ e)) = (3 : ZMod (p ^ e)) := by
      simp [u3]
    rw [hu3]
    rw [h4] at hshift
    have : (4 : ZMod (p ^ e)) * S - 1 * S = 0 := by rw [hshift, one_mul, sub_self]
    have h3 : ((4 : ZMod (p ^ e)) - 1) * S = 0 := by linear_combination this
    norm_num at h3
    exact h3
  have := congrArg (fun x => ((u3⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * x) h3S
  simpa [← mul_assoc, ← Units.val_mul] using this

private def E1 (p u : ℕ) : ℚ := ∑ t ∈ USet p u 1, (t : ℚ)⁻¹

private def S2 (p e : ℕ) : ℚ := ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2

private lemma sum_USet_inv_sq_blocks {p m e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p (2 * e) ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by
  rw [sum_USet_split_blocks p m e he]
  have hm : (m : ℚ) * S2 p e = ∑ q ∈ Finset.range m, S2 p e := by simp
  rw [hm, ← Finset.sum_sub_distrib]
  apply PDiv.sum hp
  intro q _
  simp only [S2]
  have hodd : PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) :=
    sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
  have hlin : PDiv p (2 * e) (2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    have h2q : PDiv p 0 (2 * (q : ℚ)) := PDiv.of_int_eq (2 * (q : ℤ)) (by push_cast; ring)
    have h1 : PDiv p e (2 * (q : ℚ) * (p : ℚ) ^ e) := h2q.zero_mul (PDiv.pow_p p e)
    simpa [two_mul] using h1.mul hodd
  have hrem : PDiv p (2 * e)
      (((∑ s ∈ USet p 1 e, (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2) -
        ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) +
        2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    have hsm := mem_USet.mp hs
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
    have hnd_qs : ¬ p ∣ (q * p ^ e + s) := by
      intro hd
      have hpe : p ∣ q * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
      exact hsm.2 ((Nat.dvd_add_right hpe).mp hd)
    have hcqs : Nat.Coprime (q * p ^ e + s) p := coprime_of_not_dvd hp hnd_qs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hqs0 : ((q * p ^ e + s : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hrew : (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2 +
        2 * (q : ℚ) * (p : ℚ) ^ e * ((s : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (2 * e) * ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) /
          (((s ^ 3 * (q * p ^ e + s) ^ 2 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hqs0]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) :=
      PDiv.of_int_eq ((q : ℤ) ^ 2 * (3 * (s : ℤ) + 2 * (q : ℤ) * (p : ℤ) ^ e)) (by push_cast; ring)
    exact ((PDiv.pow_p p (2 * e)).mul_zero hpoly).div_nat_coprime
      ((hcs.pow_left 3).mul_left (hcqs.pow_left 2))
  simpa using hrem.sub hp hlin

private lemma E1_cong_general {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (3 * (v + 1)) (2 * E1 p (m * p ^ v) +
      ((m : ℚ) ^ 2) * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
  let e := v + 1
  have he : 1 ≤ e := by omega
  have hUSet : USet p (m * p ^ v) 1 = USet p m e := by
    simp only [USet, e, pow_succ, pow_zero, one_mul, mul_assoc]
  have hE1 : E1 p (m * p ^ v) = ∑ t ∈ USet p m e, (t : ℚ)⁻¹ := by
    simp only [E1, hUSet]
  rw [hE1]
  have hpair : (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ∑ t ∈ USet p m e, ((m * p ^ e - t : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab; rw [mem_USet] at ha hb; omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht; rw [mem_USet] at ht; rw [Nat.sub_sub_self (by omega)]
  have h2E : (2 : ℚ) * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ((m : ℚ) * (p : ℚ) ^ e) *
        ∑ t ∈ USet p m e, ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((m * p ^ e - t : ℕ) : ℚ) + (t : ℚ) = (m : ℚ) * (p : ℚ) ^ e := by
      have := Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
      exact_mod_cast this
    field_simp [ht0, hsub0]
    linarith
  have hterm_id : PDiv p (3 * e)
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) := by
    rw [h2E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro t ht
    have htm := mem_USet.mp ht
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
      intro hsub
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
    have hcsub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((m * p ^ e - t : ℕ) : ℚ) = (m : ℚ) * (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ m * p ^ e)
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    have hrew : (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ +
        (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 2 +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (3 * e) * (m : ℚ) ^ 3 / (((t ^ 3 * (m * p ^ e - t) : ℕ) : ℚ)) := by
      push_cast
      field_simp [ht0, hsub0]
      rw [hsub_cast,
          show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (3 * e) = ((p : ℚ) ^ e) ^ 3 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    exact ((PDiv.pow_p p (3 * e)).mul_zero (PDiv.of_int_eq ((m : ℤ) ^ 3) (by push_cast; ring))).div_nat_coprime
      ((hct.pow_left 3).mul_left hcsub)
  have hmid : PDiv p (3 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) *
      ∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) := by
    have h1 : PDiv p (2 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (2 * e))
    have h2 : PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) :=
      sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
    have hm := h1.mul h2
    rwa [show 2 * e + e = 3 * e by omega] at hm
  have hsq : PDiv p (3 * e) ((m : ℚ) * (p : ℚ) ^ e *
      ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e)) := by
    have h1 : PDiv p e ((m : ℚ) * (p : ℚ) ^ e) :=
      (PDiv.natCast p m).zero_mul (PDiv.pow_p p e)
    have hm := h1.mul (sum_USet_inv_sq_blocks (m := m) hp hp5 he)
    rwa [show e + 2 * e = 3 * e by omega] at hm
  have hcomb : 2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) + (m : ℚ) ^ 2 * (p : ℚ) ^ e * S2 p e =
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) -
      (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) -
      (m : ℚ) * (p : ℚ) ^ e * ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by ring
  rw [hcomb]
  exact (hterm_id.sub hp hmid).sub hp hsq

private lemma E1_pdiv_bound {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (2 * v + 2) (E1 p (m * p ^ v)) := by
  have h1 := E1_cong_general (p := p) (m := m) (v := v) hp hp5
  have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
  have h2 : PDiv p (2 * v + 2) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
    have ha : PDiv p (v + 1) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (v + 1))
    have hm := ha.mul hS2
    rwa [show v + 1 + (v + 1) = 2 * v + 2 by omega] at hm
  have h2E : PDiv p (2 * v + 2) (2 * E1 p (m * p ^ v)) := by
    have := (h1.mono (by omega : 2 * v + 2 ≤ 3 * (v + 1))).sub hp h2
    simpa using this
  exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    (by simpa using h2E)

private lemma choose_add_eq_prod (n u : ℕ) :
    (((n + u).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 u, ((n + i : ℚ) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    rw [← ih]
    have hrec : (n + (u + 1)).choose (u + 1) * (u + 1) = (n + u).choose u * (n + u + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (n + u) u
      have h2 : (n + u).choose u * (n + u + 1) = (n + u + 1) * (n + u).choose u := mul_comm _ _
      have h3 : (n + (u + 1)).choose (u + 1) * (u + 1) = (u + 1) * (n + u + 1).choose (u + 1) := by
        rw [mul_comm, Nat.add_assoc]
      linarith
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrecQ : (((n + (u + 1)).choose (u + 1) : ℕ) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (((n + u).choose u : ℕ) : ℚ) * ((n + u + 1 : ℕ) : ℚ) := by
      exact_mod_cast hrec
    field_simp [hu1]
    push_cast at hrecQ ⊢
    linarith

private lemma Icc_split_dvd_prod {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    ∏ i ∈ Finset.Icc 1 u, f i =
      (∏ t ∈ Finset.Icc 1 (u / p), f (p * t)) *
        (∏ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i), f i) := by
  have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 u) (fun i => p ∣ i) f).symm
  rw [hpart]
  congr 1
  refine Finset.prod_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    rcases hi.2 with ⟨k, rfl⟩
    have hk : 1 ≤ k := by nlinarith [hp.pos]
    have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
    rw [hdiv]
    exact ⟨hk, (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    have h1 := Nat.mul_div_cancel' ha.2
    have h2 := Nat.mul_div_cancel' hb.2
    linarith [congrArg (p * ·) hab]
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    have hle : p * t ≤ u := by
      have := (Nat.le_div_iff_mul_le hp.pos).mp ht.2
      linarith
    refine ⟨p * t, ?_, Nat.mul_div_cancel_left t hp.pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith [hp.two_le], hle⟩, ⟨t, rfl⟩⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi
    rw [Nat.mul_div_cancel' hi.2]

private lemma filter_Icc_p_mul_eq_USet (p b : ℕ) (_hp : p.Prime) :
    (Finset.Icc 1 (p * b)).filter (fun i => ¬ p ∣ i) = USet p b 1 := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_USet, pow_one]
  have hpb : b * p = p * b := mul_comm b p
  constructor
  · rintro ⟨⟨_, hle⟩, hnd⟩
    refine ⟨?_, hnd⟩
    have hne : t ≠ p * b := fun h => hnd (h ▸ dvd_mul_right p b)
    omega
  · rintro ⟨hlt, hnd⟩
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      exact hnd (this ▸ dvd_zero p)
    exact ⟨⟨ht1, by linarith⟩, hnd⟩

private lemma choose_p_mul_eq_choose_mul_prod (p a b : ℕ) (hp : p.Prime) (hba : b ≤ a) :
    (((p * a).choose (p * b) : ℕ) : ℚ) =
      ((a.choose b : ℕ) : ℚ) *
        ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
  set d := a - b
  have ha : d + b = a := Nat.sub_add_cancel hba
  have hpa : p * d + p * b = p * a := by rw [← mul_add, ha]
  rw [← hpa, ← ha, choose_add_eq_prod, choose_add_eq_prod]
  rw [Icc_split_dvd_prod p (p * b) hp]
  rw [Nat.mul_div_cancel_left b hp.pos, filter_Icc_p_mul_eq_USet p b hp]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
    push_cast
    field_simp [hp0, ht0]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    push_cast
    field_simp [ht0]
    ring

private lemma card_USet_one_even (p b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Even (USet p b 1).card := by
  have hcard : (USet p b 1).card = b * (p - 1) := by
    have hsum : (USet p b 1).card = ∑ _t ∈ USet p b 1, (1 : ℕ) := by simp
    rw [hsum, sum_USet_split_blocks p b 1 le_rfl]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
    rw [USet_one_eq_Ico hp, Nat.card_Ico]
  rw [hcard]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨k, rfl⟩
  rw [Nat.add_sub_cancel]
  exact ⟨b * k, by ring⟩

private lemma prod_USet_pos_eq_neg (p a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) :
    (∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ))) =
      ∏ s ∈ USet p b 1, (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
  have hpb_eq : b * p = p * b := mul_comm b p
  have h1 : ∀ t ∈ USet p b 1,
      (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
        (((p * a : ℚ) - ((p * b - t : ℕ) : ℚ)) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hle_tb : t ≤ p * b := by rw [pow_one] at htm; linarith
    have hcast1 : ((p * (a - b) : ℕ) : ℚ) = (p : ℚ) * ((a : ℚ) - (b : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hba]
    have hcast2 : ((p * b - t : ℕ) : ℚ) = (p : ℚ) * (b : ℚ) - (t : ℚ) := by
      rw [Nat.cast_sub hle_tb, Nat.cast_mul]
    rw [hcast1, hcast2]
    field_simp [ht0]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
  have hnum : (∏ t ∈ USet p b 1, ((p * a : ℚ) - ((p * b - t : ℕ) : ℚ))) =
      ∏ s ∈ USet p b 1, ((p * a : ℚ) - (s : ℚ)) := by
    refine Finset.prod_bij (fun t _ => p * b - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      rw [pow_one, hpb_eq] at ht ⊢
      have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact ht))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨by omega, fun hsub => ht.2 ?_⟩
      have hadd : p * b - t + t = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro x hx y hy hxy
      rw [mem_USet, pow_one, hpb_eq] at hx hy; omega
    · intro s hs
      rw [mem_USet, pow_one, hpb_eq] at hs
      have hs1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact hs))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨p * b - s, mem_USet.mpr ⟨by rw [pow_one, hpb_eq]; omega, fun hsub => hs.2 ?_⟩, by omega⟩
      have hadd : p * b - s + s = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro _ _; rfl
  rw [hnum, ← Finset.prod_div_distrib]
  have h2 : ∀ s ∈ USet p b 1,
      ((p * a : ℚ) - (s : ℚ)) / (s : ℚ) = (-1 : ℚ) * (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
    intro s hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    push_cast
    field_simp [hs0]
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const]
  have hev := card_USet_one_even p b hp hp5
  rw [hev.neg_one_pow, one_mul]

private lemma prod_one_add_c_div_pdiv {p b x y : ℕ} {c : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hxy : x ≤ y)
    (hbx : p ^ x ∣ b) (hcy : (p : ℤ) ^ (y + 1) ∣ c) :
    PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p b 1, (1 + (c : ℚ) / (t : ℚ))) - 1) := by
  rcases hbx with ⟨m, rfl⟩
  have hbm : p ^ x * m = m * p ^ x := mul_comm _ _
  rw [hbm]
  have hUSet : USet p (m * p ^ x) 1 = USet p m (x + 1) := by
    simp only [USet, pow_succ, pow_zero, one_mul, mul_assoc]
  have hf : ∀ t ∈ USet p (m * p ^ x) 1, PDiv p (y + 1) ((c : ℚ) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    exact (PDiv.intCast_pow_dvd hcy).div_nat_coprime (coprime_of_not_dvd hp htm.2)
  have hquad := prod_one_add_sub_quad hp (by omega) (USet p (m * p ^ x) 1)
    (fun t => (c : ℚ) / (t : ℚ)) hf
  have hrem : PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) -
        ((∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) ^ 2 -
          ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2) / 2) :=
    hquad.mono (by omega)
  have hsum1 : ∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ) = (c : ℚ) * E1 p (m * p ^ x) := by
    simp only [E1, div_eq_mul_inv, ← Finset.mul_sum]
  have hsum2 : ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2 =
      (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2 := by
    rw [hUSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hE1 : PDiv p (2 * x + 2) (E1 p (m * p ^ x)) := E1_pdiv_bound hp hp5
  have hc : PDiv p (y + 1) (c : ℚ) := PDiv.intCast_pow_dvd hcy
  have hlin : PDiv p (2 * x + y + 3) ((c : ℚ) * E1 p (m * p ^ x)) := by
    have hm := hc.mul hE1
    rwa [show y + 1 + (2 * x + 2) = 2 * x + y + 3 by omega] at hm
  have hE2 : PDiv p (x + 1) (∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hblk := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := x + 1) hp hp5 (by omega)).mono
      (by omega : x + 1 ≤ 2 * (x + 1))
    have hS2 : PDiv p (x + 1) ((m : ℚ) * S2 p (x + 1)) :=
      (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
    simpa using hblk.add hp hS2
  have hq1 : PDiv p (2 * x + y + 3) (((c : ℚ) * E1 p (m * p ^ x)) ^ 2) := by
    have hp2 := hlin.pow 2
    exact hp2.mono (by omega)
  have hq2 : PDiv p (2 * x + y + 3)
      ((c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hc2 := hc.pow 2
    have hm := hc2.mul hE2
    exact hm.mono (by omega)
  have hq_div : PDiv p (2 * x + y + 3)
      ((((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) := by
    simpa using (hq1.sub hp hq2).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
  rw [hsum1, hsum2] at hrem
  have hdecomp : (∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 =
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (c : ℚ) * E1 p (m * p ^ x) -
        (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
          (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) +
      (c : ℚ) * E1 p (m * p ^ x) +
      (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2 := by ring
  rw [hdecomp]
  exact (hrem.add hp hlin).add hp hq_div

private lemma kazandzidis_choose_pdiv {p a b x y : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) (hxy : x ≤ y)
    (hax : p ^ x ∣ a) (hbx : p ^ x ∣ b)
    (hy : p ^ y ∣ a ∨ p ^ y ∣ b ∨ p ^ y ∣ (a - b)) :
    PDiv p (2 * x + y + 3)
      ((((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) - 1) := by
  have hpos : 0 < a.choose b := Nat.choose_pos hba
  have hne : ((a.choose b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hratio : (((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) =
      ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
    rw [choose_p_mul_eq_choose_mul_prod p a b hp hba]
    exact mul_div_cancel_left₀ _ hne
  rcases hy with hya | hyb | hyd
  · rw [hratio, prod_USet_pos_eq_neg p a b hp hp5 hba]
    have hcy : (p : ℤ) ^ (y + 1) ∣ -(p * a : ℤ) := by
      rcases hya with ⟨k, rfl⟩
      refine ⟨-(k : ℤ), ?_⟩
      push_cast
      ring
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy
  · have hsym1 : (p * a).choose (p * b) = (p * a).choose (p * (a - b)) := by
      rw [← Nat.choose_symm (Nat.mul_le_mul_left p hba)]
      congr 1; exact (Nat.mul_sub_left_distrib p a b).symm
    have hsym2 : a.choose b = a.choose (a - b) := (Nat.choose_symm hba).symm
    rw [hsym1, hsym2]
    have hne' : ((a.choose (a - b) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le a b)).ne'
    have hratio' : (((p * a).choose (p * (a - b)) : ℕ) : ℚ) / ((a.choose (a - b) : ℕ) : ℚ) =
        ∏ t ∈ USet p (a - b) 1, (1 + ((p * (a - (a - b)) : ℕ) : ℚ) / (t : ℚ)) := by
      rw [choose_p_mul_eq_choose_mul_prod p a (a - b) hp (Nat.sub_le a b)]
      exact mul_div_cancel_left₀ _ hne'
    rw [hratio', Nat.sub_sub_self hba]
    have hdx : p ^ x ∣ a - b := Nat.dvd_sub hax hbx
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * b : ℕ) : ℤ) := by
      rcases hyb with ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      push_cast; ring
    have hcast : ∀ t ∈ USet p (a - b) 1,
        (1 + ((p * b : ℕ) : ℚ) / (t : ℚ)) = (1 + (((p * b : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hdx hcy
  · rw [hratio]
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * (a - b) : ℕ) : ℤ) := by
      rcases hyd with ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      rw [hk]
      push_cast; ring
    have hcast : ∀ t ∈ USet p b 1,
        (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
          (1 + (((p * (a - b) : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy

private lemma DivP.of_PDiv {p k : ℕ} {q : ℚ} (hp : p.Prime) (h : PDiv p k q) : DivP p k q := by
  obtain ⟨a, b, hb, rfl⟩ := h
  have hpb : ¬ p ∣ b := fun h => hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hb.symm h)
  have hb0 : (b : ℚ) ≠ 0 := by rintro h; exact hpb (by simp_all)
  exact ⟨a, b, hpb, Nat.pos_of_ne_zero (by rintro rfl; simp_all), by field_simp⟩

private theorem kazandzidis {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb0 : 0 < b) (hba : b < a) :
    DivP p (3 + padicValNat p a + padicValNat p b + padicValNat p (a - b) + padicValNat p (a.choose b))
      (((a * p).choose (b * p) : ℚ) - (a.choose b : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd (n : ℕ) : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
  have hv {x n : ℕ} (h0 : 0 < n) (h : p ^ x ∣ n) : x ≤ padicValNat p n :=
    (padicValNat_dvd_iff_le h0.ne').mp h
  have hm {x n : ℕ} (h : x ≤ padicValNat p n) : p ^ x ∣ n := (pow_dvd_pow p h).trans (hd n)
  have h1 := hv (by omega) (Nat.dvd_sub (hm (min_le_left (padicValNat p a) (padicValNat p b)))
    (hm (min_le_right _ (padicValNat p b))))
  have h2 := hv (by omega) (Nat.sub_add_cancel hba.le ▸ dvd_add
    (hm (min_le_left (padicValNat p (a - b)) (padicValNat p b))) (hm (min_le_right _ _)))
  have h3 := hv hb0 (Nat.sub_sub_self hba.le ▸ Nat.dvd_sub
    (hm (min_le_left (padicValNat p a) (padicValNat p (a - b)))) (hm (min_le_right _ _)))
  have key : ∀ y, (y = padicValNat p a ∨ y = padicValNat p b ∨ y = padicValNat p (a - b)) →
      padicValNat p a ≤ y → padicValNat p b ≤ y → padicValNat p (a - b) ≤ y →
      DivP p (3 + padicValNat p a + padicValNat p b + padicValNat p (a - b) +
        padicValNat p (a.choose b)) (((a * p).choose (b * p) : ℚ) - (a.choose b : ℚ)) := by
    intro y hy ha hb hc
    have hk := DivP.of_PDiv hp (kazandzidis_choose_pdiv hp hp5 hba.le
      (min_le_left _ _ |>.trans ha) (hm (min_le_left _ (padicValNat p b)))
      (hm (min_le_right (padicValNat p a) _)) (by rcases hy with rfl | rfl | rfl <;> simp [hd]))
    have hc0 : ((a.choose b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hba.le).ne'
    have := ((DivP.of_nat_dvd hp (hd (a.choose b))).mul hp hk).mono (k₁ := 3 + padicValNat p a +
      padicValNat p b + padicValNat p (a - b) + padicValNat p (a.choose b)) (by omega)
    rwa [mul_sub, mul_div_cancel₀ _ hc0, mul_one, mul_comm p, mul_comm p] at this
  rcases le_total (padicValNat p a) (padicValNat p b) with h | h <;>
    rcases le_total (padicValNat p b) (padicValNat p (a - b)) with h' | h' <;>
    rcases le_total (padicValNat p a) (padicValNat p (a - b)) with h'' | h'' <;>
    first
    | exact key _ (Or.inl rfl) (by omega) (by omega) (by omega)
    | exact key _ (Or.inr (Or.inl rfl)) (by omega) (by omega) (by omega)
    | exact key _ (Or.inr (Or.inr rfl)) (by omega) (by omega) (by omega)

/-! ### Part 4: Eisenstein Ring ℤ[λ] (λ² - λ + 1 = 0) and Trace -/

private structure Eisen where
  re : ℤ
  im : ℤ

private lemma Eisen.mk_eq {x y : Eisen} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private def Eisen.eZero : Eisen := ⟨0, 0⟩
private def Eisen.eOne : Eisen := ⟨1, 0⟩
private def Eisen.eAdd (x y : Eisen) : Eisen := ⟨x.re + y.re, x.im + y.im⟩
private def Eisen.eNeg (x : Eisen) : Eisen := ⟨-x.re, -x.im⟩
private def Eisen.eSub (x y : Eisen) : Eisen := ⟨x.re - y.re, x.im - y.im⟩
private def Eisen.eMul (x y : Eisen) : Eisen :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

private instance : CommRing Eisen where
  zero := Eisen.eZero
  one := Eisen.eOne
  add := Eisen.eAdd
  neg := Eisen.eNeg
  sub := Eisen.eSub
  mul := Eisen.eMul
  add_assoc a b c := by
    apply Eisen.mk_eq
    · change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring
    · change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring
  zero_add a := by
    apply Eisen.mk_eq
    · change 0 + a.re = a.re; ring
    · change 0 + a.im = a.im; ring
  add_zero a := by
    apply Eisen.mk_eq
    · change a.re + 0 = a.re; ring
    · change a.im + 0 = a.im; ring
  nsmul n x := ⟨(n : ℤ) * x.re, (n : ℤ) * x.im⟩
  nsmul_zero x := by
    apply Eisen.mk_eq
    · change (0 : ℤ) * x.re = 0; ring
    · change (0 : ℤ) * x.im = 0; ring
  nsmul_succ n x := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im; push_cast; ring
  add_comm a b := by
    apply Eisen.mk_eq
    · change a.re + b.re = b.re + a.re; ring
    · change a.im + b.im = b.im + a.im; ring
  zsmul n x := ⟨n * x.re, n * x.im⟩
  zsmul_zero' x := by
    apply Eisen.mk_eq
    · change (0 : ℤ) * x.re = 0; ring
    · change (0 : ℤ) * x.im = 0; ring
  zsmul_succ' n x := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im; push_cast; ring
  zsmul_neg' n x := by
    apply Eisen.mk_eq
    · change Int.negSucc n * x.re = -(((n + 1 : ℕ) : ℤ) * x.re)
      rw [Int.negSucc_eq]; push_cast; ring
    · change Int.negSucc n * x.im = -(((n + 1 : ℕ) : ℤ) * x.im)
      rw [Int.negSucc_eq]; push_cast; ring
  neg_add_cancel a := by
    apply Eisen.mk_eq
    · change -a.re + a.re = 0; ring
    · change -a.im + a.im = 0; ring
  sub_eq_add_neg a b := by
    apply Eisen.mk_eq
    · change a.re - b.re = a.re + -b.re; ring
    · change a.im - b.im = a.im + -b.im; ring
  mul_assoc a b c := by
    apply Eisen.mk_eq
    · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
    · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re + a.im * b.im) * c.re +
        (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
        a.re * (b.re * c.im + b.im * c.re + b.im * c.im) + a.im * (b.re * c.re - b.im * c.im) +
        a.im * (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
  one_mul a := by
    apply Eisen.mk_eq
    · change 1 * a.re - 0 * a.im = a.re; ring
    · change 1 * a.im + 0 * a.re + 0 * a.im = a.im; ring
  mul_one a := by
    apply Eisen.mk_eq
    · change a.re * 1 - a.im * 0 = a.re; ring
    · change a.re * 0 + a.im * 1 + a.im * 0 = a.im; ring
  left_distrib a b c := by
    apply Eisen.mk_eq
    · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
      ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) + a.im * (b.im + c.im) =
        (a.re * b.im + a.im * b.re + a.im * b.im) + (a.re * c.im + a.im * c.re + a.im * c.im)
      ring
  right_distrib a b c := by
    apply Eisen.mk_eq
    · change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
        (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im)
      ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re + (a.im + b.im) * c.im =
        (a.re * c.im + a.im * c.re + a.im * c.im) + (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
  zero_mul a := by
    apply Eisen.mk_eq
    · change 0 * a.re - 0 * a.im = 0; ring
    · change 0 * a.im + 0 * a.re + 0 * a.im = 0; ring
  mul_zero a := by
    apply Eisen.mk_eq
    · change a.re * 0 - a.im * 0 = 0; ring
    · change a.re * 0 + a.im * 0 + a.im * 0 = 0; ring
  mul_comm a b := by
    apply Eisen.mk_eq
    · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring
    · change a.re * b.im + a.im * b.re + a.im * b.im = b.re * a.im + b.im * a.re + b.im * a.im; ring
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := by apply Eisen.mk_eq <;> rfl
  natCast_succ n := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · change (0 : ℤ) = 0 + 0; ring
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by apply Eisen.mk_eq <;> rfl
  intCast_negSucc n := by
    apply Eisen.mk_eq
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ); omega
    · rfl

private lemma Eisen.one_re : (1 : Eisen).re = 1 := rfl
private lemma Eisen.one_im : (1 : Eisen).im = 0 := rfl
private lemma Eisen.add_re (x y : Eisen) : (x + y).re = x.re + y.re := rfl
private lemma Eisen.add_im (x y : Eisen) : (x + y).im = x.im + y.im := rfl
private lemma Eisen.mul_re (x y : Eisen) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma Eisen.mul_im (x y : Eisen) : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl
private lemma Eisen.natCast_re (n : ℕ) : (n : Eisen).re = (n : ℤ) := rfl
private lemma Eisen.natCast_im (n : ℕ) : (n : Eisen).im = 0 := rfl
private lemma Eisen.intCast_re (z : ℤ) : (z : Eisen).re = z := rfl
private lemma Eisen.intCast_im (z : ℤ) : (z : Eisen).im = 0 := rfl

private def eLam : Eisen := ⟨0, 1⟩
private def eLamInv : Eisen := ⟨1, -1⟩

private lemma eLam_mul_inv : eLam * eLamInv = 1 := by
  apply Eisen.mk_eq <;> simp [eLam, eLamInv, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eLam_add_inv : eLam + eLamInv = 1 := by
  apply Eisen.mk_eq <;> simp [eLam, eLamInv, Eisen.add_re, Eisen.add_im, Eisen.one_re, Eisen.one_im]

private lemma eLam_pow_six : eLam ^ 6 = 1 := by
  apply Eisen.mk_eq <;>
    simp [pow_succ, pow_zero, eLam, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eLamInv_eq_pow_five : eLamInv = eLam ^ 5 := by
  apply Eisen.mk_eq <;>
    simp [pow_succ, pow_zero, eLam, eLamInv, Eisen.mul_re, Eisen.mul_im]

private def eTr : Eisen →+ ℤ where
  toFun z := 2 * z.re + z.im
  map_zero' := rfl
  map_add' x y := by
    simp only [Eisen.add_re, Eisen.add_im]
    ring

private lemma eTr_apply (z : Eisen) : eTr z = 2 * z.re + z.im := rfl

private lemma eTr_intCast (z : ℤ) : eTr (z : Eisen) = 2 * z := by
  rw [eTr_apply, Eisen.intCast_re, Eisen.intCast_im]; ring

private lemma eTr_natCast_mul (n : ℕ) (z : Eisen) : eTr ((n : Eisen) * z) = (n : ℤ) * eTr z := by
  rw [eTr_apply, eTr_apply, Eisen.mul_re, Eisen.mul_im, Eisen.natCast_re, Eisen.natCast_im]
  ring

private lemma eLam_pow_mod_six (t : ℕ) : eLam ^ t = eLam ^ (t % 6) := by
  conv_lhs => rw [← Nat.div_add_mod t 6, pow_add, pow_mul, eLam_pow_six, one_pow, one_mul]

private lemma eTr_eLam_pow_neg (t : ℕ) : eTr (eLam ^ (6 - t % 6)) = eTr (eLam ^ (t % 6)) := by
  have hlt : t % 6 < 6 := Nat.mod_lt t (by omega)
  interval_cases (t % 6) <;>
    simp [eTr_apply, pow_succ, pow_zero, eLam, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eTr_weight_mul_p_gen {p u v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    eTr (eLam ^ (u * p) * eLamInv ^ (v * p)) = eTr (eLam ^ u * eLamInv ^ v) := by
  rw [eLamInv_eq_pow_five, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  rw [show u * p + 5 * (v * p) = (u + 5 * v) * p by ring]
  set t := u + 5 * v
  have hp_not2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have hp_not3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod with h1 | h5
  · rw [eLam_pow_mod_six (t * p), eLam_pow_mod_six t]
    have hm : (t * p) % 6 = t % 6 := by rw [Nat.mul_mod, h1, mul_one, Nat.mod_mod]
    rw [hm]
  · rw [eLam_pow_mod_six (t * p), eLam_pow_mod_six t]
    by_cases ht0 : t % 6 = 0
    · have hm : (t * p) % 6 = 0 := by rw [Nat.mul_mod, ht0, zero_mul, Nat.zero_mod]
      rw [hm, ht0]
    · have hm : (t * p) % 6 = 6 - t % 6 := by
        rw [Nat.mul_mod, h5]
        have hlt : t % 6 < 6 := Nat.mod_lt t (by omega)
        omega
      rw [hm]
      exact eTr_eLam_pow_neg t

/-! ### Part 5: MacMahon Master Theorem for A124435 via 4-Term Identity -/

private noncomputable def mv3 (m₁ m₂ m₃ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![m₁, m₂, m₃]

private lemma single0_add_mv3 (a b c : ℕ) : Finsupp.single (0 : Fin 3) 1 + mv3 a b c = mv3 (a + 1) b c := by
  ext i; fin_cases i <;> simp [mv3, Nat.add_comm]

private lemma single1_add_mv3 (a b c : ℕ) : Finsupp.single (1 : Fin 3) 1 + mv3 a b c = mv3 a (b + 1) c := by
  ext i; fin_cases i <;> simp [mv3, Nat.add_comm]

private lemma single2_add_mv3 (a b c : ℕ) : Finsupp.single (2 : Fin 3) 1 + mv3 a b c = mv3 a b (c + 1) := by
  ext i; fin_cases i <;> simp [mv3, Nat.add_comm]

private lemma X_pow_mul_three {R : Type*} [CommRing R] (a b c : ℕ) :
    (MvPolynomial.X (0 : Fin 3) ^ a * MvPolynomial.X (1 : Fin 3) ^ b * MvPolynomial.X (2 : Fin 3) ^ c :
      MvPolynomial (Fin 3) R) =
      MvPolynomial.monomial (mv3 a b c) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one]
  have hd : Finsupp.single (0 : Fin 3) a + Finsupp.single (1 : Fin 3) b + Finsupp.single (2 : Fin 3) c =
      mv3 a b c := by
    ext i; fin_cases i <;> simp [mv3]
  rw [hd]

private noncomputable def L1 : MvPolynomial (Fin 3) Eisen :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
private noncomputable def L2 : MvPolynomial (Fin 3) Eisen :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C eLam * MvPolynomial.X 2
private noncomputable def L3 : MvPolynomial (Fin 3) Eisen :=
  MvPolynomial.X 0 + MvPolynomial.C eLamInv * MvPolynomial.X 1 + MvPolynomial.X 2

private lemma L123_identity :
    L1 * L2 * L3 =
      MvPolynomial.X 0 * L2 * L3 +
      MvPolynomial.X 1 * L1 * L3 +
      MvPolynomial.X 2 * L1 * L2 -
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  unfold L1 L2 L3
  have hmul : MvPolynomial.C eLam * MvPolynomial.C eLamInv = (1 : MvPolynomial (Fin 3) Eisen) := by
    rw [← map_mul, eLam_mul_inv, map_one]
  have hadd : MvPolynomial.C eLam + MvPolynomial.C eLamInv = (1 : MvPolynomial (Fin 3) Eisen) := by
    rw [← map_add, eLam_add_inv, map_one]
  linear_combination
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * hadd +
    MvPolynomial.X 1 * MvPolynomial.X 2 * (MvPolynomial.X 1 + MvPolynomial.X 2) * hmul

private noncomputable def cA (i j k : ℕ) : Eisen :=
  MvPolynomial.coeff (mv3 i j k) (L1 ^ i * L2 ^ j * L3 ^ k)

private lemma coeff_add_C_mul_X_pow_zero {R : Type*} [CommRing R] (s : Fin 3) (d : Fin 3 →₀ ℕ)
    (hd : d s = 0) (P : MvPolynomial (Fin 3) R) (c : R) (m : ℕ) (F : MvPolynomial (Fin 3) R) :
    MvPolynomial.coeff d ((P + MvPolynomial.C c * MvPolynomial.X s) ^ m * F) =
      MvPolynomial.coeff d (P ^ m * F) := by
  rw [add_pow, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro i hi him
    rw [Finset.mem_range] at hi
    have hpos : 1 ≤ m - i := by omega
    have hpow : (MvPolynomial.C c * MvPolynomial.X s : MvPolynomial (Fin 3) R) ^ (m - i) =
        MvPolynomial.X s * (MvPolynomial.C c * (MvPolynomial.C c * MvPolynomial.X s) ^ (m - i - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      ring
    have hre : P ^ i * (MvPolynomial.C c * MvPolynomial.X s) ^ (m - i) *
        (m.choose i : MvPolynomial (Fin 3) R) * F =
        MvPolynomial.X s * (P ^ i * MvPolynomial.C c * (MvPolynomial.C c * MvPolynomial.X s) ^ (m - i - 1) *
          (m.choose i : MvPolynomial (Fin 3) R) * F) := by
      rw [hpow]; ring
    rw [hre, MvPolynomial.coeff_X_mul', if_neg (by simp [hd])]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

private lemma cA_zero_3 (i j : ℕ) : cA i j 0 = ((i + j).choose i : Eisen) := by
  unfold cA
  rw [pow_zero, mul_one]
  have hL1 : L1 = (MvPolynomial.X 0 + MvPolynomial.X 1) + MvPolynomial.C (1 : Eisen) * MvPolynomial.X 2 := by
    unfold L1; simp
  rw [hL1, coeff_add_C_mul_X_pow_zero 2 (mv3 i j 0) rfl _ 1 i (L2 ^ j), mul_comm, L2,
    coeff_add_C_mul_X_pow_zero 2 (mv3 i j 0) rfl _ eLam j _, ← pow_add, add_comm j i,
    add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · have hmon : MvPolynomial.X (0 : Fin 3) ^ i * MvPolynomial.X (1 : Fin 3) ^ (i + j - i) *
        ((i + j).choose i : MvPolynomial (Fin 3) Eisen) =
        MvPolynomial.monomial (mv3 i j 0) ((i + j).choose i : Eisen) := by
      rw [show i + j - i = j by omega]
      have hC : MvPolynomial.C ((i + j).choose i : Eisen) * MvPolynomial.monomial (mv3 i j 0) (1 : Eisen) =
          MvPolynomial.monomial (mv3 i j 0) ((i + j).choose i : Eisen) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [← hC, ← X_pow_mul_three (R := Eisen), pow_zero, mul_one, map_natCast, mul_comm]
    rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro r hr hri
    rw [Finset.mem_range] at hr
    have hmon : MvPolynomial.X (0 : Fin 3) ^ r * MvPolynomial.X (1 : Fin 3) ^ (i + j - r) *
        ((i + j).choose r : MvPolynomial (Fin 3) Eisen) =
        MvPolynomial.monomial (mv3 r (i + j - r) 0) ((i + j).choose r : Eisen) := by
      have hC : MvPolynomial.C ((i + j).choose r : Eisen) *
          MvPolynomial.monomial (mv3 r (i + j - r) 0) (1 : Eisen) =
          MvPolynomial.monomial (mv3 r (i + j - r) 0) ((i + j).choose r : Eisen) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [← hC, ← X_pow_mul_three (R := Eisen), pow_zero, mul_one, map_natCast, mul_comm]
    rw [hmon, MvPolynomial.coeff_monomial, if_neg]
    intro h; have h0 := congrArg (fun f => f 0) h; simp [mv3] at h0; omega
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma cA_zero_2 (i k : ℕ) : cA i 0 k = ((i + k).choose i : Eisen) := by
  unfold cA
  rw [pow_zero, mul_one]
  have hL1 : L1 = (MvPolynomial.X 0 + MvPolynomial.X 2) + MvPolynomial.C (1 : Eisen) * MvPolynomial.X 1 := by
    unfold L1; simp; ring
  have hL3 : L3 = (MvPolynomial.X 0 + MvPolynomial.X 2) + MvPolynomial.C eLamInv * MvPolynomial.X 1 := by
    unfold L3; ring
  rw [hL1, coeff_add_C_mul_X_pow_zero 1 (mv3 i 0 k) rfl _ 1 i (L3 ^ k), mul_comm, hL3,
    coeff_add_C_mul_X_pow_zero 1 (mv3 i 0 k) rfl _ eLamInv k _, ← pow_add, add_comm k i,
    add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · have hmon : MvPolynomial.X (0 : Fin 3) ^ i * MvPolynomial.X (2 : Fin 3) ^ (i + k - i) *
        ((i + k).choose i : MvPolynomial (Fin 3) Eisen) =
        MvPolynomial.monomial (mv3 i 0 k) ((i + k).choose i : Eisen) := by
      rw [show i + k - i = k by omega]
      have hC : MvPolynomial.C ((i + k).choose i : Eisen) * MvPolynomial.monomial (mv3 i 0 k) (1 : Eisen) =
          MvPolynomial.monomial (mv3 i 0 k) ((i + k).choose i : Eisen) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [← hC, ← X_pow_mul_three (R := Eisen), pow_zero, mul_one, map_natCast, mul_comm]
    rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro r hr hri
    rw [Finset.mem_range] at hr
    have hmon : MvPolynomial.X (0 : Fin 3) ^ r * MvPolynomial.X (2 : Fin 3) ^ (i + k - r) *
        ((i + k).choose r : MvPolynomial (Fin 3) Eisen) =
        MvPolynomial.monomial (mv3 r 0 (i + k - r)) ((i + k).choose r : Eisen) := by
      have hC : MvPolynomial.C ((i + k).choose r : Eisen) *
          MvPolynomial.monomial (mv3 r 0 (i + k - r)) (1 : Eisen) =
          MvPolynomial.monomial (mv3 r 0 (i + k - r)) ((i + k).choose r : Eisen) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [← hC, ← X_pow_mul_three (R := Eisen), pow_zero, mul_one, map_natCast, mul_comm]
    rw [hmon, MvPolynomial.coeff_monomial, if_neg]
    intro h; have h0 := congrArg (fun f => f 0) h; simp [mv3] at h0; omega
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma cA_zero_1 (j k : ℕ) : cA 0 j k = ((j + k).choose j : Eisen) := by
  unfold cA
  rw [pow_zero, one_mul]
  have hL2 : L2 = (MvPolynomial.X 1 + MvPolynomial.C eLam * MvPolynomial.X 2) +
      MvPolynomial.C (1 : Eisen) * MvPolynomial.X 0 := by
    unfold L2; simp; ring
  have hL3 : L3 = (MvPolynomial.C eLamInv * MvPolynomial.X 1 + MvPolynomial.X 2) +
      MvPolynomial.C (1 : Eisen) * MvPolynomial.X 0 := by
    unfold L3; simp; ring
  rw [hL2, coeff_add_C_mul_X_pow_zero 0 (mv3 0 j k) rfl _ 1 j (L3 ^ k), mul_comm, hL3,
    coeff_add_C_mul_X_pow_zero 0 (mv3 0 j k) rfl _ 1 k _]
  have hrel : (MvPolynomial.C eLamInv * MvPolynomial.X (1 : Fin 3) + MvPolynomial.X 2 :
      MvPolynomial (Fin 3) Eisen) =
      MvPolynomial.C eLamInv * (MvPolynomial.X 1 + MvPolynomial.C eLam * MvPolynomial.X 2) := by
    have hmul : MvPolynomial.C eLamInv * MvPolynomial.C eLam = (1 : MvPolynomial (Fin 3) Eisen) := by
      rw [← map_mul, mul_comm, eLam_mul_inv, map_one]
    linear_combination -MvPolynomial.X 2 * hmul
  rw [hrel, mul_pow, ← map_pow, mul_assoc, ← pow_add, add_comm k j, MvPolynomial.coeff_C_mul,
    add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single j]
  · have hmon : MvPolynomial.X (1 : Fin 3) ^ j * (MvPolynomial.C eLam * MvPolynomial.X 2) ^ (j + k - j) *
        ((j + k).choose j : MvPolynomial (Fin 3) Eisen) =
        MvPolynomial.monomial (mv3 0 j k) (eLam ^ k * ((j + k).choose j : Eisen)) := by
      rw [show j + k - j = k by omega, mul_pow, ← map_pow]
      have hC : MvPolynomial.C (eLam ^ k * ((j + k).choose j : Eisen)) *
          MvPolynomial.monomial (mv3 0 j k) (1 : Eisen) =
          MvPolynomial.monomial (mv3 0 j k) (eLam ^ k * ((j + k).choose j : Eisen)) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [← hC, ← X_pow_mul_three (R := Eisen), pow_zero, one_mul, map_mul, map_natCast]
      ring
    rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl, ← mul_assoc, ← mul_pow, mul_comm eLamInv eLam,
      eLam_mul_inv, one_pow, one_mul]
  · intro r hr hrj
    rw [Finset.mem_range] at hr
    have hmon : MvPolynomial.X (1 : Fin 3) ^ r * (MvPolynomial.C eLam * MvPolynomial.X 2) ^ (j + k - r) *
        ((j + k).choose r : MvPolynomial (Fin 3) Eisen) =
        MvPolynomial.monomial (mv3 0 r (j + k - r)) (eLam ^ (j + k - r) * ((j + k).choose r : Eisen)) := by
      rw [mul_pow, ← map_pow]
      have hC : MvPolynomial.C (eLam ^ (j + k - r) * ((j + k).choose r : Eisen)) *
          MvPolynomial.monomial (mv3 0 r (j + k - r)) (1 : Eisen) =
          MvPolynomial.monomial (mv3 0 r (j + k - r)) (eLam ^ (j + k - r) * ((j + k).choose r : Eisen)) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [← hC, ← X_pow_mul_three (R := Eisen), pow_zero, one_mul, map_mul, map_natCast]
      ring
    rw [hmon, MvPolynomial.coeff_monomial, if_neg]
    intro h; have h1 := congrArg (fun f => f 1) h; simp [mv3] at h1; omega
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma cA_succ_rec (i j k : ℕ) :
    cA (i + 1) (j + 1) (k + 1) =
      cA i (j + 1) (k + 1) + cA (i + 1) j (k + 1) + cA (i + 1) (j + 1) k - cA i j k := by
  unfold cA
  have hpow : L1 ^ (i + 1) * L2 ^ (j + 1) * L3 ^ (k + 1) =
      (L1 * L2 * L3) * (L1 ^ i * L2 ^ j * L3 ^ k) := by ring
  rw [hpow, L123_identity]
  have hexp : (MvPolynomial.X 0 * L2 * L3 + MvPolynomial.X 1 * L1 * L3 +
      MvPolynomial.X 2 * L1 * L2 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) *
      (L1 ^ i * L2 ^ j * L3 ^ k) =
      MvPolynomial.X 0 * (L1 ^ i * L2 ^ (j + 1) * L3 ^ (k + 1)) +
      MvPolynomial.X 1 * (L1 ^ (i + 1) * L2 ^ j * L3 ^ (k + 1)) +
      MvPolynomial.X 2 * (L1 ^ (i + 1) * L2 ^ (j + 1) * L3 ^ k) -
      MvPolynomial.X 0 * (MvPolynomial.X 1 * (MvPolynomial.X 2 * (L1 ^ i * L2 ^ j * L3 ^ k))) := by
    ring
  rw [hexp, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have e0 : mv3 (i + 1) (j + 1) (k + 1) = Finsupp.single 0 1 + mv3 i (j + 1) (k + 1) := by
    rw [single0_add_mv3]
  have e1 : mv3 (i + 1) (j + 1) (k + 1) = Finsupp.single 1 1 + mv3 (i + 1) j (k + 1) := by
    rw [single1_add_mv3]
  have e2 : mv3 (i + 1) (j + 1) (k + 1) = Finsupp.single 2 1 + mv3 (i + 1) (j + 1) k := by
    rw [single2_add_mv3]
  have e3 : mv3 (i + 1) (j + 1) (k + 1) =
      Finsupp.single 0 1 + (Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 i j k)) := by
    rw [single2_add_mv3, single1_add_mv3, single0_add_mv3]
  congr 1
  · congr 1
    · congr 1
      · rw [e0, MvPolynomial.coeff_X_mul]
      · rw [e1, MvPolynomial.coeff_X_mul]
    · rw [e2, MvPolynomial.coeff_X_mul]
  · rw [e3, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]

private lemma A_eq_cA : ∀ s i j k : ℕ, i + j + k = s → (A i j k : Eisen) = cA i j k := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro i j k hijk
      cases k with
      | zero =>
          rw [A, cA_zero_3]; push_cast; rfl
      | succ k =>
          cases j with
          | zero =>
              rw [A, cA_zero_2]; push_cast; rfl
          | succ j =>
              cases i with
              | zero =>
                  rw [A, cA_zero_1]; push_cast; rfl
              | succ i =>
                  rw [A]; push_cast
                  rw [ih (i + (j + 1) + (k + 1)) (by omega) i (j + 1) (k + 1) (by omega),
                    ih ((i + 1) + j + (k + 1)) (by omega) (i + 1) j (k + 1) (by omega),
                    ih ((i + 1) + (j + 1) + k) (by omega) (i + 1) (j + 1) k (by omega),
                    ih (i + j + k) (by omega) i j k (by omega),
                    cA_succ_rec]

/-! ### Part 6: Trinomial Expansion of 2 * a(n) -/

private def trinom (n s a : ℕ) : ℕ := n.choose s * s.choose a

private def Pset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => x.2 ≤ x.1)

private def col0 (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  t.1.2 + t.2.1.2 + t.2.2.2

private def col1 (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (t.1.1 - t.1.2) + (t.2.1.1 - t.2.1.2) + (t.2.2.1 - t.2.2.2)

private def col2 (n : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (n - t.1.1) + (n - t.2.1.1) + (n - t.2.2.1)

private def Sset (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  (Pset n ×ˢ Pset n ×ˢ Pset n).filter (fun t => col0 t = n ∧ col1 t = n ∧ col2 n t = n)

private lemma add_add_pow_eq (U V W : MvPolynomial (Fin 3) Eisen) (n : ℕ) :
    (U + V + W) ^ n =
      ∑ x ∈ Pset n, U ^ x.2 * V ^ (x.1 - x.2) * W ^ (n - x.1) *
        (trinom n x.1 x.2 : MvPolynomial (Fin 3) Eisen) := by
  rw [add_pow]
  have h1 : ∀ s ∈ Finset.range (n + 1),
      (U + V) ^ s * W ^ (n - s) * (n.choose s : MvPolynomial (Fin 3) Eisen) =
      ∑ a ∈ Finset.range (s + 1),
        U ^ a * V ^ (s - a) * W ^ (n - s) * (trinom n s a : MvPolynomial (Fin 3) Eisen) := by
    intro s _
    rw [add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold trinom; push_cast; ring
  rw [Finset.sum_congr rfl h1, Pset, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma trinom_monomial_rearr (n : ℕ) (x y z : ℕ × ℕ) :
    (MvPolynomial.X (0 : Fin 3) ^ x.2 * MvPolynomial.X 1 ^ (x.1 - x.2) * MvPolynomial.X 2 ^ (n - x.1) *
      (trinom n x.1 x.2 : MvPolynomial (Fin 3) Eisen)) *
    (MvPolynomial.X 0 ^ y.2 * MvPolynomial.X 1 ^ (y.1 - y.2) * (MvPolynomial.C eLam * MvPolynomial.X 2) ^ (n - y.1) *
      (trinom n y.1 y.2 : MvPolynomial (Fin 3) Eisen)) *
    (MvPolynomial.X 0 ^ z.2 * (MvPolynomial.C eLamInv * MvPolynomial.X 1) ^ (z.1 - z.2) * MvPolynomial.X 2 ^ (n - z.1) *
      (trinom n z.1 z.2 : MvPolynomial (Fin 3) Eisen)) =
    MvPolynomial.monomial (mv3 (col0 (x, y, z)) (col1 (x, y, z)) (col2 n (x, y, z)))
      (((trinom n x.1 x.2 * trinom n y.1 y.2 * trinom n z.1 z.2 : ℕ) : Eisen) *
        (eLam ^ (n - y.1) * eLamInv ^ (z.1 - z.2))) := by
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
  have hC : MvPolynomial.C (((trinom n x.1 x.2 * trinom n y.1 y.2 * trinom n z.1 z.2 : ℕ) : Eisen) *
      (eLam ^ (n - y.1) * eLamInv ^ (z.1 - z.2))) *
      MvPolynomial.monomial (mv3 (col0 (x, y, z)) (col1 (x, y, z)) (col2 n (x, y, z))) (1 : Eisen) =
      MvPolynomial.monomial (mv3 (col0 (x, y, z)) (col1 (x, y, z)) (col2 n (x, y, z)))
        (((trinom n x.1 x.2 * trinom n y.1 y.2 * trinom n z.1 z.2 : ℕ) : Eisen) *
          (eLam ^ (n - y.1) * eLamInv ^ (z.1 - z.2))) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [← hC, ← X_pow_mul_three (R := Eisen), map_mul, map_mul, map_natCast]
  unfold col0 col1 col2
  push_cast
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

private lemma L123_pow_trinom (n : ℕ) :
    L1 ^ n * L2 ^ n * L3 ^ n =
      ∑ t ∈ Pset n ×ˢ Pset n ×ˢ Pset n,
        MvPolynomial.monomial (mv3 (col0 t) (col1 t) (col2 n t))
          (((trinom n t.1.1 t.1.2 * trinom n t.2.1.1 t.2.1.2 * trinom n t.2.2.1 t.2.2.2 : ℕ) : Eisen) *
            (eLam ^ (n - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2))) := by
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  have h12 : L1 ^ n * L2 ^ n =
      ∑ x ∈ Pset n, ∑ y ∈ Pset n,
        (MvPolynomial.X 0 ^ x.2 * MvPolynomial.X 1 ^ (x.1 - x.2) * MvPolynomial.X 2 ^ (n - x.1) *
          (trinom n x.1 x.2 : MvPolynomial (Fin 3) Eisen)) *
        (MvPolynomial.X 0 ^ y.2 * MvPolynomial.X 1 ^ (y.1 - y.2) *
          (MvPolynomial.C eLam * MvPolynomial.X 2) ^ (n - y.1) *
          (trinom n y.1 y.2 : MvPolynomial (Fin 3) Eisen)) := by
    unfold L1 L2
    rw [add_add_pow_eq, add_add_pow_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [h12, L3, add_add_pow_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact trinom_monomial_rearr n x y z

private lemma two_mul_a_eq (n : ℕ) :
    2 * a n =
      ∑ t ∈ Sset n,
        ((trinom n t.1.1 t.1.2 * trinom n t.2.1.1 t.2.1.2 * trinom n t.2.2.1 t.2.2.2 : ℕ) : ℤ) *
          eTr (eLam ^ (n - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) := by
  unfold a
  have heq := congrArg eTr (A_eq_cA (3 * n) n n n (by omega))
  rw [eTr_intCast] at heq
  rw [heq]
  unfold cA
  rw [L123_pow_trinom]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
  rw [Sset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hiff : mv3 (col0 t) (col1 t) (col2 n t) = mv3 n n n ↔ col0 t = n ∧ col1 t = n ∧ col2 n t = n := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have h0 := congrArg (fun f => f 0) h; simpa [mv3] using h0
      · have h1 := congrArg (fun f => f 1) h; simpa [mv3] using h1
      · have h2 := congrArg (fun f => f 2) h; simpa [mv3] using h2
    · rintro ⟨h0, h1, h2⟩; rw [h0, h1, h2]
  by_cases hc : col0 t = n ∧ col1 t = n ∧ col2 n t = n
  · rw [if_pos (hiff.mpr hc), if_pos hc, eTr_natCast_mul]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, map_zero]

/-! ### Part 7: Termwise p^(2r) Divisibility & Kazandzidis Supercongruence -/

-- Note: rewrote the proof of trinom_row_diff_mul_divP (dropped its two hmul rewrites, since kazandzidis
-- now states the valuation as a sum).

private lemma choose_mul_succ_left (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n + 1)
    rw [show n + 1 - (k + 1) = n - k by omega] at h2
    have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have heq : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
        ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
          = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).factorial := hfac1.symm
        _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
        _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by rw [hfac2]
        _ = ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))) heq
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma choose_not_dvd_divP {p e N j : ℕ} (hp : p.Prime) (hdiv : p ^ e ∣ N)
    (hj : ¬ p ∣ j) : DivP p e (N.choose j : ℚ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact absurd (dvd_zero p) hj
  · rcases lt_or_ge N j with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]; exact DivP.zero p e hp
    · have hNpos : 0 < N := by omega
      have hmul : j * N.choose j = N * (N - 1).choose (j - 1) := by
        have h1 := choose_mul_succ_left (N - 1) (j - 1)
        rw [Nat.sub_add_cancel hNpos, Nat.sub_add_cancel hjpos] at h1
        linarith
      have hq : (N.choose j : ℚ) = (N : ℚ) * ((N - 1).choose (j - 1) : ℚ) * ((j : ℚ)⁻¹) := by
        have h1 : (j : ℚ) * (N.choose j : ℚ) = (N : ℚ) * ((N - 1).choose (j - 1) : ℚ) := by
          exact_mod_cast hmul
        have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast hjpos.ne'
        field_simp; linarith
      rw [hq]
      simpa [add_zero] using ((DivP.of_nat_dvd hp hdiv).mul hp (DivP.nat_zero p hp _)).mul hp
        (DivP.inv_nat hj hjpos)

private lemma padicValNat_choose_ge {p M j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    padicValNat p M - padicValNat p j ≤ padicValNat p (M.choose j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hMpos : 0 < M := by omega
  have hmul : j * M.choose j = M * (M - 1).choose (j - 1) := by
    have h1 := choose_mul_succ_left (M - 1) (j - 1)
    rw [Nat.sub_add_cancel hMpos, Nat.sub_add_cancel hj1] at h1
    linarith
  have hc1 : M.choose j ≠ 0 := (Nat.choose_pos hjM).ne'
  have hc2 : (M - 1).choose (j - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat p) hmul
  rw [padicValNat.mul (by omega) hc1, padicValNat.mul hMpos.ne' hc2] at hv
  omega

private lemma trinom_eq_choose_a {n s a : ℕ} (has : a ≤ s) (hsn : s ≤ n) :
    trinom n s a = n.choose a * (n - a).choose (s - a) := by
  unfold trinom
  have h1 := Nat.choose_mul_factorial_mul_factorial hsn
  have h2 := Nat.choose_mul_factorial_mul_factorial has
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ n)
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : s - a ≤ n - a)
  rw [show n - a - (s - a) = n - s by omega] at h4
  have heq : (n.choose s * s.choose a) * (a.factorial * (s - a).factorial * (n - s).factorial) =
      (n.choose a * (n - a).choose (s - a)) * (a.factorial * (s - a).factorial * (n - s).factorial) := by
    calc (n.choose s * s.choose a) * (a.factorial * (s - a).factorial * (n - s).factorial)
        = n.choose s * (s.choose a * a.factorial * (s - a).factorial) * (n - s).factorial := by ring
      _ = n.choose s * s.factorial * (n - s).factorial := by rw [h2]
      _ = n.factorial := h1
      _ = n.choose a * a.factorial * (n - a).factorial := h3.symm
      _ = n.choose a * a.factorial * ((n - a).choose (s - a) * (s - a).factorial * (n - s).factorial) := by rw [h4]
      _ = (n.choose a * (n - a).choose (s - a)) * (a.factorial * (s - a).factorial * (n - s).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos (s - a))) (Nat.factorial_pos (n - s))) heq

private lemma trinom_eq_choose_b {n s a : ℕ} (has : a ≤ s) (hsn : s ≤ n) :
    trinom n s a = n.choose (s - a) * (n - (s - a)).choose a := by
  have hsym : trinom n s a = trinom n s (s - a) := by
    unfold trinom; rw [Nat.choose_symm has]
  rw [hsym, trinom_eq_choose_a (by omega) hsn, show s - (s - a) = a by omega]

private lemma trinom_eq_choose_c {n s a : ℕ} (hsn : s ≤ n) :
    trinom n s a = n.choose (n - s) * s.choose a := by
  unfold trinom; rw [Nat.choose_symm hsn]

private lemma trinom_divP_of_not_dvd {p r N s a : ℕ} (hp : p.Prime) (hN : p ^ r ∣ N)
    (has : a ≤ s) (hsn : s ≤ N) (hnd : ¬ p ∣ a ∨ ¬ p ∣ (s - a) ∨ ¬ p ∣ (N - s)) :
    DivP p r (trinom N s a : ℚ) := by
  rcases hnd with ha | hb | hc
  · rw [trinom_eq_choose_a has hsn]; push_cast
    simpa [add_zero] using (choose_not_dvd_divP hp hN ha).mul hp (DivP.nat_zero p hp _)
  · rw [trinom_eq_choose_b has hsn]; push_cast
    simpa [add_zero] using (choose_not_dvd_divP hp hN hb).mul hp (DivP.nat_zero p hp _)
  · rw [trinom_eq_choose_c hsn]; push_cast
    simpa [add_zero] using (choose_not_dvd_divP hp hN hc).mul hp (DivP.nat_zero p hp _)

private lemma trinom_divP_of_entry {p e M s a : ℕ} (hp : p.Prime) (has : a ≤ s) (hsn : s ≤ M)
    (hM : p ^ e ∣ M) :
    (0 < a → DivP p (e - padicValNat p a) (trinom M s a : ℚ)) ∧
    (0 < s - a → DivP p (e - padicValNat p (s - a)) (trinom M s a : ℚ)) ∧
    (0 < M - s → DivP p (e - padicValNat p (M - s)) (trinom M s a : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hpos
    have hMpos : 0 < M := by omega
    have hvM : e ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM
    have hvc := padicValNat_choose_ge hp hpos (by omega : a ≤ M)
    have hdvd : p ^ (e - padicValNat p a) ∣ M.choose a :=
      (padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr (by omega)
    rw [trinom_eq_choose_a has hsn]; push_cast
    simpa [add_zero] using (DivP.of_nat_dvd hp hdvd).mul hp (DivP.nat_zero p hp _)
  · intro hpos
    have hMpos : 0 < M := by omega
    have hvM : e ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM
    have hvc := padicValNat_choose_ge hp hpos (by omega : s - a ≤ M)
    have hdvd : p ^ (e - padicValNat p (s - a)) ∣ M.choose (s - a) :=
      (padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr (by omega)
    rw [trinom_eq_choose_b has hsn]; push_cast
    simpa [add_zero] using (DivP.of_nat_dvd hp hdvd).mul hp (DivP.nat_zero p hp _)
  · intro hpos
    have hMpos : 0 < M := by omega
    have hvM : e ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM
    have hvc := padicValNat_choose_ge hp hpos (by omega : M - s ≤ M)
    have hdvd : p ^ (e - padicValNat p (M - s)) ∣ M.choose (M - s) :=
      (padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr (by omega)
    rw [trinom_eq_choose_c hsn]; push_cast
    simpa [add_zero] using (DivP.of_nat_dvd hp hdvd).mul hp (DivP.nat_zero p hp _)

private lemma exists_other_val_le {p e x1 x2 x3 M : ℕ} (hp : p.Prime)
    (hsum : x1 + x2 + x3 = M) (hM : p ^ e ∣ M) (hx1 : 0 < x1) (hlt : padicValNat p x1 < e) :
    (0 < x2 ∧ padicValNat p x2 ≤ padicValNat p x1) ∨
    (0 < x3 ∧ padicValNat p x3 ≤ padicValNat p x1) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra h
  push Not at h
  have hd2 : p ^ (padicValNat p x1 + 1) ∣ x2 := by
    rcases Nat.eq_zero_or_pos x2 with rfl | h2pos
    · exact dvd_zero _
    · exact (padicValNat_dvd_iff_le h2pos.ne').mpr (by have := h.1 h2pos; omega)
  have hd3 : p ^ (padicValNat p x1 + 1) ∣ x3 := by
    rcases Nat.eq_zero_or_pos x3 with rfl | h3pos
    · exact dvd_zero _
    · exact (padicValNat_dvd_iff_le h3pos.ne').mpr (by have := h.2 h3pos; omega)
  have hdM : p ^ (padicValNat p x1 + 1) ∣ M := (Nat.pow_dvd_pow p (by omega)).trans hM
  have hd1 : p ^ (padicValNat p x1 + 1) ∣ x1 := by
    have hsub : x1 = M - (x2 + x3) := by omega
    conv_rhs => rw [hsub]
    exact Nat.dvd_sub hdM (dvd_add hd2 hd3)
  have hle := (padicValNat_dvd_iff_le hx1.ne').mp hd1
  omega

private lemma trinom_row_diff_mul_divP {p r M s1 a1 s2 a2 s3 a3 : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (hM : p ^ (r - 1) ∣ M)
    (h1 : a1 ≤ s1 ∧ s1 ≤ M) (h2 : a2 ≤ s2 ∧ s2 ≤ M) (h3 : a3 ≤ s3 ∧ s3 ≤ M)
    (hc0 : a1 + a2 + a3 = M) (hc2 : (M - s1) + (M - s2) + (M - s3) = M)
    (T2 T3 : ℚ)
    (hT2_0 : DivP p 0 T2) (hT3_0 : DivP p 0 T3)
    (hT2_a : 0 < a2 → DivP p ((r - 1) - padicValNat p a2) T2)
    (hT3_a : 0 < a3 → DivP p ((r - 1) - padicValNat p a3) T3)
    (hT2_c : 0 < M - s2 → DivP p ((r - 1) - padicValNat p (M - s2)) T2)
    (hT3_c : 0 < M - s3 → DivP p ((r - 1) - padicValNat p (M - s3)) T3) :
    DivP p (2 * r) (((trinom (M * p) (s1 * p) (a1 * p) : ℚ) - (trinom M s1 a1 : ℚ)) * T2 * T3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hT23 : DivP p 0 (T2 * T3) := by simpa using hT2_0.mul hp hT3_0
  have hrew : ((trinom (M * p) (s1 * p) (a1 * p) : ℚ) - (trinom M s1 a1 : ℚ)) * T2 * T3 =
      (((M * p).choose (s1 * p) : ℚ) - (M.choose s1 : ℚ)) * ((s1 * p).choose (a1 * p) : ℚ) * (T2 * T3) +
      (M.choose s1 : ℚ) * (((s1 * p).choose (a1 * p) : ℚ) - (s1.choose a1 : ℚ)) * (T2 * T3) := by
    unfold trinom; push_cast; ring
  rw [hrew]
  refine DivP.add hp ?_ ?_
  · -- Part 1: (C(Mp, s1*p) - C(M, s1)) * C(s1*p, a1*p) * T2 * T3
    rcases Nat.eq_zero_or_pos s1 with rfl | hs1pos
    · simp; exact DivP.zero p _ hp
    · rcases eq_or_lt_of_le h1.2 with rfl | hs1lt
      · simp; exact DivP.zero p _ hp
      · have hk := kazandzidis hp hp5 hs1pos hs1lt
        have hMpos : 0 < M := by omega
        have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM
        have hd1 : DivP p (r + 2 + padicValNat p (M - s1))
            ((((M * p).choose (s1 * p) : ℚ) - (M.choose s1 : ℚ)) * ((s1 * p).choose (a1 * p) : ℚ)) := by
          simpa [add_zero] using (hk.mono (by omega)).mul hp (DivP.nat_zero p hp _)
        by_cases hlt : padicValNat p (M - s1) < r - 1
        · rcases exists_other_val_le hp hc2 hM (by omega : 0 < M - s1) hlt with ⟨hpos2, hv2⟩ | ⟨hpos3, hv3⟩
          · have h23 : DivP p ((r - 1) - padicValNat p (M - s1)) (T2 * T3) := by
              simpa [add_zero] using ((hT2_c hpos2).mono (by omega)).mul hp hT3_0
            exact (hd1.mul hp h23).mono (by omega)
          · have h23 : DivP p ((r - 1) - padicValNat p (M - s1)) (T2 * T3) := by
              simpa [zero_add] using hT2_0.mul hp ((hT3_c hpos3).mono (by omega))
            exact (hd1.mul hp h23).mono (by omega)
        · exact (hd1.mul hp hT23).mono (by omega)
  · -- Part 2: C(M, s1) * (C(s1*p, a1*p) - C(s1, a1)) * T2 * T3
    rcases Nat.eq_zero_or_pos a1 with rfl | ha1pos
    · simp; exact DivP.zero p _ hp
    · rcases eq_or_lt_of_le h1.1 with rfl | ha1lt
      · simp; exact DivP.zero p _ hp
      · have hs1pos : 0 < s1 := by omega
        have hMpos : 0 < M := by omega
        have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM
        have hk := kazandzidis hp hp5 ha1pos ha1lt
        have hcs1 : DivP p ((r - 1) - padicValNat p s1) (M.choose s1 : ℚ) := by
          have hvc := padicValNat_choose_ge hp hs1pos h1.2
          exact DivP.of_nat_dvd hp ((padicValNat_dvd_iff_le (Nat.choose_pos h1.2).ne').mpr (by omega))
        have hd2 : DivP p (r + 2 + padicValNat p a1)
            ((M.choose s1 : ℚ) * (((s1 * p).choose (a1 * p) : ℚ) - (s1.choose a1 : ℚ))) :=
          (hcs1.mul hp hk).mono (by omega)
        by_cases hlt : padicValNat p a1 < r - 1
        · rcases exists_other_val_le hp hc0 hM ha1pos hlt with ⟨hpos2, hv2⟩ | ⟨hpos3, hv3⟩
          · have h23 : DivP p ((r - 1) - padicValNat p a1) (T2 * T3) := by
              simpa [add_zero] using ((hT2_a hpos2).mono (by omega)).mul hp hT3_0
            exact (hd2.mul hp h23).mono (by omega)
          · have h23 : DivP p ((r - 1) - padicValNat p a1) (T2 * T3) := by
              simpa [zero_add] using hT2_0.mul hp ((hT3_a hpos3).mono (by omega))
            exact (hd2.mul hp h23).mono (by omega)
        · exact (hd2.mul hp hT23).mono (by omega)

private lemma trinom_scaled_divP_of_entry {p r M s a : ℕ} (hp : p.Prime)
    (has : a ≤ s) (hsn : s ≤ M) (hM : p ^ (r - 1) ∣ M) :
    (0 < a → DivP p ((r - 1) - padicValNat p a) (trinom (M * p) (s * p) (a * p) : ℚ)) ∧
    (0 < M - s → DivP p ((r - 1) - padicValNat p (M - s)) (trinom (M * p) (s * p) (a * p) : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hMp : p ^ ((r - 1) + 1) ∣ M * p := by
    rw [pow_succ]; exact Nat.mul_dvd_mul_right hM p
  have hbase := trinom_divP_of_entry hp (Nat.mul_le_mul_right p has) (Nat.mul_le_mul_right p hsn) hMp
  refine ⟨?_, ?_⟩
  · intro hpos
    have hv : padicValNat p (a * p) = padicValNat p a + 1 := by
      rw [padicValNat.mul hpos.ne' hp.ne_zero, padicValNat.self hp.one_lt]
    have hres := hbase.1 (Nat.mul_pos hpos hp.pos)
    rw [hv] at hres
    exact hres.mono (by omega)
  · intro hpos
    have hsub : M * p - s * p = (M - s) * p := (Nat.sub_mul M s p).symm
    have hv : padicValNat p (M * p - s * p) = padicValNat p (M - s) + 1 := by
      rw [hsub, padicValNat.mul hpos.ne' hp.ne_zero, padicValNat.self hp.one_lt]
    have hres := hbase.2.2 (by rw [hsub]; exact Nat.mul_pos hpos hp.pos)
    rw [hv] at hres
    exact hres.mono (by omega)

private lemma trinom_triple_diff_divP {p r M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hM : p ^ (r - 1) ∣ M)
    (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) (ht : t ∈ Sset M) :
    DivP p (2 * r)
      (((trinom (M * p) (t.1.1 * p) (t.1.2 * p) : ℚ) *
        (trinom (M * p) (t.2.1.1 * p) (t.2.1.2 * p) : ℚ) *
        (trinom (M * p) (t.2.2.1 * p) (t.2.2.2 * p) : ℚ)) -
       ((trinom M t.1.1 t.1.2 : ℚ) *
        (trinom M t.2.1.1 t.2.1.2 : ℚ) *
        (trinom M t.2.2.1 t.2.2.2 : ℚ))) := by
  simp only [Sset, Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
  rcases ht with ⟨⟨⟨⟨hs1, _⟩, ha1⟩, ⟨⟨⟨hs2, _⟩, ha2⟩, ⟨⟨hs3, _⟩, ha3⟩⟩⟩, hc0, _, hc2⟩
  unfold col0 at hc0; unfold col2 at hc2
  have h1 : t.1.2 ≤ t.1.1 ∧ t.1.1 ≤ M := ⟨ha1, by omega⟩
  have h2 : t.2.1.2 ≤ t.2.1.1 ∧ t.2.1.1 ≤ M := ⟨ha2, by omega⟩
  have h3 : t.2.2.2 ≤ t.2.2.1 ∧ t.2.2.1 ≤ M := ⟨ha3, by omega⟩
  set X1 : ℚ := (trinom (M * p) (t.1.1 * p) (t.1.2 * p) : ℚ)
  set X2 : ℚ := (trinom (M * p) (t.2.1.1 * p) (t.2.1.2 * p) : ℚ)
  set X3 : ℚ := (trinom (M * p) (t.2.2.1 * p) (t.2.2.2 * p) : ℚ)
  set Y1 : ℚ := (trinom M t.1.1 t.1.2 : ℚ)
  set Y2 : ℚ := (trinom M t.2.1.1 t.2.1.2 : ℚ)
  set Y3 : ℚ := (trinom M t.2.2.1 t.2.2.2 : ℚ)
  have htel : X1 * X2 * X3 - Y1 * Y2 * Y3 =
      (X1 - Y1) * X2 * X3 + (X2 - Y2) * Y1 * X3 + (X3 - Y3) * Y1 * Y2 := by ring
  rw [htel]
  have hY1 := trinom_divP_of_entry hp h1.1 h1.2 hM
  have hY2 := trinom_divP_of_entry hp h2.1 h2.2 hM
  have hX2 := trinom_scaled_divP_of_entry hp h2.1 h2.2 hM
  have hX3 := trinom_scaled_divP_of_entry hp h3.1 h3.2 hM
  have d1 : DivP p (2 * r) ((X1 - Y1) * X2 * X3) :=
    trinom_row_diff_mul_divP hp hp5 hr hM h1 h2 h3 hc0 hc2 X2 X3
      (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) hX2.1 hX3.1 hX2.2 hX3.2
  have d2 : DivP p (2 * r) ((X2 - Y2) * Y1 * X3) :=
    trinom_row_diff_mul_divP hp hp5 hr hM h2 h1 h3 (by omega) (by omega) Y1 X3
      (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) hY1.1 hX3.1 hY1.2.2 hX3.2
  have d3 : DivP p (2 * r) ((X3 - Y3) * Y1 * Y2) :=
    trinom_row_diff_mul_divP hp hp5 hr hM h3 h1 h2 (by omega) (by omega) Y1 Y2
      (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) hY1.1 hY2.1 hY1.2.2 hY2.2.2
  exact (d1.add hp d2).add hp d3

private def allDivP (p : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  p ∣ t.1.1 ∧ p ∣ t.1.2 ∧ p ∣ t.2.1.1 ∧ p ∣ t.2.1.2 ∧ p ∣ t.2.2.1 ∧ p ∣ t.2.2.2

private instance (p : ℕ) : DecidablePred (allDivP p) := fun t => by
  unfold allDivP; infer_instance

private lemma two_rows_not_dvd_of_col {p N x1 x2 x3 : ℕ}
    (hsum : x1 + x2 + x3 = N) (hN : p ∣ N) (h1 : ¬ p ∣ x1) :
    ¬ p ∣ x2 ∨ ¬ p ∣ x3 := by
  by_contra h
  push Not at h
  have : x1 = N - (x2 + x3) := by omega
  exact h1 (this ▸ Nat.dvd_sub hN (dvd_add h.1 h.2))

private lemma trinom_triple_not_allDiv_divP {p r N : ℕ} (hp : p.Prime)
    (hr : 1 ≤ r) (hN : p ^ r ∣ N)
    (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) (ht : t ∈ Sset N) (hnd : ¬ allDivP p t) :
    DivP p (2 * r)
      ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) := by
  simp only [Sset, Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
  rcases ht with ⟨⟨⟨⟨hs1, _⟩, ha1⟩, ⟨⟨⟨hs2, _⟩, ha2⟩, ⟨⟨hs3, _⟩, ha3⟩⟩⟩, hc0, hc1, hc2⟩
  unfold col0 at hc0; unfold col1 at hc1; unfold col2 at hc2
  have hNp : p ∣ N := (dvd_pow_self p (by omega : r ≠ 0)).trans hN
  have hrow12 : (¬ p ∣ t.1.2 ∨ ¬ p ∣ (t.1.1 - t.1.2) ∨ ¬ p ∣ (N - t.1.1)) →
      (¬ p ∣ t.2.1.2 ∨ ¬ p ∣ (t.2.1.1 - t.2.1.2) ∨ ¬ p ∣ (N - t.2.1.1)) →
      DivP p (2 * r)
        ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) := by
    intro r1 r2
    have d1 := trinom_divP_of_not_dvd hp hN ha1 (by omega) r1
    have d2 := trinom_divP_of_not_dvd hp hN ha2 (by omega) r2
    have d12 : DivP p (2 * r) ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ)) := by
      simpa [two_mul] using d1.mul hp d2
    simpa [add_zero] using d12.mul hp (DivP.nat_zero p hp _)
  have hrow13 : (¬ p ∣ t.1.2 ∨ ¬ p ∣ (t.1.1 - t.1.2) ∨ ¬ p ∣ (N - t.1.1)) →
      (¬ p ∣ t.2.2.2 ∨ ¬ p ∣ (t.2.2.1 - t.2.2.2) ∨ ¬ p ∣ (N - t.2.2.1)) →
      DivP p (2 * r)
        ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) := by
    intro r1 r3
    have d1 := trinom_divP_of_not_dvd hp hN ha1 (by omega) r1
    have d3 := trinom_divP_of_not_dvd hp hN ha3 (by omega) r3
    have hre : (trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ) =
        ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) * (trinom N t.2.1.1 t.2.1.2 : ℚ) := by ring
    rw [hre]
    have d13 : DivP p (2 * r) ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) := by
      simpa [two_mul] using d1.mul hp d3
    simpa [add_zero] using d13.mul hp (DivP.nat_zero p hp _)
  have hrow23 : (¬ p ∣ t.2.1.2 ∨ ¬ p ∣ (t.2.1.1 - t.2.1.2) ∨ ¬ p ∣ (N - t.2.1.1)) →
      (¬ p ∣ t.2.2.2 ∨ ¬ p ∣ (t.2.2.1 - t.2.2.2) ∨ ¬ p ∣ (N - t.2.2.1)) →
      DivP p (2 * r)
        ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) := by
    intro r2 r3
    have d2 := trinom_divP_of_not_dvd hp hN ha2 (by omega) r2
    have d3 := trinom_divP_of_not_dvd hp hN ha3 (by omega) r3
    have hre : (trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ) =
        ((trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) * (trinom N t.1.1 t.1.2 : ℚ) := by ring
    rw [hre]
    have d23 : DivP p (2 * r) ((trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) := by
      simpa [two_mul] using d2.mul hp d3
    simpa [add_zero] using d23.mul hp (DivP.nat_zero p hp _)
  have hcol0_case : ¬ p ∣ t.1.2 ∨ ¬ p ∣ t.2.1.2 ∨ ¬ p ∣ t.2.2.2 →
      DivP p (2 * r)
        ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) := fun h => by
    rcases h with h1 | h2 | h3
    · rcases two_rows_not_dvd_of_col hc0 hNp h1 with h2 | h3
      · exact hrow12 (Or.inl h1) (Or.inl h2)
      · exact hrow13 (Or.inl h1) (Or.inl h3)
    · rcases two_rows_not_dvd_of_col (by rw [add_comm t.2.1.2 t.1.2]; exact hc0) hNp h2 with h1 | h3
      · exact hrow12 (Or.inl h1) (Or.inl h2)
      · exact hrow23 (Or.inl h2) (Or.inl h3)
    · rcases two_rows_not_dvd_of_col (by rw [add_assoc, add_comm t.2.2.2]; exact hc0) hNp h3 with h1 | h2
      · exact hrow13 (Or.inl h1) (Or.inl h3)
      · exact hrow23 (Or.inl h2) (Or.inl h3)
  have hcol2_case : ¬ p ∣ (N - t.1.1) ∨ ¬ p ∣ (N - t.2.1.1) ∨ ¬ p ∣ (N - t.2.2.1) →
      DivP p (2 * r)
        ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) := fun h => by
    rcases h with h1 | h2 | h3
    · rcases two_rows_not_dvd_of_col hc2 hNp h1 with h2 | h3
      · exact hrow12 (Or.inr (Or.inr h1)) (Or.inr (Or.inr h2))
      · exact hrow13 (Or.inr (Or.inr h1)) (Or.inr (Or.inr h3))
    · rcases two_rows_not_dvd_of_col (by rw [add_comm (N - t.2.1.1) (N - t.1.1)]; exact hc2) hNp h2 with h1 | h3
      · exact hrow12 (Or.inr (Or.inr h1)) (Or.inr (Or.inr h2))
      · exact hrow23 (Or.inr (Or.inr h2)) (Or.inr (Or.inr h3))
    · rcases two_rows_not_dvd_of_col (by rw [add_assoc, add_comm (N - t.2.2.1)]; exact hc2) hNp h3 with h1 | h2
      · exact hrow13 (Or.inr (Or.inr h1)) (Or.inr (Or.inr h3))
      · exact hrow23 (Or.inr (Or.inr h2)) (Or.inr (Or.inr h3))
  have hs1_le : t.1.1 ≤ N := Nat.le_of_lt_succ hs1
  have hs2_le : t.2.1.1 ≤ N := Nat.le_of_lt_succ hs2
  have hs3_le : t.2.2.1 ≤ N := Nat.le_of_lt_succ hs3
  by_cases ha1d : p ∣ t.1.2
  · by_cases ha2d : p ∣ t.2.1.2
    · by_cases ha3d : p ∣ t.2.2.2
      · by_cases hs1d : p ∣ t.1.1
        · by_cases hs2d : p ∣ t.2.1.1
          · by_cases hs3d : p ∣ t.2.2.1
            · exact absurd ⟨hs1d, ha1d, hs2d, ha2d, hs3d, ha3d⟩ hnd
            · exact hcol2_case (Or.inr (Or.inr fun h => hs3d (by
                rw [← Nat.sub_sub_self hs3_le]; exact Nat.dvd_sub hNp h)))
          · exact hcol2_case (Or.inr (Or.inl fun h => hs2d (by
              rw [← Nat.sub_sub_self hs2_le]; exact Nat.dvd_sub hNp h)))
        · exact hcol2_case (Or.inl fun h => hs1d (by
            rw [← Nat.sub_sub_self hs1_le]; exact Nat.dvd_sub hNp h))
      · exact hcol0_case (Or.inr (Or.inr ha3d))
    · exact hcol0_case (Or.inr (Or.inl ha2d))
  · exact hcol0_case (Or.inl ha1d)

private lemma mem_Sset_iff {n : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} :
    t ∈ Sset n ↔
      (t.1.2 ≤ t.1.1 ∧ t.1.1 ≤ n) ∧
      (t.2.1.2 ≤ t.2.1.1 ∧ t.2.1.1 ≤ n) ∧
      (t.2.2.2 ≤ t.2.2.1 ∧ t.2.2.1 ≤ n) ∧
      col0 t = n ∧ col1 t = n ∧ col2 n t = n := by
  simp only [Sset, Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private def scaleT (p : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((t.1.1 * p, t.1.2 * p), (t.2.1.1 * p, t.2.1.2 * p), (t.2.2.1 * p, t.2.2.2 * p))

private theorem main_proved :
    ∀ n r p : ℕ, 0 < n → 0 < r → p.Prime → 5 ≤ p →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)] := by
  intro n r p _hn hr hp hp5
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ n
  have hN_dvd : p ^ r ∣ N := dvd_mul_left _ n
  have h2N : (2 * a N : ℚ) =
      ∑ t ∈ Sset N,
        ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) *
          (eTr (eLam ^ (N - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ) := by
    have h := two_mul_a_eq N
    have hq : ((2 * a N : ℤ) : ℚ) =
        ((∑ t ∈ Sset N,
          ((trinom N t.1.1 t.1.2 * trinom N t.2.1.1 t.2.1.2 * trinom N t.2.2.1 t.2.2.2 : ℕ) : ℤ) *
            eTr (eLam ^ (N - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq; exact hq
  have h2M : (2 * a M : ℚ) =
      ∑ t ∈ Sset M,
        ((trinom M t.1.1 t.1.2 : ℚ) * (trinom M t.2.1.1 t.2.1.2 : ℚ) * (trinom M t.2.2.1 t.2.2.2 : ℚ)) *
          (eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ) := by
    have h := two_mul_a_eq M
    have hq : ((2 * a M : ℤ) : ℚ) =
        ((∑ t ∈ Sset M,
          ((trinom M t.1.1 t.1.2 * trinom M t.2.1.1 t.2.1.2 * trinom M t.2.2.1 t.2.2.2 : ℕ) : ℤ) *
            eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq; exact hq
  have h2diff : DivP p (2 * r) (2 * ((a N : ℚ) - (a M : ℚ))) := by
    rw [mul_sub, h2N, h2M, ← Finset.sum_filter_add_sum_filter_not (Sset N) (allDivP p)]
    have hbij : (∑ t ∈ (Sset N).filter (allDivP p),
          ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) *
            (eTr (eLam ^ (N - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ)) =
        ∑ t ∈ Sset M,
          ((trinom (M * p) (t.1.1 * p) (t.1.2 * p) : ℚ) *
            (trinom (M * p) (t.2.1.1 * p) (t.2.1.2 * p) : ℚ) *
            (trinom (M * p) (t.2.2.1 * p) (t.2.2.2 * p) : ℚ)) *
          (eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ) := by
      symm
      refine Finset.sum_nbij (scaleT p) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter, mem_Sset_iff]
        rw [mem_Sset_iff] at ht
        rcases ht with ⟨⟨ha1, hs1⟩, ⟨ha2, hs2⟩, ⟨ha3, hs3⟩, hc0, hc1, hc2⟩
        simp only [scaleT, col0, col1, col2, allDivP] at hc0 hc1 hc2 ⊢
        refine ⟨⟨⟨Nat.mul_le_mul_right p ha1, by rw [hN_eq]; exact Nat.mul_le_mul_right p hs1⟩,
          ⟨Nat.mul_le_mul_right p ha2, by rw [hN_eq]; exact Nat.mul_le_mul_right p hs2⟩,
          ⟨Nat.mul_le_mul_right p ha3, by rw [hN_eq]; exact Nat.mul_le_mul_right p hs3⟩,
          ?_, ?_, ?_⟩,
          dvd_mul_left p _, dvd_mul_left p _, dvd_mul_left p _,
          dvd_mul_left p _, dvd_mul_left p _, dvd_mul_left p _⟩
        · rw [hN_eq, ← Nat.add_mul, ← Nat.add_mul, hc0]
        · rw [← Nat.sub_mul, ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.add_mul, ← Nat.add_mul, hc1, hN_eq]
        · rw [hN_eq, ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.add_mul, ← Nat.add_mul, hc2]
      · intro t1 _ t2 _ hst
        simp only [scaleT, Prod.mk.injEq] at hst
        rcases hst with ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩⟩
        exact Prod.ext
          (Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos e1) (Nat.eq_of_mul_eq_mul_right hp.pos e2))
          (Prod.ext
            (Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos e3) (Nat.eq_of_mul_eq_mul_right hp.pos e4))
            (Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos e5) (Nat.eq_of_mul_eq_mul_right hp.pos e6)))
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_filter, mem_Sset_iff] at hu
        rcases hu with ⟨⟨⟨ha1, hs1⟩, ⟨ha2, hs2⟩, ⟨ha3, hs3⟩, hc0, hc1, hc2⟩,
          ⟨s1, hs1e⟩, ⟨a1, ha1e⟩, ⟨s2, hs2e⟩, ⟨a2, ha2e⟩, ⟨s3, hs3e⟩, ⟨a3, ha3e⟩⟩
        simp only [col0, col1, col2] at hc0 hc1 hc2
        refine ⟨((s1, a1), (s2, a2), (s3, a3)), ?_, ?_⟩
        · rw [Finset.mem_coe, mem_Sset_iff]
          simp only [col0, col1, col2]
          refine ⟨⟨Nat.le_of_mul_le_mul_left (by rw [← ha1e, ← hs1e]; exact ha1) hp.pos,
              Nat.le_of_mul_le_mul_left (by rw [← hs1e, mul_comm p M, ← hN_eq]; exact hs1) hp.pos⟩,
            ⟨Nat.le_of_mul_le_mul_left (by rw [← ha2e, ← hs2e]; exact ha2) hp.pos,
              Nat.le_of_mul_le_mul_left (by rw [← hs2e, mul_comm p M, ← hN_eq]; exact hs2) hp.pos⟩,
            ⟨Nat.le_of_mul_le_mul_left (by rw [← ha3e, ← hs3e]; exact ha3) hp.pos,
              Nat.le_of_mul_le_mul_left (by rw [← hs3e, mul_comm p M, ← hN_eq]; exact hs3) hp.pos⟩,
            Nat.eq_of_mul_eq_mul_left hp.pos
              (by rw [mul_add, mul_add, ← ha1e, ← ha2e, ← ha3e, hc0, hN_eq, mul_comm]),
            Nat.eq_of_mul_eq_mul_left hp.pos
              (by rw [mul_add, mul_add, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub,
                ← hs1e, ← ha1e, ← hs2e, ← ha2e, ← hs3e, ← ha3e, hc1, hN_eq, mul_comm]),
            Nat.eq_of_mul_eq_mul_left hp.pos
              (by rw [mul_add, mul_add, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub,
                mul_comm p M, ← hN_eq, ← hs1e, ← hs2e, ← hs3e, hc2])⟩
        · simp only [scaleT]
          exact Prod.ext
            (Prod.ext (by rw [hs1e]; ring) (by rw [ha1e]; ring))
            (Prod.ext
              (Prod.ext (by rw [hs2e]; ring) (by rw [ha2e]; ring))
              (Prod.ext (by rw [hs3e]; ring) (by rw [ha3e]; ring)))
      · intro t _
        simp only [scaleT, hN_eq]
        rw [← Nat.sub_mul, ← Nat.sub_mul, eTr_weight_mul_p_gen hp hp5]
    rw [hbij]
    have hdiv_part : DivP p (2 * r)
        ((∑ t ∈ Sset M,
            ((trinom (M * p) (t.1.1 * p) (t.1.2 * p) : ℚ) *
              (trinom (M * p) (t.2.1.1 * p) (t.2.1.2 * p) : ℚ) *
              (trinom (M * p) (t.2.2.1 * p) (t.2.2.2 * p) : ℚ)) *
            (eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ)) -
          ∑ t ∈ Sset M,
            ((trinom M t.1.1 t.1.2 : ℚ) * (trinom M t.2.1.1 t.2.1.2 : ℚ) * (trinom M t.2.2.1 t.2.2.2 : ℚ)) *
            (eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine DivP.sum hp _ _ fun t ht => ?_
      rw [← sub_mul]
      simpa [add_zero] using (trinom_triple_diff_divP hp hp5 hr hM_dvd t ht).mul hp (DivP.int_zero p hp _)
    have hndiv_part : DivP p (2 * r)
        (∑ t ∈ (Sset N).filter (fun t => ¬ allDivP p t),
          ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) *
            (eTr (eLam ^ (N - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ)) := by
      refine DivP.sum hp _ _ fun t ht => ?_
      rw [Finset.mem_filter] at ht
      simpa [add_zero] using (trinom_triple_not_allDiv_divP hp hr hN_dvd t ht.1 ht.2).mul hp (DivP.int_zero p hp _)
    have hrew : ((∑ t ∈ Sset M,
          ((trinom (M * p) (t.1.1 * p) (t.1.2 * p) : ℚ) *
            (trinom (M * p) (t.2.1.1 * p) (t.2.1.2 * p) : ℚ) *
            (trinom (M * p) (t.2.2.1 * p) (t.2.2.2 * p) : ℚ)) *
          (eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ)) +
        (∑ t ∈ (Sset N).filter (fun t => ¬ allDivP p t),
          ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) *
            (eTr (eLam ^ (N - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ))) -
        (∑ t ∈ Sset M,
          ((trinom M t.1.1 t.1.2 : ℚ) * (trinom M t.2.1.1 t.2.1.2 : ℚ) * (trinom M t.2.2.1 t.2.2.2 : ℚ)) *
          (eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ)) =
        ((∑ t ∈ Sset M,
            ((trinom (M * p) (t.1.1 * p) (t.1.2 * p) : ℚ) *
              (trinom (M * p) (t.2.1.1 * p) (t.2.1.2 * p) : ℚ) *
              (trinom (M * p) (t.2.2.1 * p) (t.2.2.2 * p) : ℚ)) *
            (eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ)) -
          (∑ t ∈ Sset M,
            ((trinom M t.1.1 t.1.2 : ℚ) * (trinom M t.2.1.1 t.2.1.2 : ℚ) * (trinom M t.2.2.1 t.2.2.2 : ℚ)) *
            (eTr (eLam ^ (M - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ))) +
        (∑ t ∈ (Sset N).filter (fun t => ¬ allDivP p t),
          ((trinom N t.1.1 t.1.2 : ℚ) * (trinom N t.2.1.1 t.2.1.2 : ℚ) * (trinom N t.2.2.1 t.2.2.2 : ℚ)) *
            (eTr (eLam ^ (N - t.2.1.1) * eLamInv ^ (t.2.2.1 - t.2.2.2)) : ℚ)) := by ring
    rw [hrew]; exact hdiv_part.add hp hndiv_part
  have h2nd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hinv2 : DivP p 0 ((2 : ℚ)⁻¹) := by simpa using DivP.inv_nat h2nd (by omega : 0 < 2)
  have hres := hinv2.mul hp h2diff
  rw [zero_add, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_mul] at hres
  have hdvd : ((p : ℤ) ^ (2 * r)) ∣ (a N - a M) := DivP.to_int_dvd hp (by push_cast; exact hres)
  rw [Int.modEq_iff_dvd]
  have : a M - a N = -(a N - a M) := by ring
  rw [this]; exact dvd_neg.mpr hdvd

end Proof

end OMA.S_oeis_a124435

theorem OMA.solution : type_of% @OMA.S_oeis_a124435.main :=
  OMA.S_oeis_a124435.Proof.main_proved

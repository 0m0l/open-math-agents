import OMAStatements.S_oeis_a352655
import Mathlib

-- Credit: Daniel Whorlow (@draonbioetl)

/-!
# Proof of OEIS A352655 (Peter Bala's two supercongruence conjectures)

For the Apery numbers `apery n = ∑_{k=0}^n C(n, k)^2 * C(n + k, k)` (A005258) and
`a n = (apery n + apery (n - 1)) / 2` (A352655), we prove both conjectures:
1. `a p - 2 = p^5 * z` for some integer `z`, for all primes `p ≥ 5`.
2. `a (p^r) - a (p^(r - 1)) = p^(3*r + 3) * z` for some integer `z`, for all primes `p ≥ 5` and `r ≥ 2`.
-/

namespace OeisA352655Proof

open scoped BigOperators
open OMA.S_oeis_a352655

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

private lemma PDiv.p (p : ℕ) : PDiv p 1 (p : ℚ) := by
  simpa using PDiv.pow_p p 1

private lemma PDiv.of_int_eq {p : ℕ} {q : ℚ} (a : ℤ) (h : q = (a : ℚ)) : PDiv p 0 q :=
  h ▸ PDiv.intCast p a

private lemma PDiv.natCast_pow_p (p k : ℕ) : PDiv p k (((p ^ k : ℕ) : ℚ)) := by
  simpa [Nat.cast_pow] using PDiv.pow_p p k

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

private lemma PDiv.inv_nat_coprime {p d : ℕ} (hd : Nat.Coprime d p) : PDiv p 0 ((d : ℚ)⁻¹) := by
  have h1 : PDiv p 0 ((1 : ℚ) / (d : ℚ)) := (PDiv.intCast p 1).div_nat_coprime hd
  simpa [one_div] using h1

private lemma PDiv.of_mul_nat_coprime {p k d : ℕ} {q : ℚ} (hd0 : d ≠ 0)
    (hd : Nat.Coprime d p) (h : PDiv p k ((d : ℚ) * q)) : PDiv p k q := by
  have hdiv := h.div_nat_coprime hd
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have heq : (d : ℚ) * q / (d : ℚ) = q := by field_simp [hdq]
  rwa [heq] at hdiv

private lemma PDiv.cancel_p_pow {p k m : ℕ} {q : ℚ} (hp : p.Prime)
    (h : PDiv p (k + m) ((p : ℚ) ^ m * q)) : PDiv p k q := by
  rcases h with ⟨a, b, hb, heq⟩
  have hp0 : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨a, b, hb, ?_⟩
  apply mul_left_cancel₀ hp0
  rw [heq, pow_add]
  ring

private lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    ((p : ℤ) ^ k) ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * n := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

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

-- ============================================================
-- Step 2: Coprime index sets, bijections, and power-sum congruences
-- ============================================================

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

private lemma prod_USet_split_p {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    (∏ t ∈ USet p u 1, f t) =
      ∏ i ∈ Finset.range u, ∏ j ∈ Finset.Ico 1 p, f (p * i + j) := by
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun t _ => (t / p, t % p)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet, pow_one] at ht
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    have hp0 : 0 < p := hp.pos
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), ?_, Nat.mod_lt t hp0⟩
    by_contra h0
    have hmod0 : t % p = 0 := by omega
    exact ht.2 (Nat.dvd_of_mod_eq_zero hmod0)
  · intro a _ b _ hab
    have h1 : a / p = b / p := congrArg Prod.fst hab
    have h2 : a % p = b % p := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
  · intro ⟨i, j⟩ hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hij
    refine ⟨p * i + j, ?_, ?_⟩
    · rw [mem_USet, pow_one]
      refine ⟨?_, ?_⟩
      · calc p * i + j < p * i + p := by omega
          _ = (i + 1) * p := by ring
          _ ≤ u * p := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hd' : p ∣ j := (Nat.dvd_add_right (dvd_mul_right p i)).mp hd
        have := Nat.le_of_dvd (by omega) hd'
        omega
    · ext
      · dsimp
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hij.2.2, add_zero]
      · dsimp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hij.2.2]
  · intro t _
    dsimp
    rw [Nat.div_add_mod]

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

private lemma sum_inv_pow4_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ s ∈ USet p 1 1, ((s : ℚ)⁻¹) ^ 4) := by
  have : NeZero (p ^ 1) := ⟨(pow_pos hp.pos 1).ne'⟩
  apply sum_USet_inv_pow_zmod hp (le_refl 1)
  suffices h : ∀ k : ℕ, p = k → ∀ [NeZero k],
      (∑ u : (ZMod k)ˣ, (((u⁻¹ : (ZMod k)ˣ) : ZMod k) ^ 4)) = 0 from h (p ^ 1) (pow_one p).symm
  rintro _ rfl _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set S : ZMod p := ∑ u : (ZMod p)ˣ, (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 4)
  have hshift : ((g : ZMod p) ^ 4) * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => g⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => mul_left_cancel h)
      (fun u _ => ⟨g * u, Finset.mem_univ _, by group⟩) ?_
    intro u _
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have hg4_ne : (g : ZMod p) ^ 4 ≠ 1 := by
    intro h1
    have hu1 : g ^ 4 = 1 := by ext; simpa using h1
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hsub : ((g : ZMod p) ^ 4 - 1) * S = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg4_ne)

private lemma wolstenholme_H1 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 2 (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) := by
  have hpair : (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) =
      ∑ s ∈ Finset.Ico 1 p, ((p - s : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun s _ => p - s)
      (fun s hs => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs => ⟨p - s, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by
        rw [Finset.mem_Ico] at hs; omega⟩)
      (fun s hs => by rw [Finset.mem_Ico] at hs; rw [Nat.sub_sub_self (by omega)])
  have h2 : (2 : ℚ) * (∑ s ∈ Finset.Ico 1 p, (s : ℚ)⁻¹) =
      (p : ℚ) * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - s : ℕ) : ℚ) + (s : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ p)
    field_simp [hs0, hps0]
    linarith
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, h2]
  have hsq : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 2) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_USet_inv_sq hp hp5 (le_refl 1)
  have hdiff : PDiv p 1 ((∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹) +
      ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - s : ℕ) : ℚ) + (s : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ p)
    have hrew : ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹ + ((s : ℚ)⁻¹) ^ 2 =
        (p : ℚ) / (((s ^ 2 * (p - s) : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hps0]
      nlinarith
    rw [hrew]
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcps : Nat.Coprime (p - s) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact (PDiv.p p).div_nat_coprime ((hcs.pow_left 2).mul_left hcps)
  have hsum1 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ) * ((p - s : ℕ) : ℚ))⁻¹) := by
    have := hdiff.sub hp hsq
    simpa using this
  have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
  simpa using hp1.mul hsum1

private lemma wolstenholme_H3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 2 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) := by
  have hp5 : 5 ≤ p := by omega
  have hpair : (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) =
      ∑ s ∈ Finset.Ico 1 p, (((p - s : ℕ) : ℚ)⁻¹) ^ 3 := by
    refine Finset.sum_bij (fun s _ => p - s)
      (fun s hs => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs => ⟨p - s, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by
        rw [Finset.mem_Ico] at hs; omega⟩)
      (fun s hs => by rw [Finset.mem_Ico] at hs; rw [Nat.sub_sub_self (by omega)])
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  have h2 : (2 : ℚ) * (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 3) =
      (p : ℚ) * ∑ s ∈ Finset.Ico 1 p,
        (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
          (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ))) := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - s : ℕ) : ℚ) = (p : ℚ) - (s : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : s ≤ p)
    push_cast
    field_simp [hs0, hps0]
    rw [hsub]; ring
  rw [Nat.cast_ofNat, h2]
  have h4 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_inv_pow4_mod_p hp hp7
  have hdiff : PDiv p 1
      ((∑ s ∈ Finset.Ico 1 p,
          (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
            (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ)))) +
        3 * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - s : ℕ) : ℚ) = (p : ℚ) - (s : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : s ≤ p)
    have hrew : (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
          (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ))) + 3 * ((s : ℚ)⁻¹) ^ 4 =
        (p : ℚ) * (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2) /
          (((s ^ 4 * (p - s) ^ 3 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hps0]
      rw [hsub]; ring
    rw [hrew]
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcps : Nat.Coprime (p - s) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hnum : PDiv p 1 ((p : ℚ) * (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2)) := by
      have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
      have hpoly : PDiv p 0 (3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (s : ℚ) + 6 * (s : ℚ) ^ 2) :=
        PDiv.of_int_eq (3 * (p : ℤ) ^ 2 - 8 * (p : ℤ) * (s : ℤ) + 6 * (s : ℤ) ^ 2) (by push_cast; ring)
      exact hp1.mul_zero hpoly
    exact hnum.div_nat_coprime ((hcs.pow_left 4).mul_left (hcps.pow_left 3))
  have hsum1 : PDiv p 1 (∑ s ∈ Finset.Ico 1 p,
      (((p : ℚ) ^ 2 - 3 * (p : ℚ) * (s : ℚ) + 3 * (s : ℚ) ^ 2) /
        (((s ^ 3 * (p - s) ^ 3 : ℕ) : ℚ)))) := by
    have h34 : PDiv p 1 (3 * ∑ s ∈ Finset.Ico 1 p, ((s : ℚ)⁻¹) ^ 4) :=
      (PDiv.intCast p 3).zero_mul h4
    simpa using hdiff.sub hp h34
  have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
  simpa using hp1.mul hsum1

private lemma two_mul_sum_Ico_triangular (f : ℕ → ℚ) (n : ℕ) :
    2 * (∑ m ∈ Finset.Ico 1 n, f m * (∑ j ∈ Finset.Ico 1 m, f j)) =
      (∑ m ∈ Finset.Ico 1 n, f m) ^ 2 - ∑ m ∈ Finset.Ico 1 n, (f m) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
      linear_combination ih

private lemma sum_H_div_self {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) / (m : ℚ)) := by
  have hrew : (∑ m ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) / (m : ℚ)) =
      ∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹ * (∑ j ∈ Finset.Ico 1 m, (j : ℚ)⁻¹) := by
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew]
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, two_mul_sum_Ico_triangular (fun j => (j : ℚ)⁻¹) p]
  have hH1 : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, (m : ℚ)⁻¹) :=
    (wolstenholme_H1 hp hp5).mono (by omega)
  have hH2 : PDiv p 1 (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 2) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_USet_inv_sq hp hp5 (le_refl 1)
  exact ((hH1.pow 2).mono (by omega)).sub hp hH2

private lemma sum_H_div_cube {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ k ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹) / ((k : ℚ) ^ 3)) := by
  have hp5 : 5 ≤ p := by omega
  let H : ℕ → ℚ := fun k => ∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹
  have hH_symm : ∀ k ∈ Finset.Ico 1 p, PDiv p 1 (H (p - k) - (H k + (k : ℚ)⁻¹)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsplit : H p = H (p - k) + ∑ j ∈ Finset.Ico (p - k) p, (j : ℚ)⁻¹ := by
      simp only [H]
      exact (Finset.sum_Ico_consecutive (fun j => (j : ℚ)⁻¹) (by omega) (by omega)).symm
    have htail : (∑ j ∈ Finset.Ico (p - k) p, (j : ℚ)⁻¹) =
        ∑ i ∈ Finset.Ico 1 (k + 1), ((p - i : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun i hi => ⟨p - i, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega), by
          rw [Finset.mem_Ico] at hi; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; congr 2; omega)
    have hHk1 : H k + (k : ℚ)⁻¹ = ∑ i ∈ Finset.Ico 1 (k + 1), (i : ℚ)⁻¹ := by
      simp only [H]
      exact (Finset.sum_Ico_succ_top (by omega : 1 ≤ k) (fun i => (i : ℚ)⁻¹)).symm
    have hrew : H (p - k) - (H k + (k : ℚ)⁻¹) =
        H p - ∑ i ∈ Finset.Ico 1 (k + 1), (((p - i : ℕ) : ℚ)⁻¹ + (i : ℚ)⁻¹) := by
      rw [hHk1, Finset.sum_add_distrib, ← htail]
      linarith
    rw [hrew]
    have hHp : PDiv p 1 (H p) := (wolstenholme_H1 hp hp5).mono (by omega)
    refine hHp.sub hp (PDiv.sum hp _ _ fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi0 : ((p - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - i : ℕ) : ℚ) + (i : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : i ≤ p)
    have heq : ((p - i : ℕ) : ℚ)⁻¹ + (i : ℚ)⁻¹ = (p : ℚ) / (((i * (p - i) : ℕ) : ℚ)) := by
      push_cast; field_simp [hi0, hpi0]; linarith
    rw [heq]
    have hci : Nat.Coprime i p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcpi : Nat.Coprime (p - i) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact (PDiv.p p).div_nat_coprime (hci.mul_left hcpi)
  have hpair : (∑ k ∈ Finset.Ico 1 p, H k / ((k : ℚ) ^ 3)) =
      ∑ k ∈ Finset.Ico 1 p, H (p - k) / (((p - k : ℕ) : ℚ) ^ 3) := by
    refine Finset.sum_bij (fun k _ => p - k)
      (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun k hk => ⟨p - k, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega), by
        rw [Finset.mem_Ico] at hk; omega⟩)
      (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Nat.sub_sub_self (by omega)])
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  have h2 : (2 : ℚ) * (∑ k ∈ Finset.Ico 1 p, H k / ((k : ℚ) ^ 3)) =
      ∑ k ∈ Finset.Ico 1 p, (H k / ((k : ℚ) ^ 3) + H (p - k) / (((p - k : ℕ) : ℚ) ^ 3)) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
  rw [Nat.cast_ofNat, h2]
  have h4 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4) := by
    rw [← USet_one_eq_Ico hp]
    exact sum_inv_pow4_mod_p hp hp7
  have htot : PDiv p 1 ((∑ k ∈ Finset.Ico 1 p,
      (H k / ((k : ℚ) ^ 3) + H (p - k) / (((p - k : ℕ) : ℚ) ^ 3))) +
      ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4) := by
    rw [← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro k hk
    have hkm := Finset.mem_Ico.mp hk
    have hck : Nat.Coprime k p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hcpk : Nat.Coprime (p - k) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : k ≤ p)
    have hcube_inv : PDiv p 1 ((((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹) := by
      have heq : (((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹ =
          (p : ℚ) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) * (k : ℚ) + 3 * (k : ℚ) ^ 2) /
            (((k ^ 3 * (p - k) ^ 3 : ℕ) : ℚ)) := by
        push_cast; field_simp [hk0, hpk0]; rw [hsub_cast]; ring
      rw [heq]
      have hp1 : PDiv p 1 (p : ℚ) := PDiv.p p
      have hpoly : PDiv p 0 ((p : ℚ) ^ 2 - 3 * (p : ℚ) * (k : ℚ) + 3 * (k : ℚ) ^ 2) :=
        PDiv.of_int_eq ((p : ℤ) ^ 2 - 3 * (p : ℤ) * (k : ℤ) + 3 * (k : ℤ) ^ 2) (by push_cast; ring)
      exact (hp1.mul_zero hpoly).div_nat_coprime ((hck.pow_left 3).mul_left (hcpk.pow_left 3))
    have hH0 : PDiv p 0 (H (p - k)) := by
      apply PDiv.sum hp
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega))
    have hrew : H k / (k : ℚ) ^ 3 + H (p - k) / ((p - k : ℕ) : ℚ) ^ 3 + ((k : ℚ)⁻¹) ^ 4 =
        H (p - k) * ((((p - k : ℕ) : ℚ) ^ 3)⁻¹ + ((k : ℚ) ^ 3)⁻¹) -
          (H (p - k) - (H k + (k : ℚ)⁻¹)) / (((k ^ 3 : ℕ) : ℚ)) := by
      push_cast; field_simp [hk0, hpk0]; ring
    rw [hrew]
    exact (hH0.zero_mul hcube_inv).sub hp ((hH_symm k hk).div_nat_coprime (hck.pow_left 3))
  simpa using htot.sub hp h4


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

private lemma sum_two_mul_add_one (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1)) = (m : ℚ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_two_mul_add_one_mul_succ (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) =
      (m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma E1_cong_v0 {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let A1 : ℚ := ∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹
    let A2 : ℚ := ∑ j ∈ Finset.Ico 1 p, ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹
    PDiv p 5 (2 * E1 p m - (p : ℚ) * A1 * (m : ℚ) ^ 2 +
      (p : ℚ) ^ 3 * A2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2)) := by
  intro A1 A2
  have hsplit : E1 p m = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico 1 p, ((p * i + j : ℕ) : ℚ)⁻¹ := by
    simp only [E1]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun t _ => (t / p, t % p)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet, pow_one] at ht
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), ?_, Nat.mod_lt t hp.pos⟩
      by_contra h0
      exact ht.2 (Nat.dvd_of_mod_eq_zero (by omega))
    · intro a _ b _ hab
      have h1 : a / p = b / p := congrArg Prod.fst hab
      have h2 : a % p = b % p := congrArg Prod.snd hab
      rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
    · intro ⟨i, j⟩ hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hij
      refine ⟨p * i + j, mem_USet.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [pow_one]
        calc p * i + j < p * i + p := by omega
          _ = (i + 1) * p := by ring
          _ ≤ m * p := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd)
        omega
      · ext <;> dsimp
        · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hij.2.2, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hij.2.2]
    · intro t _; dsimp; rw [Nat.div_add_mod]
  have h2E : 2 * E1 p m = ∑ i ∈ Finset.range m,
      ((p : ℚ) * (2 * (i : ℚ) + 1)) *
        ∑ j ∈ Finset.Ico 1 p,
          (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ))⁻¹ := by
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpair : (∑ j ∈ Finset.Ico 1 p, ((p * i + j : ℕ) : ℚ)⁻¹) =
        ∑ j ∈ Finset.Ico 1 p, ((p * i + (p - j) : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun j hj => ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
          rw [Finset.mem_Ico] at hj; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Nat.sub_sub_self (by omega)])
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have h1 : ((p * i + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((p * i + (p - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : j ≤ p)
    field_simp [h1, h2]
    push_cast
    rw [hsub]; ring
  have hA1 : (p : ℚ) * A1 * (m : ℚ) ^ 2 =
      ∑ i ∈ Finset.range m, ((p : ℚ) * (2 * (i : ℚ) + 1)) * A1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_two_mul_add_one]; ring
  have hA2 : (p : ℚ) ^ 3 * A2 * ((m : ℚ) ^ 2 * ((m : ℚ) ^ 2 - 1) / 2) =
      ∑ i ∈ Finset.range m,
        ((p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) * A2 := by
    rw [← Finset.sum_mul]
    have : (∑ i ∈ Finset.range m, (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1)) =
        (p : ℚ) ^ 3 * ∑ i ∈ Finset.range m, (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, sum_two_mul_add_one_mul_succ]; ring
  rw [h2E, hA1, hA2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply PDiv.sum hp
  intro i _
  simp only [A1, A2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply PDiv.sum hp
  intro j hj
  rw [Finset.mem_Ico] at hj
  set d : ℕ := j * (p - j)
  set D : ℕ := (p * i + j) * (p * i + (p - j))
  have hD_eq : (D : ℚ) = (d : ℚ) + (p : ℚ) ^ 2 * (i : ℚ) * ((i : ℚ) + 1) := by
    simp only [D, d]
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
      exact_mod_cast Nat.cast_sub (by omega : j ≤ p)
    push_cast; rw [hsub]; ring
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hrew : (p : ℚ) * (2 * (i : ℚ) + 1) *
        (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ))⁻¹ -
      (p : ℚ) * (2 * (i : ℚ) + 1) * (((j * (p - j) : ℕ) : ℚ))⁻¹ +
      (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) *
        ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹ =
      (p : ℚ) ^ 5 * ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) /
        (((d ^ 2 * D : ℕ) : ℚ)) := by
    have hD_cast : (((p * i + j : ℕ) : ℚ) * ((p * i + (p - j) : ℕ) : ℚ)) = (D : ℚ) := by
      simp only [D, Nat.cast_mul]
    rw [hD_cast]
    change (p : ℚ) * (2 * (i : ℚ) + 1) * (D : ℚ)⁻¹ -
      (p : ℚ) * (2 * (i : ℚ) + 1) * (d : ℚ)⁻¹ +
      (p : ℚ) ^ 3 * (2 * (i : ℚ) + 1) * (i : ℚ) * ((i : ℚ) + 1) * ((d : ℚ) ^ 2)⁻¹ =
      (p : ℚ) ^ 5 * ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) /
        (((d ^ 2 * D : ℕ) : ℚ))
    push_cast
    field_simp [hd0, hD0]
    rw [hD_eq]; ring
  rw [hrew]
  have hcj : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hcpj : Nat.Coprime (p - j) p := coprime_of_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  have hcd : Nat.Coprime d p := hcj.mul_left hcpj
  have hcD : Nat.Coprime D p := by
    have hc1 : Nat.Coprime (p * i + j) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd); omega)
    have hc2 : Nat.Coprime (p * i + (p - j)) p := coprime_of_not_dvd hp (fun hd => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p i)).mp hd); omega)
    exact hc1.mul_left hc2
  have hpoly : PDiv p 0 ((2 * (i : ℚ) + 1) * ((i : ℚ) * ((i : ℚ) + 1)) ^ 2) :=
    PDiv.of_int_eq ((2 * (i : ℤ) + 1) * ((i : ℤ) * ((i : ℤ) + 1)) ^ 2) (by push_cast; ring)
  exact ((PDiv.pow_p p 5).mul_zero hpoly).div_nat_coprime ((hcd.pow_left 2).mul_left hcD)

private lemma A1_pdiv_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹) := by
  have hrel : (p : ℚ) * (∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹) =
      2 * (∑ j ∈ Finset.Ico 1 p, (j : ℚ)⁻¹) := by
    have hpair : (∑ j ∈ Finset.Ico 1 p, (j : ℚ)⁻¹) =
        ∑ j ∈ Finset.Ico 1 p, ((p - j : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun j hj => ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
          rw [Finset.mem_Ico] at hj; omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Nat.sub_sub_self (by omega)])
    rw [two_mul, Finset.mul_sum]
    conv_rhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpj0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p - j : ℕ) : ℚ) + (j : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : j ≤ p)
    push_cast; field_simp [hj0, hpj0]; linarith
  apply PDiv.cancel_p_pow (m := 1) hp
  rw [pow_one, hrel]
  exact (PDiv.intCast p 2).zero_mul (wolstenholme_H1 hp hp5)


-- ============================================================
-- Step 7: Product identities for binomial coefficients
-- ============================================================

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

private lemma choose_sub_one_eq_prod (N u : ℕ) (hu : u < N) :
    (((N - 1).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 u, (((N : ℚ) - (i : ℚ)) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ← ih (by omega)]
    have hrec : (N - 1).choose (u + 1) * (u + 1) = (N - 1).choose u * (N - (u + 1)) := by
      have h1 := Nat.choose_succ_right_eq (N - 1) u
      have hsub : N - 1 - u = N - (u + 1) := by omega
      rwa [hsub] at h1
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrecQ : (((N - 1).choose (u + 1) : ℕ) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (((N - 1).choose u : ℕ) : ℚ) * ((N - (u + 1) : ℕ) : ℚ) := by
      exact_mod_cast hrec
    have hcast : ((N - (u + 1) : ℕ) : ℚ) = (N : ℚ) - ((u + 1 : ℕ) : ℚ) := by
      exact Nat.cast_sub (by omega)
    rw [hcast] at hrecQ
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


-- ============================================================
-- Step 8: Parity and Exact Dual Identity for Apery numbers
-- ============================================================

private lemma PDiv.cancel_unit {p k : ℕ} {q u : ℚ} (hp : p.Prime)
    (hu : PDiv p 1 (u - 2)) (hp5 : 5 ≤ p) (h : PDiv p k (q * u)) : PDiv p k q := by
  rcases hu with ⟨a, b, hb, hub⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hu_eq : u = ((2 * (b : ℤ) + a * (p : ℤ) : ℤ) : ℚ) / (b : ℚ) := by
    have : u = 2 + (a : ℚ) * (p : ℚ) ^ 1 / (b : ℚ) := by linarith
    rw [this]; push_cast; field_simp [hb0]
  set n : ℤ := 2 * (b : ℤ) + a * (p : ℤ)
  have hnd : ¬ ((p : ℤ) ∣ n) := by
    intro hd
    have h2b : (p : ℤ) ∣ 2 * (b : ℤ) := by
      have hpa : (p : ℤ) ∣ a * (p : ℤ) := dvd_mul_left (p : ℤ) a
      have : 2 * (b : ℤ) = n - a * (p : ℤ) := by omega
      rw [this]; exact dvd_sub hd hpa
    have h2b_nat : p ∣ 2 * b := by exact_mod_cast h2b
    have hcop : Nat.Coprime p (2 * b) :=
      ((coprime_two_of_ge_five hp hp5).symm).mul_right hb.symm
    have h1 : p ∣ Nat.gcd p (2 * b) := Nat.dvd_gcd dvd_rfl h2b_nat
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hn0 : (n : ℚ) ≠ 0 := by
    intro h0; have : n = 0 := by exact_mod_cast h0
    exact hnd (this ▸ dvd_zero _)
  have hcop_n : Nat.Coprime n.natAbs p := by
    apply coprime_of_not_dvd hp
    intro hd
    exact hnd (Int.natCast_dvd.mpr hd)
  rcases h with ⟨c, d, hd, hqu⟩
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h0; have : d = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hd)
  have hq_eq : q = ((c * (b : ℤ) : ℤ) : ℚ) * (p : ℚ) ^ k / ((d : ℚ) * (n : ℚ)) := by
    rw [hu_eq] at hqu
    push_cast
    field_simp [hb0, hd0, hn0] at hqu ⊢
    linarith
  by_cases hn_pos : 0 ≤ n
  · refine ⟨c * (b : ℤ), d * n.natAbs, hd.mul_left hcop_n, ?_⟩
    rw [hq_eq]
    have hnat : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn_pos
    have hnatQ : (n.natAbs : ℚ) = (n : ℚ) := by rw [← Int.cast_natCast, hnat]
    push_cast; rw [hnatQ]
  · refine ⟨-(c * (b : ℤ)), d * n.natAbs, hd.mul_left hcop_n, ?_⟩
    rw [hq_eq]
    have hnat : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
    have hnatQ : (n.natAbs : ℚ) = -(n : ℚ) := by rw [← Int.cast_natCast, hnat]; push_cast; rfl
    push_cast; rw [hnatQ]; ring

private lemma even_choose_two_mul {k : ℕ} (hk : 1 ≤ k) : Even ((2 * k).choose k) := by
  have h : (2 * k).choose k * k = (2 * k - 1).choose (k - 1) * (2 * k) := by
    have h1 := Nat.add_one_mul_choose_eq (2 * k - 1) (k - 1)
    have ha : 2 * k - 1 + 1 = 2 * k := by omega
    have hb : k - 1 + 1 = k := by omega
    rw [ha, hb] at h1
    linarith
  have h2 : (2 * k).choose k = 2 * (2 * k - 1).choose (k - 1) := by
    have : (2 * k).choose k * k = (2 * (2 * k - 1).choose (k - 1)) * k := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) this
  exact ⟨(2 * k - 1).choose (k - 1), by omega⟩

private lemma choose_mul_choose_add_eq (n k : ℕ) :
    n.choose k * (n + k).choose k = (n + k).choose (2 * k) * (2 * k).choose k := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
    have hsub : n + k - k = n := by omega
    have hsub2 : 2 * k - k = k := by omega
    rw [hsub, hsub2] at h1
    linarith
  · have h1 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (n + k).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]; simp

private lemma odd_apery (n : ℕ) : Odd (apery n) := by
  simp only [apery]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_pow, mul_one, add_zero]
  suffices h : Even (∑ k ∈ Finset.range n, (n.choose (k + 1)) ^ 2 * (n + (k + 1)).choose (k + 1)) by
    rcases h with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hmod : (∑ k ∈ Finset.range n, (n.choose (k + 1)) ^ 2 * (n + (k + 1)).choose (k + 1)) % 2 = 0 := by
    rw [Finset.sum_nat_mod]
    have hall : ∀ k ∈ Finset.range n,
        ((n.choose (k + 1)) ^ 2 * (n + (k + 1)).choose (k + 1)) % 2 = 0 := by
      intro k _
      have hev := even_choose_two_mul (k := k + 1) (by omega)
      rcases hev with ⟨m, hm⟩
      have hprod : (n.choose (k + 1)) ^ 2 * (n + (k + 1)).choose (k + 1) =
          2 * (n.choose (k + 1) * (n + (k + 1)).choose (2 * (k + 1)) * m) := by
        have h1 : (n.choose (k + 1)) ^ 2 * (n + (k + 1)).choose (k + 1) =
            n.choose (k + 1) * ((n + (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1)) := by
          rw [← choose_mul_choose_add_eq n (k + 1)]; ring
        rw [h1, hm]; ring
      rw [hprod]
      exact Nat.mul_mod_right 2 _
    rw [Finset.sum_eq_zero hall]; norm_num
  exact Nat.even_iff.mpr hmod

private lemma exists_int_a (n : ℕ) : ∃ z : ℤ, a n = (z : ℚ) := by
  rcases odd_apery n with ⟨m1, hm1⟩
  rcases odd_apery (n - 1) with ⟨m2, hm2⟩
  refine ⟨(m1 + m2 + 1 : ℕ), ?_⟩
  simp only [a, hm1, hm2]
  push_cast
  ring

private lemma fwd_diff_choose (d : ℕ) : ∀ a b : ℕ, d ≤ b →
    ∑ m ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose b : ℤ) =
    (a.choose (b - d) : ℤ) := by
  induction d with
  | zero =>
    intro a b _
    simp
  | succ d ih =>
    intro a b hdb
    have hsplit : ∑ m ∈ Finset.range (d + 2),
        (-1 : ℤ) ^ (d + 1 - m) * ((d + 1).choose m : ℤ) * ((a + m).choose b : ℤ) =
        ∑ m ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) *
            (((a + (m + 1)).choose b : ℤ) - ((a + m).choose b : ℤ)) := by
      have h1 : ∑ m ∈ Finset.range (d + 2),
          (-1 : ℤ) ^ (d + 1 - m) * ((d + 1).choose m : ℤ) * ((a + m).choose b : ℤ) =
          (-1 : ℤ) ^ (d + 1) * (a.choose b : ℤ) +
          ∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * ((d.choose m : ℤ) + (d.choose (m + 1) : ℤ)) *
              ((a + (m + 1)).choose b : ℤ) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
      rw [h1]
      have h2 : ∑ m ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - m) * ((d.choose m : ℤ) + (d.choose (m + 1) : ℤ)) *
            ((a + (m + 1)).choose b : ℤ) =
          (∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + (m + 1)).choose b : ℤ)) +
          (∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h2]
      have h3 : (-1 : ℤ) ^ (d + 1) * (a.choose b : ℤ) +
          ∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ) =
          -∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose b : ℤ) := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
        have hdrop : ∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ) =
            ∑ m ∈ Finset.range d,
              (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]
          simp
        rw [hdrop]
        have hneg : ∑ m ∈ Finset.range d,
            (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ) =
            -∑ m ∈ Finset.range d,
              (-1 : ℤ) ^ (d - (m + 1)) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          have hsub : d - m = (d - (m + 1)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hneg, pow_succ]
        ring
      rw [← add_assoc, add_comm ((-1 : ℤ) ^ (d + 1) * (a.choose b : ℤ)), add_assoc, h3]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit]
    have hpas : ∀ m, ((a + (m + 1)).choose b : ℤ) - ((a + m).choose b : ℤ) =
        ((a + m).choose (b - 1) : ℤ) := by
      intro m
      have hb1 : b = (b - 1) + 1 := by omega
      conv_lhs => rw [hb1]
      rw [show a + (m + 1) = (a + m) + 1 by omega, Nat.choose_succ_succ]
      push_cast; ring
    have hrew : ∑ m ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) *
          (((a + (m + 1)).choose b : ℤ) - ((a + m).choose b : ℤ)) =
        ∑ m ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose (b - 1) : ℤ) :=
      Finset.sum_congr rfl fun m _ => by rw [hpas m]
    rw [hrew, ih a (b - 1) (by omega), show b - 1 - d = b - (d + 1) by omega]

private lemma apery_dual (n : ℕ) :
    (apery n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 := by
  have hvand : ∀ k : ℕ, ((n + k).choose k : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * (k.choose j : ℤ) := by
    intro k
    have hnat : (n + k).choose k = ∑ j ∈ Finset.range (n + 1), n.choose j * k.choose j := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => n.choose x * k.choose y)]
      have h2 : ∑ j ∈ Finset.range (k + 1), n.choose j * k.choose (k - j) =
          ∑ j ∈ Finset.range (k + 1), n.choose j * k.choose j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Nat.choose_symm (by omega : j ≤ k)]
      rw [h2]
      have hle := Finset.sum_subset (f := fun j => n.choose j * k.choose j)
        (s₁ := Finset.range (min n k + 1)) (s₂ := Finset.range (k + 1))
        (fun x hx => Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega))
        (fun x hx hnx => by
          rw [Finset.mem_range] at hx hnx
          simp [Nat.choose_eq_zero_of_lt (by omega : n < x)])
      have hle2 := Finset.sum_subset (f := fun j => n.choose j * k.choose j)
        (s₁ := Finset.range (min n k + 1)) (s₂ := Finset.range (n + 1))
        (fun x hx => Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega))
        (fun x hx hnx => by
          rw [Finset.mem_range] at hx hnx
          simp [Nat.choose_eq_zero_of_lt (by omega : k < x)])
      rw [← hle, hle2]
    exact_mod_cast hnat
  have hrhs : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) ^ 2 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) * ((n + k).choose n : ℤ) *
            (if j ≤ k then 1 else 0) := by
    have hstep1 : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) *
            ((n.choose j : ℤ) * (k.choose j : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 =
          ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ)) *
            ((n + k).choose k : ℤ) := by ring
      rw [hsq, hvand k, Finset.mul_sum]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hj hk
    have hsym : (n + k).choose k = (n + k).choose n := by
      have := Nat.choose_symm (n := n + k) (k := k) (by omega)
      simpa [Nat.add_sub_cancel] using this.symm
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte, mul_one]
      have hcm := Nat.choose_mul (n := n) (k := k) (s := j) hjk
      have hcmZ : (n.choose k : ℤ) * (k.choose j : ℤ) =
          (n.choose j : ℤ) * ((n - j).choose (k - j) : ℤ) := by exact_mod_cast hcm
      rw [hsym]
      calc (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose n : ℤ) *
              ((n.choose j : ℤ) * (k.choose j : ℤ))
          = (-1 : ℤ) ^ (n - k) * ((n.choose k : ℤ) * (k.choose j : ℤ)) *
              (n.choose j : ℤ) * ((n + k).choose n : ℤ) := by ring
        _ = (-1 : ℤ) ^ (n - k) * ((n.choose j : ℤ) * ((n - j).choose (k - j) : ℤ)) *
              (n.choose j : ℤ) * ((n + k).choose n : ℤ) := by rw [hcmZ]
        _ = (n.choose j : ℤ) ^ 2 * ((-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) *
              ((n + k).choose n : ℤ)) := by ring
    · simp only [hjk, ↓reduceIte, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega : k < j)]
      simp
  rw [hrhs]
  simp only [apery, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  have hreindex : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) * ((n + k).choose n : ℤ) *
        (if j ≤ k then 1 else 0) =
      ∑ m ∈ Finset.range (n - j + 1),
        (-1 : ℤ) ^ (n - j - m) * ((n - j).choose m : ℤ) * (((n + j) + m).choose n : ℤ) := by
    have hfilt : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) * ((n + k).choose n : ℤ) *
          (if j ≤ k then 1 else 0) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => j ≤ k),
          (-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) * ((n + k).choose n : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨j + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rw [show n - j - (k - j) = n - k by omega, show n + j + (k - j) = n + k by omega]
  rw [hreindex, fwd_diff_choose (n - j) (n + j) n (by omega), show n - (n - j) = j by omega]

private def Fk (N k : ℕ) : ℚ :=
  ((N.choose k : ℚ) ^ 2) * (((N + k).choose k : ℚ))

private def Fk_neg (N k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * (((N - 1).choose k : ℚ)) * ((((N - 1 + k).choose k : ℚ)) ^ 2)

private lemma two_mul_a_eq_symm {N : ℕ} (hN : Odd N) :
    2 * a N = 2 + ((2 * N).choose N : ℚ) + ∑ k ∈ Finset.Ico 1 N, (Fk N k + Fk_neg N k) := by
  have hN1 : 1 ≤ N := by rcases hN with ⟨m, rfl⟩; omega
  have h2a : 2 * a N = (apery N : ℚ) + (apery (N - 1) : ℚ) := by
    simp only [a]; ring
  rw [h2a]
  have hB : (apery N : ℚ) = 1 + ((2 * N).choose N : ℚ) + ∑ k ∈ Finset.Ico 1 N, Fk N k := by
    simp only [apery, Fk, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_self, one_pow, one_mul, Nat.cast_one, show N + N = 2 * N by omega]
    have hshift : ∑ k ∈ Finset.range (N - 1),
        ((N.choose (k + 1) : ℚ) ^ 2 * ((N + (k + 1)).choose (k + 1) : ℚ)) =
        ∑ k ∈ Finset.Ico 1 N, ((N.choose k : ℚ) ^ 2 * ((N + k).choose k : ℚ)) := by
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hk; omega))
        (fun a _ b _ hab => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega),
          by rw [Finset.mem_Ico] at hk; omega⟩)
        (fun _ _ => rfl)
    have hNm1 : N = (N - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hNm1, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, add_zero, Nat.cast_one, one_pow, mul_one]
    rw [← hNm1, hshift]
    ring
  have hB1 : (apery (N - 1) : ℚ) = 1 + ∑ k ∈ Finset.Ico 1 N, Fk_neg N k := by
    have hdual : (apery (N - 1) : ℚ) =
        ∑ k ∈ Finset.range N,
          (-1 : ℚ) ^ (N - 1 - k) * (((N - 1).choose k : ℚ)) *
            ((((N - 1 + k).choose k : ℚ)) ^ 2) := by
      have hd := apery_dual (N - 1)
      have hdQ : (apery (N - 1) : ℚ) =
          ∑ k ∈ Finset.range (N - 1 + 1),
            (-1 : ℚ) ^ (N - 1 - k) * (((N - 1).choose k : ℚ)) *
              ((((N - 1 + k).choose k : ℚ)) ^ 2) := by exact_mod_cast hd
      rwa [Nat.sub_add_cancel hN1] at hdQ
    rw [hdual]
    have hN_even : Even (N - 1) := by rcases hN with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    have hsign : ∀ k ∈ Finset.range N, (-1 : ℚ) ^ (N - 1 - k) = (-1 : ℚ) ^ k := by
      intro k hk
      rw [Finset.mem_range] at hk
      rcases hN_even with ⟨m, hm⟩
      have hev : Even ((N - 1 - k) + k) := by
        rw [Nat.sub_add_cancel (by omega)]; exact ⟨m, hm⟩
      have hprod : (-1 : ℚ) ^ (N - 1 - k) * (-1 : ℚ) ^ k = 1 := by
        rw [← pow_add]; exact hev.neg_one_pow
      have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
        rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
      calc (-1 : ℚ) ^ (N - 1 - k) = (-1 : ℚ) ^ (N - 1 - k) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by
            rw [hsq, mul_one]
        _ = ((-1 : ℚ) ^ (N - 1 - k) * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ k := by ring
        _ = (-1 : ℚ) ^ k := by rw [hprod, one_mul]
    rw [Finset.sum_congr rfl fun k hk => by rw [hsign k hk]]
    have hNm1 : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hNm1]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, add_zero, Nat.cast_one, one_pow, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ => k + 1)
      (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun a _ b _ hab => by omega)
      (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega),
        by rw [Finset.mem_Ico] at hk; omega⟩)
      (fun _ _ => rfl)
  rw [hB, hB1, Finset.sum_add_distrib]
  ring

private lemma choose_eq_div_mul_prod_one_sub {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (N.choose k : ℚ) =
      (-1 : ℚ) ^ (k - 1) * ((N : ℚ) / (k : ℚ)) *
        ∏ t ∈ Finset.Ico 1 k, (1 - (N : ℚ) / (t : ℚ)) := by
  have h1 : k * N.choose k = N * (N - 1).choose (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hk1] at h
    linarith
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1Q : (N.choose k : ℚ) = ((N : ℚ) / (k : ℚ)) * (((N - 1).choose (k - 1) : ℕ) : ℚ) := by
    have hQ : (k : ℚ) * (N.choose k : ℚ) = (N : ℚ) * (((N - 1).choose (k - 1) : ℕ) : ℚ) := by
      exact_mod_cast h1
    field_simp [hk0]; linarith
  rw [h1Q, choose_sub_one_eq_prod N (k - 1) (by omega)]
  have hIcc : Finset.Icc 1 (k - 1) = Finset.Ico 1 k := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  have hflip : ∏ t ∈ Finset.Ico 1 k, (((N : ℚ) - (t : ℚ)) / (t : ℚ)) =
      (-1 : ℚ) ^ (k - 1) * ∏ t ∈ Finset.Ico 1 k, (1 - (N : ℚ) / (t : ℚ)) := by
    have hterm : ∀ t ∈ Finset.Ico 1 k,
        ((N : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 - (N : ℚ) / (t : ℚ)) := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ht0]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  rw [hflip]; ring

private lemma choose_add_sub_one_eq_div_mul_prod {N k : ℕ} (hk1 : 1 ≤ k) (hN1 : 1 ≤ N) :
    ((N - 1 + k).choose k : ℚ) =
      ((N : ℚ) / (k : ℚ)) * ∏ t ∈ Finset.Ico 1 k, (1 + (N : ℚ) / (t : ℚ)) := by
  have h1 : (N - 1 + k).choose k * k = N * (N - 1 + k).choose (k - 1) := by
    have h := Nat.choose_succ_right_eq (N - 1 + k) (k - 1)
    have ha : k - 1 + 1 = k := by omega
    have hb : N - 1 + k - (k - 1) = N := by omega
    rw [ha, hb] at h
    linarith
  have h2 : N - 1 + k = N + (k - 1) := by omega
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1Q : ((N - 1 + k).choose k : ℚ) = ((N : ℚ) / (k : ℚ)) * (((N + (k - 1)).choose (k - 1) : ℕ) : ℚ) := by
    rw [h2] at h1
    have hQ : (((N + (k - 1)).choose k : ℕ) : ℚ) * (k : ℚ) =
        (N : ℚ) * (((N + (k - 1)).choose (k - 1) : ℕ) : ℚ) := by exact_mod_cast h1
    rw [h2]
    field_simp [hk0]; linarith
  rw [h1Q, choose_add_eq_prod N (k - 1)]
  have hIcc : Finset.Icc 1 (k - 1) = Finset.Ico 1 k := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Finset.mem_Ico] at ht
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ht0]; ring

private lemma Fk_eq_prod {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    Fk N k = ((N : ℚ) / (k : ℚ)) ^ 2 *
      (∏ t ∈ Finset.Ico 1 k, (1 - (N : ℚ) / (t : ℚ)) ^ 2) *
      (∏ t ∈ Finset.Icc 1 k, (1 + (N : ℚ) / (t : ℚ))) := by
  simp only [Fk]
  rw [choose_eq_div_mul_prod_one_sub hk1 (by omega), choose_add_eq_prod N k]
  have hsq : ((-1 : ℚ) ^ (k - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hprod_sq : (∏ t ∈ Finset.Ico 1 k, (1 - (N : ℚ) / (t : ℚ))) ^ 2 =
      ∏ t ∈ Finset.Ico 1 k, (1 - (N : ℚ) / (t : ℚ)) ^ 2 := by
    rw [Finset.prod_pow]
  have hprod_add : ∏ t ∈ Finset.Icc 1 k, (((N : ℚ) + (t : ℚ)) / (t : ℚ)) =
      ∏ t ∈ Finset.Icc 1 k, (1 + (N : ℚ) / (t : ℚ)) := by
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [ht0]; ring
  rw [mul_pow, mul_pow, hsq, one_mul, hprod_sq, hprod_add]

private lemma Fk_neg_eq_prod {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    Fk_neg N k = ((N : ℚ) / (k : ℚ)) ^ 2 *
      (∏ t ∈ Finset.Ico 1 k, (1 + (N : ℚ) / (t : ℚ)) ^ 2) *
      (∏ t ∈ Finset.Icc 1 k, (1 - (N : ℚ) / (t : ℚ))) := by
  simp only [Fk_neg]
  rw [choose_sub_one_eq_prod N k hkN, choose_add_sub_one_eq_div_mul_prod hk1 (by omega)]
  have hflip : ∏ t ∈ Finset.Icc 1 k, (((N : ℚ) - (t : ℚ)) / (t : ℚ)) =
      (-1 : ℚ) ^ k * ∏ t ∈ Finset.Icc 1 k, (1 - (N : ℚ) / (t : ℚ)) := by
    have hterm : ∀ t ∈ Finset.Icc 1 k,
        ((N : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 - (N : ℚ) / (t : ℚ)) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ht0]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  rw [hflip, mul_pow]
  have hprod_sq : (∏ t ∈ Finset.Ico 1 k, (1 + (N : ℚ) / (t : ℚ))) ^ 2 =
      ∏ t ∈ Finset.Ico 1 k, (1 + (N : ℚ) / (t : ℚ)) ^ 2 := by
    rw [Finset.prod_pow]
  rw [hprod_sq]
  have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
  calc (-1 : ℚ) ^ k * ((-1 : ℚ) ^ k * ∏ t ∈ Finset.Icc 1 k, (1 - (N : ℚ) / (t : ℚ))) *
        (((N : ℚ) / (k : ℚ)) ^ 2 * ∏ t ∈ Finset.Ico 1 k, (1 + (N : ℚ) / (t : ℚ)) ^ 2)
      = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) * ((N : ℚ) / (k : ℚ)) ^ 2 *
          (∏ t ∈ Finset.Ico 1 k, (1 + (N : ℚ) / (t : ℚ)) ^ 2) *
          (∏ t ∈ Finset.Icc 1 k, (1 - (N : ℚ) / (t : ℚ))) := by ring
    _ = ((N : ℚ) / (k : ℚ)) ^ 2 *
          (∏ t ∈ Finset.Ico 1 k, (1 + (N : ℚ) / (t : ℚ)) ^ 2) *
          (∏ t ∈ Finset.Icc 1 k, (1 - (N : ℚ) / (t : ℚ))) := by rw [hsq, one_mul]

-- ============================================================
-- Step 9: Multiple harmonic sum congruences and Part 1 (a p ≡ 2 mod p^5)
-- ============================================================

private def h1 (k : ℕ) : ℚ := ∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹
private def h2 (k : ℕ) : ℚ := ∑ j ∈ Finset.Ico 1 k, ((j : ℚ)⁻¹) ^ 2

private lemma h1_succ (k : ℕ) (hk : 1 ≤ k) : h1 (k + 1) = h1 k + (k : ℚ)⁻¹ := by
  simp only [h1]
  exact Finset.sum_Ico_succ_top hk (fun j => (j : ℚ)⁻¹)

private lemma h2_succ (k : ℕ) (hk : 1 ≤ k) : h2 (k + 1) = h2 k + ((k : ℚ)⁻¹) ^ 2 := by
  simp only [h2]
  exact Finset.sum_Ico_succ_top hk (fun j => ((j : ℚ)⁻¹) ^ 2)

private lemma h1_pdiv_zero {p k : ℕ} (hp : p.Prime) (hk : k ≤ p) : PDiv p 0 (h1 k) := by
  apply PDiv.sum hp
  intro j hj
  rw [Finset.mem_Ico] at hj
  exact PDiv.inv_nat_coprime (coprime_of_not_dvd hp fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)

private lemma h2_pdiv_zero {p k : ℕ} (hp : p.Prime) (hk : k ≤ p) : PDiv p 0 (h2 k) := by
  apply PDiv.sum hp
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hc : Nat.Coprime j p := coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  simpa using (PDiv.inv_nat_coprime hc).pow 2

private lemma M22_pdiv {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2) := by
  have hp5 : 5 ≤ p := by omega
  have hrew : (∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2) =
      ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 2 * (∑ j ∈ Finset.Ico 1 k, ((j : ℚ)⁻¹) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ => by simp only [h2, inv_pow, div_eq_mul_inv, mul_comm]
  rw [hrew]
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, two_mul_sum_Ico_triangular (fun j => ((j : ℚ)⁻¹) ^ 2) p]
  have hH2 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 2) := by
    rw [← USet_one_eq_Ico hp]; exact sum_USet_inv_sq hp hp5 le_rfl
  have hH4 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, (((k : ℚ)⁻¹) ^ 2) ^ 2) := by
    have : (∑ k ∈ Finset.Ico 1 p, (((k : ℚ)⁻¹) ^ 2) ^ 2) =
        ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4 :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [this, ← USet_one_eq_Ico hp]
    exact sum_inv_pow4_mod_p hp hp7
  exact ((hH2.pow 2).mono (by omega)).sub hp hH4

private lemma sum_Icc_alt_choose_tail (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ k ∈ Finset.Icc j n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) =
      (-1 : ℚ) ^ (j - 1) * ((n - 1).choose (j - 1) : ℚ) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases hjn' : j = n + 1
    · subst hjn'
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.add_sub_cancel]
    · have hle : j ≤ n := by omega
      have hsplit : ∑ k ∈ Finset.Icc j (n + 1), (-1 : ℚ) ^ (k - 1) * ((n + 1).choose k : ℚ) =
          (∑ k ∈ Finset.Icc j n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ)) +
          ∑ k ∈ Finset.Icc j (n + 1), (-1 : ℚ) ^ (k - 1) * (n.choose (k - 1) : ℚ) := by
        rw [Finset.sum_Icc_succ_top (by omega : j ≤ n + 1)]
        have hpas : ∀ k ∈ Finset.Icc j n,
            (-1 : ℚ) ^ (k - 1) * ((n + 1).choose k : ℚ) =
              (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) +
              (-1 : ℚ) ^ (k - 1) * (n.choose (k - 1) : ℚ) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1]
          rw [Nat.choose_succ_succ, Nat.cast_add, show (k - 1).succ = k by omega, ← hk1]
          ring
        rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib, Finset.sum_Icc_succ_top (by omega : j ≤ n + 1)]
        simp only [Nat.choose_self, Nat.add_sub_cancel]
        ring
      rw [hsplit, ih j hj1 hle]
      have hshift : ∑ k ∈ Finset.Icc j (n + 1), (-1 : ℚ) ^ (k - 1) * (n.choose (k - 1) : ℚ) =
          (-1 : ℚ) ^ (j - 1) * (n.choose (j - 1) : ℚ) -
          ∑ k ∈ Finset.Icc j n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) := by
        have hfirst : Finset.Icc j (n + 1) = insert j (Finset.Icc (j + 1) (n + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hfirst, Finset.sum_insert (by simp)]
        have hbij : ∑ k ∈ Finset.Icc (j + 1) (n + 1), (-1 : ℚ) ^ (k - 1) * (n.choose (k - 1) : ℚ) =
            -∑ k ∈ Finset.Icc j n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun k _ => k - 1)
            (fun k hk => Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
            (fun a ha b hb hab => by rw [Finset.mem_Icc] at ha hb; omega)
            (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega), by omega⟩)
            (fun k hk => ?_)
          rw [Finset.mem_Icc] at hk
          have hsub : k - 1 = (k - 1 - 1) + 1 := by omega
          conv_lhs => arg 1; rw [hsub, pow_succ]
          ring
        rw [hbij]; ring
      rw [hshift, ih j hj1 hle]
      simp only [Nat.add_sub_cancel]
      ring

private lemma binom_sum_h1 (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * h1 (k + 1) = (n : ℚ)⁻¹ := by
  have hswap : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * h1 (k + 1) =
      ∑ j ∈ Finset.Icc 1 n, (j : ℚ)⁻¹ *
        ∑ k ∈ Finset.Icc j n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) := by
    have h1eq : ∀ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * h1 (k + 1) =
        ∑ j ∈ Finset.Icc 1 n, if j ≤ k then (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * (j : ℚ)⁻¹ else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      simp only [h1, Finset.mul_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [Finset.sum_congr rfl h1eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => by ring
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hswap]
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      (j : ℚ)⁻¹ * (∑ k ∈ Finset.Icc j n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ)) =
        (n : ℚ)⁻¹ * ((-1 : ℚ) ^ (j - 1) * (n.choose j : ℚ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [sum_Icc_alt_choose_tail n j hj.1 hj.2]
    have hrec : j * n.choose j = n * (n - 1).choose (j - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
      rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hj.1] at h
      linarith
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrecQ : (j : ℚ) * (n.choose j : ℚ) = (n : ℚ) * ((n - 1).choose (j - 1) : ℚ) := by
      exact_mod_cast hrec
    field_simp [hj0, hn0]
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have halt : ∑ j ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (j - 1) * (n.choose j : ℚ) = 1 := by
    have h0 := add_pow (-1 : ℚ) 1 n
    simp only [neg_add_cancel, zero_pow (by omega : n ≠ 0), one_pow, mul_one] at h0
    rw [Finset.sum_range_succ'] at h0
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
    have hbij : ∑ j ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (j - 1) * (n.choose j : ℚ) =
        -∑ k ∈ Finset.range n, (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => j - 1)
        (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun a ha b hb hab => by rw [Finset.mem_Icc] at ha hb; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by omega⟩)
        (fun j hj => ?_)
      rw [Finset.mem_Icc] at hj
      rw [Nat.sub_add_cancel hj.1]
      have hpow : (-1 : ℚ) ^ j = (-1 : ℚ) ^ (j - 1) * (-1 : ℚ) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        exact pow_succ (-1 : ℚ) (j - 1)
      rw [hpow]
      ring
    rw [hbij]; linarith
  rw [halt, mul_one]

private lemma binom_alt_step (f g : ℕ → ℚ)
    (hstep : ∀ m, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) * f k = g m) :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * (f k / (k : ℚ)) =
      ∑ m ∈ Finset.Icc 1 n, g m / (m : ℚ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [← ih]
    have hdiff : (∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℚ) ^ (k - 1) * ((n + 1).choose k : ℚ) * (f k / (k : ℚ))) -
        (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * (f k / (k : ℚ))) =
        g (n + 1) / ((n + 1 : ℕ) : ℚ) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hsub : (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * ((n + 1).choose k : ℚ) * (f k / (k : ℚ))) +
          (-1 : ℚ) ^ n * ((n + 1).choose (n + 1) : ℚ) * (f (n + 1) / ((n + 1 : ℕ) : ℚ)) -
          (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * (f k / (k : ℚ))) =
          ∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℚ) ^ (k - 1) * (n.choose (k - 1) : ℚ) * (f k / (k : ℚ)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        simp only [Nat.choose_self, Nat.add_sub_cancel]
        have hcomb : (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * ((n + 1).choose k : ℚ) * (f k / (k : ℚ))) -
            (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * (f k / (k : ℚ))) =
            ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose (k - 1) : ℚ) * (f k / (k : ℚ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, Nat.choose_succ_succ, Nat.cast_add, show (k - 1).succ = k by omega, ← hk1]
          ring
        linarith
      simp only [Nat.add_sub_cancel]
      rw [hsub, ← hstep (n + 1) (by omega), Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hrec : k * (n + 1).choose k = (n + 1) * n.choose (k - 1) := by
        have h := Nat.add_one_mul_choose_eq n (k - 1)
        rw [Nat.sub_add_cancel hk.1] at h
        linarith
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn10 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrecQ : (k : ℚ) * ((n + 1).choose k : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.choose (k - 1) : ℚ) := by
        exact_mod_cast hrec
      field_simp [hk0, hn10]
      linear_combination -(f k) * hrecQ
    linarith

private lemma choose_p_sub_one_alt_pdiv {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    PDiv p 1 ((-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) + 1) := by
  rw [choose_sub_one_eq_prod p k hkp]
  have hflip : (-1 : ℚ) ^ (k - 1) * ∏ t ∈ Finset.Icc 1 k, (((p : ℚ) - (t : ℚ)) / (t : ℚ)) =
      -(∏ t ∈ Finset.Icc 1 k, (1 + (-(p : ℤ) : ℚ) / (t : ℚ))) := by
    have hterm : ∀ t ∈ Finset.Icc 1 k,
        ((p : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 + (-(p : ℤ) : ℚ) / (t : ℚ)) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [ht0]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    have hpow : (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ k = -1 := by
      rw [← pow_add, show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc (-1 : ℚ) ^ (k - 1) * ((-1 : ℚ) ^ k * ∏ t ∈ Finset.Icc 1 k, (1 + (-(p : ℤ) : ℚ) / (t : ℚ)))
        = ((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ k) * ∏ t ∈ Finset.Icc 1 k, (1 + (-(p : ℤ) : ℚ) / (t : ℚ)) := by ring
      _ = -(∏ t ∈ Finset.Icc 1 k, (1 + (-(p : ℤ) : ℚ) / (t : ℚ))) := by rw [hpow]; ring
  rw [hflip]
  have hprod := prod_one_add_sub_one (p := p) (k := 1) hp (Finset.Icc 1 k)
    (fun t => (-(p : ℤ) : ℚ) / (t : ℚ)) fun t ht => by
      rw [Finset.mem_Icc] at ht
      have hct : Nat.Coprime t p := coprime_of_not_dvd hp fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      have hnum : PDiv p 1 ((-(p : ℤ) : ℚ)) := by
        simpa using (PDiv.p p).neg
      exact hnum.div_nat_coprime hct
  have hneg := hprod.neg
  simpa [sub_eq_add_neg, add_comm] using hneg

private lemma M211_pdiv {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, (m : ℚ)⁻¹ * h2 m) := by
  have hp5 : 5 ≤ p := by omega
  have hstep1 := binom_alt_step (fun k => h1 (k + 1)) (fun m => (m : ℚ)⁻¹) (fun m hm => binom_sum_h1 m hm)
  have hstep2 := binom_alt_step (fun k => h1 (k + 1) / (k : ℚ))
    (fun m => ∑ j ∈ Finset.Icc 1 m, (j : ℚ)⁻¹ / (j : ℚ))
    (fun m _ => hstep1 m)
  have hstep3 := binom_alt_step (fun k => h1 (k + 1) / (k : ℚ) / (k : ℚ))
    (fun l => ∑ m ∈ Finset.Icc 1 l, (∑ j ∈ Finset.Icc 1 m, (j : ℚ)⁻¹ / (j : ℚ)) / (m : ℚ))
    (fun l _ => hstep2 l) (p - 1)
  have hIcc_eq : Finset.Icc 1 (p - 1) = Finset.Ico 1 p := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc_eq] at hstep3
  -- LHS of hstep3 is congruent to -∑_{k=1}^{p-1} h1(k+1)/k^3 mod p, which is PDiv p 1
  have hLHS : PDiv p 1
      (∑ k ∈ Finset.Ico 1 p, (-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) *
        (h1 (k + 1) / (k : ℚ) / (k : ℚ) / (k : ℚ))) := by
    have hdiff : PDiv p 1
        ((∑ k ∈ Finset.Ico 1 p, (-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) *
          (h1 (k + 1) / (k : ℚ) / (k : ℚ) / (k : ℚ))) +
          ∑ k ∈ Finset.Ico 1 p, h1 (k + 1) / (k : ℚ) ^ 3) := by
      rw [← Finset.sum_add_distrib]
      apply PDiv.sum hp
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hck : Nat.Coprime k p := coprime_of_not_dvd hp fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      have hrew : (-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) *
            (h1 (k + 1) / (k : ℚ) / (k : ℚ) / (k : ℚ)) + h1 (k + 1) / (k : ℚ) ^ 3 =
          ((-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) + 1) * h1 (k + 1) / ((k ^ 3 : ℕ) : ℚ) := by
        push_cast; ring
      rw [hrew]
      exact ((choose_p_sub_one_alt_pdiv hp hk.1 hk.2).mul_zero
        (h1_pdiv_zero hp (by omega))).div_nat_coprime (hck.pow_left 3)
    have hsum_h1 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, h1 (k + 1) / (k : ℚ) ^ 3) := by
      have hsplit : (∑ k ∈ Finset.Ico 1 p, h1 (k + 1) / (k : ℚ) ^ 3) =
          (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) +
          ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [h1_succ k hk.1]; ring
      rw [hsplit]
      have h13 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) := by
        simpa [h1] using sum_H_div_cube hp hp7
      have h4 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 4) := by
        rw [← USet_one_eq_Ico hp]; exact sum_inv_pow4_mod_p hp hp7
      exact h13.add hp h4
    simpa using hdiff.sub hp hsum_h1
  rw [hstep3] at hLHS
  -- Expand RHS of hstep3 into M(2,1,1) + M(3,1) + M(2,2) + H4
  have hRHS_eq : (∑ l ∈ Finset.Ico 1 p,
      (∑ m ∈ Finset.Icc 1 l, (∑ j ∈ Finset.Icc 1 m, (j : ℚ)⁻¹ / (j : ℚ)) / (m : ℚ)) / (l : ℚ)) =
      (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, (m : ℚ)⁻¹ * h2 m) +
      (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3) +
      (∑ l ∈ Finset.Ico 1 p, h2 l / (l : ℚ) ^ 2) +
      (∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    have hinner : ∀ m : ℕ, 1 ≤ m → (∑ j ∈ Finset.Icc 1 m, (j : ℚ)⁻¹ / (j : ℚ)) = h2 m + ((m : ℚ)⁻¹) ^ 2 := by
      intro m hm
      have hI : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hI]
      have heq : (∑ j ∈ Finset.Ico 1 (m + 1), (j : ℚ)⁻¹ / (j : ℚ)) = h2 (m + 1) := by
        simp only [h2]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq, h2_succ m hm]
    have hsplit_m : ∑ m ∈ Finset.Icc 1 l, (∑ j ∈ Finset.Icc 1 m, (j : ℚ)⁻¹ / (j : ℚ)) / (m : ℚ) =
        (∑ m ∈ Finset.Ico 1 l, (h2 m + ((m : ℚ)⁻¹) ^ 2) / (m : ℚ)) +
        (h2 l + ((l : ℚ)⁻¹) ^ 2) / (l : ℚ) := by
      have hI : Finset.Icc 1 l = Finset.Ico 1 (l + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hI, Finset.sum_Ico_succ_top hl.1]
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Ico] at hm; rw [hinner m hm.1]
      · rw [hinner l hl.1]
    rw [hsplit_m]
    have hsplit2 : ∑ m ∈ Finset.Ico 1 l, (h2 m + ((m : ℚ)⁻¹) ^ 2) / (m : ℚ) =
        (∑ m ∈ Finset.Ico 1 l, (m : ℚ)⁻¹ * h2 m) +
        ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit2]; ring
  rw [hRHS_eq] at hLHS
  have hM22 := M22_pdiv hp hp7
  have hH4 : PDiv p 1 (∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4) := by
    rw [← USet_one_eq_Ico hp]; exact sum_inv_pow4_mod_p hp hp7
  have hM31 : PDiv p 1 (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3) := by
    -- M(3, 1) + M(1, 3) = H_1 * H_3 - H_4
    have hstuf : (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3) +
        (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) =
        (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹) * (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 3) -
        ∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4 := by
      have hmul : (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹) * (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 3) =
          ∑ l ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
      have h13eq : (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) =
          ∑ l ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico (l + 1) p, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3 := by
        have hstep : ∀ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3 =
            ∑ l ∈ Finset.Ico 1 p, if l < k then (l : ℚ)⁻¹ * ((k : ℚ)⁻¹) ^ 3 else 0 := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          simp only [h1, Finset.sum_div, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun l _ => by ring
          ext l; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Ico] at hl
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [hmul, h13eq]
      have hsum_split : ∀ l ∈ Finset.Ico 1 p,
          (∑ m ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3) =
          (∑ m ∈ Finset.Ico 1 l, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3) +
          ((l : ℚ)⁻¹) ^ 4 +
          (∑ m ∈ Finset.Ico (l + 1) p, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3) := by
        intro l hl
        rw [Finset.mem_Ico] at hl
        rw [← Finset.sum_Ico_consecutive (f := fun m => (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3) (by omega : 1 ≤ l) (by omega : l ≤ p)]
        rw [Finset.sum_eq_sum_Ico_succ_bot hl.2]
        have : (l : ℚ)⁻¹ * ((l : ℚ)⁻¹) ^ 3 = ((l : ℚ)⁻¹) ^ 4 := by ring
        rw [this]; ring
      rw [Finset.sum_congr rfl hsum_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hfactor : ∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3 =
          ∑ l ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico 1 l, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3 :=
        Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
      rw [hfactor]; ring
    have hH1 := (wolstenholme_H1 hp hp5).mono (by omega : 1 ≤ 2)
    have hH3 := (wolstenholme_H3 hp hp7).mono (by omega : 1 ≤ 2)
    have h13 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) := by
      simpa [h1] using sum_H_div_cube hp hp7
    have hrhs := ((hH1.mul hH3).mono (by omega : 1 ≤ 1 + 1)).sub hp hH4
    have hfin := hrhs.sub hp h13
    have heq : (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹) * (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 3) -
        (∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4) -
        (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) =
        ∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3 := by linarith
    rwa [heq] at hfin
  have hsub := ((hLHS.sub hp hH4).sub hp hM22).sub hp hM31
  have heq : ((∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, (m : ℚ)⁻¹ * h2 m) +
      (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3) +
      (∑ l ∈ Finset.Ico 1 p, h2 l / (l : ℚ) ^ 2) +
      (∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4)) -
      (∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4) -
      (∑ l ∈ Finset.Ico 1 p, h2 l / (l : ℚ) ^ 2) -
      (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3) =
      ∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, (m : ℚ)⁻¹ * h2 m := by ring
  rwa [heq] at hsub

private lemma M112_pdiv {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 1 (∑ k ∈ Finset.Ico 1 p, (h1 k) ^ 2 / (k : ℚ) ^ 2) := by
  have hp5 : 5 ≤ p := by omega
  have hsq : ∀ k, (h1 k) ^ 2 = h2 k + 2 * ∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹ * h1 j := by
    intro k
    have h := two_mul_sum_Ico_triangular (fun j => (j : ℚ)⁻¹) k
    simp only [h1, h2]
    linarith
  have hsplit : (∑ k ∈ Finset.Ico 1 p, (h1 k) ^ 2 / (k : ℚ) ^ 2) =
      (∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2) +
      2 * (∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 2 * ∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹ * h1 j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [hsq k]; ring
  rw [hsplit]
  refine (M22_pdiv hp hp7).add hp ((PDiv.intCast p 2).zero_mul ?_)
  have hrev_eq : ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) ^ 2 * ∑ j ∈ Finset.Ico 1 k, (j : ℚ)⁻¹ * h1 j =
      ∑ l ∈ Finset.Ico 1 p, (((p - l : ℕ) : ℚ)⁻¹) ^ 2 *
        ∑ m ∈ Finset.Ico (l + 1) p, (((p - m : ℕ) : ℚ)⁻¹) *
          ∑ i ∈ Finset.Ico (m + 1) p, (((p - i : ℕ) : ℚ)⁻¹) := by
    refine Finset.sum_bij (fun k _ => p - k)
      (fun k hk => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun l hl => ⟨p - l, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hl; omega),
        by rw [Finset.mem_Ico] at hl; omega⟩)
      (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [Nat.sub_sub_self (by omega)]
    congr 1
    refine Finset.sum_bij (fun j _ => p - j)
      (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun m hm => ⟨p - m, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hm; omega),
        by rw [Finset.mem_Ico] at hm; omega⟩)
      (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    rw [Nat.sub_sub_self (by omega)]
    congr 1
    simp only [h1]
    refine Finset.sum_bij (fun i _ => p - i)
      (fun i hi => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega))
      (fun a ha b hb hab => by rw [Finset.mem_Ico] at ha hb; omega)
      (fun r hr => ⟨p - r, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hr; omega),
        by rw [Finset.mem_Ico] at hr; omega⟩)
      (fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    rw [Nat.sub_sub_self (by omega)]
  have hM211_eq : ∑ i ∈ Finset.Ico 1 p, (i : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 i, (m : ℚ)⁻¹ * h2 m =
      ∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 2 *
        ∑ m ∈ Finset.Ico (l + 1) p, (m : ℚ)⁻¹ * ∑ i ∈ Finset.Ico (m + 1) p, (i : ℚ)⁻¹ := by
    have hstep1 : ∑ i ∈ Finset.Ico 1 p, (i : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 i, (m : ℚ)⁻¹ * h2 m =
        ∑ i ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico 1 p, ∑ l ∈ Finset.Ico 1 p,
          if l < m ∧ m < i then ((l : ℚ)⁻¹) ^ 2 * (m : ℚ)⁻¹ * (i : ℚ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [Finset.mul_sum]
      have hm_eq : ∀ m ∈ Finset.Ico 1 i,
          (i : ℚ)⁻¹ * ((m : ℚ)⁻¹ * h2 m) =
          ∑ l ∈ Finset.Ico 1 p, if l < m ∧ m < i then ((l : ℚ)⁻¹) ^ 2 * (m : ℚ)⁻¹ * (i : ℚ)⁻¹ else 0 := by
        intro m hm
        rw [Finset.mem_Ico] at hm
        simp only [h2, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun l _ => by ring
        ext l; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hm_eq]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Ico 1 i) (s₂ := Finset.Ico 1 p)
        (fun m hm => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hm; omega))
        (fun m hm hnm => by
          rw [Finset.mem_Ico] at hm hnm
          refine Finset.sum_eq_zero fun l _ => ?_
          split_ifs with h
          · omega
          · rfl)]
    have hstep2 : ∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 2 *
          ∑ m ∈ Finset.Ico (l + 1) p, (m : ℚ)⁻¹ * ∑ i ∈ Finset.Ico (m + 1) p, (i : ℚ)⁻¹ =
        ∑ l ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico 1 p, ∑ i ∈ Finset.Ico 1 p,
          if l < m ∧ m < i then ((l : ℚ)⁻¹) ^ 2 * (m : ℚ)⁻¹ * (i : ℚ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      rw [Finset.mul_sum]
      have hm_eq : ∀ m ∈ Finset.Ico (l + 1) p,
          ((l : ℚ)⁻¹) ^ 2 * ((m : ℚ)⁻¹ * ∑ i ∈ Finset.Ico (m + 1) p, (i : ℚ)⁻¹) =
          ∑ i ∈ Finset.Ico 1 p, if l < m ∧ m < i then ((l : ℚ)⁻¹) ^ 2 * (m : ℚ)⁻¹ * (i : ℚ)⁻¹ else 0 := by
        intro m hm
        rw [Finset.mem_Ico] at hm
        simp only [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun i _ => by ring
        ext i; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hm_eq]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Ico (l + 1) p) (s₂ := Finset.Ico 1 p)
        (fun m hm => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hm; omega))
        (fun m hm hnm => by
          rw [Finset.mem_Ico] at hm hnm
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with h
          · omega
          · rfl)]
    rw [hstep1, hstep2]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hdiff : PDiv p 1
      ((∑ l ∈ Finset.Ico 1 p, (((p - l : ℕ) : ℚ)⁻¹) ^ 2 *
          ∑ m ∈ Finset.Ico (l + 1) p, (((p - m : ℕ) : ℚ)⁻¹) *
            ∑ i ∈ Finset.Ico (m + 1) p, (((p - i : ℕ) : ℚ)⁻¹)) -
       (∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 2 *
          ∑ m ∈ Finset.Ico (l + 1) p, (m : ℚ)⁻¹ * ∑ i ∈ Finset.Ico (m + 1) p, (i : ℚ)⁻¹)) := by
    rw [← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro l hl
    rw [Finset.mem_Ico] at hl
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hinv_cong : ∀ x : ℕ, 1 ≤ x → x < p → PDiv p 1 (((p - x : ℕ) : ℚ)⁻¹ + (x : ℚ)⁻¹) := by
      intro x hx1 hxp
      have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpx0 : ((p - x : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hadd : ((p - x : ℕ) : ℚ) + (x : ℚ) = (p : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : x ≤ p)
      have hrew : ((p - x : ℕ) : ℚ)⁻¹ + (x : ℚ)⁻¹ = (p : ℚ) / (((x * (p - x) : ℕ) : ℚ)) := by
        push_cast; field_simp [hx0, hpx0]; linarith
      rw [hrew]
      have hcx : Nat.Coprime x p := coprime_of_not_dvd hp fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      have hcpx : Nat.Coprime (p - x) p := coprime_of_not_dvd hp fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      exact (PDiv.p p).div_nat_coprime (hcx.mul_left hcpx)
    have hinv0 : ∀ x : ℕ, 1 ≤ x → x < p → PDiv p 0 ((x : ℚ)⁻¹) := fun x hx1 hxp =>
      PDiv.inv_nat_coprime (coprime_of_not_dvd hp fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
    have h1c := hinv_cong l hl.1 hl.2
    have h2c := hinv_cong m (by omega) hm.2
    have h3c := hinv_cong i (by omega) hi.2
    have hl0 := hinv0 l hl.1 hl.2
    have hpl0 := hinv0 (p - l) (by omega) (by omega)
    have hm0 := hinv0 m (by omega) hm.2
    have hpm0 := hinv0 (p - m) (by omega) (by omega)
    have hi0 := hinv0 i (by omega) hi.2
    have hpi0 := hinv0 (p - i) (by omega) (by omega)
    have hsq_l : PDiv p 1 ((((p - l : ℕ) : ℚ)⁻¹) ^ 2 - ((l : ℚ)⁻¹) ^ 2) := by
      have : (((p - l : ℕ) : ℚ)⁻¹) ^ 2 - ((l : ℚ)⁻¹) ^ 2 =
          (((p - l : ℕ) : ℚ)⁻¹ + (l : ℚ)⁻¹) * (((p - l : ℕ) : ℚ)⁻¹ - (l : ℚ)⁻¹) := by ring
      rw [this]; exact h1c.mul_zero (hpl0.sub hp hl0)
    have hmi : PDiv p 1 (((p - m : ℕ) : ℚ)⁻¹ * ((p - i : ℕ) : ℚ)⁻¹ - (m : ℚ)⁻¹ * (i : ℚ)⁻¹) := by
      have : ((p - m : ℕ) : ℚ)⁻¹ * ((p - i : ℕ) : ℚ)⁻¹ - (m : ℚ)⁻¹ * (i : ℚ)⁻¹ =
          (((p - m : ℕ) : ℚ)⁻¹ + (m : ℚ)⁻¹) * ((p - i : ℕ) : ℚ)⁻¹ -
          (m : ℚ)⁻¹ * (((p - i : ℕ) : ℚ)⁻¹ + (i : ℚ)⁻¹) := by ring
      rw [this]; exact (h2c.mul_zero hpi0).sub hp (hm0.zero_mul h3c)
    have hrew : (((p - l : ℕ) : ℚ)⁻¹) ^ 2 * (((p - m : ℕ) : ℚ)⁻¹ * ((p - i : ℕ) : ℚ)⁻¹) -
        ((l : ℚ)⁻¹) ^ 2 * ((m : ℚ)⁻¹ * (i : ℚ)⁻¹) =
        ((((p - l : ℕ) : ℚ)⁻¹) ^ 2 - ((l : ℚ)⁻¹) ^ 2) * (((p - m : ℕ) : ℚ)⁻¹ * ((p - i : ℕ) : ℚ)⁻¹) +
        ((l : ℚ)⁻¹) ^ 2 * (((p - m : ℕ) : ℚ)⁻¹ * ((p - i : ℕ) : ℚ)⁻¹ - (m : ℚ)⁻¹ * (i : ℚ)⁻¹) := by ring
    rw [hrew]
    exact (hsq_l.mul_zero (hpm0.mul_zero hpi0)).add hp ((hl0.pow 2).zero_mul hmi)
  rw [hrev_eq]
  have hM211 := M211_pdiv hp hp7
  rw [hM211_eq] at hM211
  simpa using hdiff.add hp hM211

private lemma H4_USet_pdiv_all {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p (e - 1) (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
  by_cases he1 : e = 1
  · subst he1; simp only [Nat.sub_self]
    apply PDiv.sum hp; intro t ht
    simpa using (PDiv.inv_nat_coprime (coprime_of_not_dvd hp (mem_USet.mp ht).2)).pow 4
  · have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
    let S := USet p 1 e
    let D : ℕ := ∏ s ∈ S, s ^ 4
    have hcop_s : ∀ s ∈ S, Nat.Coprime s p := fun s hs => coprime_of_not_dvd hp (mem_USet.mp hs).2
    have hcop_D : Nat.Coprime D p := Nat.Coprime.prod_left fun s hs => (hcop_s s hs).pow_left 4
    have hD_pos : ∀ s ∈ S, s ^ 4 ∣ D := fun s hs => Finset.dvd_prod_of_mem _ hs
    let A : ℕ := ∑ s ∈ S, D / s ^ 4
    have hsum_eq : (∑ s ∈ S, ((s : ℚ)⁻¹) ^ 4) = (A : ℚ) / (D : ℚ) := by
      have hD0 : (D : ℚ) ≠ 0 := by
        intro h0; have : D = 0 := by exact_mod_cast h0
        rw [this] at hcop_D; exact hp.ne_one (by simpa using hcop_D)
      rw [eq_div_iff hD0, Finset.sum_mul]
      simp only [A, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
      have hmulq : ((D / s ^ 4 : ℕ) : ℚ) * (s : ℚ) ^ 4 = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hD_pos s hs)
      rw [inv_pow, ← hmulq]; field_simp [hs0]
    rw [hsum_eq]
    have hcop1p : Nat.Coprime (1 + p) (p ^ e) := by
      apply Nat.Coprime.pow_right
      apply coprime_of_not_dvd hp
      intro hd
      have : p ∣ 1 := (Nat.dvd_add_left dvd_rfl).mp hd
      exact hp.not_dvd_one this
    let u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime (1 + p) hcop1p
    set Z : ZMod (p ^ e) := ∑ v : (ZMod (p ^ e))ˣ, (((v⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 4)
    have hshift : ((u : ZMod (p ^ e)) ^ 4) * Z = Z := by
      simp only [Z, Finset.mul_sum]
      refine Finset.sum_bij (fun v _ => u⁻¹ * v) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => mul_left_cancel h)
        (fun v _ => ⟨u * v, Finset.mem_univ _, by group⟩) ?_
      intro v _
      rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
    have hA_z : (A : ZMod (p ^ e)) = (D : ZMod (p ^ e)) * Z := by
      rw [Finset.mul_sum]; simp only [A, Nat.cast_sum]
      refine Finset.sum_bij (fun s hs => ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb hab
        have hval : (a : ZMod (p ^ e)) = (b : ZMod (p ^ e)) := by
          have := congrArg Units.val hab; simpa [ZMod.coe_unitOfCoprime] using this
        have ha_lt : a < p ^ e := by simpa [S, USet] using (mem_USet.mp ha).1
        have hb_lt : b < p ^ e := by simpa [S, USet] using (mem_USet.mp hb).1
        have hmod := (ZMod.natCast_eq_natCast_iff' a b (p ^ e)).mp hval
        rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
      · intro v _
        let s : ℕ := (v : ZMod (p ^ e)).val
        have hs_lt : s < p ^ e := ZMod.val_lt _
        have hs_cast : (s : ZMod (p ^ e)) = (v : ZMod (p ^ e)) := ZMod.natCast_zmod_val _
        have hs_cop : Nat.Coprime s (p ^ e) := by
          have h1 : IsUnit (s : ZMod (p ^ e)) := by rw [hs_cast]; exact v.isUnit
          rwa [ZMod.isUnit_iff_coprime] at h1
        have hs_nd : ¬ p ∣ s := by
          intro hd
          have h1 : p ∣ Nat.gcd s (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
          rw [hs_cop.gcd_eq_one] at h1; exact hp.not_dvd_one h1
        refine ⟨s, mem_USet.mpr ⟨by simpa using hs_lt, hs_nd⟩, ?_⟩
        ext; simp [ZMod.coe_unitOfCoprime, hs_cast]
      · intro s hs
        set v : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)
        have hv_val : (v : ZMod (p ^ e)) = (s : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime _ _
        have hmul_z : ((D / s ^ 4 : ℕ) : ZMod (p ^ e)) * (v : ZMod (p ^ e)) ^ 4 = (D : ZMod (p ^ e)) := by
          rw [hv_val]
          have hcast : (((D / s ^ 4) * s ^ 4 : ℕ) : ZMod (p ^ e)) = (D : ZMod (p ^ e)) := by
            rw [Nat.div_mul_cancel (hD_pos s hs)]
          simpa [Nat.cast_mul, Nat.cast_pow] using hcast
        calc ((D / s ^ 4 : ℕ) : ZMod (p ^ e))
            = ((D / s ^ 4 : ℕ) : ZMod (p ^ e)) * ((v : ZMod (p ^ e)) ^ 4 *
                ((v⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 4) := by
                rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
          _ = (((D / s ^ 4 : ℕ) : ZMod (p ^ e)) * (v : ZMod (p ^ e)) ^ 4) *
                ((v⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 4 := by ring
          _ = (D : ZMod (p ^ e)) * ((v⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 4 := by rw [hmul_z]
    have hmul0 : (((1 + p) ^ 4 - 1 : ℕ) : ZMod (p ^ e)) * (A : ZMod (p ^ e)) = 0 := by
      rw [hA_z]
      have hu4 : (((1 + p) ^ 4 - 1 : ℕ) : ZMod (p ^ e)) = (u : ZMod (p ^ e)) ^ 4 - 1 := by
        have hu_val : (u : ZMod (p ^ e)) = ((1 + p : ℕ) : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime _ _
        rw [hu_val, Nat.cast_sub (Nat.one_le_pow 4 (1 + p) (by omega)), Nat.cast_pow, Nat.cast_one]
      rw [hu4]
      calc ((u : ZMod (p ^ e)) ^ 4 - 1) * ((D : ZMod (p ^ e)) * Z)
          = (D : ZMod (p ^ e)) * (((u : ZMod (p ^ e)) ^ 4) * Z - Z) := by ring
        _ = 0 := by rw [hshift, sub_self, mul_zero]
    have hdvd_pe : p ^ e ∣ ((1 + p) ^ 4 - 1) * A := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]; exact hmul0
    have hfac : (1 + p) ^ 4 - 1 = p * (4 + 6 * p + 4 * p ^ 2 + p ^ 3) := by
      have : (1 + p) ^ 4 = 1 + p * (4 + 6 * p + 4 * p ^ 2 + p ^ 3) := by ring
      omega
    rw [hfac, show p ^ e = p * p ^ (e - 1) by rw [← pow_succ', Nat.sub_add_cancel he], mul_assoc] at hdvd_pe
    have hdvd1 : p ^ (e - 1) ∣ (4 + 6 * p + 4 * p ^ 2 + p ^ 3) * A :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd_pe
    have hcop4 : Nat.Coprime (p ^ (e - 1)) (4 + 6 * p + 4 * p ^ 2 + p ^ 3) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hd
      have h4 : p ∣ 4 := by
        have : 4 + 6 * p + 4 * p ^ 2 + p ^ 3 = 4 + p * (6 + 4 * p + p ^ 2) := by ring
        rw [this] at hd
        exact (Nat.dvd_add_left (dvd_mul_right p _)).mp hd
      have := Nat.le_of_dvd (by norm_num) h4; omega
    exact (PDiv.natCast_pow_dvd (hcop4.dvd_of_dvd_mul_left hdvd1)).div_nat_coprime hcop_D

private lemma H4_USet_pdiv_ge7 {p e : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (he : 1 ≤ e) :
    PDiv p e (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
  have hp5 : 5 ≤ p := by omega
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  apply sum_USet_inv_pow_zmod hp he
  have hcop2 : Nat.Coprime 2 (p ^ e) := (coprime_two_of_ge_five hp hp5).pow_right e
  have hcop15 : Nat.Coprime 15 (p ^ e) := by
    apply Nat.Coprime.pow_right
    exact coprime_of_not_dvd hp fun hd => by
      have h35 : p ∣ 3 ∨ p ∣ 5 := hp.dvd_mul.mp (by simpa using hd)
      rcases h35 with h3 | h5
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
  let u2 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 2 hcop2
  let u15 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 15 hcop15
  set Z : ZMod (p ^ e) := ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 4)
  have hshift : ((u2 : ZMod (p ^ e)) ^ 4) * Z = Z := by
    simp only [Z, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u2⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => mul_left_cancel h)
      (fun u _ => ⟨u2 * u, Finset.mem_univ _, by group⟩) ?_
    intro u _; rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have h15Z : (u15 : ZMod (p ^ e)) * Z = 0 := by
    have hu2 : (u2 : ZMod (p ^ e)) = (2 : ZMod (p ^ e)) := by simp [u2]
    have hu15 : (u15 : ZMod (p ^ e)) = (15 : ZMod (p ^ e)) := by simp [u15]
    rw [hu2] at hshift; rw [hu15]
    have : ((2 : ZMod (p ^ e)) ^ 4 - 1) * Z = 0 := by linear_combination hshift
    norm_num at this; exact this
  have := congrArg (fun x => ((u15⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * x) h15Z
  simpa [← mul_assoc, ← Units.val_mul] using this

private lemma H1_add_half_S2_pdiv {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    (7 ≤ p → PDiv p (4 * e) (2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e)) ∧
    (2 ≤ e → PDiv p (4 * e - 1) (2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e)) := by
  have hUSet : USet p (p ^ (e - 1)) 1 = USet p 1 e := by
    simp only [USet, one_mul]
    rw [pow_one, ← pow_succ, Nat.sub_add_cancel he]
  have hE1 : E1 p (p ^ (e - 1)) = ∑ t ∈ USet p 1 e, (t : ℚ)⁻¹ := by simp only [E1, hUSet]
  have hpair : (∑ t ∈ USet p 1 e, (t : ℚ)⁻¹) = ∑ t ∈ USet p 1 e, ((p ^ e - t : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun t _ => p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_USet, one_mul] at ht ⊢
      have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht)); omega, fun hsub => ht.2 ?_⟩
      exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
    · intro a ha b hb hab; rw [mem_USet, one_mul] at ha hb; omega
    · intro t ht; rw [mem_USet, one_mul] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht))
      have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
      refine ⟨p ^ e - t, mem_USet.mpr ⟨by rw [one_mul]; omega, fun hsub => ht.2 ?_⟩, by omega⟩
      exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
    · intro t ht; rw [mem_USet, one_mul] at ht; rw [Nat.sub_sub_self (by omega)]
  have h2E : 2 * E1 p (p ^ (e - 1)) = (p : ℚ) ^ e *
      ∑ t ∈ USet p 1 e, ((t : ℚ) * ((p ^ e - t : ℕ) : ℚ))⁻¹ := by
    rw [hE1, two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm := mem_USet.mp ht; rw [one_mul] at htm
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p ^ e - t : ℕ) : ℚ) + (t : ℚ) = (p : ℚ) ^ e := by
      exact_mod_cast Nat.sub_add_cancel (by omega : t ≤ p ^ e)
    field_simp [ht0, hsub0]; linarith
  have hexact : PDiv p (4 * e)
      (2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e +
        (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) +
        (p : ℚ) ^ (3 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
    rw [h2E, S2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro t ht
    have htm := mem_USet.mp ht; rw [one_mul] at htm
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hcsub : Nat.Coprime (p ^ e - t) p := coprime_of_not_dvd hp fun hsub =>
      htm.2 ((Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd))
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p ^ e - t : ℕ) : ℚ) = (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ p ^ e); simpa [Nat.cast_pow] using this
    have hrew : (p : ℚ) ^ e * ((t : ℚ) * ((p ^ e - t : ℕ) : ℚ))⁻¹ +
        (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 2 +
        (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 3 +
        (p : ℚ) ^ (3 * e) * ((t : ℚ)⁻¹) ^ 4 =
        (p : ℚ) ^ (4 * e) / (((t ^ 4 * (p ^ e - t) : ℕ) : ℚ)) := by
      push_cast; field_simp [ht0, hsub0]; rw [hsub_cast]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (3 * e) = ((p : ℚ) ^ e) ^ 3 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (4 * e) = ((p : ℚ) ^ e) ^ 4 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    exact (PDiv.pow_p p (4 * e)).div_nat_coprime ((hct.pow_left 4).mul_left hcsub)
  have hH3_rel : PDiv p (2 * e) (2 * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) +
      3 * (p : ℚ) ^ e * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
    have hpair3 : (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) =
        ∑ t ∈ USet p 1 e, (((p ^ e - t : ℕ) : ℚ)⁻¹) ^ 3 := by
      refine Finset.sum_bij (fun t _ => p ^ e - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [mem_USet, one_mul] at ht ⊢
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        refine ⟨by have := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht)); omega, fun hsub => ht.2 ?_⟩
        exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
      · intro a ha b hb hab; rw [mem_USet, one_mul] at ha hb; omega
      · intro t ht; rw [mem_USet, one_mul] at ht
        have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht))
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        refine ⟨p ^ e - t, mem_USet.mpr ⟨by rw [one_mul]; omega, fun hsub => ht.2 ?_⟩, by omega⟩
        exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
      · intro t ht; rw [mem_USet, one_mul] at ht; rw [Nat.sub_sub_self (by omega)]
    have hrew0 : 2 * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) =
        (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) + ∑ t ∈ USet p 1 e, (((p ^ e - t : ℕ) : ℚ)⁻¹) ^ 3 := by
      rw [two_mul, ← hpair3]
    rw [hrew0, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro t ht
    have htm := mem_USet.mp ht; rw [one_mul] at htm
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hcsub : Nat.Coprime (p ^ e - t) p := coprime_of_not_dvd hp fun hsub =>
      htm.2 ((Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd))
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p ^ e - t : ℕ) : ℚ) = (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ p ^ e); simpa [Nat.cast_pow] using this
    have hrew : ((t : ℚ)⁻¹) ^ 3 + (((p ^ e - t : ℕ) : ℚ)⁻¹) ^ 3 +
        3 * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 4 =
        (p : ℚ) ^ (2 * e) * (3 * (p : ℚ) ^ (2 * e) - 8 * (p : ℚ) ^ e * (t : ℚ) + 6 * (t : ℚ) ^ 2) /
          (((t ^ 4 * (p ^ e - t) ^ 3 : ℕ) : ℚ)) := by
      push_cast; field_simp [ht0, hsub0]; rw [hsub_cast]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 (3 * (p : ℚ) ^ (2 * e) - 8 * (p : ℚ) ^ e * (t : ℚ) + 6 * (t : ℚ) ^ 2) :=
      PDiv.of_int_eq (3 * (p : ℤ) ^ (2 * e) - 8 * (p : ℤ) ^ e * (t : ℤ) + 6 * (t : ℤ) ^ 2)
        (by push_cast; ring)
    exact ((PDiv.pow_p p (2 * e)).mul_zero hpoly).div_nat_coprime
      ((hct.pow_left 4).mul_left (hcsub.pow_left 3))
  constructor
  · intro hp7
    have h4 := H4_USet_pdiv_ge7 hp hp7 he
    have h3 : PDiv p (2 * e) (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) := by
      have h34 : PDiv p (2 * e) (3 * (p : ℚ) ^ e * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
        have h1 : PDiv p e (3 * (p : ℚ) ^ e) := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p e)
        simpa [two_mul] using h1.mul h4
      have h2H3 : PDiv p (2 * e) (2 * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) := by
        simpa using hH3_rel.sub hp h34
      exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
        (by simpa using h2H3)
    have ht3 : PDiv p (4 * e) ((p : ℚ) ^ (2 * e) * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) := by
      have := (PDiv.pow_p p (2 * e)).mul h3
      rwa [show 2 * e + 2 * e = 4 * e by omega] at this
    have ht4 : PDiv p (4 * e) ((p : ℚ) ^ (3 * e) * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
      have := (PDiv.pow_p p (3 * e)).mul h4
      rwa [show 3 * e + e = 4 * e by omega] at this
    have hsub := (hexact.sub hp ht4).sub hp ht3
    have heq : 2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e +
        (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) +
        (p : ℚ) ^ (3 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) -
        (p : ℚ) ^ (3 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) -
        (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) =
        2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e := by ring
    rwa [heq] at hsub
  · intro he2
    have h4 := H4_USet_pdiv_all hp hp5 he
    have h3 : PDiv p (2 * e - 1) (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) := by
      have h34 : PDiv p (2 * e - 1) (3 * (p : ℚ) ^ e * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
        have h1 : PDiv p e (3 * (p : ℚ) ^ e) := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p e)
        have hm := h1.mul h4
        rwa [show e + (e - 1) = 2 * e - 1 by omega] at hm
      have h2H3 : PDiv p (2 * e - 1) (2 * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) := by
        simpa using (hH3_rel.mono (by omega : 2 * e - 1 ≤ 2 * e)).sub hp h34
      exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
        (by simpa using h2H3)
    have ht3 : PDiv p (4 * e - 1) ((p : ℚ) ^ (2 * e) * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) := by
      have := (PDiv.pow_p p (2 * e)).mul h3
      rwa [show 2 * e + (2 * e - 1) = 4 * e - 1 by omega] at this
    have ht4 : PDiv p (4 * e - 1) ((p : ℚ) ^ (3 * e) * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
      have := (PDiv.pow_p p (3 * e)).mul h4
      rwa [show 3 * e + (e - 1) = 4 * e - 1 by omega] at this
    have hsub := ((hexact.mono (by omega : 4 * e - 1 ≤ 4 * e)).sub hp ht4).sub hp ht3
    have heq : 2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e +
        (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) +
        (p : ℚ) ^ (3 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) -
        (p : ℚ) ^ (3 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) -
        (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) =
        2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e := by ring
    rwa [heq] at hsub

private lemma prod_one_add_USet_pdiv {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    let P : ℚ := ∏ t ∈ USet p 1 e, (1 + (p : ℚ) ^ e / (t : ℚ))
    (7 ≤ p → PDiv p (5 * e) (P - 1 + (p : ℚ) ^ (2 * e) * S2 p e)) ∧
    (2 ≤ e → PDiv p (5 * e - 1) (P - 1 + (p : ℚ) ^ (2 * e) * S2 p e)) := by
  intro P
  have hUSet : USet p (p ^ (e - 1)) 1 = USet p 1 e := by
    simp only [USet, one_mul]
    rw [pow_one, ← pow_succ, Nat.sub_add_cancel he]
  have hP_pair : P = ∏ t ∈ USet p 1 e, (1 + (p : ℚ) ^ e / ((p ^ e - t : ℕ) : ℚ)) := by
    simp only [P]
    refine Finset.prod_bij (fun t _ => p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_USet, one_mul] at ht ⊢
      have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht)); omega, fun hsub => ht.2 ?_⟩
      exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
    · intro a ha b hb hab; rw [mem_USet, one_mul] at ha hb; omega
    · intro t ht; rw [mem_USet, one_mul] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht))
      have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
      refine ⟨p ^ e - t, mem_USet.mpr ⟨by rw [one_mul]; omega, fun hsub => ht.2 ?_⟩, by omega⟩
      exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
    · intro t ht; rw [mem_USet, one_mul] at ht; rw [Nat.sub_sub_self (by omega)]
  have hP_sq : P ^ 2 = ∏ t ∈ USet p 1 e, (1 + 2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) := by
    rw [sq]
    conv_lhs => arg 2; rw [hP_pair]
    simp only [P]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht => ?_
    have htm := mem_USet.mp ht; rw [one_mul] at htm
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p ^ e - t : ℕ) : ℚ) = (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ p ^ e); simpa [Nat.cast_pow] using this
    push_cast; field_simp [ht0, hsub0]; rw [hsub_cast]
    rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
    ring
  have hf_pdiv : ∀ t ∈ USet p 1 e, PDiv p (2 * e) (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) := by
    intro t ht
    have htm := mem_USet.mp ht; rw [one_mul] at htm
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hcsub : Nat.Coprime (p ^ e - t) p := coprime_of_not_dvd hp fun hsub =>
      htm.2 ((Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd))
    exact ((PDiv.intCast p 2).zero_mul (PDiv.pow_p p (2 * e))).div_nat_coprime (hct.mul_left hcsub)
  have hquad := prod_one_add_sub_quad hp (by omega) (USet p 1 e)
    (fun t => 2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) hf_pdiv
  rw [← hP_sq] at hquad
  have hsum_lin : ∑ t ∈ USet p 1 e, 2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ)) =
      4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) := by
    have hE1 : E1 p (p ^ (e - 1)) = ∑ t ∈ USet p 1 e, (t : ℚ)⁻¹ := by simp only [E1, hUSet]
    have hpair : (∑ t ∈ USet p 1 e, (t : ℚ)⁻¹) = ∑ t ∈ USet p 1 e, ((p ^ e - t : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun t _ => p ^ e - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [mem_USet, one_mul] at ht ⊢
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        refine ⟨by have := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht)); omega, fun hsub => ht.2 ?_⟩
        exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
      · intro a ha b hb hab; rw [mem_USet, one_mul] at ha hb; omega
      · intro t ht; rw [mem_USet, one_mul] at ht
        have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht))
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        refine ⟨p ^ e - t, mem_USet.mpr ⟨by rw [one_mul]; omega, fun hsub => ht.2 ?_⟩, by omega⟩
        exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
      · intro t ht; rw [mem_USet, one_mul] at ht; rw [Nat.sub_sub_self (by omega)]
    rw [hE1, show (4 : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p 1 e, (t : ℚ)⁻¹) =
        2 * (p : ℚ) ^ e * ((∑ t ∈ USet p 1 e, (t : ℚ)⁻¹) + ∑ t ∈ USet p 1 e, (t : ℚ)⁻¹) by ring]
    conv_rhs => arg 2; arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm := mem_USet.mp ht; rw [one_mul] at htm
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((p ^ e - t : ℕ) : ℚ) + (t : ℚ) = (p : ℚ) ^ e := by
      exact_mod_cast Nat.sub_add_cancel (by omega : t ≤ p ^ e)
    push_cast; field_simp [ht0, hsub0]
    rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm], ← hadd]
    ring
  have hP_sub1 : PDiv p 1 (P - 1) := by
    have h := prod_one_add_sub_one (p := p) (k := e) hp (USet p 1 e)
      (fun t => (p : ℚ) ^ e / (t : ℚ)) fun t ht =>
        (PDiv.pow_p p e).div_nat_coprime (coprime_of_not_dvd hp (mem_USet.mp ht).2)
    exact h.mono he
  have hS2_e : PDiv p e (S2 p e) := sum_USet_inv_sq hp hp5 he
  have hu_unit : PDiv p 1 ((P + 1 - (p : ℚ) ^ (2 * e) * S2 p e) - 2) := by
    have hrew : (P + 1 - (p : ℚ) ^ (2 * e) * S2 p e) - 2 = (P - 1) - (p : ℚ) ^ (2 * e) * S2 p e := by ring
    rw [hrew]
    exact hP_sub1.sub hp (((PDiv.pow_p p (2 * e)).mul hS2_e).mono (by omega))
  have hsq1 : PDiv p (6 * e) ((∑ t ∈ USet p 1 e, 2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) := by
    rw [hsum_lin]
    have hE1_p : PDiv p (2 * e) (E1 p (p ^ (e - 1))) := by
      have h := E1_pdiv_bound (p := p) (m := 1) (v := e - 1) hp hp5
      simpa [Nat.sub_add_cancel he, show 2 * (e - 1) + 2 = 2 * e by omega] using h
    have hlin : PDiv p (3 * e) (4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1))) := by
      have h1 : PDiv p e (4 * (p : ℚ) ^ e) := (PDiv.intCast p 4).zero_mul (PDiv.pow_p p e)
      have hm := h1.mul hE1_p
      rwa [show e + 2 * e = 3 * e by omega] at hm
    simpa [show 2 * (3 * e) = 6 * e by omega] using hlin.pow 2
  have hsq2_diff : PDiv p (5 * e)
      ((∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) -
       4 * (p : ℚ) ^ (4 * e) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro t ht
    have htm := mem_USet.mp ht; rw [one_mul] at htm
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hcsub : Nat.Coprime (p ^ e - t) p := coprime_of_not_dvd hp fun hsub =>
      htm.2 ((Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd))
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p ^ e - t : ℕ) : ℚ) = (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ p ^ e); simpa [Nat.cast_pow] using this
    have hrew : (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2 -
        4 * (p : ℚ) ^ (4 * e) * ((t : ℚ)⁻¹) ^ 4 =
        (p : ℚ) ^ (5 * e) * (4 * (2 * (t : ℚ) - (p : ℚ) ^ e)) /
          (((t ^ 4 * (p ^ e - t) ^ 2 : ℕ) : ℚ)) := by
      push_cast; field_simp [ht0, hsub0]; rw [hsub_cast]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (4 * e) = ((p : ℚ) ^ e) ^ 4 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (5 * e) = ((p : ℚ) ^ e) ^ 5 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 (4 * (2 * (t : ℚ) - (p : ℚ) ^ e)) :=
      PDiv.of_int_eq (4 * (2 * (t : ℤ) - (p : ℤ) ^ e)) (by push_cast; ring)
    exact ((PDiv.pow_p p (5 * e)).mul_zero hpoly).div_nat_coprime
      ((hct.pow_left 4).mul_left (hcsub.pow_left 2))
  have hS2_sq : PDiv p (6 * e) (((p : ℚ) ^ (2 * e) * S2 p e) ^ 2) := by
    have h1 : PDiv p (3 * e) ((p : ℚ) ^ (2 * e) * S2 p e) := by
      have hm := (PDiv.pow_p p (2 * e)).mul hS2_e
      rwa [show 2 * e + e = 3 * e by omega] at hm
    simpa [show 2 * (3 * e) = 6 * e by omega] using h1.pow 2
  have hH1_both := H1_add_half_S2_pdiv hp hp5 he
  -- Helper: from PDiv p K (P^2 - 1 + 2*p^(2e)*S2 p e) with K <= 6*e, deduce PDiv p K (P - 1 + p^(2e)*S2 p e)
  have hfrom_sq : ∀ K : ℕ, K ≤ 6 * e →
      PDiv p K (P ^ 2 - 1 + 2 * (p : ℚ) ^ (2 * e) * S2 p e) →
      PDiv p K (P - 1 + (p : ℚ) ^ (2 * e) * S2 p e) := by
    intro K hK hsqK
    apply PDiv.cancel_unit hp hu_unit hp5
    have hrew : (P - 1 + (p : ℚ) ^ (2 * e) * S2 p e) * (P + 1 - (p : ℚ) ^ (2 * e) * S2 p e) =
        (P ^ 2 - 1 + 2 * (p : ℚ) ^ (2 * e) * S2 p e) - ((p : ℚ) ^ (2 * e) * S2 p e) ^ 2 := by ring
    rw [hrew]
    exact hsqK.sub hp (hS2_sq.mono hK)
  constructor
  · intro hp7
    apply hfrom_sq (5 * e) (by omega)
    have hH4 : PDiv p (5 * e) (4 * (p : ℚ) ^ (4 * e) * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
      have h1 : PDiv p (4 * e) (4 * (p : ℚ) ^ (4 * e)) := (PDiv.intCast p 4).zero_mul (PDiv.pow_p p (4 * e))
      have hm := h1.mul (H4_USet_pdiv_ge7 hp hp7 he)
      rwa [show 4 * e + e = 5 * e by omega] at hm
    have hsq2 : PDiv p (5 * e) (∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) := by
      simpa using hsq2_diff.add hp hH4
    have hqterm : PDiv p (5 * e)
        (((∑ t ∈ USet p 1 e, 2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2 -
          ∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) / 2) :=
      ((hsq1.mono (by omega)).sub hp hsq2).div_nat_coprime (coprime_two_of_ge_five hp hp5)
    have hlin_rel : PDiv p (5 * e) (4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) + 2 * (p : ℚ) ^ (2 * e) * S2 p e) := by
      have h1 : PDiv p e (2 * (p : ℚ) ^ e) := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p e)
      have hm := h1.mul (hH1_both.1 hp7)
      have heq : 2 * (p : ℚ) ^ e * (2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e) =
          4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) + 2 * (p : ℚ) ^ (2 * e) * S2 p e := by
        rw [show (p : ℚ) ^ (2 * e) = (p : ℚ) ^ e * (p : ℚ) ^ e by rw [← pow_add, two_mul]]; ring
      rw [heq, show e + 4 * e = 5 * e by omega] at hm
      exact hm
    have hstep := ((hquad.mono (by omega : 5 * e ≤ 3 * (2 * e))).add hp hqterm).add hp hlin_rel
    rw [hsum_lin] at hstep
    have heq : P ^ 2 - 1 - 4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) -
        ((4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1))) ^ 2 -
          ∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) / 2 +
        ((4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1))) ^ 2 -
          ∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) / 2 +
        (4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) + 2 * (p : ℚ) ^ (2 * e) * S2 p e) =
        P ^ 2 - 1 + 2 * (p : ℚ) ^ (2 * e) * S2 p e := by ring
    rwa [heq] at hstep
  · intro he2
    apply hfrom_sq (5 * e - 1) (by omega)
    have hH4 : PDiv p (5 * e - 1) (4 * (p : ℚ) ^ (4 * e) * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
      have h1 : PDiv p (4 * e) (4 * (p : ℚ) ^ (4 * e)) := (PDiv.intCast p 4).zero_mul (PDiv.pow_p p (4 * e))
      have hm := h1.mul (H4_USet_pdiv_all hp hp5 he)
      rwa [show 4 * e + (e - 1) = 5 * e - 1 by omega] at hm
    have hsq2 : PDiv p (5 * e - 1) (∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) := by
      simpa using (hsq2_diff.mono (by omega : 5 * e - 1 ≤ 5 * e)).add hp hH4
    have hqterm : PDiv p (5 * e - 1)
        (((∑ t ∈ USet p 1 e, 2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2 -
          ∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) / 2) :=
      ((hsq1.mono (by omega)).sub hp hsq2).div_nat_coprime (coprime_two_of_ge_five hp hp5)
    have hlin_rel : PDiv p (5 * e - 1) (4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) + 2 * (p : ℚ) ^ (2 * e) * S2 p e) := by
      have h1 : PDiv p e (2 * (p : ℚ) ^ e) := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p e)
      have hm := h1.mul (hH1_both.2 he2)
      have heq : 2 * (p : ℚ) ^ e * (2 * E1 p (p ^ (e - 1)) + (p : ℚ) ^ e * S2 p e) =
          4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) + 2 * (p : ℚ) ^ (2 * e) * S2 p e := by
        rw [show (p : ℚ) ^ (2 * e) = (p : ℚ) ^ e * (p : ℚ) ^ e by rw [← pow_add, two_mul]]; ring
      rw [heq, show e + (4 * e - 1) = 5 * e - 1 by omega] at hm
      exact hm
    have hstep := ((hquad.mono (by omega : 5 * e - 1 ≤ 3 * (2 * e))).add hp hqterm).add hp hlin_rel
    rw [hsum_lin] at hstep
    have heq : P ^ 2 - 1 - 4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) -
        ((4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1))) ^ 2 -
          ∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) / 2 +
        ((4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1))) ^ 2 -
          ∑ t ∈ USet p 1 e, (2 * (p : ℚ) ^ (2 * e) / (((t * (p ^ e - t) : ℕ) : ℚ))) ^ 2) / 2 +
        (4 * (p : ℚ) ^ e * E1 p (p ^ (e - 1)) + 2 * (p : ℚ) ^ (2 * e) * S2 p e) =
        P ^ 2 - 1 + 2 * (p : ℚ) ^ (2 * e) * S2 p e := by ring
    rwa [heq] at hstep

private lemma part1_ge7 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∃ z : ℤ, a p - 2 = (p : ℚ) ^ 5 * z := by
  have hp5 : 5 ≤ p := by omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases exists_int_a p with ⟨ap, hap⟩
  suffices h : PDiv p 5 (2 * (a p - 2)) by
    have h1 : PDiv p 5 (a p - 2) := PDiv.of_mul_nat_coprime (d := 2) (by norm_num)
      (coprime_two_of_ge_five hp hp5) (by simpa using h)
    have h2 : PDiv p 5 (((ap - 2 : ℤ) : ℚ)) := by
      simpa [hap] using h1
    rcases PDiv.int_dvd_of_pdiv hp h2 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hap]
    have hzQ : ((ap - 2 : ℤ) : ℚ) = (p : ℚ) ^ 5 * (z : ℚ) := by exact_mod_cast hz
    simpa using hzQ
  have hsym := two_mul_a_eq_symm hodd
  have hrew : 2 * (a p - 2) =
      (((2 * p).choose p : ℚ) - 2 + 2 * (p : ℚ) ^ 2 * S2 p 1) +
      ((∑ k ∈ Finset.Ico 1 p, (Fk p k + Fk_neg p k)) - 2 * (p : ℚ) ^ 2 * S2 p 1) := by
    linarith
  rw [hrew]
  apply PDiv.add hp
  · -- Central binomial part
    have hcent : ((2 * p).choose p : ℚ) = 2 * ∏ t ∈ USet p 1 1, (1 + (p : ℚ) ^ 1 / (t : ℚ)) := by
      have h := choose_p_mul_eq_choose_mul_prod p 2 1 hp (by omega)
      have h21 : (2 : ℕ).choose 1 = 2 := by decide
      have hmul : p * 2 = 2 * p := mul_comm p 2
      have hmul1 : p * 1 = p := mul_one p
      rw [hmul, hmul1, h21] at h
      simpa [pow_one] using h
    rw [hcent]
    have hP := (prod_one_add_USet_pdiv (p := p) (e := 1) hp hp5 le_rfl).1 hp7
    have h2P := (PDiv.intCast p 2).zero_mul hP
    push_cast at h2P
    have heq : 2 * ((∏ t ∈ USet p 1 1, (1 + (p : ℚ) ^ 1 / (t : ℚ))) - 1 + (p : ℚ) ^ (2 * 1) * S2 p 1) =
        2 * (∏ t ∈ USet p 1 1, (1 + (p : ℚ) ^ 1 / (t : ℚ))) - 2 + 2 * (p : ℚ) ^ 2 * S2 p 1 := by ring
    rw [heq] at h2P
    simpa [pow_one] using h2P
  · -- Sum over k ∈ Ico 1 p of Fk p k + Fk_neg p k
    have hS2_eq : 2 * (p : ℚ) ^ 2 * S2 p 1 = ∑ k ∈ Finset.Ico 1 p, 2 * (p : ℚ) ^ 2 / (k : ℚ) ^ 2 := by
      rw [S2, USet_one_eq_Ico hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hmain_sum : PDiv p 5 ((p : ℚ) ^ 4 *
        ((∑ k ∈ Finset.Ico 1 p, (h1 k) ^ 2 / (k : ℚ) ^ 2) -
         3 * (∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2) -
         2 * (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3))) := by
      have hA := M112_pdiv hp hp7
      have hB := (PDiv.intCast p 3).zero_mul (M22_pdiv hp hp7)
      have hC : PDiv p 1 (2 * ∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) :=
        (PDiv.intCast p 2).zero_mul (by simpa [h1] using sum_H_div_cube hp hp7)
      have hm := (PDiv.pow_p p 4).mul ((hA.sub hp hB).sub hp hC)
      rwa [show 4 + 1 = 5 by omega] at hm
    suffices hterm_err : PDiv p 5
        (((∑ k ∈ Finset.Ico 1 p, (Fk p k + Fk_neg p k)) - 2 * (p : ℚ) ^ 2 * S2 p 1) -
          (p : ℚ) ^ 4 *
            ((∑ k ∈ Finset.Ico 1 p, (h1 k) ^ 2 / (k : ℚ) ^ 2) -
             3 * (∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2) -
             2 * (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3))) by
      simpa using hterm_err.add hp hmain_sum
    rw [hS2_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hck : Nat.Coprime k p := coprime_of_not_dvd hp fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hIcc : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hkn : k ∉ Finset.Ico 1 k := by simp
    have hFp : Fk p k = ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (1 + (p : ℚ) / (k : ℚ)) *
        ∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3)) := by
      rw [Fk_eq_prod hk.1 hk.2, hIcc, Finset.prod_insert hkn, div_pow]
      have hmul_prod : (∏ t ∈ Finset.Ico 1 k, (1 - (p : ℚ) / (t : ℚ)) ^ 2) *
          (∏ t ∈ Finset.Ico 1 k, (1 + (p : ℚ) / (t : ℚ))) =
          ∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => by ring
      calc ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (∏ t ∈ Finset.Ico 1 k, (1 - (p : ℚ) / (t : ℚ)) ^ 2) *
            ((1 + (p : ℚ) / (k : ℚ)) * ∏ t ∈ Finset.Ico 1 k, (1 + (p : ℚ) / (t : ℚ)))
          = ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (1 + (p : ℚ) / (k : ℚ)) *
            ((∏ t ∈ Finset.Ico 1 k, (1 - (p : ℚ) / (t : ℚ)) ^ 2) *
              (∏ t ∈ Finset.Ico 1 k, (1 + (p : ℚ) / (t : ℚ)))) := by ring
        _ = _ := by rw [hmul_prod]
    have hFm : Fk_neg p k = ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (1 - (p : ℚ) / (k : ℚ)) *
        ∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3)) := by
      rw [Fk_neg_eq_prod hk.1 hk.2, hIcc, Finset.prod_insert hkn, div_pow]
      have hmul_prod : (∏ t ∈ Finset.Ico 1 k, (1 + (p : ℚ) / (t : ℚ)) ^ 2) *
          (∏ t ∈ Finset.Ico 1 k, (1 - (p : ℚ) / (t : ℚ))) =
          ∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => by ring
      calc ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (∏ t ∈ Finset.Ico 1 k, (1 + (p : ℚ) / (t : ℚ)) ^ 2) *
            ((1 - (p : ℚ) / (k : ℚ)) * ∏ t ∈ Finset.Ico 1 k, (1 - (p : ℚ) / (t : ℚ)))
          = ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (1 - (p : ℚ) / (k : ℚ)) *
            ((∏ t ∈ Finset.Ico 1 k, (1 + (p : ℚ) / (t : ℚ)) ^ 2) *
              (∏ t ∈ Finset.Ico 1 k, (1 - (p : ℚ) / (t : ℚ)))) := by ring
        _ = _ := by rw [hmul_prod]
    -- Expand both products to O(p^3)
    have hct : ∀ t ∈ Finset.Ico 1 k, Nat.Coprime t p := fun t ht => by
      rw [Finset.mem_Ico] at ht
      exact coprime_of_not_dvd hp fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have hfp : ∀ t ∈ Finset.Ico 1 k,
        PDiv p 1 (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3) := by
      intro t ht
      have hc := hct t ht
      have h1t : PDiv p 1 (-(p : ℚ) / (t : ℚ)) := (PDiv.p p).neg.div_nat_coprime hc
      have h2t : PDiv p 1 ((p : ℚ) ^ 2 / (t : ℚ) ^ 2) := by
        have := ((PDiv.pow_p p 2).div_nat_coprime (hc.pow_left 2)).mono (by omega : 1 ≤ 2)
        simpa using this
      have h3t : PDiv p 1 ((p : ℚ) ^ 3 / (t : ℚ) ^ 3) := by
        have := ((PDiv.pow_p p 3).div_nat_coprime (hc.pow_left 3)).mono (by omega : 1 ≤ 3)
        simpa using this
      exact (h1t.sub hp h2t).add hp h3t
    have hfm : ∀ t ∈ Finset.Ico 1 k,
        PDiv p 1 ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3) := by
      intro t ht
      have hc := hct t ht
      have h1t : PDiv p 1 ((p : ℚ) / (t : ℚ)) := (PDiv.p p).div_nat_coprime hc
      have h2t : PDiv p 1 ((p : ℚ) ^ 2 / (t : ℚ) ^ 2) := by
        have := ((PDiv.pow_p p 2).div_nat_coprime (hc.pow_left 2)).mono (by omega : 1 ≤ 2)
        simpa using this
      have h3t : PDiv p 1 ((p : ℚ) ^ 3 / (t : ℚ) ^ 3) := by
        have := ((PDiv.pow_p p 3).div_nat_coprime (hc.pow_left 3)).mono (by omega : 1 ≤ 3)
        simpa using this
      exact (h1t.sub hp h2t).sub hp h3t
    have hqp := prod_one_add_sub_quad hp (by omega) (Finset.Ico 1 k) _ hfp
    have hqm := prod_one_add_sub_quad hp (by omega) (Finset.Ico 1 k) _ hfm
    -- Simplify the linear + quadratic approximations mod p^3
    have hPp_approx : PDiv p 3
        ((∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
         (1 - (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2)) := by
      -- Compare the quadratic polynomial in hqp with 1 - p*h1 + p^2*(h1^2 - 3*h2)/2
      set Sp1 := ∑ t ∈ Finset.Ico 1 k, (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3)
      set Sp2 := ∑ t ∈ Finset.Ico 1 k, (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3) ^ 2
      have hSp1_err : PDiv p 3 (Sp1 - (-(p : ℚ) * h1 k - (p : ℚ) ^ 2 * h2 k)) := by
        simp only [Sp1, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro t ht
        have hrew : (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3) -
            (-(p : ℚ) * (t : ℚ)⁻¹ - (p : ℚ) ^ 2 * ((t : ℚ)⁻¹) ^ 2) =
            (p : ℚ) ^ 3 / ((t ^ 3 : ℕ) : ℚ) := by push_cast; ring
        rw [hrew]
        exact (PDiv.pow_p p 3).div_nat_coprime ((hct t ht).pow_left 3)
      have hSp1_1 : PDiv p 1 Sp1 := PDiv.sum hp _ _ hfp
      have hSp1_p2 : PDiv p 2 (Sp1 + (p : ℚ) * h1 k) := by
        have hrew : Sp1 + (p : ℚ) * h1 k = (Sp1 - (-(p : ℚ) * h1 k - (p : ℚ) ^ 2 * h2 k)) - (p : ℚ) ^ 2 * h2 k := by ring
        rw [hrew]
        exact (hSp1_err.mono (by omega)).sub hp ((PDiv.pow_p p 2).mul_zero (h2_pdiv_zero hp (by omega)))
      have hSp1_sq : PDiv p 3 (Sp1 ^ 2 - (p : ℚ) ^ 2 * (h1 k) ^ 2) := by
        have hrew : Sp1 ^ 2 - (p : ℚ) ^ 2 * (h1 k) ^ 2 = (Sp1 + (p : ℚ) * h1 k) * (Sp1 - (p : ℚ) * h1 k) := by ring
        rw [hrew]
        have h1m : PDiv p 1 (Sp1 - (p : ℚ) * h1 k) :=
          hSp1_1.sub hp ((PDiv.p p).mul_zero (h1_pdiv_zero hp (by omega)))
        simpa using hSp1_p2.mul h1m
      have hSp2_err : PDiv p 3 (Sp2 - (p : ℚ) ^ 2 * h2 k) := by
        simp only [Sp2, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro t ht
        have hc := hct t ht
        have hrew : (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3) ^ 2 -
            (p : ℚ) ^ 2 * ((t : ℚ)⁻¹) ^ 2 =
            (p : ℚ) ^ 3 * (2 * (t : ℚ) ^ 3 - (p : ℚ) * (t : ℚ) ^ 2 - 2 * (p : ℚ) ^ 2 * (t : ℚ) + (p : ℚ) ^ 3) /
              (((t ^ 6 : ℕ) : ℚ)) := by
          have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Ico] at ht; omega)
          push_cast; field_simp [ht0]; ring
        rw [hrew]
        have hpoly : PDiv p 0 (2 * (t : ℚ) ^ 3 - (p : ℚ) * (t : ℚ) ^ 2 - 2 * (p : ℚ) ^ 2 * (t : ℚ) + (p : ℚ) ^ 3) :=
          PDiv.of_int_eq (2 * (t : ℤ) ^ 3 - (p : ℤ) * (t : ℤ) ^ 2 - 2 * (p : ℤ) ^ 2 * (t : ℤ) + (p : ℤ) ^ 3)
            (by push_cast; ring)
        exact ((PDiv.pow_p p 3).mul_zero hpoly).div_nat_coprime (hc.pow_left 6)
      have hdiff : PDiv p 3 ((1 + Sp1 + (Sp1 ^ 2 - Sp2) / 2) -
          (1 - (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2)) := by
        have hrew : (1 + Sp1 + (Sp1 ^ 2 - Sp2) / 2) -
            (1 - (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2) =
            (Sp1 - (-(p : ℚ) * h1 k - (p : ℚ) ^ 2 * h2 k)) +
            ((Sp1 ^ 2 - (p : ℚ) ^ 2 * (h1 k) ^ 2) - (Sp2 - (p : ℚ) ^ 2 * h2 k)) / 2 := by ring
        rw [hrew]
        exact hSp1_err.add hp ((hSp1_sq.sub hp hSp2_err).div_nat_coprime (coprime_two_of_ge_five hp hp5))
      have hqp' : PDiv p 3 ((∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) - (1 + Sp1 + (Sp1 ^ 2 - Sp2) / 2)) := by
        have hrew : (∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) - 1 - Sp1 - (Sp1 ^ 2 - Sp2) / 2 =
            (∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) - (1 + Sp1 + (Sp1 ^ 2 - Sp2) / 2) := by ring
        rw [← hrew]; simpa [Sp1, Sp2] using hqp
      have hcomb := hqp'.add hp hdiff
      have heq : (∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
          (1 + Sp1 + (Sp1 ^ 2 - Sp2) / 2) +
          ((1 + Sp1 + (Sp1 ^ 2 - Sp2) / 2) - (1 - (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2)) =
          (∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
          (1 - (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2) := by ring
      rwa [heq] at hcomb
    have hPm_approx : PDiv p 3
        ((∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
         (1 + (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2)) := by
      set Sm1 := ∑ t ∈ Finset.Ico 1 k, ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3)
      set Sm2 := ∑ t ∈ Finset.Ico 1 k, ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3) ^ 2
      have hSm1_err : PDiv p 3 (Sm1 - ((p : ℚ) * h1 k - (p : ℚ) ^ 2 * h2 k)) := by
        simp only [Sm1, h1, h2, Finset.mul_sum]
        have hrew : (∑ t ∈ Finset.Ico 1 k, ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3)) -
            ((∑ t ∈ Finset.Ico 1 k, (p : ℚ) * (t : ℚ)⁻¹) - ∑ t ∈ Finset.Ico 1 k, (p : ℚ) ^ 2 * ((t : ℚ)⁻¹) ^ 2) =
            -(∑ t ∈ Finset.Ico 1 k, (p : ℚ) ^ 3 / ((t ^ 3 : ℕ) : ℚ)) := by
          rw [← Finset.sum_neg_distrib]
          have : (∑ t ∈ Finset.Ico 1 k, ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3)) -
              ((∑ t ∈ Finset.Ico 1 k, (p : ℚ) * (t : ℚ)⁻¹) - ∑ t ∈ Finset.Ico 1 k, (p : ℚ) ^ 2 * ((t : ℚ)⁻¹) ^ 2) =
              ∑ t ∈ Finset.Ico 1 k, (((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3) -
                ((p : ℚ) * (t : ℚ)⁻¹ - (p : ℚ) ^ 2 * ((t : ℚ)⁻¹) ^ 2)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          rw [this]
          refine Finset.sum_congr rfl fun t _ => by push_cast; ring
        rw [hrew]
        exact (PDiv.sum hp _ _ fun t ht => (PDiv.pow_p p 3).div_nat_coprime ((hct t ht).pow_left 3)).neg
      have hSm1_1 : PDiv p 1 Sm1 := PDiv.sum hp _ _ hfm
      have hSm1_p2 : PDiv p 2 (Sm1 - (p : ℚ) * h1 k) := by
        have hrew : Sm1 - (p : ℚ) * h1 k = (Sm1 - ((p : ℚ) * h1 k - (p : ℚ) ^ 2 * h2 k)) - (p : ℚ) ^ 2 * h2 k := by ring
        rw [hrew]
        exact (hSm1_err.mono (by omega)).sub hp ((PDiv.pow_p p 2).mul_zero (h2_pdiv_zero hp (by omega)))
      have hSm1_sq : PDiv p 3 (Sm1 ^ 2 - (p : ℚ) ^ 2 * (h1 k) ^ 2) := by
        have hrew : Sm1 ^ 2 - (p : ℚ) ^ 2 * (h1 k) ^ 2 = (Sm1 - (p : ℚ) * h1 k) * (Sm1 + (p : ℚ) * h1 k) := by ring
        rw [hrew]
        have h1p : PDiv p 1 (Sm1 + (p : ℚ) * h1 k) :=
          hSm1_1.add hp ((PDiv.p p).mul_zero (h1_pdiv_zero hp (by omega)))
        simpa using hSm1_p2.mul h1p
      have hSm2_err : PDiv p 3 (Sm2 - (p : ℚ) ^ 2 * h2 k) := by
        simp only [Sm2, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro t ht
        have hc := hct t ht
        have hrew : ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3) ^ 2 -
            (p : ℚ) ^ 2 * ((t : ℚ)⁻¹) ^ 2 =
            (p : ℚ) ^ 3 * (-2 * (t : ℚ) ^ 3 - (p : ℚ) * (t : ℚ) ^ 2 + 2 * (p : ℚ) ^ 2 * (t : ℚ) + (p : ℚ) ^ 3) /
              (((t ^ 6 : ℕ) : ℚ)) := by
          have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Ico] at ht; omega)
          push_cast; field_simp [ht0]; ring
        rw [hrew]
        have hpoly : PDiv p 0 (-2 * (t : ℚ) ^ 3 - (p : ℚ) * (t : ℚ) ^ 2 + 2 * (p : ℚ) ^ 2 * (t : ℚ) + (p : ℚ) ^ 3) :=
          PDiv.of_int_eq (-2 * (t : ℤ) ^ 3 - (p : ℤ) * (t : ℤ) ^ 2 + 2 * (p : ℤ) ^ 2 * (t : ℤ) + (p : ℤ) ^ 3)
            (by push_cast; ring)
        exact ((PDiv.pow_p p 3).mul_zero hpoly).div_nat_coprime (hc.pow_left 6)
      have hdiff : PDiv p 3 ((1 + Sm1 + (Sm1 ^ 2 - Sm2) / 2) -
          (1 + (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2)) := by
        have hrew : (1 + Sm1 + (Sm1 ^ 2 - Sm2) / 2) -
            (1 + (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2) =
            (Sm1 - ((p : ℚ) * h1 k - (p : ℚ) ^ 2 * h2 k)) +
            ((Sm1 ^ 2 - (p : ℚ) ^ 2 * (h1 k) ^ 2) - (Sm2 - (p : ℚ) ^ 2 * h2 k)) / 2 := by ring
        rw [hrew]
        exact hSm1_err.add hp ((hSm1_sq.sub hp hSm2_err).div_nat_coprime (coprime_two_of_ge_five hp hp5))
      have hqm' : PDiv p 3 ((∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) - (1 + Sm1 + (Sm1 ^ 2 - Sm2) / 2)) := by
        have hrew : (∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) - 1 - Sm1 - (Sm1 ^ 2 - Sm2) / 2 =
            (∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) - (1 + Sm1 + (Sm1 ^ 2 - Sm2) / 2) := by ring
        rw [← hrew]; simpa [Sm1, Sm2] using hqm
      have hcomb := hqm'.add hp hdiff
      have heq : (∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
          (1 + Sm1 + (Sm1 ^ 2 - Sm2) / 2) +
          ((1 + Sm1 + (Sm1 ^ 2 - Sm2) / 2) - (1 + (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2)) =
          (∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
          (1 + (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2) := by ring
      rwa [heq] at hcomb
    rw [hFp, hFm]
    set Ep := (∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
        (1 - (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2)
    set Em := (∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
        (1 + (p : ℚ) * h1 k + (p : ℚ) ^ 2 * ((h1 k) ^ 2 - 3 * h2 k) / 2)
    have hrew_k : ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (1 + (p : ℚ) / (k : ℚ)) *
          (∏ t ∈ Finset.Ico 1 k, (1 + (-(p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 + (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) +
        ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (1 - (p : ℚ) / (k : ℚ)) *
          (∏ t ∈ Finset.Ico 1 k, (1 + ((p : ℚ) / (t : ℚ) - (p : ℚ) ^ 2 / (t : ℚ) ^ 2 - (p : ℚ) ^ 3 / (t : ℚ) ^ 3))) -
        2 * (p : ℚ) ^ 2 / (k : ℚ) ^ 2 -
        (p : ℚ) ^ 4 * ((h1 k) ^ 2 / (k : ℚ) ^ 2 - 3 * (h2 k / (k : ℚ) ^ 2) - 2 * (h1 k / (k : ℚ) ^ 3)) =
        ((p : ℚ) ^ 2 / ((k ^ 2 : ℕ) : ℚ)) * ((1 + (p : ℚ) / (k : ℚ)) * Ep + (1 - (p : ℚ) / (k : ℚ)) * Em) := by
      simp only [Ep, Em]; push_cast; field_simp [hk0]; ring
    rw [hrew_k]
    have hfac1 : PDiv p 2 ((p : ℚ) ^ 2 / ((k ^ 2 : ℕ) : ℚ)) :=
      (PDiv.pow_p p 2).div_nat_coprime (hck.pow_left 2)
    have h1pk : PDiv p 0 (1 + (p : ℚ) / (k : ℚ)) :=
      (PDiv.intCast p 1).add hp (((PDiv.p p).div_nat_coprime hck).mono (by omega))
    have h1mk : PDiv p 0 (1 - (p : ℚ) / (k : ℚ)) :=
      (PDiv.intCast p 1).sub hp (((PDiv.p p).div_nat_coprime hck).mono (by omega))
    have hfac2 : PDiv p 3 ((1 + (p : ℚ) / (k : ℚ)) * Ep + (1 - (p : ℚ) / (k : ℚ)) * Em) :=
      (h1pk.zero_mul hPp_approx).add hp (h1mk.zero_mul hPm_approx)
    simpa [show 2 + 3 = 5 by omega] using hfac1.mul hfac2

private lemma part1_main (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ z : ℤ, a p - 2 = (p : ℚ) ^ 5 * z := by
  by_cases hp7 : 7 ≤ p
  · exact part1_ge7 hp hp7
  · have hp_eq : p = 5 := by
      have : p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl
      · rfl
      · exfalso; exact absurd hp (by decide)
    subst hp_eq
    refine ⟨2, ?_⟩
    norm_num [a, apery, Finset.sum_range_succ, Nat.choose]

-- ============================================================
-- Step 10: Exact congruence 2 * p * M(1, 2) ≡ 3 * S2(p, 1) (mod p^3)
-- ============================================================

private def M12 (p : ℕ) : ℚ := ∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 2

private lemma M12_cong_p_sq {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    PDiv p 3 (2 * (p : ℚ) * M12 p - 3 * S2 p 1) := by
  have hp5 : 5 ≤ p := by omega
  -- Step 1: 2 * M12 p = ∑_{a=1}^{p-1} ∑_{d=1}^{p-1-a} 1/(a * d * (a + d))
  have h2M12 : 2 * M12 p = ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
      ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ))⁻¹ := by
    have hsplit : M12 p =
        (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ))⁻¹) - M12 p := by
      -- On 1 <= a < b <= p-1, 1/(a*b^2) = 1/(a*(b-a)*b) - 1/((b-a)*b^2), and reindex d = b - a!
      have hM_swap : M12 p = ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) * (b : ℚ) ^ 2)⁻¹ := by
        simp only [M12, h1, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      have hM_rev : M12 p = ∑ b ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 b, ((d : ℚ) * (b : ℚ) ^ 2)⁻¹ := hM_swap
      have hsum_tri : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ))⁻¹) =
          ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ))⁻¹ := by
        have hL : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ))⁻¹) =
            ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ))⁻¹ := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_Ico] at ha
          refine Finset.sum_bij (fun d _ => a + d)
            (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
            (fun x _ y _ hxy => by omega)
            (fun b hb => ⟨b - a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hb; omega), by rw [Finset.mem_Ico] at hb; omega⟩)
            (fun d hd => by simp)
        rw [hL]
        have hstep1 : (∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ))⁻¹) =
            ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 p,
              if a < b then ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ))⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_Ico] at ha
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext b; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_Ico] at hb
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [hsum_tri]
      have h2 : M12 p + M12 p = ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b,
          ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ))⁻¹ := by
        have hrev_b : ∑ b ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 b, ((d : ℚ) * (b : ℚ) ^ 2)⁻¹ =
            ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, (((b - a : ℕ) : ℚ) * (b : ℚ) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_bij (fun d _ => b - d)
            (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
            (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
            (fun a ha => ⟨b - a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega), by rw [Finset.mem_Ico] at ha; omega⟩)
            (fun d hd => by rw [Finset.mem_Ico] at hd; rw [Nat.sub_sub_self (by omega)])
        conv_lhs => arg 1; rw [hM_swap]
        conv_lhs => arg 2; rw [hM_rev, hrev_b]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_Ico] at hb ha
        have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hba0 : ((b - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hadd : (a : ℚ) + ((b - a : ℕ) : ℚ) = (b : ℚ) := by
          exact_mod_cast Nat.add_sub_cancel' (by omega : a ≤ b)
        field_simp [ha0, hb0, hba0]; linarith
      linarith
    linarith
  -- Step 2: 2 * M12 p + ∑_{a+d<p} 1/(a*d*(p-a-d)) has PDiv p 2!
  set T3 : ℚ := ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
      ((a : ℚ) * (d : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹
  have h2M12_T3 : PDiv p 2 (2 * M12 p + T3) := by
    rw [h2M12]; simp only [T3]
    have hcomb : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ))⁻¹) +
        (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) =
        (p : ℚ) * ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
          ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Ico] at ha hd
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have had0 : ((a + d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpad0 : ((p - a - d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : ((a + d : ℕ) : ℚ) + ((p - a - d : ℕ) : ℚ) = (p : ℚ) := by
        exact_mod_cast (by omega : a + d + (p - a - d) = p)
      field_simp [ha0, hd0, had0, hpad0]; linarith
    rw [hcomb]
    suffices h1 : PDiv p 1 (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
        ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) by
      simpa using (PDiv.p p).mul h1
    -- Compare with -∑_{a+d<p} 1/(a*d*(a+d)^2) = -2*M(1,3) which has PDiv p 1!
    have hM13_eq : 2 * (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) =
        ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
          ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) ^ 2)⁻¹ := by
      have hsum_tri : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
            ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) ^ 2)⁻¹) =
          ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ) ^ 2)⁻¹ := by
        have hL : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) ^ 2)⁻¹) =
            ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_Ico] at ha
          refine Finset.sum_bij (fun d _ => a + d)
            (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
            (fun x _ y _ hxy => by omega)
            (fun b hb => ⟨b - a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hb; omega), by rw [Finset.mem_Ico] at hb; omega⟩)
            (fun d hd => by simp)
        rw [hL]
        have hstep1 : (∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ) ^ 2)⁻¹) =
            ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 p,
              if a < b then ((a : ℚ) * ((b - a : ℕ) : ℚ) * (b : ℚ) ^ 2)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_Ico] at ha; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext b; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_Ico] at hb; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [hsum_tri, two_mul]
      have hM_swap : (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) =
          ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) * (b : ℚ) ^ 3)⁻¹ := by
        simp only [h1, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      have hrev_b : (∑ b ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 b, ((d : ℚ) * (b : ℚ) ^ 3)⁻¹) =
          ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, (((b - a : ℕ) : ℚ) * (b : ℚ) ^ 3)⁻¹ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_bij (fun d _ => b - d)
          (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
          (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
          (fun a ha => ⟨b - a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega), by rw [Finset.mem_Ico] at ha; omega⟩)
          (fun d hd => by rw [Finset.mem_Ico] at hd; rw [Nat.sub_sub_self (by omega)])
      conv_lhs => arg 1; rw [hM_swap]
      conv_lhs => arg 2; rw [hM_swap, hrev_b]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ico] at hb ha
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hba0 : ((b - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hadd : (a : ℚ) + ((b - a : ℕ) : ℚ) = (b : ℚ) := by
        exact_mod_cast Nat.add_sub_cancel' (by omega : a ≤ b)
      field_simp [ha0, hb0, hba0]; linarith
    have hdiff_M13 : PDiv p 1
        ((∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
            ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) +
         (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
            ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) ^ 2)⁻¹)) := by
      rw [← Finset.sum_add_distrib]
      apply PDiv.sum hp; intro a ha; rw [← Finset.sum_add_distrib]
      apply PDiv.sum hp; intro d hd
      rw [Finset.mem_Ico] at ha hd
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have had0 : ((a + d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpad0 : ((p - a - d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : ((a + d : ℕ) : ℚ) + ((p - a - d : ℕ) : ℚ) = (p : ℚ) := by
        exact_mod_cast (by omega : a + d + (p - a - d) = p)
      have hrew : ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹ +
          ((a : ℚ) * (d : ℚ) * ((a + d : ℕ) : ℚ) ^ 2)⁻¹ =
          (p : ℚ) / (((a * d * (a + d) ^ 2 * (p - a - d) : ℕ) : ℚ)) := by
        push_cast; field_simp [ha0, hd0, had0, hpad0]; push_cast at hsum; linarith
      rw [hrew]
      have hca : Nat.Coprime a p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have hcd : Nat.Coprime d p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have hcad : Nat.Coprime (a + d) p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have hcpad : Nat.Coprime (p - a - d) p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
      exact (PDiv.p p).div_nat_coprime (((hca.mul_left hcd).mul_left (hcad.pow_left 2)).mul_left hcpad)
    have hM13 : PDiv p 1 (2 * ∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) :=
      (PDiv.intCast p 2).zero_mul (by simpa [h1] using sum_H_div_cube hp hp7)
    rw [hM13_eq] at hM13
    simpa using hdiff_M13.sub hp hM13
  -- Step 3: p * T3 = 3 * S_lt where S_lt = ∑_{a+d<p} 1/(a*d)
  set S_lt : ℚ := ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ))⁻¹
  have hpT3 : (p : ℚ) * T3 = 3 * S_lt := by
    simp only [T3, S_lt, Finset.mul_sum]
    have hsplit3 : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
        (p : ℚ) * ((a : ℚ) * (d : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) =
        (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((d : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) +
        (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) +
        (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ))⁻¹) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Ico] at ha hd
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : ((p - a - d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : (a : ℚ) + (d : ℚ) + ((p - a - d : ℕ) : ℚ) = (p : ℚ) := by
        exact_mod_cast (by omega : a + d + (p - a - d) = p)
      field_simp [ha0, hd0, hc0]; linarith
    rw [hsplit3]
    have hsym1 : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) =
        ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ))⁻¹ := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ico] at ha
      refine Finset.sum_bij (fun d _ => p - a - d)
        (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
        (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
        (fun c hc => ⟨p - a - c, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hc; omega), by rw [Finset.mem_Ico] at hc; omega⟩)
        (fun _ _ => rfl)
    have hsym2 : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((d : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) =
        ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ))⁻¹ := by
      -- First swap a and d in S_lt? Actually reindex (a, d) -> (d, a) gives hsym1!
      have hswap : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((d : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) =
          ∑ d ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 (p - d), ((d : ℚ) * ((p - d - a : ℕ) : ℚ))⁻¹ := by
        have hL : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((d : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹) =
            ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 p,
              if a + d < p then ((d : ℚ) * ((p - a - d : ℕ) : ℚ))⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_Ico] at ha; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        rw [hL, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Ico] at hd; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun a ha => ?_
        · ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        · rw [show p - a - d = p - d - a by omega]
      rw [hswap, hsym1]
    rw [hsym1, hsym2]; simp only [← Finset.mul_sum]; ring
  -- Step 4: 2 * S_lt + 2 * p * M12 p + (2 / p) * H_1(p) has PDiv p 3!
  have hS_lt_rel : PDiv p 3 (2 * S_lt + 2 * (p : ℚ) * M12 p + 2 * (E1 p 1 / (p : ℚ))) := by
    have hH1_sq : (E1 p 1) ^ 2 = S_lt + 2 * (E1 p 1 / (p : ℚ)) +
        ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹ := by
      have hE1 : E1 p 1 = ∑ a ∈ Finset.Ico 1 p, (a : ℚ)⁻¹ := by simp only [E1, USet_one_eq_Ico hp]
      rw [hE1, sq, Finset.sum_mul]
      have hsplit_d : ∀ a ∈ Finset.Ico 1 p,
          (a : ℚ)⁻¹ * (∑ d ∈ Finset.Ico 1 p, (d : ℚ)⁻¹) =
          (∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) * (d : ℚ))⁻¹) +
          ((a : ℚ) * ((p - a : ℕ) : ℚ))⁻¹ +
          (∑ d ∈ Finset.Ico (p - a + 1) p, ((a : ℚ) * (d : ℚ))⁻¹) := by
        intro a ha
        rw [Finset.mem_Ico] at ha
        rw [Finset.mul_sum]
        rw [← Finset.sum_Ico_consecutive (f := fun d => (a : ℚ)⁻¹ * (d : ℚ)⁻¹) (by omega : 1 ≤ p - a) (by omega : p - a ≤ p)]
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : p - a < p)]
        have hconv : ∀ d, (a : ℚ)⁻¹ * (d : ℚ)⁻¹ = ((a : ℚ) * (d : ℚ))⁻¹ := fun d => by ring
        simp only [hconv]; ring
      rw [Finset.sum_congr rfl hsplit_d, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hdiag : (∑ a ∈ Finset.Ico 1 p, ((a : ℚ) * ((p - a : ℕ) : ℚ))⁻¹) =
          2 * ((∑ a ∈ Finset.Ico 1 p, (a : ℚ)⁻¹) / (p : ℚ)) := by
        have hpair : (∑ a ∈ Finset.Ico 1 p, (a : ℚ)⁻¹) = ∑ a ∈ Finset.Ico 1 p, ((p - a : ℕ) : ℚ)⁻¹ := by
          refine Finset.sum_bij (fun a _ => p - a)
            (fun a ha => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega))
            (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
            (fun a ha => ⟨p - a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega), by rw [Finset.mem_Ico] at ha; omega⟩)
            (fun a ha => by rw [Finset.mem_Ico] at ha; rw [Nat.sub_sub_self (by omega)])
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [eq_comm, two_mul]
        conv_lhs => arg 2; arg 1; rw [hpair]
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_Ico] at ha
        have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpa0 : ((p - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hadd : (a : ℚ) + ((p - a : ℕ) : ℚ) = (p : ℚ) := by
          exact_mod_cast Nat.add_sub_cancel' (by omega : a ≤ p)
        field_simp [hp0, ha0, hpa0]; linarith
      have hgt : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico (p - a + 1) p, ((a : ℚ) * (d : ℚ))⁻¹) =
          ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹ := by
        refine Finset.sum_bij (fun a _ => p - a)
          (fun a ha => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega))
          (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
          (fun a ha => ⟨p - a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega), by rw [Finset.mem_Ico] at ha; omega⟩)
          (fun a ha => ?_)
        rw [Finset.mem_Ico] at ha
        rw [Nat.sub_sub_self (by omega)]
        refine Finset.sum_bij (fun d _ => p - d)
          (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
          (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
          (fun d hd => ⟨p - d, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega), by rw [Finset.mem_Ico] at hd; omega⟩)
          (fun d hd => by rw [Finset.mem_Ico] at hd; rw [Nat.sub_sub_self (by omega)])
      rw [hdiag, hgt]
    -- Show S_gt - S_lt - 2 * p * M12 p has PDiv p 3!
    have hSgt_diff : PDiv p 3
        ((∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹) -
         S_lt - 2 * (p : ℚ) * M12 p) := by
      -- Note ∑_{a+d<p} 1/((p-a)*(p-d)) - 1/(a*d) = p * (∑_{a+d<p} 1/(a^2*d) + 1/(a*d^2)) + p^2 * (∑ 1/(a^3*d) + 1/(a^2*d^2) + 1/(a*d^3)) + O(p^3)
      -- First: ∑_{a+d<p} 1/(a^2*d) = ∑_{1<=a<b<p} 1/(a^2*(p-b)) = -M21 - p*M22 + O(p^2) = M12 + O(p^2)!
      have hA21 : PDiv p 2 ((∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹) - M12 p) := by
        -- Reindex d = p - b (so a < b < p): 1/(a^2*(p-b)) + 1/(a^2*b) = p/(a^2*b*(p-b)) ≡ -p/(a^2*b^2) (mod p^2)!
        have hre : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹) =
            ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ))⁻¹ := by
          have h1 : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹) =
              ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ))⁻¹ := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_Ico] at ha
            refine Finset.sum_bij (fun d _ => p - d)
              (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
              (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
              (fun b hb => ⟨p - b, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hb; omega), by rw [Finset.mem_Ico] at hb; omega⟩)
              (fun d hd => by rw [Finset.mem_Ico] at hd; rw [Nat.sub_sub_self (by omega)])
          rw [h1]
          have h2 : (∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ))⁻¹) =
              ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 p,
                if a < b then ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ))⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_Ico] at ha; rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext b; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
          rw [h2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_Ico] at hb; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        -- Compare ∑_{a<b} 1/(a^2*(p-b)) with -M21 + p*M22, where M21 = ∑_{a<b} 1/(a^2*b)
        set M21 : ℚ := ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 2 * (b : ℚ))⁻¹
        have hstep1 : PDiv p 2 ((∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ))⁻¹) +
            M21 + (p : ℚ) * (∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2)) := by
          simp only [M21, h2, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply PDiv.sum hp; intro b hb
          apply PDiv.sum hp; intro a ha
          rw [Finset.mem_Ico] at hb ha
          have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpb0 : ((p - b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : ((p - b : ℕ) : ℚ) = (p : ℚ) - (b : ℚ) := by exact_mod_cast Nat.cast_sub (by omega : b ≤ p)
          have hrew : ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ))⁻¹ + ((a : ℚ) ^ 2 * (b : ℚ))⁻¹ +
              (p : ℚ) * (((a : ℚ)⁻¹) ^ 2 / (b : ℚ) ^ 2) =
              (p : ℚ) ^ 2 / (((a ^ 2 * b ^ 2 * (p - b) : ℕ) : ℚ)) := by
            push_cast; field_simp [ha0, hb0, hpb0]; rw [hsub]; ring
          rw [hrew]
          have hca : Nat.Coprime a p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          have hcb : Nat.Coprime b p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          have hcpb : Nat.Coprime (p - b) p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          exact (PDiv.pow_p p 2).div_nat_coprime (((hca.pow_left 2).mul_left (hcb.pow_left 2)).mul_left hcpb)
        -- Also M21 + M12 p = H1*H2 - H3 has PDiv p 2!
        have hM21_M12 : PDiv p 2 (M21 + M12 p) := by
          have hstuf : M21 + M12 p = (∑ a ∈ Finset.Ico 1 p, (a : ℚ)⁻¹) * (∑ b ∈ Finset.Ico 1 p, ((b : ℚ)⁻¹) ^ 2) -
              ∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 3 := by
            have hmul : (∑ a ∈ Finset.Ico 1 p, (a : ℚ)⁻¹) * (∑ b ∈ Finset.Ico 1 p, ((b : ℚ)⁻¹) ^ 2) =
                ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 p, (a : ℚ)⁻¹ * ((b : ℚ)⁻¹) ^ 2 := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
            have hM12_eq : M12 p = ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, (a : ℚ)⁻¹ * ((b : ℚ)⁻¹) ^ 2 := by
              simp only [M12, h1, Finset.sum_div]
              have hstep : ∀ b ∈ Finset.Ico 1 p,
                  (∑ a ∈ Finset.Ico 1 b, (a : ℚ)⁻¹ / (b : ℚ) ^ 2) =
                  ∑ a ∈ Finset.Ico 1 p, if a < b then (a : ℚ)⁻¹ * ((b : ℚ)⁻¹) ^ 2 else 0 := by
                intro b hb; rw [Finset.mem_Ico] at hb; rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun a _ => by ring
                ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
              rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [Finset.mem_Ico] at ha; rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext b; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
            have hM21_eq : M21 = ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 a, (a : ℚ)⁻¹ * ((b : ℚ)⁻¹) ^ 2 := by
              simp only [M21]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            rw [hmul, hM12_eq, hM21_eq]
            have hsplit_a : ∀ a ∈ Finset.Ico 1 p,
                (∑ b ∈ Finset.Ico 1 p, (a : ℚ)⁻¹ * ((b : ℚ)⁻¹) ^ 2) =
                (∑ b ∈ Finset.Ico 1 a, (a : ℚ)⁻¹ * ((b : ℚ)⁻¹) ^ 2) +
                ((a : ℚ)⁻¹) ^ 3 +
                (∑ b ∈ Finset.Ico (a + 1) p, (a : ℚ)⁻¹ * ((b : ℚ)⁻¹) ^ 2) := by
              intro a ha; rw [Finset.mem_Ico] at ha
              rw [← Finset.sum_Ico_consecutive (f := fun b => (a : ℚ)⁻¹ * ((b : ℚ)⁻¹) ^ 2) (by omega : 1 ≤ a) (by omega : a ≤ p)]
              rw [Finset.sum_eq_sum_Ico_succ_bot ha.2]
              have : (a : ℚ)⁻¹ * ((a : ℚ)⁻¹) ^ 2 = ((a : ℚ)⁻¹) ^ 3 := by ring
              rw [this]; ring
            rw [Finset.sum_congr rfl hsplit_a, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
          rw [hstuf]
          have hH1 := wolstenholme_H1 hp hp5
          have hH2 : PDiv p 1 (∑ b ∈ Finset.Ico 1 p, ((b : ℚ)⁻¹) ^ 2) := by
            rw [← USet_one_eq_Ico hp]; exact sum_USet_inv_sq hp hp5 le_rfl
          have hH3 := wolstenholme_H3 hp hp7
          exact ((hH1.mul hH2).mono (by omega : 2 ≤ 2 + 1)).sub hp hH3
        have hpM22 : PDiv p 2 ((p : ℚ) * ∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2) := by
          simpa using (PDiv.p p).mul (M22_pdiv hp hp7)
        rw [hre]
        have hcomb := (hstep1.sub hp hpM22).sub hp hM21_M12
        have heq : ((∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ))⁻¹) +
            M21 + (p : ℚ) * ∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2) -
            (p : ℚ) * (∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2) - (M21 + M12 p) =
            (∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ))⁻¹) - M12 p := by ring
        rwa [heq] at hcomb
      -- Also ∑_{a+d<p} 1/(a^3*d) and ∑_{a+d<p} 1/(a^2*d^2) both have PDiv p 1!
      have hA31 : PDiv p 1 (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 3 * (d : ℚ))⁻¹) := by
        have hre : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 3 * (d : ℚ))⁻¹) =
            ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 3 * ((p - b : ℕ) : ℚ))⁻¹ := by
          have h1 : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 3 * (d : ℚ))⁻¹) =
              ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) ^ 3 * ((p - b : ℕ) : ℚ))⁻¹ := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_Ico] at ha
            refine Finset.sum_bij (fun d _ => p - d)
              (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
              (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
              (fun b hb => ⟨p - b, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hb; omega), by rw [Finset.mem_Ico] at hb; omega⟩)
              (fun d hd => by rw [Finset.mem_Ico] at hd; rw [Nat.sub_sub_self (by omega)])
          rw [h1]
          have h2 : (∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) ^ 3 * ((p - b : ℕ) : ℚ))⁻¹) =
              ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 p,
                if a < b then ((a : ℚ) ^ 3 * ((p - b : ℕ) : ℚ))⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_Ico] at ha; rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext b; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
          rw [h2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_Ico] at hb; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        rw [hre]
        have hdiff : PDiv p 1
            ((∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 3 * ((p - b : ℕ) : ℚ))⁻¹) +
             (∑ b ∈ Finset.Ico 1 p, (b : ℚ)⁻¹ * ∑ a ∈ Finset.Ico 1 b, ((a : ℚ)⁻¹) ^ 3)) := by
          rw [← Finset.sum_add_distrib]
          apply PDiv.sum hp; intro b hb
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply PDiv.sum hp; intro a ha
          rw [Finset.mem_Ico] at hb ha
          have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpb0 : ((p - b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hadd : (b : ℚ) + ((p - b : ℕ) : ℚ) = (p : ℚ) := by
            exact_mod_cast Nat.add_sub_cancel' (by omega : b ≤ p)
          have hrew : ((a : ℚ) ^ 3 * ((p - b : ℕ) : ℚ))⁻¹ + (b : ℚ)⁻¹ * ((a : ℚ)⁻¹) ^ 3 =
              (p : ℚ) / (((a ^ 3 * b * (p - b) : ℕ) : ℚ)) := by
            push_cast; field_simp [ha0, hb0, hpb0]; linarith
          rw [hrew]
          have hca : Nat.Coprime a p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          have hcb : Nat.Coprime b p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          have hcpb : Nat.Coprime (p - b) p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          exact (PDiv.p p).div_nat_coprime (((hca.pow_left 3).mul_left hcb).mul_left hcpb)
        -- And M(3, 1) has PDiv p 1!
        have hM31 : PDiv p 1 (∑ b ∈ Finset.Ico 1 p, (b : ℚ)⁻¹ * ∑ a ∈ Finset.Ico 1 b, ((a : ℚ)⁻¹) ^ 3) := by
          have hstuf : (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3) +
              (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) =
              (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹) * (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 3) -
              ∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4 := by
            have hmul : (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹) * (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 3) =
                ∑ l ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3 := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
            have h13eq : (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) =
                ∑ l ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico (l + 1) p, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3 := by
              have hstep : ∀ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3 =
                  ∑ l ∈ Finset.Ico 1 p, if l < k then (l : ℚ)⁻¹ * ((k : ℚ)⁻¹) ^ 3 else 0 := by
                intro k hk; rw [Finset.mem_Ico] at hk; simp only [h1, Finset.sum_div, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun l _ => by ring
                ext l; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
              rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [Finset.mem_Ico] at hl; rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext m; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
            rw [hmul, h13eq]
            have hsum_split : ∀ l ∈ Finset.Ico 1 p,
                (∑ m ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3) =
                (∑ m ∈ Finset.Ico 1 l, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3) +
                ((l : ℚ)⁻¹) ^ 4 +
                (∑ m ∈ Finset.Ico (l + 1) p, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3) := by
              intro l hl; rw [Finset.mem_Ico] at hl
              rw [← Finset.sum_Ico_consecutive (f := fun m => (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3) (by omega : 1 ≤ l) (by omega : l ≤ p)]
              rw [Finset.sum_eq_sum_Ico_succ_bot hl.2]
              have : (l : ℚ)⁻¹ * ((l : ℚ)⁻¹) ^ 3 = ((l : ℚ)⁻¹) ^ 4 := by ring
              rw [this]; ring
            rw [Finset.sum_congr rfl hsum_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hfactor : ∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 l, ((m : ℚ)⁻¹) ^ 3 =
                ∑ l ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico 1 l, (l : ℚ)⁻¹ * ((m : ℚ)⁻¹) ^ 3 :=
              Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
            rw [hfactor]; ring
          have hH1 := (wolstenholme_H1 hp hp5).mono (by omega : 1 ≤ 2)
          have hH3 := (wolstenholme_H3 hp hp7).mono (by omega : 1 ≤ 2)
          have hH4 : PDiv p 1 (∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4) := by
            rw [← USet_one_eq_Ico hp]; exact sum_inv_pow4_mod_p hp hp7
          have h13 : PDiv p 1 (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) := by
            simpa [h1] using sum_H_div_cube hp hp7
          have hrhs := (((hH1.mul hH3).mono (by omega : 1 ≤ 1 + 1)).sub hp hH4).sub hp h13
          have heq : (∑ l ∈ Finset.Ico 1 p, (l : ℚ)⁻¹) * (∑ m ∈ Finset.Ico 1 p, ((m : ℚ)⁻¹) ^ 3) -
              (∑ l ∈ Finset.Ico 1 p, ((l : ℚ)⁻¹) ^ 4) - (∑ k ∈ Finset.Ico 1 p, h1 k / (k : ℚ) ^ 3) =
              ∑ b ∈ Finset.Ico 1 p, (b : ℚ)⁻¹ * ∑ a ∈ Finset.Ico 1 b, ((a : ℚ)⁻¹) ^ 3 := by linarith
          rwa [heq] at hrhs
        simpa using hdiff.sub hp hM31
      have hA22 : PDiv p 1 (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹) := by
        have hre : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹) =
            ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ) ^ 2)⁻¹ := by
          have h1 : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹) =
              ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ) ^ 2)⁻¹ := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_Ico] at ha
            refine Finset.sum_bij (fun d _ => p - d)
              (fun d hd => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hd; omega))
              (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
              (fun b hb => ⟨p - b, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hb; omega), by rw [Finset.mem_Ico] at hb; omega⟩)
              (fun d hd => by rw [Finset.mem_Ico] at hd; rw [Nat.sub_sub_self (by omega)])
          rw [h1]
          have h2 : (∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico (a + 1) p, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ) ^ 2)⁻¹) =
              ∑ a ∈ Finset.Ico 1 p, ∑ b ∈ Finset.Ico 1 p,
                if a < b then ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ) ^ 2)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_Ico] at ha; rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext b; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
          rw [h2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_Ico] at hb; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        rw [hre]
        have hdiff : PDiv p 1
            ((∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 b, ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ) ^ 2)⁻¹) -
             (∑ k ∈ Finset.Ico 1 p, h2 k / (k : ℚ) ^ 2)) := by
          simp only [h2, Finset.sum_div, ← Finset.sum_sub_distrib]
          apply PDiv.sum hp; intro b hb
          apply PDiv.sum hp; intro a ha
          rw [Finset.mem_Ico] at hb ha
          have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpb0 : ((p - b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : ((p - b : ℕ) : ℚ) = (p : ℚ) - (b : ℚ) := by exact_mod_cast Nat.cast_sub (by omega : b ≤ p)
          have hrew : ((a : ℚ) ^ 2 * ((p - b : ℕ) : ℚ) ^ 2)⁻¹ - ((a : ℚ)⁻¹) ^ 2 / (b : ℚ) ^ 2 =
              (p : ℚ) * (2 * (b : ℚ) - (p : ℚ)) / (((a ^ 2 * b ^ 2 * (p - b) ^ 2 : ℕ) : ℚ)) := by
            push_cast; field_simp [ha0, hb0, hpb0]; rw [hsub]; ring
          rw [hrew]
          have hca : Nat.Coprime a p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          have hcb : Nat.Coprime b p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          have hcpb : Nat.Coprime (p - b) p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
          have hpoly : PDiv p 0 (2 * (b : ℚ) - (p : ℚ)) :=
            PDiv.of_int_eq (2 * (b : ℤ) - (p : ℤ)) (by push_cast; ring)
          exact ((PDiv.p p).mul_zero hpoly).div_nat_coprime
            (((hca.pow_left 2).mul_left (hcb.pow_left 2)).mul_left (hcpb.pow_left 2))
        simpa using hdiff.add hp (M22_pdiv hp hp7)
      -- Symmetry in (a, d) for ∑_{a+d<p} f(a, d):
      have hsym_ad : ∀ f : ℕ → ℕ → ℚ,
          (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), f a d) =
          ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), f d a := by
        intro f
        have hL : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), f a d) =
            ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 p, if a + d < p then f a d else 0 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_Ico] at ha; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        rw [hL, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Ico] at hd; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun a _ => rfl
        ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      have hterm_exp : PDiv p 3
          ((∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹) -
           S_lt -
           (p : ℚ) * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((a : ℚ) ^ 2 * (d : ℚ))⁻¹ + ((a : ℚ) * (d : ℚ) ^ 2)⁻¹)) -
           (p : ℚ) ^ 2 * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
             (((a : ℚ) ^ 3 * (d : ℚ))⁻¹ + ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹ + ((a : ℚ) * (d : ℚ) ^ 3)⁻¹))) := by
        simp only [S_lt, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro a ha
        apply PDiv.sum hp; intro d hd
        rw [Finset.mem_Ico] at ha hd
        have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpa0 : ((p - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpd0 : ((p - d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsa : ((p - a : ℕ) : ℚ) = (p : ℚ) - (a : ℚ) := by exact_mod_cast Nat.cast_sub (by omega : a ≤ p)
        have hsd : ((p - d : ℕ) : ℚ) = (p : ℚ) - (d : ℚ) := by exact_mod_cast Nat.cast_sub (by omega : d ≤ p)
        have hrew : (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹ - ((a : ℚ) * (d : ℚ))⁻¹ -
            (p : ℚ) * (((a : ℚ) ^ 2 * (d : ℚ))⁻¹ + ((a : ℚ) * (d : ℚ) ^ 2)⁻¹) -
            (p : ℚ) ^ 2 * (((a : ℚ) ^ 3 * (d : ℚ))⁻¹ + ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹ + ((a : ℚ) * (d : ℚ) ^ 3)⁻¹) =
            (p : ℚ) ^ 3 * ((a : ℚ) ^ 3 + (a : ℚ) ^ 2 * (d : ℚ) + (a : ℚ) * (d : ℚ) ^ 2 + (d : ℚ) ^ 3 -
              (p : ℚ) * ((a : ℚ) ^ 2 + (a : ℚ) * (d : ℚ) + (d : ℚ) ^ 2)) /
              (((a ^ 3 * d ^ 3 * (p - a) * (p - d) : ℕ) : ℚ)) := by
          push_cast; field_simp [ha0, hd0, hpa0, hpd0]; rw [hsa, hsd]; ring
        rw [hrew]
        have hca : Nat.Coprime a p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
        have hcd : Nat.Coprime d p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
        have hcpa : Nat.Coprime (p - a) p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
        have hcpd : Nat.Coprime (p - d) p := coprime_of_not_dvd hp fun h => by have := Nat.le_of_dvd (by omega) h; omega
        have hpoly : PDiv p 0 ((a : ℚ) ^ 3 + (a : ℚ) ^ 2 * (d : ℚ) + (a : ℚ) * (d : ℚ) ^ 2 + (d : ℚ) ^ 3 -
            (p : ℚ) * ((a : ℚ) ^ 2 + (a : ℚ) * (d : ℚ) + (d : ℚ) ^ 2)) :=
          PDiv.of_int_eq ((a : ℤ) ^ 3 + (a : ℤ) ^ 2 * (d : ℤ) + (a : ℤ) * (d : ℤ) ^ 2 + (d : ℤ) ^ 3 -
            (p : ℤ) * ((a : ℤ) ^ 2 + (a : ℤ) * (d : ℤ) + (d : ℤ) ^ 2)) (by push_cast; ring)
        exact ((PDiv.pow_p p 3).mul_zero hpoly).div_nat_coprime
          ((((hca.pow_left 3).mul_left (hcd.pow_left 3)).mul_left hcpa).mul_left hcpd)
      have hlin_sum : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
            (((a : ℚ) ^ 2 * (d : ℚ))⁻¹ + ((a : ℚ) * (d : ℚ) ^ 2)⁻¹)) =
          2 * ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹ := by
        simp only [Finset.sum_add_distrib]
        rw [hsym_ad (fun a d => ((a : ℚ) * (d : ℚ) ^ 2)⁻¹)]
        have : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((d : ℚ) * (a : ℚ) ^ 2)⁻¹) =
            ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹ :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
        rw [this, two_mul]
      have hquad_sum : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a),
            (((a : ℚ) ^ 3 * (d : ℚ))⁻¹ + ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹ + ((a : ℚ) * (d : ℚ) ^ 3)⁻¹)) =
          2 * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 3 * (d : ℚ))⁻¹) +
          (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹) := by
        simp only [Finset.sum_add_distrib]
        rw [hsym_ad (fun a d => ((a : ℚ) * (d : ℚ) ^ 3)⁻¹)]
        have : (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((d : ℚ) * (a : ℚ) ^ 3)⁻¹) =
            ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 3 * (d : ℚ))⁻¹ :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
        rw [this]; ring
      rw [hlin_sum, hquad_sum] at hterm_exp
      have hp_lin : PDiv p 3 ((p : ℚ) * (2 * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹) - 2 * M12 p)) := by
        have h1 : PDiv p 2 (2 * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹) - 2 * M12 p) := by
          have := (PDiv.intCast p 2).zero_mul hA21
          simpa [mul_sub] using this
        simpa [show 1 + 2 = 3 by omega] using (PDiv.p p).mul h1
      have hp_quad : PDiv p 3 ((p : ℚ) ^ 2 * (2 * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 3 * (d : ℚ))⁻¹) +
          (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹))) := by
        have h1 := ((PDiv.intCast p 2).zero_mul hA31).add hp hA22
        simpa [show 2 + 1 = 3 by omega] using (PDiv.pow_p p 2).mul h1
      have hcomb := (hterm_exp.add hp hp_quad).add hp hp_lin
      have heq : ((∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹) -
          S_lt - (p : ℚ) * (2 * ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹) -
          (p : ℚ) ^ 2 * (2 * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 3 * (d : ℚ))⁻¹) +
            ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹)) +
          (p : ℚ) ^ 2 * (2 * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 3 * (d : ℚ))⁻¹) +
            ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ) ^ 2)⁻¹) +
          (p : ℚ) * (2 * (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), ((a : ℚ) ^ 2 * (d : ℚ))⁻¹) - 2 * M12 p) =
          (∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹) -
          S_lt - 2 * (p : ℚ) * M12 p := by ring
      rwa [heq] at hcomb
    have hE1_sq : PDiv p 3 ((E1 p 1) ^ 2) := by
      have h1 : PDiv p 2 (E1 p 1) := by simpa [E1, USet_one_eq_Ico hp] using wolstenholme_H1 hp hp5
      exact (h1.pow 2).mono (by omega)
    have hcomb := hE1_sq.sub hp hSgt_diff
    rw [hH1_sq] at hcomb
    have heq : (S_lt + 2 * (E1 p 1 / (p : ℚ)) +
        ∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹) -
        ((∑ a ∈ Finset.Ico 1 p, ∑ d ∈ Finset.Ico 1 (p - a), (((p - a : ℕ) : ℚ) * ((p - d : ℕ) : ℚ))⁻¹) -
          S_lt - 2 * (p : ℚ) * M12 p) =
        2 * S_lt + 2 * (p : ℚ) * M12 p + 2 * (E1 p 1 / (p : ℚ)) := by ring
    rwa [heq] at hcomb
  -- Step 5: Combine 2*p*M12 + 3*S_lt ≡ 0 (mod p^3), 2*S_lt + 2*p*M12 + 2*E1/p ≡ 0 (mod p^3), and 2*E1 + p*S2 ≡ 0 (mod p^4)
  have hrel1 : PDiv p 3 (2 * (p : ℚ) * M12 p + 3 * S_lt) := by
    have hm := (PDiv.p p).mul h2M12_T3
    have heq : (p : ℚ) * (2 * M12 p + T3) = 2 * (p : ℚ) * M12 p + 3 * S_lt := by
      have : (p : ℚ) * (2 * M12 p + T3) = 2 * (p : ℚ) * M12 p + (p : ℚ) * T3 := by ring
      rw [this, hpT3]
    rw [heq, show 1 + 2 = 3 by omega] at hm
    exact hm
  have hrel2 : PDiv p 3 (6 * (E1 p 1 / (p : ℚ)) + 3 * S2 p 1) := by
    have hH := (H1_add_half_S2_pdiv (p := p) (e := 1) hp hp5 le_rfl).1 hp7
    simp only [Nat.sub_self, pow_zero, pow_one, mul_one] at hH
    have h3H : PDiv p 4 ((p : ℚ) * (6 * (E1 p 1 / (p : ℚ)) + 3 * S2 p 1)) := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have heq : (p : ℚ) * (6 * (E1 p 1 / (p : ℚ)) + 3 * S2 p 1) = 3 * (2 * E1 p 1 + (p : ℚ) * S2 p 1) := by
        field_simp [hp0]; ring
      rw [heq]
      exact (PDiv.intCast p 3).zero_mul hH
    exact PDiv.cancel_p_pow (k := 3) (m := 1) hp (by simpa using h3H)
  have hfin := (((PDiv.intCast p 3).zero_mul hS_lt_rel).sub hp ((PDiv.intCast p 2).zero_mul hrel1)).sub hp hrel2
  push_cast at hfin
  have heq : 3 * (2 * S_lt + 2 * (p : ℚ) * M12 p + 2 * (E1 p 1 / (p : ℚ))) -
      2 * (2 * (p : ℚ) * M12 p + 3 * S_lt) - (6 * (E1 p 1 / (p : ℚ)) + 3 * S2 p 1) =
      2 * (p : ℚ) * M12 p - 3 * S2 p 1 := by ring
  rwa [heq] at hfin

private lemma M12_cong_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 2 (2 * (p : ℚ) * M12 p - 3 * S2 p 1) := by
  by_cases hp7 : 7 ≤ p
  · exact (M12_cong_p_sq hp hp7).mono (by omega)
  · have hp_eq : p = 5 := by
      have : p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl
      · rfl
      · exfalso; exact absurd hp (by decide)
    subst hp_eq
    refine ⟨1, 24, by decide, ?_⟩
    have hM12 : M12 5 = 17 / 32 := by
      simp only [M12, h1]
      norm_num [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide,
                show Finset.Ico 1 4 = {1, 2, 3} by decide,
                show Finset.Ico 1 3 = {1, 2} by decide,
                show Finset.Ico 1 2 = {1} by decide,
                Finset.Ico_self]
    have hS2 : S2 5 1 = 205 / 144 := by
      rw [S2, USet_one_eq_Ico (by decide : Nat.Prime 5)]
      norm_num [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide]
    rw [hM12, hS2]; norm_num

-- ============================================================
-- Step 11: Even/Odd Product Expansion and W, Adiff, Xs, Ys, Zs
-- ============================================================

private lemma prod_even_odd_approx {p k : ℕ} (hp : p.Prime) (_hp5 : 5 ≤ p) (hk : 1 ≤ k)
    (S : Finset ℕ) (a b : ℕ → ℚ)
    (ha : ∀ t ∈ S, PDiv p k (a t)) (hb : ∀ t ∈ S, PDiv p (2 * k) (b t)) :
    let Pp : ℚ := ∏ t ∈ S, ((1 + b t) + a t)
    let Pm : ℚ := ∏ t ∈ S, ((1 + b t) - a t)
    PDiv p (2 * k) ((Pp + Pm) / 2 - 1) ∧
    PDiv p k ((Pp - Pm) / 2) ∧
    PDiv p (3 * k) ((Pp - Pm) / 2 - ∑ t ∈ S, a t) ∧
    PDiv p (4 * k) ((Pp + Pm) / 2 - 1 - ∑ t ∈ S, b t -
      ((∑ t ∈ S, a t) ^ 2 - ∑ t ∈ S, (a t) ^ 2) / 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [PDiv.zero]
  | insert t S htn ih =>
    have haS : ∀ x ∈ S, PDiv p k (a x) := fun x hx => ha x (Finset.mem_insert_of_mem hx)
    have hbS : ∀ x ∈ S, PDiv p (2 * k) (b x) := fun x hx => hb x (Finset.mem_insert_of_mem hx)
    have hat : PDiv p k (a t) := ha t (Finset.mem_insert_self t S)
    have hbt : PDiv p (2 * k) (b t) := hb t (Finset.mem_insert_self t S)
    rcases ih haS hbS with ⟨hE1, hO1, hO3, hE4⟩
    set Pp := ∏ x ∈ S, ((1 + b x) + a x)
    set Pm := ∏ x ∈ S, ((1 + b x) - a x)
    set E := (Pp + Pm) / 2
    set O := (Pp - Pm) / 2
    set A := ∑ x ∈ S, a x
    set B := ∑ x ∈ S, b x
    set A2 := ∑ x ∈ S, (a x) ^ 2
    have hE_ins : (∏ x ∈ insert t S, ((1 + b x) + a x) + ∏ x ∈ insert t S, ((1 + b x) - a x)) / 2 =
        (1 + b t) * E + a t * O := by
      rw [Finset.prod_insert htn, Finset.prod_insert htn]
      simp only [E, O, Pp, Pm]; ring
    have hO_ins : (∏ x ∈ insert t S, ((1 + b x) + a x) - ∏ x ∈ insert t S, ((1 + b x) - a x)) / 2 =
        (1 + b t) * O + a t * E := by
      rw [Finset.prod_insert htn, Finset.prod_insert htn]
      simp only [E, O, Pp, Pm]; ring
    have hE_new : PDiv p (2 * k) (((1 + b t) * E + a t * O) - 1) := by
      have hrew : (1 + b t) * E + a t * O - 1 =
          (E - 1) + b t + b t * (E - 1) + a t * O := by ring
      rw [hrew]
      have h1 : PDiv p (2 * k) (b t * (E - 1)) := (hbt.mul hE1).mono (by omega)
      have h2 : PDiv p (2 * k) (a t * O) := by simpa [two_mul] using hat.mul hO1
      exact ((hE1.add hp hbt).add hp h1).add hp h2
    have hO_new : PDiv p k ((1 + b t) * O + a t * E) := by
      have hrew : (1 + b t) * O + a t * E = O + b t * O + a t + a t * (E - 1) := by ring
      rw [hrew]
      have h1 : PDiv p k (b t * O) := (hbt.mul hO1).mono (by omega)
      have h2 : PDiv p k (a t * (E - 1)) := (hat.mul hE1).mono (by omega)
      exact ((hO1.add hp h1).add hp hat).add hp h2
    have hO3_new : PDiv p (3 * k) (((1 + b t) * O + a t * E) - (a t + A)) := by
      have hrew : (1 + b t) * O + a t * E - (a t + A) =
          (O - A) + b t * O + a t * (E - 1) := by ring
      rw [hrew]
      have h1 : PDiv p (3 * k) (b t * O) := by
        have := hbt.mul hO1; rwa [show 2 * k + k = 3 * k by omega] at this
      have h2 : PDiv p (3 * k) (a t * (E - 1)) := by
        have := hat.mul hE1; rwa [show k + 2 * k = 3 * k by omega] at this
      exact (hO3.add hp h1).add hp h2
    have hE4_new : PDiv p (4 * k) (((1 + b t) * E + a t * O) - 1 - (b t + B) -
        ((a t + A) ^ 2 - ((a t) ^ 2 + A2)) / 2) := by
      have hrew : (1 + b t) * E + a t * O - 1 - (b t + B) -
          ((a t + A) ^ 2 - ((a t) ^ 2 + A2)) / 2 =
          (E - 1 - B - (A ^ 2 - A2) / 2) + b t * (E - 1) + a t * (O - A) := by ring
      rw [hrew]
      have h1 : PDiv p (4 * k) (b t * (E - 1)) := by
        have := hbt.mul hE1; rwa [show 2 * k + 2 * k = 4 * k by omega] at this
      have h2 : PDiv p (4 * k) (a t * (O - A)) := by
        have := hat.mul hO3; rwa [show k + 3 * k = 4 * k by omega] at this
      exact (hE4.add hp h1).add hp h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hE_ins] using hE_new
    · simpa [hO_ins] using hO_new
    · rw [Finset.sum_insert htn]
      simpa [hO_ins] using hO3_new
    · rw [Finset.sum_insert htn, Finset.sum_insert htn, Finset.sum_insert htn]
      simpa [hE_ins] using hE4_new

private lemma prod_apery_even_odd {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 1 ≤ s)
    (S : Finset ℕ) (hcop : ∀ t ∈ S, Nat.Coprime t p) :
    let Pp : ℚ := ∏ t ∈ S, ((1 - (p : ℚ) ^ s / (t : ℚ)) ^ 2 * (1 + (p : ℚ) ^ s / (t : ℚ)))
    let Pm : ℚ := ∏ t ∈ S, ((1 - (p : ℚ) ^ s / (t : ℚ)) * (1 + (p : ℚ) ^ s / (t : ℚ)) ^ 2)
    let H1S : ℚ := ∑ t ∈ S, (t : ℚ)⁻¹
    let H2S : ℚ := ∑ t ∈ S, ((t : ℚ)⁻¹) ^ 2
    PDiv p (2 * s) ((Pp + Pm) / 2 - 1) ∧
    PDiv p s ((Pp - Pm) / 2) ∧
    PDiv p (3 * s) ((Pp - Pm) / 2 + (p : ℚ) ^ s * H1S) ∧
    PDiv p (4 * s) ((Pp + Pm) / 2 - 1 - (p : ℚ) ^ (2 * s) * (H1S ^ 2 - 3 * H2S) / 2) := by
  intro Pp Pm H1S H2S
  let a : ℕ → ℚ := fun t => -(p : ℚ) ^ s / (t : ℚ) + (p : ℚ) ^ (3 * s) / (t : ℚ) ^ 3
  let b : ℕ → ℚ := fun t => -(p : ℚ) ^ (2 * s) / (t : ℚ) ^ 2
  have hPp_eq : Pp = ∏ t ∈ S, ((1 + b t) + a t) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [a, b]
    rw [show (p : ℚ) ^ (2 * s) = ((p : ℚ) ^ s) ^ 2 by rw [← pow_mul, mul_comm],
        show (p : ℚ) ^ (3 * s) = ((p : ℚ) ^ s) ^ 3 by rw [← pow_mul, mul_comm]]
    ring
  have hPm_eq : Pm = ∏ t ∈ S, ((1 + b t) - a t) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [a, b]
    rw [show (p : ℚ) ^ (2 * s) = ((p : ℚ) ^ s) ^ 2 by rw [← pow_mul, mul_comm],
        show (p : ℚ) ^ (3 * s) = ((p : ℚ) ^ s) ^ 3 by rw [← pow_mul, mul_comm]]
    ring
  have ha : ∀ t ∈ S, PDiv p s (a t) := by
    intro t ht
    have hc := hcop t ht
    have h1 : PDiv p s (-(p : ℚ) ^ s / (t : ℚ)) := (PDiv.pow_p p s).neg.div_nat_coprime hc
    have h3 : PDiv p s ((p : ℚ) ^ (3 * s) / (t : ℚ) ^ 3) := by
      have := ((PDiv.pow_p p (3 * s)).div_nat_coprime (hc.pow_left 3)).mono (by omega : s ≤ 3 * s)
      simpa using this
    exact h1.add hp h3
  have hb : ∀ t ∈ S, PDiv p (2 * s) (b t) := by
    intro t ht
    have hc := hcop t ht
    have := (PDiv.pow_p p (2 * s)).neg.div_nat_coprime (hc.pow_left 2)
    simpa [b] using this
  have hmain := prod_even_odd_approx hp hp5 hs S a b ha hb
  rw [← hPp_eq, ← hPm_eq] at hmain
  rcases hmain with ⟨hE2, hO1, hO3, hE4⟩
  have hA_diff : PDiv p (3 * s) ((∑ t ∈ S, a t) + (p : ℚ) ^ s * H1S) := by
    simp only [a, H1S, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply PDiv.sum hp; intro t ht
    have hrew : -(p : ℚ) ^ s / (t : ℚ) + (p : ℚ) ^ (3 * s) / (t : ℚ) ^ 3 + (p : ℚ) ^ s * (t : ℚ)⁻¹ =
        (p : ℚ) ^ (3 * s) / ((t ^ 3 : ℕ) : ℚ) := by push_cast; ring
    rw [hrew]
    exact (PDiv.pow_p p (3 * s)).div_nat_coprime ((hcop t ht).pow_left 3)
  have hB_eq : ∑ t ∈ S, b t = -(p : ℚ) ^ (2 * s) * H2S := by
    simp only [b, H2S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hH1_0 : PDiv p 0 H1S := PDiv.sum hp _ _ fun t ht => PDiv.inv_nat_coprime (hcop t ht)
  have hA_s : PDiv p s (∑ t ∈ S, a t) := PDiv.sum hp _ _ ha
  have hAsq_diff : PDiv p (4 * s) ((∑ t ∈ S, a t) ^ 2 - (p : ℚ) ^ (2 * s) * H1S ^ 2) := by
    have hrew : (∑ t ∈ S, a t) ^ 2 - (p : ℚ) ^ (2 * s) * H1S ^ 2 =
        ((∑ t ∈ S, a t) + (p : ℚ) ^ s * H1S) * ((∑ t ∈ S, a t) - (p : ℚ) ^ s * H1S) := by
      rw [show (p : ℚ) ^ (2 * s) = ((p : ℚ) ^ s) ^ 2 by rw [← pow_mul, mul_comm]]; ring
    rw [hrew]
    have hsub : PDiv p s ((∑ t ∈ S, a t) - (p : ℚ) ^ s * H1S) :=
      hA_s.sub hp ((PDiv.pow_p p s).mul_zero hH1_0)
    have hm := hA_diff.mul hsub
    rwa [show 3 * s + s = 4 * s by omega] at hm
  have hA2_diff : PDiv p (4 * s) ((∑ t ∈ S, (a t) ^ 2) - (p : ℚ) ^ (2 * s) * H2S) := by
    simp only [a, H2S, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp; intro t ht
    have hc := hcop t ht
    have hrew : (-(p : ℚ) ^ s / (t : ℚ) + (p : ℚ) ^ (3 * s) / (t : ℚ) ^ 3) ^ 2 -
        (p : ℚ) ^ (2 * s) * ((t : ℚ)⁻¹) ^ 2 =
        (p : ℚ) ^ (4 * s) * (-2 * (t : ℚ) ^ 2 + (p : ℚ) ^ (2 * s)) / (((t ^ 6 : ℕ) : ℚ)) := by
      have ht0 : (t : ℚ) ≠ 0 := by
        intro h0; have : t = 0 := by exact_mod_cast h0
        rw [this] at hc; exact hp.ne_one (by simpa using hc)
      push_cast; field_simp [ht0]
      rw [show (p : ℚ) ^ (2 * s) = ((p : ℚ) ^ s) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (3 * s) = ((p : ℚ) ^ s) ^ 3 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (4 * s) = ((p : ℚ) ^ s) ^ 4 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 (-2 * (t : ℚ) ^ 2 + (p : ℚ) ^ (2 * s)) :=
      PDiv.of_int_eq (-2 * (t : ℤ) ^ 2 + (p : ℤ) ^ (2 * s)) (by push_cast; ring)
    exact ((PDiv.pow_p p (4 * s)).mul_zero hpoly).div_nat_coprime (hc.pow_left 6)
  refine ⟨hE2, hO1, ?_, ?_⟩
  · have hcomb := hO3.add hp hA_diff
    have heq : (Pp - Pm) / 2 - ∑ t ∈ S, a t + ((∑ t ∈ S, a t) + (p : ℚ) ^ s * H1S) =
        (Pp - Pm) / 2 + (p : ℚ) ^ s * H1S := by ring
    rwa [heq] at hcomb
  · have hq := (hAsq_diff.sub hp hA2_diff).div_nat_coprime (coprime_two_of_ge_five hp hp5)
    push_cast at hq
    rw [hB_eq] at hE4
    have hcomb := hE4.add hp hq
    have heq : (Pp + Pm) / 2 - 1 - -((p : ℚ) ^ (2 * s)) * H2S -
        ((∑ t ∈ S, a t) ^ 2 - ∑ t ∈ S, (a t) ^ 2) / 2 +
        (((∑ t ∈ S, a t) ^ 2 - (p : ℚ) ^ (2 * s) * H1S ^ 2) -
          ((∑ t ∈ S, (a t) ^ 2) - (p : ℚ) ^ (2 * s) * H2S)) / 2 =
        (Pp + Pm) / 2 - 1 - (p : ℚ) ^ (2 * s) * (H1S ^ 2 - 3 * H2S) / 2 := by ring
    rwa [heq] at hcomb

private def Ap (M j : ℕ) : ℚ :=
  (((M - 1).choose j : ℚ) ^ 2) * (((M + j).choose j : ℚ))

private def Am (M j : ℕ) : ℚ :=
  (-1 : ℚ) ^ j * (((M - 1).choose j : ℚ)) * ((((M + j).choose j : ℚ)) ^ 2)

private def W (M j : ℕ) : ℚ := Ap M j + Am M j

private def Adiff (M j : ℕ) : ℚ := Ap M j - Am M j

private def Xs (p s : ℕ) : ℚ := ∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2)

private def Ys (p s : ℕ) : ℚ := ∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j

private def Zs (p s : ℕ) : ℚ :=
  ∑ u ∈ Finset.Ico 1 (p ^ s), ((u : ℚ) / (p : ℚ) ^ s) ^ 2 * (Fk (p ^ s) u - Fk_neg (p ^ s) u)

private lemma Ap_zero (M : ℕ) : Ap M 0 = 1 := by simp [Ap]
private lemma Am_zero (M : ℕ) : Am M 0 = 1 := by simp [Am]
private lemma W_zero (M : ℕ) : W M 0 = 2 := by simp [W, Ap_zero, Am_zero]; norm_num
private lemma Adiff_zero (M : ℕ) : Adiff M 0 = 0 := by simp [Adiff, Ap_zero, Am_zero]

private lemma Ap_eq_prod {M j : ℕ} (hj : j < M) :
    Ap M j = ∏ t ∈ Finset.Icc 1 j, ((1 - (M : ℚ) / (t : ℚ)) ^ 2 * (1 + (M : ℚ) / (t : ℚ))) := by
  simp only [Ap]
  rw [choose_sub_one_eq_prod M j hj, choose_add_eq_prod M j, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Finset.mem_Icc] at ht
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ht0]; ring

private lemma Am_eq_prod {M j : ℕ} (hj : j < M) :
    Am M j = ∏ t ∈ Finset.Icc 1 j, ((1 - (M : ℚ) / (t : ℚ)) * (1 + (M : ℚ) / (t : ℚ)) ^ 2) := by
  simp only [Am]
  rw [choose_sub_one_eq_prod M j hj, choose_add_eq_prod M j, ← Finset.prod_pow]
  have hflip : (-1 : ℚ) ^ j * ∏ t ∈ Finset.Icc 1 j, (((M : ℚ) - (t : ℚ)) / (t : ℚ)) =
      ∏ t ∈ Finset.Icc 1 j, (1 - (M : ℚ) / (t : ℚ)) := by
    have hterm : ∀ t ∈ Finset.Icc 1 j, ((M : ℚ) - (t : ℚ)) / (t : ℚ) = (-1 : ℚ) * (1 - (M : ℚ) / (t : ℚ)) := by
      intro t ht; rw [Finset.mem_Icc] at ht
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ht0]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
      rw [← pow_add, show j + j = 2 * j by omega, pow_mul]; norm_num
    rw [← mul_assoc, hsq, one_mul]
  rw [hflip, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Finset.mem_Icc] at ht
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ht0]; ring

private lemma Fk_eq_Ap {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    Fk N k = ((N : ℚ) / (k : ℚ)) ^ 2 * (1 + (N : ℚ) / (k : ℚ)) * Ap N (k - 1) := by
  rw [Fk_eq_prod hk1 hkN, Ap_eq_prod (by omega : k - 1 < N)]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIco : Finset.Ico 1 k = Finset.Icc 1 (k - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hkn : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.prod_insert hkn, hIco, Finset.prod_mul_distrib]
  ring

private lemma Fk_neg_eq_Am {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    Fk_neg N k = ((N : ℚ) / (k : ℚ)) ^ 2 * (1 - (N : ℚ) / (k : ℚ)) * Am N (k - 1) := by
  rw [Fk_neg_eq_prod hk1 hkN, Am_eq_prod (by omega : k - 1 < N)]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIco : Finset.Ico 1 k = Finset.Icc 1 (k - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hkn : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.prod_insert hkn, hIco, Finset.prod_mul_distrib]
  ring

private lemma Fk_add_eq_W_Adiff {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    Fk N k + Fk_neg N k = ((N : ℚ) / (k : ℚ)) ^ 2 * (W N (k - 1) + ((N : ℚ) / (k : ℚ)) * Adiff N (k - 1)) := by
  rw [Fk_eq_Ap hk1 hkN, Fk_neg_eq_Am hk1 hkN]; simp only [W, Adiff]; ring

private lemma Fk_sub_eq_Adiff_W {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    Fk N k - Fk_neg N k = ((N : ℚ) / (k : ℚ)) ^ 2 * (Adiff N (k - 1) + ((N : ℚ) / (k : ℚ)) * W N (k - 1)) := by
  rw [Fk_eq_Ap hk1 hkN, Fk_neg_eq_Am hk1 hkN]; simp only [W, Adiff]; ring

private def CopSet (p n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun t => ¬ p ∣ t)

private def Cp_cop (p s n : ℕ) : ℚ :=
  ∏ t ∈ CopSet p n, ((1 - (p : ℚ) ^ s / (t : ℚ)) ^ 2 * (1 + (p : ℚ) ^ s / (t : ℚ)))

private def Cm_cop (p s n : ℕ) : ℚ :=
  ∏ t ∈ CopSet p n, ((1 - (p : ℚ) ^ s / (t : ℚ)) * (1 + (p : ℚ) ^ s / (t : ℚ)) ^ 2)

private def E_cop (p s n : ℕ) : ℚ := (Cp_cop p s n + Cm_cop p s n) / 2
private def O_cop (p s n : ℕ) : ℚ := (Cp_cop p s n - Cm_cop p s n) / 2

private lemma Ap_split {p s m u : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hm : m < p ^ (s - 1)) (hu : u < p) :
    Ap (p ^ s) (p * m + u) = Ap (p ^ (s - 1)) m * Cp_cop p s (p * m + u) := by
  have hlt : p * m + u < p ^ s := by
    have hps : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
    rw [hps]; nlinarith
  rw [Ap_eq_prod hlt, Ap_eq_prod hm]
  simp only [Cp_cop, CopSet, Nat.cast_pow]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * m + u)) (fun t => p ∣ t)]
  congr 1
  have hps : (p : ℚ) ^ s = (p : ℚ) * (p : ℚ) ^ (s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine Finset.prod_bij (fun t _ => t / p) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    rcases ht.2 with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hp.pos]
    constructor
    · by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0; simp at ht
    · by_contra hgt
      have hle : p * (m + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
      nlinarith [hp.pos]
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    rcases ha.2 with ⟨qa, rfl⟩; rcases hb.2 with ⟨qb, rfl⟩
    rw [Nat.mul_div_cancel_left qa hp.pos, Nat.mul_div_cancel_left qb hp.pos] at hab
    rw [hab]
  · intro q hq
    rw [Finset.mem_Icc] at hq
    refine ⟨p * q, ?_, Nat.mul_div_cancel_left q hp.pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith [hp.pos], by nlinarith [hp.pos]⟩, dvd_mul_right p q⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht.2 with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hp.pos, Nat.cast_mul, hps]
    have hq0 : (q : ℚ) ≠ 0 := by
      have : 1 ≤ q := by by_contra h0; have hq0 : q = 0 := (by omega); subst hq0; simp at ht
      exact Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp0, hq0]

private lemma Am_split {p s m u : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hm : m < p ^ (s - 1)) (hu : u < p) :
    Am (p ^ s) (p * m + u) = Am (p ^ (s - 1)) m * Cm_cop p s (p * m + u) := by
  have hlt : p * m + u < p ^ s := by
    have hps : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
    rw [hps]; nlinarith
  rw [Am_eq_prod hlt, Am_eq_prod hm]
  simp only [Cm_cop, CopSet, Nat.cast_pow]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * m + u)) (fun t => p ∣ t)]
  congr 1
  have hps : (p : ℚ) ^ s = (p : ℚ) * (p : ℚ) ^ (s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine Finset.prod_bij (fun t _ => t / p) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    rcases ht.2 with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hp.pos]
    constructor
    · by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0; simp at ht
    · by_contra hgt
      have hle : p * (m + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
      nlinarith [hp.pos]
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    rcases ha.2 with ⟨qa, rfl⟩; rcases hb.2 with ⟨qb, rfl⟩
    rw [Nat.mul_div_cancel_left qa hp.pos, Nat.mul_div_cancel_left qb hp.pos] at hab
    rw [hab]
  · intro q hq
    rw [Finset.mem_Icc] at hq
    refine ⟨p * q, ?_, Nat.mul_div_cancel_left q hp.pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith [hp.pos], by nlinarith [hp.pos]⟩, dvd_mul_right p q⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht.2 with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hp.pos, Nat.cast_mul, hps]
    have hq0 : (q : ℚ) ≠ 0 := by
      have : 1 ≤ q := by by_contra h0; have hq0 : q = 0 := (by omega); subst hq0; simp at ht
      exact Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp0, hq0]

private lemma W_split {p s m u : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hm : m < p ^ (s - 1)) (hu : u < p) :
    W (p ^ s) (p * m + u) =
      W (p ^ (s - 1)) m * E_cop p s (p * m + u) + Adiff (p ^ (s - 1)) m * O_cop p s (p * m + u) := by
  simp only [W, Adiff, E_cop, O_cop]
  rw [Ap_split hp hs hm hu, Am_split hp hs hm hu]; ring

private lemma Adiff_split {p s m u : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hm : m < p ^ (s - 1)) (hu : u < p) :
    Adiff (p ^ s) (p * m + u) =
      Adiff (p ^ (s - 1)) m * E_cop p s (p * m + u) + W (p ^ (s - 1)) m * O_cop p s (p * m + u) := by
  simp only [W, Adiff, E_cop, O_cop]
  rw [Ap_split hp hs hm hu, Am_split hp hs hm hu]; ring

private lemma E_O_cop_approx {p s n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 1 ≤ s) :
    let H1C : ℚ := ∑ t ∈ CopSet p n, (t : ℚ)⁻¹
    let H2C : ℚ := ∑ t ∈ CopSet p n, ((t : ℚ)⁻¹) ^ 2
    PDiv p (2 * s) (E_cop p s n - 1) ∧
    PDiv p s (O_cop p s n) ∧
    PDiv p (3 * s) (O_cop p s n + (p : ℚ) ^ s * H1C) ∧
    PDiv p (4 * s) (E_cop p s n - 1 - (p : ℚ) ^ (2 * s) * (H1C ^ 2 - 3 * H2C) / 2) := by
  exact prod_apery_even_odd hp hp5 hs (CopSet p n) fun t ht =>
    coprime_of_not_dvd hp (Finset.mem_filter.mp ht).2

private lemma W_Adiff_pdiv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ s j, j < p ^ s → PDiv p 2 (W (p ^ s) j - 2) ∧ PDiv p 1 (Adiff (p ^ s) j) := by
  intro s
  induction s with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [pow_zero, W_zero, Adiff_zero, sub_self]
    exact ⟨PDiv.zero p 2, PDiv.zero p 1⟩
  | succ s ih =>
    intro j hj
    have hlt_m : j / p < p ^ s := by
      have : j < p * p ^ s := by simpa [pow_succ'] using hj
      exact Nat.div_lt_of_lt_mul this
    have hlt_u : j % p < p := Nat.mod_lt j hp.pos
    have hj_eq : j = p * (j / p) + j % p := (Nat.div_add_mod j p).symm
    rcases ih (j / p) hlt_m with ⟨hW, hA⟩
    rcases E_O_cop_approx (p := p) (s := s + 1) (n := p * (j / p) + j % p) hp hp5 (by omega) with ⟨hE2, hO1, _, _⟩
    have hW0 : PDiv p 0 (W (p ^ s) (j / p)) := by
      have := (hW.mono (by omega : 0 ≤ 2)).add hp (PDiv.intCast p 2)
      simpa using this
    have hE0 : PDiv p 0 (E_cop p (s + 1) (p * (j / p) + j % p)) := by
      have := (hE2.mono (by omega : 0 ≤ 2 * (s + 1))).add hp (PDiv.intCast p 1)
      simpa using this
    rw [hj_eq]
    constructor
    · rw [W_split hp (by omega) hlt_m hlt_u]
      simp only [Nat.add_sub_cancel]
      have hrew : W (p ^ s) (j / p) * E_cop p (s + 1) (p * (j / p) + j % p) +
            Adiff (p ^ s) (j / p) * O_cop p (s + 1) (p * (j / p) + j % p) - 2 =
          (W (p ^ s) (j / p) - 2) * E_cop p (s + 1) (p * (j / p) + j % p) +
          2 * (E_cop p (s + 1) (p * (j / p) + j % p) - 1) +
          Adiff (p ^ s) (j / p) * O_cop p (s + 1) (p * (j / p) + j % p) := by ring
      rw [hrew]
      have t1 : PDiv p 2 ((W (p ^ s) (j / p) - 2) * E_cop p (s + 1) (p * (j / p) + j % p)) := hW.mul_zero hE0
      have t2 : PDiv p 2 (2 * (E_cop p (s + 1) (p * (j / p) + j % p) - 1)) :=
        (PDiv.intCast p 2).zero_mul (hE2.mono (by omega))
      have t3 : PDiv p 2 (Adiff (p ^ s) (j / p) * O_cop p (s + 1) (p * (j / p) + j % p)) :=
        (hA.mul hO1).mono (by omega)
      exact (t1.add hp t2).add hp t3
    · rw [Adiff_split hp (by omega) hlt_m hlt_u]
      simp only [Nat.add_sub_cancel]
      have t1 : PDiv p 1 (Adiff (p ^ s) (j / p) * E_cop p (s + 1) (p * (j / p) + j % p)) := hA.mul_zero hE0
      have t2 : PDiv p 1 (W (p ^ s) (j / p) * O_cop p (s + 1) (p * (j / p) + j % p)) :=
        hW0.zero_mul (hO1.mono (by omega))
      exact t1.add hp t2

private lemma sum_range_p_h1_succ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 2 ((∑ u ∈ Finset.range p, h1 (u + 1)) + ((p : ℚ) - 1)) := by
  have hexact : (∑ u ∈ Finset.range p, h1 (u + 1)) =
      (p : ℚ) * (∑ t ∈ Finset.Ico 1 p, (t : ℚ)⁻¹) - ((p : ℚ) - 1) := by
    have hstep : ∀ u ∈ Finset.range p,
        h1 (u + 1) = ∑ t ∈ Finset.Ico 1 p, if t ≤ u then (t : ℚ)⁻¹ else 0 := by
      intro u hu; rw [Finset.mem_range] at hu
      simp only [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.Ico 1 p,
        (∑ u ∈ Finset.range p, if t ≤ u then (t : ℚ)⁻¹ else 0) = ((p : ℚ) - (t : ℚ)) * (t : ℚ)⁻¹ := by
      intro t ht; rw [Finset.mem_Ico] at ht
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range p).filter (fun u => t ≤ u)).card = p - t := by
        have hset : (Finset.range p).filter (fun u => t ≤ u) = Finset.Ico t p := by
          ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hset, Nat.card_Ico]
      rw [hcard, Nat.cast_sub (by omega : t ≤ p)]
    rw [Finset.sum_congr rfl hinner]
    have hterm : ∀ t ∈ Finset.Ico 1 p, ((p : ℚ) - (t : ℚ)) * (t : ℚ)⁻¹ = (p : ℚ) * (t : ℚ)⁻¹ - 1 := by
      intro t ht; rw [Finset.mem_Ico] at ht
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ht0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hexact]
  have hrew : (p : ℚ) * (∑ t ∈ Finset.Ico 1 p, (t : ℚ)⁻¹) - ((p : ℚ) - 1) + ((p : ℚ) - 1) =
      (p : ℚ) * (∑ t ∈ Finset.Ico 1 p, (t : ℚ)⁻¹) := by ring
  rw [hrew]
  exact ((PDiv.p p).mul (wolstenholme_H1 hp hp5)).mono (by omega)

private lemma sum_range_p_h2_succ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 2 (∑ u ∈ Finset.range p, h2 (u + 1)) := by
  have hexact : (∑ u ∈ Finset.range p, h2 (u + 1)) =
      (p : ℚ) * S2 p 1 - ∑ t ∈ Finset.Ico 1 p, (t : ℚ)⁻¹ := by
    have hstep : ∀ u ∈ Finset.range p,
        h2 (u + 1) = ∑ t ∈ Finset.Ico 1 p, if t ≤ u then ((t : ℚ)⁻¹) ^ 2 else 0 := by
      intro u hu; rw [Finset.mem_range] at hu
      simp only [h2, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.Ico 1 p,
        (∑ u ∈ Finset.range p, if t ≤ u then ((t : ℚ)⁻¹) ^ 2 else 0) = ((p : ℚ) - (t : ℚ)) * ((t : ℚ)⁻¹) ^ 2 := by
      intro t ht; rw [Finset.mem_Ico] at ht
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range p).filter (fun u => t ≤ u)).card = p - t := by
        have hset : (Finset.range p).filter (fun u => t ≤ u) = Finset.Ico t p := by
          ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hset, Nat.card_Ico]
      rw [hcard, Nat.cast_sub (by omega : t ≤ p)]
    rw [Finset.sum_congr rfl hinner]
    have hterm : ∀ t ∈ Finset.Ico 1 p,
        ((p : ℚ) - (t : ℚ)) * ((t : ℚ)⁻¹) ^ 2 = (p : ℚ) * ((t : ℚ)⁻¹) ^ 2 - (t : ℚ)⁻¹ := by
      intro t ht; rw [Finset.mem_Ico] at ht
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ht0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, S2, USet_one_eq_Ico hp]
  rw [hexact]
  have h1 : PDiv p 2 ((p : ℚ) * S2 p 1) := by
    have := (PDiv.p p).mul (sum_USet_inv_sq hp hp5 le_rfl)
    simpa [S2] using this
  exact h1.sub hp (wolstenholme_H1 hp hp5)

private lemma sum_range_p_h1_sq_sub_3h2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 2 ((∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) - (2 * (p : ℚ) - 2)) := by
  have htri : ∀ u ∈ Finset.range p,
      (h1 (u + 1)) ^ 2 - 3 * h2 (u + 1) =
      2 * (∑ b ∈ Finset.Ico 1 (u + 1), (b : ℚ)⁻¹ * h1 b) - 2 * h2 (u + 1) := by
    intro u _
    have h := two_mul_sum_Ico_triangular (fun j => (j : ℚ)⁻¹) (u + 1)
    simp only [h1, h2] at h ⊢
    linarith
  rw [Finset.sum_congr rfl htri, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hswap : (∑ u ∈ Finset.range p, ∑ b ∈ Finset.Ico 1 (u + 1), (b : ℚ)⁻¹ * h1 b) =
      (p : ℚ) * (∑ b ∈ Finset.Ico 1 p, (b : ℚ)⁻¹ * h1 b) - ∑ b ∈ Finset.Ico 1 p, h1 b := by
    have hstep : ∀ u ∈ Finset.range p,
        (∑ b ∈ Finset.Ico 1 (u + 1), (b : ℚ)⁻¹ * h1 b) =
        ∑ b ∈ Finset.Ico 1 p, if b ≤ u then (b : ℚ)⁻¹ * h1 b else 0 := by
      intro u hu; rw [Finset.mem_range] at hu
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext b; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ b ∈ Finset.Ico 1 p,
        (∑ u ∈ Finset.range p, if b ≤ u then (b : ℚ)⁻¹ * h1 b else 0) =
        ((p : ℚ) - (b : ℚ)) * ((b : ℚ)⁻¹ * h1 b) := by
      intro b hb; rw [Finset.mem_Ico] at hb
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range p).filter (fun u => b ≤ u)).card = p - b := by
        have hset : (Finset.range p).filter (fun u => b ≤ u) = Finset.Ico b p := by
          ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hset, Nat.card_Ico]
      rw [hcard, Nat.cast_sub (by omega : b ≤ p)]
    rw [Finset.sum_congr rfl hinner]
    have hterm : ∀ b ∈ Finset.Ico 1 p,
        ((p : ℚ) - (b : ℚ)) * ((b : ℚ)⁻¹ * h1 b) = (p : ℚ) * ((b : ℚ)⁻¹ * h1 b) - h1 b := by
      intro b hb; rw [Finset.mem_Ico] at hb
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hb0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hswap]
  have hM11 : PDiv p 1 (∑ b ∈ Finset.Ico 1 p, (b : ℚ)⁻¹ * h1 b) := by
    apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    rw [Nat.cast_ofNat]
    have h := two_mul_sum_Ico_triangular (fun j => (j : ℚ)⁻¹) p
    simp only [h1]
    rw [h]
    have hH1 := (wolstenholme_H1 hp hp5).pow 2
    have hH2 : PDiv p 1 (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 2) := by
      rw [← USet_one_eq_Ico hp]; exact sum_USet_inv_sq hp hp5 le_rfl
    exact (hH1.mono (by omega : 1 ≤ 2 * 2)).sub hp hH2
  have hsum_h1b : PDiv p 2 ((∑ b ∈ Finset.Ico 1 p, h1 b) + ((p : ℚ) - 1)) := by
    have hshift : (∑ u ∈ Finset.range p, h1 (u + 1)) =
        (∑ b ∈ Finset.Ico 1 p, h1 b) + h1 p := by
      have hpm1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hpm1]
      rw [Finset.sum_range_succ, ← hpm1]
      congr 1
      refine Finset.sum_bij (fun u _ => u + 1)
        (fun u hu => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hu; omega))
        (fun a _ b _ h => by omega)
        (fun b hb => ⟨b - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hb; omega), by rw [Finset.mem_Ico] at hb; omega⟩)
        (fun _ _ => rfl)
    have hsub1 := (sum_range_p_h1_succ hp hp5).sub hp (show PDiv p 2 (h1 p) from wolstenholme_H1 hp hp5)
    rw [hshift] at hsub1
    have heq : ((∑ b ∈ Finset.Ico 1 p, h1 b) + h1 p) + ((p : ℚ) - 1) - h1 p =
        (∑ b ∈ Finset.Ico 1 p, h1 b) + ((p : ℚ) - 1) := by ring
    rwa [heq] at hsub1
  have hpM11 : PDiv p 2 ((p : ℚ) * ∑ b ∈ Finset.Ico 1 p, (b : ℚ)⁻¹ * h1 b) := by
    simpa using (PDiv.p p).mul hM11
  have hrew : 2 * ((p : ℚ) * (∑ b ∈ Finset.Ico 1 p, (b : ℚ)⁻¹ * h1 b) - ∑ b ∈ Finset.Ico 1 p, h1 b) -
      2 * (∑ u ∈ Finset.range p, h2 (u + 1)) - (2 * (p : ℚ) - 2) =
      ((2 : ℤ) : ℚ) * ((p : ℚ) * ∑ b ∈ Finset.Ico 1 p, (b : ℚ)⁻¹ * h1 b) -
      ((2 : ℤ) : ℚ) * ((∑ b ∈ Finset.Ico 1 p, h1 b) + ((p : ℚ) - 1)) -
      ((2 : ℤ) : ℚ) * (∑ u ∈ Finset.range p, h2 (u + 1)) := by push_cast; ring
  rw [hrew]
  exact (((PDiv.intCast p 2).zero_mul hpM11).sub hp ((PDiv.intCast p 2).zero_mul hsum_h1b)).sub hp
    ((PDiv.intCast p 2).zero_mul (sum_range_p_h2_succ hp hp5))

private lemma Y1_cong {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 3 (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ)) := by
  simp only [Ys, pow_one]
  have hterm : ∀ u ∈ Finset.range p, Adiff p u = 2 * O_cop p 1 u := by
    intro u hu; rw [Finset.mem_range] at hu
    have h := Adiff_split (p := p) (s := 1) (m := 0) (u := u) hp le_rfl (by simp) hu
    simp only [pow_one, mul_zero, zero_add, Nat.sub_self, pow_zero, Adiff_zero, zero_mul, W_zero] at h
    exact h
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hCop_eq : ∀ u ∈ Finset.range p, CopSet p u = Finset.Ico 1 (u + 1) := by
    intro u hu; rw [Finset.mem_range] at hu
    ext t; simp only [CopSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · intro h; omega
    · intro h; refine ⟨by omega, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
  have hdiff : PDiv p 3 ((∑ u ∈ Finset.range p, O_cop p 1 u) + (p : ℚ) * ∑ u ∈ Finset.range p, h1 (u + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply PDiv.sum hp; intro u hu
    have hO := (E_O_cop_approx (p := p) (s := 1) (n := u) hp hp5 le_rfl).2.2.1
    simpa [hCop_eq u hu, h1, pow_one] using hO
  have hsum := (PDiv.p p).mul (sum_range_p_h1_succ hp hp5)
  have hcomb := (PDiv.intCast p 2).zero_mul (hdiff.sub hp (by simpa [show 1 + 2 = 3 by omega] using hsum))
  have heq : ((2 : ℤ) : ℚ) * ((∑ u ∈ Finset.range p, O_cop p 1 u) + (p : ℚ) * (∑ u ∈ Finset.range p, h1 (u + 1)) -
      (p : ℚ) * ((∑ u ∈ Finset.range p, h1 (u + 1)) + ((p : ℚ) - 1))) =
      2 * (∑ u ∈ Finset.range p, O_cop p 1 u) - 2 * ((p : ℚ) - 1) * (p : ℚ) := by push_cast; ring
  rwa [heq] at hcomb

private lemma X1_cong {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 4 (Xs p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ) ^ 2) := by
  simp only [Xs, pow_one]
  have hterm : ∀ u ∈ Finset.range p, W p u - 2 = 2 * (E_cop p 1 u - 1) := by
    intro u hu; rw [Finset.mem_range] at hu
    have h := W_split (p := p) (s := 1) (m := 0) (u := u) hp le_rfl (by simp) hu
    simp only [pow_one, mul_zero, zero_add, Nat.sub_self, pow_zero, W_zero, Adiff_zero, zero_mul, add_zero] at h
    rw [h]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hCop_eq : ∀ u ∈ Finset.range p, CopSet p u = Finset.Ico 1 (u + 1) := by
    intro u hu; rw [Finset.mem_range] at hu
    ext t; simp only [CopSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · intro h; omega
    · intro h; refine ⟨by omega, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
  have hdiff : PDiv p 4 ((2 * ∑ u ∈ Finset.range p, (E_cop p 1 u - 1)) -
      (p : ℚ) ^ 2 * ∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp; intro u hu
    have hE := (E_O_cop_approx (p := p) (s := 1) (n := u) hp hp5 le_rfl).2.2.2
    have h2E := (PDiv.intCast p 2).zero_mul hE
    have heq : ((2 : ℤ) : ℚ) * (E_cop p 1 u - 1 - (p : ℚ) ^ (2 * 1) *
        ((∑ t ∈ CopSet p u, (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p u, ((t : ℚ)⁻¹) ^ 2) / 2) =
        2 * (E_cop p 1 u - 1) - (p : ℚ) ^ 2 * ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1)) := by
      rw [hCop_eq u hu]; simp only [h1, h2]; push_cast; ring
    rw [heq] at h2E
    simpa using h2E
  have hsum := (PDiv.pow_p p 2).mul (sum_range_p_h1_sq_sub_3h2 hp hp5)
  rw [show 2 + 2 = 4 by omega] at hsum
  have hcomb := hdiff.add hp hsum
  have heq : (2 * ∑ u ∈ Finset.range p, (E_cop p 1 u - 1)) -
      (p : ℚ) ^ 2 * (∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) +
      (p : ℚ) ^ 2 * ((∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) - (2 * (p : ℚ) - 2)) =
      2 * (∑ u ∈ Finset.range p, (E_cop p 1 u - 1)) - 2 * ((p : ℚ) - 1) * (p : ℚ) ^ 2 := by ring
  rwa [heq] at hcomb

private lemma sum_CopSet_split {p u : ℕ} (m : ℕ) (_hp : p.Prime) (hu : u < p) (f : ℕ → ℚ) :
    (∑ t ∈ CopSet p (p * m + u), f t) =
      (∑ t ∈ USet p m 1, f t) + ∑ v ∈ Finset.Ico 1 (u + 1), f (p * m + v) := by
  have hdisj : Disjoint (USet p m 1) ((Finset.Ico 1 (u + 1)).image (fun v => p * m + v)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_USet, pow_one, mul_comm] at hx1
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨v, hv, rfl⟩
    rw [Finset.mem_Ico] at hv; omega
  have hunion : CopSet p (p * m + u) =
      USet p m 1 ∪ (Finset.Ico 1 (u + 1)).image (fun v => p * m + v) := by
    ext x
    simp only [CopSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, mem_USet, pow_one,
      Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hnd⟩
      by_cases hlt : x < m * p
      · exact Or.inl ⟨hlt, hnd⟩
      · right
        have hpm_le : p * m ≤ x := by rw [mul_comm] at hlt; omega
        refine ⟨x - p * m, ⟨?_, by omega⟩, by omega⟩
        by_contra h0
        have heq : x = p * m := by omega
        exact hnd (heq ▸ dvd_mul_right p m)
    · rintro (⟨hlt, hnd⟩ | ⟨v, ⟨hv1, hvu⟩, rfl⟩)
      · have hpm_gt : x < p * m := by rw [mul_comm]; exact hlt
        refine ⟨⟨?_, by omega⟩, hnd⟩
        by_contra h0; have : x = 0 := by omega
        exact hnd (this ▸ dvd_zero p)
      · refine ⟨⟨by omega, by omega⟩, fun hd => ?_⟩
        have hv_dvd : p ∣ v := (Nat.dvd_add_right (dvd_mul_right p m)).mp hd
        have := Nat.le_of_dvd (by omega) hv_dvd; omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image]
  intro a _ b _ hab; exact Nat.add_left_cancel hab

private lemma H1_cop_approx {p m u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : u < p) :
    PDiv p 1 ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) - h1 (u + 1)) ∧
    PDiv p 2 ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) - (h1 (u + 1) - (p : ℚ) * (m : ℚ) * h2 (u + 1))) ∧
    PDiv p 1 ((∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2) - h2 (u + 1)) := by
  have hE1 : PDiv p 2 (E1 p m) := by
    have := E1_pdiv_bound (p := p) (m := m) (v := 0) hp hp5
    simpa using this
  have hsplit1 := sum_CopSet_split m hp hu (fun t => (t : ℚ)⁻¹)
  have hsplit2 := sum_CopSet_split m hp hu (fun t => ((t : ℚ)⁻¹) ^ 2)
  have h2_approx : PDiv p 2 ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) -
      (h1 (u + 1) - (p : ℚ) * (m : ℚ) * h2 (u + 1))) := by
    rw [hsplit1]
    have hrew : (∑ t ∈ USet p m 1, (t : ℚ)⁻¹) + (∑ v ∈ Finset.Ico 1 (u + 1), ((p * m + v : ℕ) : ℚ)⁻¹) -
        (h1 (u + 1) - (p : ℚ) * (m : ℚ) * h2 (u + 1)) =
        E1 p m + ∑ v ∈ Finset.Ico 1 (u + 1),
          (((p * m + v : ℕ) : ℚ)⁻¹ - (v : ℚ)⁻¹ + (p : ℚ) * (m : ℚ) * ((v : ℚ)⁻¹) ^ 2) := by
      simp only [E1, h1, h2, Finset.mul_sum]
      have : (∑ t ∈ USet p m 1, (t : ℚ)⁻¹) + (∑ v ∈ Finset.Ico 1 (u + 1), ((p * m + v : ℕ) : ℚ)⁻¹) -
          ((∑ v ∈ Finset.Ico 1 (u + 1), (v : ℚ)⁻¹) - ∑ v ∈ Finset.Ico 1 (u + 1), (p : ℚ) * (m : ℚ) * ((v : ℚ)⁻¹) ^ 2) =
          (∑ t ∈ USet p m 1, (t : ℚ)⁻¹) +
          ((∑ v ∈ Finset.Ico 1 (u + 1), ((p * m + v : ℕ) : ℚ)⁻¹) - (∑ v ∈ Finset.Ico 1 (u + 1), (v : ℚ)⁻¹) +
            ∑ v ∈ Finset.Ico 1 (u + 1), (p : ℚ) * (m : ℚ) * ((v : ℚ)⁻¹) ^ 2) := by ring
      rw [this, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hrew]
    apply hE1.add hp
    apply PDiv.sum hp; intro v hv; rw [Finset.mem_Ico] at hv
    have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpmv0 : ((p * m + v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcv : Nat.Coprime v p := coprime_of_not_dvd hp fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hcpmv : Nat.Coprime (p * m + v) p := coprime_of_not_dvd hp fun hd => by
      have hv_dvd : p ∣ v := (Nat.dvd_add_right (dvd_mul_right p m)).mp hd
      have := Nat.le_of_dvd (by omega) hv_dvd; omega
    have hrew_v : ((p * m + v : ℕ) : ℚ)⁻¹ - (v : ℚ)⁻¹ + (p : ℚ) * (m : ℚ) * ((v : ℚ)⁻¹) ^ 2 =
        (p : ℚ) ^ 2 * (m : ℚ) ^ 2 / (((v ^ 2 * (p * m + v) : ℕ) : ℚ)) := by
      push_cast; field_simp [hv0, hpmv0]; ring
    rw [hrew_v]
    have hm2 : PDiv p 0 ((m : ℚ) ^ 2) := PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)
    exact ((PDiv.pow_p p 2).mul_zero hm2).div_nat_coprime ((hcv.pow_left 2).mul_left hcpmv)
  have h1p : PDiv p 1 ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) - h1 (u + 1)) := by
    have hpm : PDiv p 1 ((p : ℚ) * (m : ℚ) * h2 (u + 1)) := by
      have h1m : PDiv p 1 ((p : ℚ) * (m : ℚ)) := (PDiv.p p).mul_zero (PDiv.natCast p m)
      exact h1m.mul_zero (h2_pdiv_zero hp (by omega))
    have hcomb := (h2_approx.mono (by omega : 1 ≤ 2)).sub hp hpm
    have heq : (∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) - (h1 (u + 1) - (p : ℚ) * (m : ℚ) * h2 (u + 1)) -
        (p : ℚ) * (m : ℚ) * h2 (u + 1) = (∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) - h1 (u + 1) := by ring
    rwa [heq] at hcomb
  have hsq : PDiv p 1 ((∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2) - h2 (u + 1)) := by
    rw [hsplit2]
    have hUS2 : PDiv p 1 (∑ t ∈ USet p m 1, ((t : ℚ)⁻¹) ^ 2) := by
      have hb := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := 1) hp hp5 le_rfl).mono (by omega : 1 ≤ 2 * 1)
      have hmS := (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 le_rfl)
      simpa [S2] using hb.add hp hmS
    have hrew : (∑ t ∈ USet p m 1, ((t : ℚ)⁻¹) ^ 2) +
        (∑ v ∈ Finset.Ico 1 (u + 1), (((p * m + v : ℕ) : ℚ)⁻¹) ^ 2) - h2 (u + 1) =
        (∑ t ∈ USet p m 1, ((t : ℚ)⁻¹) ^ 2) +
        ∑ v ∈ Finset.Ico 1 (u + 1), ((((p * m + v : ℕ) : ℚ)⁻¹) ^ 2 - ((v : ℚ)⁻¹) ^ 2) := by
      simp only [h2]; rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    rw [hrew]
    apply hUS2.add hp
    apply PDiv.sum hp; intro v hv; rw [Finset.mem_Ico] at hv
    have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpmv0 : ((p * m + v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcv : Nat.Coprime v p := coprime_of_not_dvd hp fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hcpmv : Nat.Coprime (p * m + v) p := coprime_of_not_dvd hp fun hd => by
      have hv_dvd : p ∣ v := (Nat.dvd_add_right (dvd_mul_right p m)).mp hd
      have := Nat.le_of_dvd (by omega) hv_dvd; omega
    have hrew_v : (((p * m + v : ℕ) : ℚ)⁻¹) ^ 2 - ((v : ℚ)⁻¹) ^ 2 =
        (p : ℚ) * (-(m : ℚ) * (2 * (v : ℚ) + (p : ℚ) * (m : ℚ))) / (((v ^ 2 * (p * m + v) ^ 2 : ℕ) : ℚ)) := by
      push_cast; field_simp [hv0, hpmv0]; ring
    rw [hrew_v]
    have hpoly : PDiv p 0 (-(m : ℚ) * (2 * (v : ℚ) + (p : ℚ) * (m : ℚ))) :=
      PDiv.of_int_eq (-(m : ℤ) * (2 * (v : ℤ) + (p : ℤ) * (m : ℤ))) (by push_cast; ring)
    exact ((PDiv.p p).mul_zero hpoly).div_nat_coprime ((hcv.pow_left 2).mul_left (hcpmv.pow_left 2))
  exact ⟨h1p, h2_approx, hsq⟩

private lemma sum_u_O_cong {p s m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 1 ≤ s) :
    PDiv p (s + 2) ((∑ u ∈ Finset.range p, O_cop p s (p * m + u)) - ((p : ℚ) - 1) * (p : ℚ) ^ s) := by
  have hO_main : PDiv p (s + 2) ((∑ u ∈ Finset.range p, O_cop p s (p * m + u)) +
      (p : ℚ) ^ s * ∑ u ∈ Finset.range p, (∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply PDiv.sum hp; intro u _
    have hO := (E_O_cop_approx (p := p) (s := s) (n := p * m + u) hp hp5 hs).2.2.1
    exact hO.mono (by omega : s + 2 ≤ 3 * s)
  have hH1_sum : PDiv p 2 ((∑ u ∈ Finset.range p, ∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) + ((p : ℚ) - 1)) := by
    have hdiff : PDiv p 2 ((∑ u ∈ Finset.range p, ∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) -
        ((∑ u ∈ Finset.range p, h1 (u + 1)) - (p : ℚ) * (m : ℚ) * ∑ u ∈ Finset.range p, h2 (u + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro u hu
      exact (H1_cop_approx hp hp5 (Finset.mem_range.mp hu)).2.1
    have hpmH2 : PDiv p 2 ((p : ℚ) * (m : ℚ) * ∑ u ∈ Finset.range p, h2 (u + 1)) := by
      have h0 : PDiv p 0 ((p : ℚ) * (m : ℚ)) := PDiv.of_int_eq ((p : ℤ) * (m : ℤ)) (by push_cast; ring)
      exact h0.zero_mul (sum_range_p_h2_succ hp hp5)
    have hcomb := (hdiff.sub hp hpmH2).add hp (sum_range_p_h1_succ hp hp5)
    have heq : (∑ u ∈ Finset.range p, ∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) -
        ((∑ u ∈ Finset.range p, h1 (u + 1)) - (p : ℚ) * (m : ℚ) * ∑ u ∈ Finset.range p, h2 (u + 1)) -
        (p : ℚ) * (m : ℚ) * ∑ u ∈ Finset.range p, h2 (u + 1) +
        ((∑ u ∈ Finset.range p, h1 (u + 1)) + ((p : ℚ) - 1)) =
        (∑ u ∈ Finset.range p, ∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) + ((p : ℚ) - 1) := by ring
    rwa [heq] at hcomb
  have h2 := (PDiv.pow_p p s).mul hH1_sum
  have hcomb := hO_main.sub hp h2
  have heq : (∑ u ∈ Finset.range p, O_cop p s (p * m + u)) +
      (p : ℚ) ^ s * (∑ u ∈ Finset.range p, ∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) -
      (p : ℚ) ^ s * ((∑ u ∈ Finset.range p, ∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) + ((p : ℚ) - 1)) =
      (∑ u ∈ Finset.range p, O_cop p s (p * m + u)) - ((p : ℚ) - 1) * (p : ℚ) ^ s := by ring
  rwa [heq] at hcomb

private lemma sum_u_E_sub_one_cong {p s m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 1 ≤ s) :
    PDiv p (2 * s + 1) (2 * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) + 2 * (p : ℚ) ^ (2 * s)) := by
  have hE_main : PDiv p (2 * s + 1) (2 * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) -
      (p : ℚ) ^ (2 * s) * ∑ u ∈ Finset.range p,
        ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp; intro u _
    have hE := (E_O_cop_approx (p := p) (s := s) (n := p * m + u) hp hp5 hs).2.2.2
    have h2E := ((PDiv.intCast p 2).zero_mul hE).mono (by omega : 2 * s + 1 ≤ 4 * s)
    have heq : ((2 : ℤ) : ℚ) * (E_cop p s (p * m + u) - 1 - (p : ℚ) ^ (2 * s) *
        ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2) / 2) =
        2 * (E_cop p s (p * m + u) - 1) - (p : ℚ) ^ (2 * s) *
          ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2) := by
      push_cast; ring
    rwa [heq] at h2E
  have hdiff : PDiv p 1 ((∑ u ∈ Finset.range p,
        ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2)) + 2) := by
    have hstep : PDiv p 1 ((∑ u ∈ Finset.range p,
          ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2)) -
        ∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) := by
      rw [← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro u hu
      have hu' := Finset.mem_range.mp hu
      rcases H1_cop_approx (p := p) (m := m) (u := u) hp hp5 hu' with ⟨h1c, _, h2c⟩
      have hH1_0 : PDiv p 0 (∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) :=
        PDiv.sum hp _ _ fun t ht => PDiv.inv_nat_coprime (coprime_of_not_dvd hp (Finset.mem_filter.mp ht).2)
      have hsq_d : PDiv p 1 ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - (h1 (u + 1)) ^ 2) := by
        have hrew : (∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - (h1 (u + 1)) ^ 2 =
            ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) - h1 (u + 1)) *
            ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) + h1 (u + 1)) := by ring
        rw [hrew]; exact h1c.mul_zero (hH1_0.add hp (h1_pdiv_zero hp (by omega)))
      have hrew : ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2) -
          ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1)) =
          ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - (h1 (u + 1)) ^ 2) -
          ((3 : ℤ) : ℚ) * ((∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2) - h2 (u + 1)) := by push_cast; ring
      rw [hrew]; exact hsq_d.sub hp ((PDiv.intCast p 3).zero_mul h2c)
    have hbase : PDiv p 1 ((∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) + 2) := by
      have h2p : PDiv p 1 (2 * (p : ℚ)) := by
        simpa using (PDiv.intCast p 2).zero_mul (PDiv.p p)
      have hcomb := ((sum_range_p_h1_sq_sub_3h2 hp hp5).mono (by omega : 1 ≤ 2)).add hp h2p
      have heq : (∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) - (2 * (p : ℚ) - 2) + 2 * (p : ℚ) =
          (∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) + 2 := by ring
      rwa [heq] at hcomb
    have hcomb := hstep.add hp hbase
    have heq : ((∑ u ∈ Finset.range p, ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 -
          3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2)) -
        ∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) +
        ((∑ u ∈ Finset.range p, ((h1 (u + 1)) ^ 2 - 3 * h2 (u + 1))) + 2) =
        (∑ u ∈ Finset.range p, ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 -
          3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2)) + 2 := by ring
    rwa [heq] at hcomb
  have h2 := (PDiv.pow_p p (2 * s)).mul hdiff
  have hcomb := hE_main.add hp h2
  have heq : 2 * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) -
      (p : ℚ) ^ (2 * s) * (∑ u ∈ Finset.range p,
        ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2)) +
      (p : ℚ) ^ (2 * s) * ((∑ u ∈ Finset.range p,
        ((∑ t ∈ CopSet p (p * m + u), (t : ℚ)⁻¹) ^ 2 - 3 * ∑ t ∈ CopSet p (p * m + u), ((t : ℚ)⁻¹) ^ 2)) + 2) =
      2 * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) + 2 * (p : ℚ) ^ (2 * s) := by ring
  rwa [heq] at hcomb

private lemma sum_range_p_mul_split {p M : ℕ} (hp : p.Prime) (f : ℕ → ℚ) :
    (∑ j ∈ Finset.range (p * M), f j) = ∑ m ∈ Finset.range M, ∑ u ∈ Finset.range p, f (p * m + u) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun j _ => (j / p, j % p)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.div_lt_of_lt_mul hj, Nat.mod_lt j hp.pos⟩
  · intro a _ b _ hab
    have h1 : a / p = b / p := congrArg Prod.fst hab
    have h2 : a % p = b % p := congrArg Prod.snd hab
    have ha := Nat.div_add_mod a p
    have hb := Nat.div_add_mod b p
    rw [← ha, ← hb, h1, h2]
  · intro ⟨m, u⟩ hmu
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmu
    refine ⟨p * m + u, Finset.mem_range.mpr (by nlinarith [hp.pos]), ?_⟩
    ext
    · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hmu.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmu.2]
  · intro j _; rw [Nat.div_add_mod]

private lemma Ys_step {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 2 ≤ s) :
    PDiv p (s + 1) (Ys p s - (p : ℚ) * Ys p (s - 1)) := by
  simp only [Ys]
  have hps : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hps, sum_range_p_mul_split hp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Split into ∑_m (Adiff(p^(s-1),m) * ∑_u (E - 1) + (W(p^(s-1),m) - 2) * ∑_u O + 2 * (∑_u O - (p-1)*p^s)) + 2*p^(s-1)*(p-1)*p^s
  have hmain : PDiv p (s + 1)
      ((∑ m ∈ Finset.range (p ^ (s - 1)),
          ((∑ u ∈ Finset.range p, Adiff (p ^ s) (p * m + u)) - (p : ℚ) * Adiff (p ^ (s - 1)) m)) -
       2 * (p : ℚ) ^ (s - 1) * ((p : ℚ) - 1) * (p : ℚ) ^ s) := by
    have hconst : 2 * (p : ℚ) ^ (s - 1) * ((p : ℚ) - 1) * (p : ℚ) ^ s =
        ∑ _m ∈ Finset.range (p ^ (s - 1)), (2 * ((p : ℚ) - 1) * (p : ℚ) ^ s) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hconst, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp; intro m hm; rw [Finset.mem_range] at hm
    have hsp : ∀ u ∈ Finset.range p, Adiff (p ^ s) (p * m + u) =
        Adiff (p ^ (s - 1)) m * E_cop p s (p * m + u) + W (p ^ (s - 1)) m * O_cop p s (p * m + u) :=
      fun u hu => Adiff_split hp (by omega) hm (Finset.mem_range.mp hu)
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hrew : (Adiff (p ^ (s - 1)) m * ∑ u ∈ Finset.range p, E_cop p s (p * m + u)) +
        (W (p ^ (s - 1)) m * ∑ u ∈ Finset.range p, O_cop p s (p * m + u)) -
        (p : ℚ) * Adiff (p ^ (s - 1)) m - 2 * ((p : ℚ) - 1) * (p : ℚ) ^ s =
        Adiff (p ^ (s - 1)) m * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) +
        (W (p ^ (s - 1)) m - 2) * (∑ u ∈ Finset.range p, O_cop p s (p * m + u)) +
        ((2 : ℤ) : ℚ) * ((∑ u ∈ Finset.range p, O_cop p s (p * m + u)) - ((p : ℚ) - 1) * (p : ℚ) ^ s) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hrew]
    rcases W_Adiff_pdiv hp hp5 (s - 1) m hm with ⟨hW, hA⟩
    have hE_sum : PDiv p (2 * s) (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) :=
      PDiv.sum hp _ _ fun u _ => (E_O_cop_approx (p := p) (s := s) (n := p * m + u) hp hp5 (by omega)).1
    have hO_sum : PDiv p s (∑ u ∈ Finset.range p, O_cop p s (p * m + u)) :=
      PDiv.sum hp _ _ fun u _ => (E_O_cop_approx (p := p) (s := s) (n := p * m + u) hp hp5 (by omega)).2.1
    have t1 : PDiv p (s + 1) (Adiff (p ^ (s - 1)) m * ∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) :=
      (hA.mul hE_sum).mono (by omega)
    have t2 : PDiv p (s + 1) ((W (p ^ (s - 1)) m - 2) * ∑ u ∈ Finset.range p, O_cop p s (p * m + u)) :=
      (hW.mul hO_sum).mono (by omega)
    have t3 : PDiv p (s + 1) (((2 : ℤ) : ℚ) * ((∑ u ∈ Finset.range p, O_cop p s (p * m + u)) - ((p : ℚ) - 1) * (p : ℚ) ^ s)) :=
      ((PDiv.intCast p 2).zero_mul (sum_u_O_cong hp hp5 (by omega))).mono (by omega)
    exact (t1.add hp t2).add hp t3
  have hconst_p : PDiv p (s + 1) (2 * (p : ℚ) ^ (s - 1) * ((p : ℚ) - 1) * (p : ℚ) ^ s) := by
    have h0 : PDiv p 0 (2 * ((p : ℚ) - 1)) := PDiv.of_int_eq (2 * ((p : ℤ) - 1)) (by push_cast; ring)
    have hpow : PDiv p (2 * s - 1) ((p : ℚ) ^ (s - 1) * (p : ℚ) ^ s) := by
      have hm := (PDiv.pow_p p (s - 1)).mul (PDiv.pow_p p s)
      rwa [show s - 1 + s = 2 * s - 1 by omega] at hm
    have hrew : 2 * (p : ℚ) ^ (s - 1) * ((p : ℚ) - 1) * (p : ℚ) ^ s =
        (2 * ((p : ℚ) - 1)) * ((p : ℚ) ^ (s - 1) * (p : ℚ) ^ s) := by ring
    rw [hrew]; exact (h0.zero_mul hpow).mono (by omega)
  have hcomb := hmain.add hp hconst_p
  have heq : ((∑ m ∈ Finset.range (p ^ (s - 1)),
        ((∑ u ∈ Finset.range p, Adiff (p ^ s) (p * m + u)) - (p : ℚ) * Adiff (p ^ (s - 1)) m)) -
      2 * (p : ℚ) ^ (s - 1) * ((p : ℚ) - 1) * (p : ℚ) ^ s) +
      2 * (p : ℚ) ^ (s - 1) * ((p : ℚ) - 1) * (p : ℚ) ^ s =
      ∑ m ∈ Finset.range (p ^ (s - 1)),
        ((∑ u ∈ Finset.range p, Adiff (p ^ s) (p * m + u)) - (p : ℚ) * Adiff (p ^ (s - 1)) m) := by ring
  rw [heq] at hcomb; rwa [← hps]

private lemma Ys_pdiv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ s, 1 ≤ s → PDiv p s (Ys p s) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      have h1 := (Y1_cong hp hp5).mono (by omega : 1 ≤ 3)
      have h2 : PDiv p 1 (2 * ((p : ℚ) - 1) * (p : ℚ)) := by
        have h0 : PDiv p 0 (2 * ((p : ℚ) - 1)) := PDiv.of_int_eq (2 * ((p : ℤ) - 1)) (by push_cast; ring)
        exact h0.zero_mul (PDiv.p p)
      simpa using h1.add hp h2
    · have hst := (Ys_step (p := p) (s := s + 1) hp hp5 (by omega)).mono (by omega : s + 1 ≤ s + 1 + 1)
      simp only [Nat.add_sub_cancel] at hst
      have hpY : PDiv p (s + 1) ((p : ℚ) * Ys p s) := by
        have := (PDiv.p p).mul (ih (by omega))
        rwa [show 1 + s = s + 1 by omega] at this
      simpa using hst.add hp hpY

private lemma Y2_cong {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 3 (Ys p 2 + 2 * (p : ℚ) ^ 2) := by
  have hst := Ys_step (p := p) (s := 2) hp hp5 le_rfl
  simp only [show 2 - 1 = 1 by norm_num, show 2 + 1 = 3 by norm_num] at hst
  have h1 : PDiv p 3 ((p : ℚ) * (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ))) :=
    ((PDiv.p p).mul (Y1_cong hp hp5)).mono (by omega)
  have h2 : PDiv p 3 (2 * (p : ℚ) ^ 3) := by
    have := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p 3); push_cast at this; exact this
  have hcomb := (hst.add hp h1).add hp h2
  have heq : (Ys p 2 - (p : ℚ) * Ys p 1) + (p : ℚ) * (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ)) + 2 * (p : ℚ) ^ 3 =
      Ys p 2 + 2 * (p : ℚ) ^ 2 := by ring
  rwa [heq] at hcomb

private lemma sum_range_p_pow_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ u ∈ Finset.range p, (u : ℚ)) ∧
    PDiv p 1 (∑ u ∈ Finset.range p, (u : ℚ) ^ 2) := by
  have h1 : (∑ u ∈ Finset.range p, (u : ℚ)) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
    have hnat : 2 * (∑ u ∈ Finset.range p, u) = p * (p - 1) := by
      have := Finset.sum_range_id_mul_two p; linarith
    have hQ : 2 * (∑ u ∈ Finset.range p, (u : ℚ)) = (p : ℚ) * ((p : ℚ) - 1) := by
      have : ((2 * ∑ u ∈ Finset.range p, u : ℕ) : ℚ) = ((p * (p - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at this; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this; exact this
    linarith
  have h2 : (∑ u ∈ Finset.range p, (u : ℚ) ^ 2) = (p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / 6 := by
    have hind : ∀ n : ℕ, 6 * (∑ u ∈ Finset.range n, (u : ℚ) ^ 2) =
        (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    linarith [hind p]
  constructor
  · rw [h1]
    have h0 : PDiv p 0 ((p : ℚ) - 1) := PDiv.of_int_eq ((p : ℤ) - 1) (by push_cast; ring)
    exact ((PDiv.p p).mul_zero h0).div_nat_coprime (coprime_two_of_ge_five hp hp5)
  · rw [h2]
    have h0 : PDiv p 0 (((p : ℚ) - 1) * (2 * (p : ℚ) - 1)) :=
      PDiv.of_int_eq (((p : ℤ) - 1) * (2 * (p : ℤ) - 1)) (by push_cast; ring)
    have hcop6 : Nat.Coprime 6 p := by
      simpa [show (6 : ℕ) = 2 * 3 by norm_num] using
        (coprime_two_of_ge_five hp hp5).mul_left (coprime_three_of_ge_five hp hp5)
    have hrew : (p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / 6 =
        (p : ℚ) * (((p : ℚ) - 1) * (2 * (p : ℚ) - 1)) / (6 : ℕ) := by push_cast; ring
    rw [hrew]; exact ((PDiv.p p).mul_zero h0).div_nat_coprime hcop6

private lemma Ys_weighted_pdiv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ s, 1 ≤ s → ∀ k, k ≤ 2 → PDiv p s (∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j * (j : ℚ) ^ k) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro k hk
    by_cases hs0 : s = 0
    · subst hs0
      apply PDiv.sum hp; intro j hj
      exact (W_Adiff_pdiv hp hp5 1 j (Finset.mem_range.mp hj)).2.mul_zero
        ((PDiv.natCast p j).pow k)
    · have hs1 : 1 ≤ s := by omega
      by_cases hk0 : k = 0
      · subst hk0; simpa [Ys] using Ys_pdiv hp hp5 (s + 1) (by omega)
      · have hps : p ^ (s + 1) = p * p ^ s := pow_succ' p s
        rw [hps, sum_range_p_mul_split hp]
        -- Replace Adiff(p^(s+1), p*m + u) with Adiff(p^s, m) (error has PDiv p (s+1) term-by-term!)
        have herr : PDiv p (s + 1)
            ((∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
                Adiff (p ^ (s + 1)) (p * m + u) * ((p * m + u : ℕ) : ℚ) ^ k) -
             (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
                Adiff (p ^ s) m * ((p * m + u : ℕ) : ℚ) ^ k)) := by
          rw [← Finset.sum_sub_distrib]
          apply PDiv.sum hp; intro m hm; rw [← Finset.sum_sub_distrib]
          apply PDiv.sum hp; intro u hu
          rw [Finset.mem_range] at hm hu
          rw [Adiff_split hp (by omega) hm hu, Nat.add_sub_cancel]
          have hrew : (Adiff (p ^ s) m * E_cop p (s + 1) (p * m + u) + W (p ^ s) m * O_cop p (s + 1) (p * m + u)) *
                ((p * m + u : ℕ) : ℚ) ^ k - Adiff (p ^ s) m * ((p * m + u : ℕ) : ℚ) ^ k =
              (Adiff (p ^ s) m * (E_cop p (s + 1) (p * m + u) - 1) +
                W (p ^ s) m * O_cop p (s + 1) (p * m + u)) * ((p * m + u : ℕ) : ℚ) ^ k := by ring
          rw [hrew]
          rcases W_Adiff_pdiv hp hp5 s m hm with ⟨hW, hA⟩
          rcases E_O_cop_approx (p := p) (s := s + 1) (n := p * m + u) hp hp5 (by omega) with ⟨hE2, hO1, _, _⟩
          have hW0 : PDiv p 0 (W (p ^ s) m) := by
            simpa using (hW.mono (by omega : 0 ≤ 2)).add hp (PDiv.intCast p 2)
          have h1 : PDiv p (s + 1) (Adiff (p ^ s) m * (E_cop p (s + 1) (p * m + u) - 1)) :=
            (hA.mul hE2).mono (by omega)
          have h2 : PDiv p (s + 1) (W (p ^ s) m * O_cop p (s + 1) (p * m + u)) := hW0.zero_mul hO1
          exact (h1.add hp h2).mul_zero ((PDiv.natCast p (p * m + u)).pow k)
        have hmain : PDiv p (s + 1)
            (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              Adiff (p ^ s) m * ((p * m + u : ℕ) : ℚ) ^ k) := by
          rcases sum_range_p_pow_dvd hp hp5 with ⟨hu1, hu2⟩
          have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with rfl | rfl
          · have hrew : (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
                Adiff (p ^ s) m * ((p * m + u : ℕ) : ℚ) ^ 1) =
                (p : ℚ) ^ 2 * (∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m * (m : ℚ) ^ 1) +
                Ys p s * (∑ u ∈ Finset.range p, (u : ℚ)) := by
              have hA : Ys p s * (∑ u ∈ Finset.range p, (u : ℚ)) =
                  ∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p, Adiff (p ^ s) m * (u : ℚ) := by
                simp only [Ys, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
              rw [hA, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              have hterm : ∀ u, Adiff (p ^ s) m * ((p * m + u : ℕ) : ℚ) ^ 1 =
                  Adiff (p ^ s) m * ((p : ℚ) * (m : ℚ)) + Adiff (p ^ s) m * (u : ℚ) := fun u => by push_cast; ring
              rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul]; ring
            rw [hrew]
            have t1 : PDiv p (s + 1) ((p : ℚ) ^ 2 * ∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m * (m : ℚ) ^ 1) :=
              ((PDiv.pow_p p 2).mul (ih hs1 1 (by omega))).mono (by omega)
            have t2 : PDiv p (s + 1) (Ys p s * ∑ u ∈ Finset.range p, (u : ℚ)) := by
              have := (Ys_pdiv hp hp5 s hs1).mul hu1; rwa [show s + 1 = s + 1 from rfl] at this
            exact t1.add hp t2
          · have hrew : (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
                Adiff (p ^ s) m * ((p * m + u : ℕ) : ℚ) ^ 2) =
                (p : ℚ) ^ 3 * (∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m * (m : ℚ) ^ 2) +
                2 * (p : ℚ) * (∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m * (m : ℚ) ^ 1) *
                  (∑ u ∈ Finset.range p, (u : ℚ)) +
                Ys p s * (∑ u ∈ Finset.range p, (u : ℚ) ^ 2) := by
              have hA1 : 2 * (p : ℚ) * (∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m * (m : ℚ) ^ 1) *
                  (∑ u ∈ Finset.range p, (u : ℚ)) =
                  ∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
                    2 * (p : ℚ) * (Adiff (p ^ s) m * (m : ℚ) ^ 1) * (u : ℚ) := by
                rw [show 2 * (p : ℚ) * (∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m * (m : ℚ) ^ 1) =
                    ∑ m ∈ Finset.range (p ^ s), 2 * (p : ℚ) * (Adiff (p ^ s) m * (m : ℚ) ^ 1) from Finset.mul_sum _ _ _,
                    Finset.sum_mul]
                refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
              have hA2 : Ys p s * (∑ u ∈ Finset.range p, (u : ℚ) ^ 2) =
                  ∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p, Adiff (p ^ s) m * (u : ℚ) ^ 2 := by
                simp only [Ys, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
              rw [hA1, hA2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              have hexp : ∀ u : ℕ, Adiff (p ^ s) m * ((p * m + u : ℕ) : ℚ) ^ 2 =
                  Adiff (p ^ s) m * ((p : ℚ) ^ 2 * (m : ℚ) ^ 2) +
                  2 * (p : ℚ) * (Adiff (p ^ s) m * (m : ℚ) ^ 1) * (u : ℚ) +
                  Adiff (p ^ s) m * (u : ℚ) ^ 2 := fun u => by push_cast; ring
              rw [Finset.sum_congr rfl fun u _ => hexp u, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            rw [hrew]
            have t1 : PDiv p (s + 1) ((p : ℚ) ^ 3 * ∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m * (m : ℚ) ^ 2) :=
              ((PDiv.pow_p p 3).mul (ih hs1 2 (by omega))).mono (by omega)
            have t2 : PDiv p (s + 1) (2 * (p : ℚ) * (∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m * (m : ℚ) ^ 1) *
                (∑ u ∈ Finset.range p, (u : ℚ))) := by
              have h2p : PDiv p 1 (2 * (p : ℚ)) := by
                have := (PDiv.intCast p 2).zero_mul (PDiv.p p); push_cast at this; exact this
              exact ((h2p.mul (ih hs1 1 (by omega))).mul hu1).mono (by omega)
            have t3 : PDiv p (s + 1) (Ys p s * ∑ u ∈ Finset.range p, (u : ℚ) ^ 2) :=
              (Ys_pdiv hp hp5 s hs1).mul hu2
            exact (t1.add hp t2).add hp t3
        simpa [hps] using herr.add hp hmain

private lemma Xs_step {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 2 ≤ s) :
    PDiv p (s + 3) (Xs p s - (p : ℚ) * Xs p (s - 1) - ((p : ℚ) - 1) * (p : ℚ) ^ s * Ys p (s - 1)) := by
  simp only [Xs, Ys]
  have hps : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hps, sum_range_p_mul_split hp, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  -- Add and subtract 2 * p^(s-1) * p^(2s) (which has PDiv p (3s-1) >= PDiv p (s+3) for s >= 2!)
  have hmain : PDiv p (s + 3)
      ((∑ m ∈ Finset.range (p ^ (s - 1)),
          ((∑ u ∈ Finset.range p, (W (p ^ s) (p * m + u) - 2)) -
           (p : ℚ) * (W (p ^ (s - 1)) m - 2) -
           ((p : ℚ) - 1) * (p : ℚ) ^ s * Adiff (p ^ (s - 1)) m)) +
       2 * (p : ℚ) ^ (s - 1) * (p : ℚ) ^ (2 * s)) := by
    have hconst : 2 * (p : ℚ) ^ (s - 1) * (p : ℚ) ^ (2 * s) =
        ∑ _m ∈ Finset.range (p ^ (s - 1)), (2 * (p : ℚ) ^ (2 * s)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hconst, ← Finset.sum_add_distrib]
    apply PDiv.sum hp; intro m hm; rw [Finset.mem_range] at hm
    have hsp : ∀ u ∈ Finset.range p, W (p ^ s) (p * m + u) - 2 =
        (W (p ^ (s - 1)) m - 2) * E_cop p s (p * m + u) +
        2 * (E_cop p s (p * m + u) - 1) +
        Adiff (p ^ (s - 1)) m * O_cop p s (p * m + u) := by
      intro u hu
      rw [W_split hp (by omega) hm (Finset.mem_range.mp hu)]; ring
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hrew : (W (p ^ (s - 1)) m - 2) * (∑ u ∈ Finset.range p, E_cop p s (p * m + u)) +
        2 * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) +
        Adiff (p ^ (s - 1)) m * (∑ u ∈ Finset.range p, O_cop p s (p * m + u)) -
        (p : ℚ) * (W (p ^ (s - 1)) m - 2) -
        ((p : ℚ) - 1) * (p : ℚ) ^ s * Adiff (p ^ (s - 1)) m +
        2 * (p : ℚ) ^ (2 * s) =
        (W (p ^ (s - 1)) m - 2) * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) +
        (2 * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) + 2 * (p : ℚ) ^ (2 * s)) +
        Adiff (p ^ (s - 1)) m * ((∑ u ∈ Finset.range p, O_cop p s (p * m + u)) - ((p : ℚ) - 1) * (p : ℚ) ^ s) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
    rw [hrew]
    rcases W_Adiff_pdiv hp hp5 (s - 1) m hm with ⟨hW, hA⟩
    have hE_sum : PDiv p (2 * s) (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) :=
      PDiv.sum hp _ _ fun u _ => (E_O_cop_approx (p := p) (s := s) (n := p * m + u) hp hp5 (by omega)).1
    have t1 : PDiv p (s + 3) ((W (p ^ (s - 1)) m - 2) * ∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) :=
      (hW.mul hE_sum).mono (by omega)
    have t2 : PDiv p (s + 3) (2 * (∑ u ∈ Finset.range p, (E_cop p s (p * m + u) - 1)) + 2 * (p : ℚ) ^ (2 * s)) :=
      (sum_u_E_sub_one_cong hp hp5 (by omega)).mono (by omega)
    have t3 : PDiv p (s + 3) (Adiff (p ^ (s - 1)) m * ((∑ u ∈ Finset.range p, O_cop p s (p * m + u)) - ((p : ℚ) - 1) * (p : ℚ) ^ s)) := by
      have := hA.mul (sum_u_O_cong (p := p) (s := s) (m := m) hp hp5 (by omega))
      rwa [show 1 + (s + 2) = s + 3 by omega] at this
    exact (t1.add hp t2).add hp t3
  have hconst_p : PDiv p (s + 3) (2 * (p : ℚ) ^ (s - 1) * (p : ℚ) ^ (2 * s)) := by
    have hpow : PDiv p (3 * s - 1) ((p : ℚ) ^ (s - 1) * (p : ℚ) ^ (2 * s)) := by
      have hm := (PDiv.pow_p p (s - 1)).mul (PDiv.pow_p p (2 * s))
      rwa [show s - 1 + 2 * s = 3 * s - 1 by omega] at hm
    have hrew : 2 * (p : ℚ) ^ (s - 1) * (p : ℚ) ^ (2 * s) =
        ((2 : ℤ) : ℚ) * ((p : ℚ) ^ (s - 1) * (p : ℚ) ^ (2 * s)) := by push_cast; ring
    rw [hrew]; exact ((PDiv.intCast p 2).zero_mul hpow).mono (by omega)
  have hcomb := hmain.sub hp hconst_p
  have heq : ((∑ m ∈ Finset.range (p ^ (s - 1)),
        ((∑ u ∈ Finset.range p, (W (p ^ s) (p * m + u) - 2)) -
         (p : ℚ) * (W (p ^ (s - 1)) m - 2) -
         ((p : ℚ) - 1) * (p : ℚ) ^ s * Adiff (p ^ (s - 1)) m)) +
      2 * (p : ℚ) ^ (s - 1) * (p : ℚ) ^ (2 * s)) -
      2 * (p : ℚ) ^ (s - 1) * (p : ℚ) ^ (2 * s) =
      ∑ m ∈ Finset.range (p ^ (s - 1)),
        ((∑ u ∈ Finset.range p, (W (p ^ s) (p * m + u) - 2)) -
         (p : ℚ) * (W (p ^ (s - 1)) m - 2) -
         ((p : ℚ) - 1) * (p : ℚ) ^ s * Adiff (p ^ (s - 1)) m) := by ring
  rw [heq] at hcomb; rwa [← hps]

private lemma X2_cong {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 5 (Xs p 2 + 2 * (p : ℚ) ^ 4) := by
  have hst := Xs_step (p := p) (s := 2) hp hp5 le_rfl
  simp only [show 2 - 1 = 1 by norm_num, show 2 + 3 = 5 by norm_num] at hst
  have h1 : PDiv p 5 ((p : ℚ) * (Xs p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ) ^ 2)) := by
    have := (PDiv.p p).mul (X1_cong hp hp5); rwa [show 1 + 4 = 5 by omega] at this
  have h2 : PDiv p 5 (((p : ℚ) - 1) * (p : ℚ) ^ 2 * (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ))) := by
    have ha : PDiv p 2 (((p : ℚ) - 1) * (p : ℚ) ^ 2) :=
      (PDiv.of_int_eq ((p : ℤ) - 1) (by push_cast; ring)).zero_mul (PDiv.pow_p p 2)
    have hm := ha.mul (Y1_cong hp hp5)
    rwa [show 2 + 3 = 5 by omega] at hm
  have h3 : PDiv p 5 (2 * (p : ℚ) ^ 5) := by
    have := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p 5); push_cast at this; exact this
  have hcomb := ((hst.add hp h1).add hp h2).add hp h3
  have heq : (Xs p 2 - (p : ℚ) * Xs p 1 - ((p : ℚ) - 1) * (p : ℚ) ^ 2 * Ys p 1) +
      (p : ℚ) * (Xs p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ) ^ 2) +
      ((p : ℚ) - 1) * (p : ℚ) ^ 2 * (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ)) +
      2 * (p : ℚ) ^ 5 = Xs p 2 + 2 * (p : ℚ) ^ 4 := by ring
  rwa [heq] at hcomb

private lemma Xs_pdiv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ s, 3 ≤ s → PDiv p (s + 3) (Xs p s) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs2 : s = 2
    · subst hs2
      have hst := Xs_step (p := p) (s := 3) hp hp5 (by omega)
      simp only [show 3 - 1 = 2 by norm_num, show 3 + 3 = 6 by norm_num] at hst
      have h1 : PDiv p 6 ((p : ℚ) * (Xs p 2 + 2 * (p : ℚ) ^ 4)) := by
        have := (PDiv.p p).mul (X2_cong hp hp5); rwa [show 1 + 5 = 6 by omega] at this
      have h2 : PDiv p 6 (((p : ℚ) - 1) * (p : ℚ) ^ 3 * (Ys p 2 + 2 * (p : ℚ) ^ 2)) := by
        have ha : PDiv p 3 (((p : ℚ) - 1) * (p : ℚ) ^ 3) :=
          (PDiv.of_int_eq ((p : ℤ) - 1) (by push_cast; ring)).zero_mul (PDiv.pow_p p 3)
        have hm := ha.mul (Y2_cong hp hp5)
        rwa [show 3 + 3 = 6 by omega] at hm
      have h3 : PDiv p 6 (2 * (p : ℚ) ^ 6) := by
        have := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p 6); push_cast at this; exact this
      have hcomb := ((hst.add hp h1).add hp h2).sub hp h3
      have heq : (Xs p 3 - (p : ℚ) * Xs p 2 - ((p : ℚ) - 1) * (p : ℚ) ^ 3 * Ys p 2) +
          (p : ℚ) * (Xs p 2 + 2 * (p : ℚ) ^ 4) +
          ((p : ℚ) - 1) * (p : ℚ) ^ 3 * (Ys p 2 + 2 * (p : ℚ) ^ 2) -
          2 * (p : ℚ) ^ 6 = Xs p 3 := by ring
      rwa [heq] at hcomb
    · have hs3 : 3 ≤ s := by omega
      have hst := Xs_step (p := p) (s := s + 1) hp hp5 (by omega)
      simp only [Nat.add_sub_cancel] at hst
      have h1 : PDiv p (s + 1 + 3) ((p : ℚ) * Xs p s) := by
        have := (PDiv.p p).mul (ih hs3); rwa [show 1 + (s + 3) = s + 1 + 3 by omega] at this
      have h2 : PDiv p (s + 1 + 3) (((p : ℚ) - 1) * (p : ℚ) ^ (s + 1) * Ys p s) := by
        have ha : PDiv p (s + 1) (((p : ℚ) - 1) * (p : ℚ) ^ (s + 1)) :=
          (PDiv.of_int_eq ((p : ℤ) - 1) (by push_cast; ring)).zero_mul (PDiv.pow_p p (s + 1))
        exact (ha.mul (Ys_pdiv hp hp5 s (by omega))).mono (by omega)
      have hcomb := (hst.add hp h1).add hp h2
      have heq : (Xs p (s + 1) - (p : ℚ) * Xs p s - ((p : ℚ) - 1) * (p : ℚ) ^ (s + 1) * Ys p s) +
          (p : ℚ) * Xs p s + ((p : ℚ) - 1) * (p : ℚ) ^ (s + 1) * Ys p s = Xs p (s + 1) := by ring
      rwa [heq] at hcomb

private lemma Xs_pdiv_s_add_2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (s : ℕ) (hs : 2 ≤ s) :
    PDiv p (s + 2) (Xs p s) := by
  by_cases hs2 : s = 2
  · subst hs2
    have h1 := (X2_cong hp hp5).mono (by omega : 4 ≤ 5)
    have h2 : PDiv p 4 (2 * (p : ℚ) ^ 4) := by
      have := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p 4); push_cast at this; exact this
    simpa using h1.sub hp h2
  · exact (Xs_pdiv hp hp5 s (by omega)).mono (by omega)

private lemma W_weighted_pdiv_all {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ s, 2 ≤ s → ∀ t : ℕ, PDiv p s (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro t
    by_cases hs1 : s = 1
    · subst hs1
      apply PDiv.sum hp; intro j hj
      exact (W_Adiff_pdiv hp hp5 2 j (Finset.mem_range.mp hj)).1.mul_zero ((PDiv.natCast p j).pow t)
    · have hs2 : 2 ≤ s := by omega
      have hps : p ^ (s + 1) = p * p ^ s := pow_succ' p s
      rw [hps, sum_range_p_mul_split hp]
      -- Replace W(p^(s+1), p*m+u) - 2 with W(p^s, m) - 2 (error has PDiv p (s+2) >= PDiv p (s+1)!)
      have herr : PDiv p (s + 1)
          ((∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              (W (p ^ (s + 1)) (p * m + u) - 2) * ((p * m + u : ℕ) : ℚ) ^ t) -
           (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t)) := by
        rw [← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro m hm; rw [← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro u hu
        rw [Finset.mem_range] at hm hu
        rw [W_split hp (by omega) hm hu, Nat.add_sub_cancel]
        have hrew : (W (p ^ s) m * E_cop p (s + 1) (p * m + u) + Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) - 2) *
              ((p * m + u : ℕ) : ℚ) ^ t - (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t =
            ((W (p ^ s) m - 2) * (E_cop p (s + 1) (p * m + u) - 1) +
              2 * (E_cop p (s + 1) (p * m + u) - 1) +
              Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u)) * ((p * m + u : ℕ) : ℚ) ^ t := by ring
        rw [hrew]
        rcases W_Adiff_pdiv hp hp5 s m hm with ⟨hW, hA⟩
        rcases E_O_cop_approx (p := p) (s := s + 1) (n := p * m + u) hp hp5 (by omega) with ⟨hE2, hO1, _, _⟩
        have h1 : PDiv p (s + 1) ((W (p ^ s) m - 2) * (E_cop p (s + 1) (p * m + u) - 1)) := (hW.mul hE2).mono (by omega)
        have h2 : PDiv p (s + 1) (2 * (E_cop p (s + 1) (p * m + u) - 1)) := by
          have := ((PDiv.intCast p 2).zero_mul hE2).mono (by omega : s + 1 ≤ 2 * (s + 1)); push_cast at this; exact this
        have h3 : PDiv p (s + 1) (Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u)) := (hA.mul hO1).mono (by omega)
        exact ((h1.add hp h2).add hp h3).mul_zero ((PDiv.natCast p (p * m + u)).pow t)
      have hmain : PDiv p (s + 1)
          (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t) := by
        -- Expand (p*m + u)^t by binomial theorem!
        have hbin : ∀ m u : ℕ, ((p * m + u : ℕ) : ℚ) ^ t =
            ∑ i ∈ Finset.range (t + 1), (t.choose i : ℚ) * ((p : ℚ) * (m : ℚ)) ^ i * (u : ℚ) ^ (t - i) := by
          intro m u
          rw [Nat.cast_add, Nat.cast_mul, add_pow]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hrew : (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t) =
            ∑ i ∈ Finset.range (t + 1),
              (t.choose i : ℚ) * (p : ℚ) ^ i * (∑ u ∈ Finset.range p, (u : ℚ) ^ (t - i)) *
                (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ i) := by
          have h1 : ∀ m : ℕ, (∑ u ∈ Finset.range p, (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t) =
              ∑ i ∈ Finset.range (t + 1),
                (t.choose i : ℚ) * (p : ℚ) ^ i * (∑ u ∈ Finset.range p, (u : ℚ) ^ (t - i)) *
                  ((W (p ^ s) m - 2) * (m : ℚ) ^ i) := by
            intro m
            simp only [hbin, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by rw [mul_pow]; ring
          rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        rw [hrew]
        apply PDiv.sum hp; intro i _
        by_cases hi0 : i = 0
        · subst hi0
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
          have hX : PDiv p (s + 1) (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2)) :=
            (Xs_pdiv_s_add_2 hp hp5 s hs2).mono (by omega)
          have hu0 : PDiv p 0 (∑ u ∈ Finset.range p, (u : ℚ) ^ t) :=
            PDiv.sum hp _ _ fun u _ => (PDiv.natCast p u).pow t
          exact hu0.zero_mul hX
        · have hi1 : 1 ≤ i := by omega
          have hpi : PDiv p 1 ((p : ℚ) ^ i) := (PDiv.pow_p p i).mono hi1
          have hc0 : PDiv p 0 ((t.choose i : ℚ) * ∑ u ∈ Finset.range p, (u : ℚ) ^ (t - i)) :=
            (PDiv.natCast p (t.choose i)).zero_mul (PDiv.sum hp _ _ fun u _ => (PDiv.natCast p u).pow (t - i))
          have hrew_i : (t.choose i : ℚ) * (p : ℚ) ^ i * (∑ u ∈ Finset.range p, (u : ℚ) ^ (t - i)) *
              (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ i) =
              ((t.choose i : ℚ) * ∑ u ∈ Finset.range p, (u : ℚ) ^ (t - i)) *
              ((p : ℚ) ^ i * ∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ i) := by ring
          rw [hrew_i]
          have hm := hpi.mul (ih hs2 i)
          rw [show 1 + s = s + 1 by omega] at hm
          exact hc0.zero_mul hm
      simpa [hps] using herr.add hp hmain

private lemma sum_u_h1_cancel_12 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p 2 ((∑ u ∈ Finset.range p, (u : ℚ)) - (p : ℚ) * ∑ u ∈ Finset.range p, (u : ℚ) * h1 (u + 1)) ∧
    PDiv p 2 ((∑ u ∈ Finset.range p, (u : ℚ) ^ 2) - (p : ℚ) * ∑ u ∈ Finset.range p, (u : ℚ) ^ 2 * h1 (u + 1)) := by
  have hsum1 : ∀ n : ℕ, 2 * (∑ u ∈ Finset.range n, (u : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hsum2 : ∀ n : ℕ, 6 * (∑ u ∈ Finset.range n, (u : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hswap : ∀ t : ℕ, (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) =
      (∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹ *
        ((∑ u ∈ Finset.range p, (u : ℚ) ^ t) - ∑ u ∈ Finset.range v, (u : ℚ) ^ t)) := by
    intro t
    have hstep : ∀ u ∈ Finset.range p,
        (u : ℚ) ^ t * h1 (u + 1) = ∑ v ∈ Finset.Ico 1 p, if v ≤ u then (v : ℚ)⁻¹ * (u : ℚ) ^ t else 0 := by
      intro u hu; rw [Finset.mem_range] at hu
      simp only [h1, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun v _ => by ring
      ext v; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_Ico] at hv
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hset : (Finset.range p).filter (fun u => v ≤ u) = Finset.range p \ Finset.range v := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]; omega
    rw [hset, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega : v ≤ p))]
  constructor
  · have h1_eq : (∑ u ∈ Finset.range p, (u : ℚ) * h1 (u + 1)) =
        ((p : ℚ) * ((p : ℚ) - 1) / 2) * (∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹) -
        ((p : ℚ) - 1) * ((p : ℚ) - 2) / 4 := by
      have hsw := hswap 1
      simp only [pow_one] at hsw
      rw [hsw]
      have hterm : ∀ v ∈ Finset.Ico 1 p,
          (v : ℚ)⁻¹ * ((∑ u ∈ Finset.range p, (u : ℚ)) - ∑ u ∈ Finset.range v, (u : ℚ)) =
          ((p : ℚ) * ((p : ℚ) - 1) / 2) * (v : ℚ)⁻¹ - ((v : ℚ) - 1) / 2 := by
        intro v hv; rw [Finset.mem_Ico] at hv
        have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hp1 := hsum1 p; have hv1 := hsum1 v
        field_simp [hv0]; linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      have hlin : ∑ v ∈ Finset.Ico 1 p, ((v : ℚ) - 1) / 2 = ((p : ℚ) - 1) * ((p : ℚ) - 2) / 4 := by
        have hIco : Finset.Ico 1 p = (Finset.range (p - 1)).image (fun k => k + 1) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro h; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hIco, Finset.sum_image (fun a _ b _ h => by omega)]
        have hterm2 : ∀ k ∈ Finset.range (p - 1), (((k + 1 : ℕ) : ℚ) - 1) / 2 = (k : ℚ) / 2 := by
          intro k _; push_cast; ring
        rw [Finset.sum_congr rfl hterm2, ← Finset.sum_div]
        have hs := hsum1 (p - 1)
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hs
        linarith
      exact hlin
    rw [h1_eq]
    have hrew : (∑ u ∈ Finset.range p, (u : ℚ)) -
        (p : ℚ) * (((p : ℚ) * ((p : ℚ) - 1) / 2) * (∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹) -
          ((p : ℚ) - 1) * ((p : ℚ) - 2) / 4) =
        (p : ℚ) ^ 2 * ((p : ℚ) - 1) / 4 -
        ((p : ℚ) * ((p : ℚ) - 1) / 2) * ((p : ℚ) * ∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹) := by
      linarith [hsum1 p]
    rw [hrew]
    have hcop4 : Nat.Coprime 4 p := by
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using (coprime_two_of_ge_five hp hp5).pow_left 2
    have t1 : PDiv p 2 ((p : ℚ) ^ 2 * ((p : ℚ) - 1) / 4) := by
      have h0 : PDiv p 0 ((p : ℚ) - 1) := PDiv.of_int_eq ((p : ℤ) - 1) (by push_cast; ring)
      simpa using ((PDiv.pow_p p 2).mul_zero h0).div_nat_coprime hcop4
    have t2 : PDiv p 2 (((p : ℚ) * ((p : ℚ) - 1) / 2) * ((p : ℚ) * ∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹)) := by
      have h0 : PDiv p 0 ((p : ℚ) * ((p : ℚ) - 1) / 2) := by
        have h : PDiv p 0 ((p : ℚ) * ((p : ℚ) - 1)) :=
          PDiv.of_int_eq ((p : ℤ) * ((p : ℤ) - 1)) (by push_cast; ring)
        simpa using h.div_nat_coprime (coprime_two_of_ge_five hp hp5)
      exact h0.zero_mul (((PDiv.p p).mul (wolstenholme_H1 hp hp5)).mono (by omega))
    exact t1.sub hp t2
  · have h2_eq : (∑ u ∈ Finset.range p, (u : ℚ) ^ 2 * h1 (u + 1)) =
        ((p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / 6) * (∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹) -
        ((p : ℚ) - 1) * (4 * (p : ℚ) ^ 2 - 11 * (p : ℚ) + 6) / 36 := by
      rw [hswap 2]
      have hterm : ∀ v ∈ Finset.Ico 1 p,
          (v : ℚ)⁻¹ * ((∑ u ∈ Finset.range p, (u : ℚ) ^ 2) - ∑ u ∈ Finset.range v, (u : ℚ) ^ 2) =
          ((p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / 6) * (v : ℚ)⁻¹ -
          (2 * (v : ℚ) ^ 2 - 3 * (v : ℚ) + 1) / 6 := by
        intro v hv; rw [Finset.mem_Ico] at hv
        have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hp2 := hsum2 p; have hv2 := hsum2 v
        field_simp [hv0]; linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      have hquad : ∑ v ∈ Finset.Ico 1 p, (2 * (v : ℚ) ^ 2 - 3 * (v : ℚ) + 1) / 6 =
          ((p : ℚ) - 1) * (4 * (p : ℚ) ^ 2 - 11 * (p : ℚ) + 6) / 36 := by
        have hIco : Finset.Ico 1 p = Finset.range p \ {0} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]; omega
        rw [← Finset.sum_div, hIco, Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hp.pos))]
        simp only [Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, sub_zero, zero_add]
        have hsplit : (∑ v ∈ Finset.range p, (2 * (v : ℚ) ^ 2 - 3 * (v : ℚ) + 1)) =
            2 * (∑ v ∈ Finset.range p, (v : ℚ) ^ 2) - 3 * (∑ v ∈ Finset.range p, (v : ℚ)) + (p : ℚ) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hsplit]
        linarith [hsum1 p, hsum2 p]
      exact hquad
    rw [h2_eq]
    have hrew : (∑ u ∈ Finset.range p, (u : ℚ) ^ 2) -
        (p : ℚ) * (((p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / 6) * (∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹) -
          ((p : ℚ) - 1) * (4 * (p : ℚ) ^ 2 - 11 * (p : ℚ) + 6) / 36) =
        (p : ℚ) ^ 2 * (((p : ℚ) - 1) * (4 * (p : ℚ) + 1)) / 36 -
        ((p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / 6) * ((p : ℚ) * ∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹) := by
      linarith [hsum2 p]
    rw [hrew]
    have hcop6 : Nat.Coprime 6 p := by
      simpa [show (6 : ℕ) = 2 * 3 by norm_num] using
        (coprime_two_of_ge_five hp hp5).mul_left (coprime_three_of_ge_five hp hp5)
    have hcop36 : Nat.Coprime 36 p := by
      simpa [show (36 : ℕ) = 6 ^ 2 by norm_num] using hcop6.pow_left 2
    have t1 : PDiv p 2 ((p : ℚ) ^ 2 * (((p : ℚ) - 1) * (4 * (p : ℚ) + 1)) / 36) := by
      have h0 : PDiv p 0 (((p : ℚ) - 1) * (4 * (p : ℚ) + 1)) :=
        PDiv.of_int_eq (((p : ℤ) - 1) * (4 * (p : ℤ) + 1)) (by push_cast; ring)
      simpa using ((PDiv.pow_p p 2).mul_zero h0).div_nat_coprime hcop36
    have t2 : PDiv p 2 (((p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / 6) *
        ((p : ℚ) * ∑ v ∈ Finset.Ico 1 p, (v : ℚ)⁻¹)) := by
      have h0 : PDiv p 0 ((p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / 6) := by
        have h : PDiv p 0 ((p : ℚ) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1)) :=
          PDiv.of_int_eq ((p : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1)) (by push_cast; ring)
        simpa using h.div_nat_coprime hcop6
      exact h0.zero_mul (((PDiv.p p).mul (wolstenholme_H1 hp hp5)).mono (by omega))
    exact t1.sub hp t2

private lemma W_weighted_pdiv_12 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ s, 2 ≤ s → ∀ t, (t = 1 ∨ t = 2) →
      PDiv p (s + 2) (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro t ht
    have hps : p ^ (s + 1) = p * p ^ s := pow_succ' p s
    rw [hps, sum_range_p_mul_split hp]
    by_cases hs1 : s = 1
    · subst hs1
      -- Base case s + 1 = 2, need PDiv p 4!
      have hX1_mod3 : PDiv p 3 (Xs p 1 + 2 * (p : ℚ) ^ 2) := by
        have h1 := (X1_cong hp hp5).mono (by omega : 3 ≤ 4)
        have h2 : PDiv p 3 (2 * (p : ℚ) ^ 3) := by
          have := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p 3); push_cast at this; exact this
        have hcomb := h1.add hp h2
        have heq : (Xs p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ) ^ 2) + 2 * (p : ℚ) ^ 3 = Xs p 1 + 2 * (p : ℚ) ^ 2 := by ring
        rwa [heq] at hcomb
      have hY1_mod2 : PDiv p 2 (Ys p 1 + 2 * (p : ℚ)) := by
        have h1 := (Y1_cong hp hp5).mono (by omega : 2 ≤ 3)
        have h2 : PDiv p 2 (2 * (p : ℚ) ^ 2) := by
          have := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p 2); push_cast at this; exact this
        have hcomb := h1.add hp h2
        have heq : (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ)) + 2 * (p : ℚ) ^ 2 = Ys p 1 + 2 * (p : ℚ) := by ring
        rwa [heq] at hcomb
      have hmain_red : PDiv p 4
          ((∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
              (W (p ^ 2) (p * m + u) - 2) * ((p * m + u : ℕ) : ℚ) ^ t) -
           (Xs p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t) -
            (p : ℚ) ^ 2 * Ys p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)))) := by
        -- Split W(p^2, p*m+u) - 2 = (W(p,m)-2)*E + 2*(E-1) + Adiff(p,m)*O
        have hsplit : (∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
              (W (p ^ 2) (p * m + u) - 2) * ((p * m + u : ℕ) : ℚ) ^ t) =
            (∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
              ((W p m - 2) * (E_cop p 2 (p * m + u) - 1) + 2 * (E_cop p 2 (p * m + u) - 1) +
               Adiff p m * (O_cop p 2 (p * m + u) + (p : ℚ) ^ 2 * h1 (u + 1))) * ((p * m + u : ℕ) : ℚ) ^ t) +
            (∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
              (W p m - 2) * (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t)) -
            (p : ℚ) ^ 2 * (∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
              Adiff p m * h1 (u + 1) * (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t)) +
            (Xs p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t) -
             (p : ℚ) ^ 2 * Ys p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1))) := by
          have hW_eq : ∀ m ∈ Finset.range p, ∀ u ∈ Finset.range p,
              W (p ^ 2) (p * m + u) - 2 =
              ((W p m - 2) * (E_cop p 2 (p * m + u) - 1) + 2 * (E_cop p 2 (p * m + u) - 1) +
               Adiff p m * (O_cop p 2 (p * m + u) + (p : ℚ) ^ 2 * h1 (u + 1))) +
              (W p m - 2) - (p : ℚ) ^ 2 * Adiff p m * h1 (u + 1) := by
            intro m hm u hu
            have h := W_split (p := p) (s := 2) (m := m) (u := u) hp (by omega)
              (by simpa using Finset.mem_range.mp hm) (Finset.mem_range.mp hu)
            simp only [show 2 - 1 = 1 by norm_num, pow_one] at h
            rw [h]; ring
          have hX_sum : Xs p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t) =
              ∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p, (W p m - 2) * (u : ℚ) ^ t := by
            simp only [Xs, pow_one, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
          have hY_sum : (p : ℚ) ^ 2 * Ys p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) =
              ∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p, (p : ℚ) ^ 2 * Adiff p m * h1 (u + 1) * (u : ℚ) ^ t := by
            simp only [Ys, pow_one]
            rw [show (p : ℚ) ^ 2 * (∑ m ∈ Finset.range p, Adiff p m) =
                ∑ m ∈ Finset.range p, (p : ℚ) ^ 2 * Adiff p m from Finset.mul_sum _ _ _, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          rw [hX_sum, hY_sum]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun u hu => ?_
          rw [hW_eq m hm u hu]; ring
        rw [hsplit]
        have hclean : ∀ a b c d : ℚ, (a + b - c + d) - d = a + b - c := fun _ _ _ _ => by ring
        rw [hclean]
        have hP1 : PDiv p 4 (∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
            ((W p m - 2) * (E_cop p 2 (p * m + u) - 1) + 2 * (E_cop p 2 (p * m + u) - 1) +
             Adiff p m * (O_cop p 2 (p * m + u) + (p : ℚ) ^ 2 * h1 (u + 1))) * ((p * m + u : ℕ) : ℚ) ^ t) := by
          apply PDiv.sum hp; intro m hm; apply PDiv.sum hp; intro u hu
          rw [Finset.mem_range] at hm hu
          rcases W_Adiff_pdiv hp hp5 1 m (by simpa using hm) with ⟨hW, hA⟩
          simp only [pow_one] at hW hA
          rcases E_O_cop_approx (p := p) (s := 2) (n := p * m + u) hp hp5 (by omega) with ⟨hE2, _, hO3, _⟩
          have hO_h1 : PDiv p 3 (O_cop p 2 (p * m + u) + (p : ℚ) ^ 2 * h1 (u + 1)) := by
            have h1c := (H1_cop_approx (p := p) (m := m) (u := u) hp hp5 hu).1
            have hsub := (hO3.mono (by omega : 3 ≤ 3 * 2)).sub hp ((PDiv.pow_p p 2).mul h1c)
            have heq : (O_cop p 2 (p * m + u) + (p : ℚ) ^ 2 * ∑ x ∈ CopSet p (p * m + u), (x : ℚ)⁻¹) -
                (p : ℚ) ^ 2 * ((∑ x ∈ CopSet p (p * m + u), (x : ℚ)⁻¹) - h1 (u + 1)) =
                O_cop p 2 (p * m + u) + (p : ℚ) ^ 2 * h1 (u + 1) := by ring
            rwa [heq] at hsub
          have t1 : PDiv p 4 ((W p m - 2) * (E_cop p 2 (p * m + u) - 1)) := (hW.mul hE2).mono (by omega)
          have t2 : PDiv p 4 (2 * (E_cop p 2 (p * m + u) - 1)) := by
            have := ((PDiv.intCast p 2).zero_mul hE2).mono (by omega : 4 ≤ 2 * 2); push_cast at this; exact this
          have t3 : PDiv p 4 (Adiff p m * (O_cop p 2 (p * m + u) + (p : ℚ) ^ 2 * h1 (u + 1))) := by
            have := hA.mul hO_h1; rwa [show 1 + 3 = 4 by omega] at this
          exact ((t1.add hp t2).add hp t3).mul_zero ((PDiv.natCast p (p * m + u)).pow t)
        have hP2 : PDiv p 4 (∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
            (W p m - 2) * (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t)) := by
          apply PDiv.sum hp; intro m hm; rw [Finset.mem_range] at hm
          have hW : PDiv p 2 (W p m - 2) := by
            simpa using (W_Adiff_pdiv hp hp5 1 m (by simpa using hm)).1
          rw [← Finset.mul_sum]
          suffices hsu : PDiv p 2 (∑ u ∈ Finset.range p, (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t)) by
            simpa [show 2 + 2 = 4 by omega] using hW.mul hsu
          rcases ht with rfl | rfl
          · have hrew : (∑ u ∈ Finset.range p, (((p * m + u : ℕ) : ℚ) ^ 1 - (u : ℚ) ^ 1)) =
                (p : ℚ) ^ 2 * (m : ℚ) := by
              have h1 : ∀ u : ℕ, ((p * m + u : ℕ) : ℚ) ^ 1 - (u : ℚ) ^ 1 = (p : ℚ) * (m : ℚ) := fun u => by
                push_cast; ring
              rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            rw [hrew]; exact (PDiv.pow_p p 2).mul_zero (PDiv.natCast p m)
          · have hrew : (∑ u ∈ Finset.range p, (((p * m + u : ℕ) : ℚ) ^ 2 - (u : ℚ) ^ 2)) =
                (p : ℚ) ^ 3 * (m : ℚ) ^ 2 + 2 * (p : ℚ) * (m : ℚ) * (∑ u ∈ Finset.range p, (u : ℚ)) := by
              have h1 : ∀ u : ℕ, ((p * m + u : ℕ) : ℚ) ^ 2 - (u : ℚ) ^ 2 =
                  (p : ℚ) ^ 2 * (m : ℚ) ^ 2 + 2 * (p : ℚ) * (m : ℚ) * (u : ℚ) := fun u => by
                push_cast; ring
              rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
            rw [hrew]
            have a1 : PDiv p 2 ((p : ℚ) ^ 3 * (m : ℚ) ^ 2) :=
              ((PDiv.pow_p p 3).mul_zero ((PDiv.natCast p m).pow 2)).mono (by omega)
            have a2 : PDiv p 2 (2 * (p : ℚ) * (m : ℚ) * ∑ u ∈ Finset.range p, (u : ℚ)) := by
              have h2pm : PDiv p 1 (2 * (p : ℚ) * (m : ℚ)) := by
                have h2m : PDiv p 0 (2 * (m : ℚ)) := PDiv.of_int_eq (2 * (m : ℤ)) (by push_cast; ring)
                have hmul := h2m.zero_mul (PDiv.p p)
                have heq : (2 * (m : ℚ)) * (p : ℚ) = 2 * (p : ℚ) * (m : ℚ) := by ring
                rwa [heq] at hmul
              simpa using h2pm.mul (sum_range_p_pow_dvd hp hp5).1
            exact a1.add hp a2
        have hP3 : PDiv p 4 ((p : ℚ) ^ 2 * ∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
            Adiff p m * h1 (u + 1) * (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t)) := by
          suffices hs2 : PDiv p 2 (∑ m ∈ Finset.range p, ∑ u ∈ Finset.range p,
              Adiff p m * h1 (u + 1) * (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t)) by
            simpa [show 2 + 2 = 4 by omega] using (PDiv.pow_p p 2).mul hs2
          apply PDiv.sum hp; intro m hm; apply PDiv.sum hp; intro u hu
          rw [Finset.mem_range] at hm hu
          have hA : PDiv p 1 (Adiff p m) := by simpa using (W_Adiff_pdiv hp hp5 1 m (by simpa using hm)).2
          have hsub : PDiv p 1 (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t) := by
            rcases ht with rfl | rfl
            · have : ((p * m + u : ℕ) : ℚ) ^ 1 - (u : ℚ) ^ 1 = (p : ℚ) * (m : ℚ) := by push_cast; ring
              rw [this]; exact (PDiv.p p).mul_zero (PDiv.natCast p m)
            · have : ((p * m + u : ℕ) : ℚ) ^ 2 - (u : ℚ) ^ 2 =
                  (p : ℚ) * ((m : ℚ) * ((p : ℚ) * (m : ℚ) + 2 * (u : ℚ))) := by push_cast; ring
              rw [this]
              exact (PDiv.p p).mul_zero (PDiv.of_int_eq ((m : ℤ) * ((p : ℤ) * (m : ℤ) + 2 * (u : ℤ)))
                (by push_cast; ring))
          simpa using (hA.mul_zero (h1_pdiv_zero hp (by omega))).mul hsub
        exact (hP1.add hp hP2).sub hp hP3
      -- Now show Xs p 1 * (∑ u^t) - p^2 * Ys p 1 * (∑ u^t * h1(u+1)) has PDiv p 4!
      have hcancel : PDiv p 4 (Xs p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t) -
          (p : ℚ) ^ 2 * Ys p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1))) := by
        have hrew : Xs p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t) -
            (p : ℚ) ^ 2 * Ys p 1 * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) =
            (Xs p 1 + 2 * (p : ℚ) ^ 2) * (∑ u ∈ Finset.range p, (u : ℚ) ^ t) -
            (p : ℚ) ^ 2 * (Ys p 1 + 2 * (p : ℚ)) * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) -
            2 * (p : ℚ) ^ 2 * ((∑ u ∈ Finset.range p, (u : ℚ) ^ t) -
              (p : ℚ) * ∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) := by ring
        rw [hrew]
        have hu_p : PDiv p 1 (∑ u ∈ Finset.range p, (u : ℚ) ^ t) := by
          rcases ht with rfl | rfl
          · simpa using (sum_range_p_pow_dvd hp hp5).1
          · exact (sum_range_p_pow_dvd hp hp5).2
        have huh1_0 : PDiv p 0 (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) :=
          PDiv.sum hp _ _ fun u hu =>
            ((PDiv.natCast p u).pow t).zero_mul (h1_pdiv_zero hp (by rw [Finset.mem_range] at hu; omega))
        have hdiff2 : PDiv p 2 ((∑ u ∈ Finset.range p, (u : ℚ) ^ t) -
            (p : ℚ) * ∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) := by
          rcases ht with rfl | rfl
          · simpa using (sum_u_h1_cancel_12 hp hp5).1
          · exact (sum_u_h1_cancel_12 hp hp5).2
        have t1 : PDiv p 4 ((Xs p 1 + 2 * (p : ℚ) ^ 2) * ∑ u ∈ Finset.range p, (u : ℚ) ^ t) := by
          have := hX1_mod3.mul hu_p; rwa [show 3 + 1 = 4 by omega] at this
        have t2 : PDiv p 4 ((p : ℚ) ^ 2 * (Ys p 1 + 2 * (p : ℚ)) *
            ∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) := by
          have := ((PDiv.pow_p p 2).mul hY1_mod2).mul_zero huh1_0
          rwa [show 2 + 2 = 4 by omega] at this
        have t3 : PDiv p 4 (2 * (p : ℚ) ^ 2 * ((∑ u ∈ Finset.range p, (u : ℚ) ^ t) -
            (p : ℚ) * ∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1))) := by
          have h2p2 : PDiv p 2 (2 * (p : ℚ) ^ 2) := by
            have := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p 2); push_cast at this; exact this
          have := h2p2.mul hdiff2; rwa [show 2 + 2 = 4 by omega] at this
        exact (t1.sub hp t2).sub hp t3
      simpa [hps] using hmain_red.add hp hcancel
    · -- Inductive step s >= 2 (so s + 1 >= 3), target PDiv p (s + 3)!
      have hs2 : 2 ≤ s := by omega
      -- Split W(p^(s+1), p*m+u) - 2 = (W(p^s, m) - 2) + (W-2)*(E-1) + 2*(E-1) + Adiff(p^s, m)*O
      have herr : PDiv p (s + 3)
          ((∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              (W (p ^ (s + 1)) (p * m + u) - 2) * ((p * m + u : ℕ) : ℚ) ^ t) -
           (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t) -
           (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) * ((p * m + u : ℕ) : ℚ) ^ t)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro m hm
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro u hu
        rw [Finset.mem_range] at hm hu
        rw [W_split hp (by omega) hm hu, Nat.add_sub_cancel]
        have hrew : (W (p ^ s) m * E_cop p (s + 1) (p * m + u) + Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) - 2) *
              ((p * m + u : ℕ) : ℚ) ^ t - (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t -
              Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) * ((p * m + u : ℕ) : ℚ) ^ t =
            ((W (p ^ s) m - 2) * (E_cop p (s + 1) (p * m + u) - 1) +
              2 * (E_cop p (s + 1) (p * m + u) - 1)) * ((p * m + u : ℕ) : ℚ) ^ t := by ring
        rw [hrew]
        rcases W_Adiff_pdiv hp hp5 s m hm with ⟨hW, _⟩
        have hE2 := (E_O_cop_approx (p := p) (s := s + 1) (n := p * m + u) hp hp5 (by omega)).1
        have t1 : PDiv p (s + 3) ((W (p ^ s) m - 2) * (E_cop p (s + 1) (p * m + u) - 1)) := (hW.mul hE2).mono (by omega)
        have t2 : PDiv p (s + 3) (2 * (E_cop p (s + 1) (p * m + u) - 1)) := by
          have := ((PDiv.intCast p 2).zero_mul hE2).mono (by omega : s + 3 ≤ 2 * (s + 1)); push_cast at this; exact this
        exact (t1.add hp t2).mul_zero ((PDiv.natCast p (p * m + u)).pow t)
      have hAdiff_part : PDiv p (s + 3)
          (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) * ((p * m + u : ℕ) : ℚ) ^ t) := by
        -- Compare with -(p^(s+1)) * Ys p s * (∑ u^t * h1(u+1)) (which has PDiv p (2s+1) >= s+3!)
        have hdiff : PDiv p (s + 3)
            ((∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
                Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) * ((p * m + u : ℕ) : ℚ) ^ t) +
             (p : ℚ) ^ (s + 1) * Ys p s * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1))) := by
          have hY_sum : (p : ℚ) ^ (s + 1) * Ys p s * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) =
              ∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
                (p : ℚ) ^ (s + 1) * Adiff (p ^ s) m * h1 (u + 1) * (u : ℚ) ^ t := by
            simp only [Ys]
            rw [show (p : ℚ) ^ (s + 1) * (∑ m ∈ Finset.range (p ^ s), Adiff (p ^ s) m) =
                ∑ m ∈ Finset.range (p ^ s), (p : ℚ) ^ (s + 1) * Adiff (p ^ s) m from Finset.mul_sum _ _ _,
                Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          rw [hY_sum, ← Finset.sum_add_distrib]
          apply PDiv.sum hp; intro m hm; rw [← Finset.sum_add_distrib]
          apply PDiv.sum hp; intro u hu; rw [Finset.mem_range] at hm hu
          have hrew : Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) * ((p * m + u : ℕ) : ℚ) ^ t +
              (p : ℚ) ^ (s + 1) * Adiff (p ^ s) m * h1 (u + 1) * (u : ℚ) ^ t =
              Adiff (p ^ s) m * (O_cop p (s + 1) (p * m + u) + (p : ℚ) ^ (s + 1) * h1 (u + 1)) *
                ((p * m + u : ℕ) : ℚ) ^ t -
              Adiff (p ^ s) m * ((p : ℚ) ^ (s + 1) * h1 (u + 1)) *
                (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t) := by ring
          rw [hrew]
          have hA := (W_Adiff_pdiv hp hp5 s m hm).2
          have hO3 := (E_O_cop_approx (p := p) (s := s + 1) (n := p * m + u) hp hp5 (by omega)).2.2.1
          have h1c := (H1_cop_approx (p := p) (m := m) (u := u) hp hp5 hu).1
          have hO_h1 : PDiv p (s + 2) (O_cop p (s + 1) (p * m + u) + (p : ℚ) ^ (s + 1) * h1 (u + 1)) := by
            have hsub := (hO3.mono (by omega : s + 2 ≤ 3 * (s + 1))).sub hp ((PDiv.pow_p p (s + 1)).mul h1c)
            have heq : (O_cop p (s + 1) (p * m + u) + (p : ℚ) ^ (s + 1) * ∑ x ∈ CopSet p (p * m + u), (x : ℚ)⁻¹) -
                (p : ℚ) ^ (s + 1) * ((∑ x ∈ CopSet p (p * m + u), (x : ℚ)⁻¹) - h1 (u + 1)) =
                O_cop p (s + 1) (p * m + u) + (p : ℚ) ^ (s + 1) * h1 (u + 1) := by ring
            rwa [heq] at hsub
          have hsub_u : PDiv p 1 (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t) := by
            rcases ht with rfl | rfl
            · have : ((p * m + u : ℕ) : ℚ) ^ 1 - (u : ℚ) ^ 1 = (p : ℚ) * (m : ℚ) := by push_cast; ring
              rw [this]; exact (PDiv.p p).mul_zero (PDiv.natCast p m)
            · have : ((p * m + u : ℕ) : ℚ) ^ 2 - (u : ℚ) ^ 2 =
                  (p : ℚ) * ((m : ℚ) * ((p : ℚ) * (m : ℚ) + 2 * (u : ℚ))) := by push_cast; ring
              rw [this]
              exact (PDiv.p p).mul_zero (PDiv.of_int_eq ((m : ℤ) * ((p : ℤ) * (m : ℤ) + 2 * (u : ℤ)))
                (by push_cast; ring))
          have t1 : PDiv p (s + 3) (Adiff (p ^ s) m * (O_cop p (s + 1) (p * m + u) + (p : ℚ) ^ (s + 1) * h1 (u + 1)) *
              ((p * m + u : ℕ) : ℚ) ^ t) := by
            have := (hA.mul hO_h1).mul_zero ((PDiv.natCast p (p * m + u)).pow t)
            rwa [show 1 + (s + 2) = s + 3 by omega] at this
          have t2 : PDiv p (s + 3) (Adiff (p ^ s) m * ((p : ℚ) ^ (s + 1) * h1 (u + 1)) *
              (((p * m + u : ℕ) : ℚ) ^ t - (u : ℚ) ^ t)) := by
            have hA_p := hA.mul ((PDiv.pow_p p (s + 1)).mul_zero (h1_pdiv_zero (k := u + 1) hp (by omega)))
            have h2 := hA_p.mul hsub_u
            rwa [show 1 + (s + 1) + 1 = s + 3 by omega] at h2
          exact t1.sub hp t2
        have hY_term : PDiv p (s + 3) ((p : ℚ) ^ (s + 1) * Ys p s * (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1))) := by
          have huh1_0 : PDiv p 0 (∑ u ∈ Finset.range p, (u : ℚ) ^ t * h1 (u + 1)) :=
            PDiv.sum hp _ _ fun u hu =>
              ((PDiv.natCast p u).pow t).zero_mul (h1_pdiv_zero hp (by rw [Finset.mem_range] at hu; omega))
          exact (((PDiv.pow_p p (s + 1)).mul (Ys_pdiv hp hp5 s (by omega))).mul_zero huh1_0).mono (by omega)
        simpa using hdiff.sub hp hY_term
      have hW_part : PDiv p (s + 3)
          (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t) := by
        rcases sum_range_p_pow_dvd hp hp5 with ⟨hu1, hu2⟩
        rcases ht with rfl | rfl
        · have hrew : (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ 1) =
              (p : ℚ) ^ 2 * (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ 1) +
              Xs p s * (∑ u ∈ Finset.range p, (u : ℚ)) := by
            have hX : Xs p s * (∑ u ∈ Finset.range p, (u : ℚ)) =
                ∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p, (W (p ^ s) m - 2) * (u : ℚ) := by
              simp only [Xs, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
            rw [hX, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hterm : ∀ u, (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ 1 =
                (W (p ^ s) m - 2) * ((p : ℚ) * (m : ℚ)) + (W (p ^ s) m - 2) * (u : ℚ) := fun u => by push_cast; ring
            rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]; ring
          rw [hrew]
          have t1 : PDiv p (s + 3) ((p : ℚ) ^ 2 * ∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ 1) :=
            ((PDiv.pow_p p 2).mul (ih hs2 1 (Or.inl rfl))).mono (by omega)
          have t2 : PDiv p (s + 3) (Xs p s * ∑ u ∈ Finset.range p, (u : ℚ)) := by
            have := (Xs_pdiv_s_add_2 hp hp5 s hs2).mul hu1; rwa [show s + 2 + 1 = s + 3 by omega] at this
          exact t1.add hp t2
        · have hrew : (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
              (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ 2) =
              (p : ℚ) ^ 3 * (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ 2) +
              2 * (p : ℚ) * (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ 1) *
                (∑ u ∈ Finset.range p, (u : ℚ)) +
              Xs p s * (∑ u ∈ Finset.range p, (u : ℚ) ^ 2) := by
            have hX1 : 2 * (p : ℚ) * (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ 1) *
                (∑ u ∈ Finset.range p, (u : ℚ)) =
                ∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
                  2 * (p : ℚ) * ((W (p ^ s) m - 2) * (m : ℚ) ^ 1) * (u : ℚ) := by
              rw [show 2 * (p : ℚ) * (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ 1) =
                  ∑ m ∈ Finset.range (p ^ s), 2 * (p : ℚ) * ((W (p ^ s) m - 2) * (m : ℚ) ^ 1) from Finset.mul_sum _ _ _,
                  Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
            have hX2 : Xs p s * (∑ u ∈ Finset.range p, (u : ℚ) ^ 2) =
                ∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p, (W (p ^ s) m - 2) * (u : ℚ) ^ 2 := by
              simp only [Xs, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
            rw [hX1, hX2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hexp : ∀ u : ℕ, (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ 2 =
                (W (p ^ s) m - 2) * ((p : ℚ) ^ 2 * (m : ℚ) ^ 2) +
                2 * (p : ℚ) * ((W (p ^ s) m - 2) * (m : ℚ) ^ 1) * (u : ℚ) +
                (W (p ^ s) m - 2) * (u : ℚ) ^ 2 := fun u => by push_cast; ring
            rw [Finset.sum_congr rfl fun u _ => hexp u, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          rw [hrew]
          have t1 : PDiv p (s + 3) ((p : ℚ) ^ 3 * ∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ 2) :=
            ((PDiv.pow_p p 3).mul (ih hs2 2 (Or.inr rfl))).mono (by omega)
          have t2 : PDiv p (s + 3) (2 * (p : ℚ) * (∑ m ∈ Finset.range (p ^ s), (W (p ^ s) m - 2) * (m : ℚ) ^ 1) *
              (∑ u ∈ Finset.range p, (u : ℚ))) := by
            have h2p : PDiv p 1 (2 * (p : ℚ)) := by
              have := (PDiv.intCast p 2).zero_mul (PDiv.p p); push_cast at this; exact this
            exact ((h2p.mul (ih hs2 1 (Or.inl rfl))).mul hu1).mono (by omega)
          have t3 : PDiv p (s + 3) (Xs p s * ∑ u ∈ Finset.range p, (u : ℚ) ^ 2) := by
            have := (Xs_pdiv_s_add_2 hp hp5 s hs2).mul hu2; rwa [show s + 2 + 1 = s + 3 by omega] at this
          exact (t1.add hp t2).add hp t3
      have hcomb := (herr.add hp hAdiff_part).add hp hW_part
      have heq : ((∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            (W (p ^ (s + 1)) (p * m + u) - 2) * ((p * m + u : ℕ) : ℚ) ^ t) -
          (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t) -
          (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) * ((p * m + u : ℕ) : ℚ) ^ t)) +
          (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            Adiff (p ^ s) m * O_cop p (s + 1) (p * m + u) * ((p * m + u : ℕ) : ℚ) ^ t) +
          (∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            (W (p ^ s) m - 2) * ((p * m + u : ℕ) : ℚ) ^ t) =
          ∑ m ∈ Finset.range (p ^ s), ∑ u ∈ Finset.range p,
            (W (p ^ (s + 1)) (p * m + u) - 2) * ((p * m + u : ℕ) : ℚ) ^ t := by ring
      rw [heq] at hcomb; rwa [← hps]

private lemma choose_two_mul_p_pow_sub_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ s, 1 ≤ s → PDiv p 3 (((2 * p ^ s).choose (p ^ s) : ℚ) - 2) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_add, pow_one]
      by_cases hp7 : 7 ≤ p
      · have hcent : ((2 * p).choose p : ℚ) = 2 * ∏ t ∈ USet p 1 1, (1 + (p : ℚ) ^ 1 / (t : ℚ)) := by
          have h := choose_p_mul_eq_choose_mul_prod p 2 1 hp (by omega)
          have h21 : (2 : ℕ).choose 1 = 2 := by decide
          rw [mul_comm p 2, mul_one, h21] at h; simpa [pow_one] using h
        rw [hcent]
        have hP := (prod_one_add_USet_pdiv (p := p) (e := 1) hp hp5 le_rfl).1 hp7
        have hS2 : PDiv p 3 ((p : ℚ) ^ 2 * S2 p 1) := by
          have := (PDiv.pow_p p 2).mul (sum_USet_inv_sq hp hp5 le_rfl); simpa [S2] using this
        have hP3 : PDiv p 3 ((∏ t ∈ USet p 1 1, (1 + (p : ℚ) ^ 1 / (t : ℚ))) - 1) := by
          have := (hP.mono (by omega : 3 ≤ 5 * 1)).sub hp hS2
          simpa using this
        have h2P := (PDiv.intCast p 2).zero_mul hP3
        push_cast at h2P
        have heq : 2 * ((∏ t ∈ USet p 1 1, (1 + (p : ℚ) ^ 1 / (t : ℚ))) - 1) =
            2 * (∏ t ∈ USet p 1 1, (1 + (p : ℚ) ^ 1 / (t : ℚ))) - 2 := by ring
        rwa [heq] at h2P
      · have hp_eq : p = 5 := by
          have : p = 5 ∨ p = 6 := by omega
          rcases this with rfl | rfl
          · rfl
          · exfalso; exact absurd hp (by decide)
        subst hp_eq
        refine ⟨2, 1, by decide, ?_⟩
        norm_num [Nat.choose]
    · have hs1 : 1 ≤ s := by omega
      have hcent : ((2 * p ^ (s + 1)).choose (p ^ (s + 1)) : ℚ) =
          ((2 * p ^ s).choose (p ^ s) : ℚ) * ∏ t ∈ USet p 1 (s + 1), (1 + (p : ℚ) ^ (s + 1) / (t : ℚ)) := by
        have h := choose_p_mul_eq_choose_mul_prod p (2 * p ^ s) (p ^ s) hp (by omega)
        have h1 : p * (2 * p ^ s) = 2 * p ^ (s + 1) := by rw [pow_succ']; ring
        have h2 : p * p ^ s = p ^ (s + 1) := (pow_succ' p s).symm
        have h3 : 2 * p ^ s - p ^ s = p ^ s := by omega
        have h4 : USet p (p ^ s) 1 = USet p 1 (s + 1) := by
          simp only [USet, one_mul]; rw [pow_one, pow_succ]
        rw [h1, h2, h3, h4] at h
        have h5 : ∀ t, (p : ℚ) * (p : ℚ) ^ s / (t : ℚ) = (p : ℚ) ^ (s + 1) / (t : ℚ) := fun t => by
          rw [pow_succ']
        simpa [h5] using h
      rw [hcent]
      set P := ∏ t ∈ USet p 1 (s + 1), (1 + (p : ℚ) ^ (s + 1) / (t : ℚ))
      have hP := (prod_one_add_USet_pdiv (p := p) (e := s + 1) hp hp5 (by omega)).2 (by omega)
      have hS2 : PDiv p 3 ((p : ℚ) ^ (2 * (s + 1)) * S2 p (s + 1)) :=
        ((PDiv.pow_p p (2 * (s + 1))).mul (sum_USet_inv_sq hp hp5 (by omega))).mono (by omega)
      have hP3 : PDiv p 3 (P - 1) := by
        have := (hP.mono (by omega : 3 ≤ 5 * (s + 1) - 1)).sub hp hS2
        simpa [P] using this
      have hrew : ((2 * p ^ s).choose (p ^ s) : ℚ) * P - 2 =
          (((2 * p ^ s).choose (p ^ s) : ℚ) - 2) + ((2 * p ^ s).choose (p ^ s) : ℚ) * (P - 1) := by ring
      rw [hrew]
      exact (ih hs1).add hp ((PDiv.natCast p ((2 * p ^ s).choose (p ^ s))).zero_mul hP3)

private lemma sum_Ico_p_pow_inv_pdiv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ s, 1 ≤ s → PDiv p 3 ((p : ℚ) ^ s * ∑ u ∈ Finset.Ico 1 (p ^ s), (u : ℚ)⁻¹) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_add, pow_one]
      have := (PDiv.p p).mul (wolstenholme_H1 hp hp5)
      rwa [show 1 + 2 = 3 by omega] at this
    · have hs1 : 1 ≤ s := by omega
      have hsplit : (∑ u ∈ Finset.Ico 1 (p ^ (s + 1)), (u : ℚ)⁻¹) =
          (p : ℚ)⁻¹ * (∑ m ∈ Finset.Ico 1 (p ^ s), (m : ℚ)⁻¹) + E1 p (p ^ s) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (p ^ (s + 1))) (fun u => p ∣ u)]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_bij (fun u _ => u / p) ?_ ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_Ico] at hu ⊢
            rcases hu.2 with ⟨q, rfl⟩
            rw [Nat.mul_div_cancel_left q hp.pos]
            have hlt : p * q < p * p ^ s := by simpa [pow_succ'] using hu.1.2
            refine ⟨?_, Nat.lt_of_mul_lt_mul_left hlt⟩
            by_contra h0
            have hq0 : q = 0 := by omega
            subst hq0; simp at hu
          · intro a ha b hb hab; simp only [Finset.mem_filter] at ha hb
            rcases ha.2 with ⟨qa, rfl⟩; rcases hb.2 with ⟨qb, rfl⟩
            rw [Nat.mul_div_cancel_left qa hp.pos, Nat.mul_div_cancel_left qb hp.pos] at hab
            rw [hab]
          · intro q hq; rw [Finset.mem_Ico] at hq
            refine ⟨p * q, ?_, Nat.mul_div_cancel_left q hp.pos⟩
            simp only [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by nlinarith [hp.pos], by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hq.2 hp.pos⟩,
                   dvd_mul_right p q⟩
          · intro u hu; simp only [Finset.mem_filter] at hu
            rcases hu.2 with ⟨q, rfl⟩
            rw [Nat.mul_div_cancel_left q hp.pos, Nat.cast_mul, mul_inv]
        · simp only [E1]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp only [Finset.mem_filter, Finset.mem_Ico, mem_USet]
          rw [pow_one, pow_succ]
          constructor
          · rintro ⟨⟨_, h2⟩, hnd⟩; exact ⟨h2, hnd⟩
          · rintro ⟨h2, hnd⟩
            refine ⟨⟨?_, h2⟩, hnd⟩
            by_contra h0
            have hu0 : u = 0 := by omega
            exact hnd (hu0 ▸ dvd_zero p)
      rw [hsplit, mul_add]
      have h1 : (p : ℚ) ^ (s + 1) * ((p : ℚ)⁻¹ * ∑ m ∈ Finset.Ico 1 (p ^ s), (m : ℚ)⁻¹) =
          (p : ℚ) ^ s * ∑ m ∈ Finset.Ico 1 (p ^ s), (m : ℚ)⁻¹ := by
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [pow_succ]; field_simp [hp0]
      rw [h1]
      have hE : PDiv p 3 ((p : ℚ) ^ (s + 1) * E1 p (p ^ s)) := by
        have hE1 := E1_pdiv_bound (p := p) (m := 1) (v := s) hp hp5
        simp only [one_mul] at hE1
        exact ((PDiv.pow_p p (s + 1)).mul hE1).mono (by omega)
      exact (ih hs1).add hp hE

private lemma Zs_sub_Ys_pdiv {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 1 ≤ s) :
    PDiv p 3 (Zs p s - Ys p s) := by
  have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  have hZs_eq : Zs p s = (∑ u ∈ Finset.Ico 1 (p ^ s), Adiff (p ^ s) (u - 1)) +
      ∑ u ∈ Finset.Ico 1 (p ^ s), ((p : ℚ) ^ s / (u : ℚ)) * W (p ^ s) (u - 1) := by
    simp only [Zs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Ico] at hu
    rw [Fk_sub_eq_Adiff_W hu.1 hu.2]
    have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : (p : ℚ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hp.ne_zero)
    push_cast; field_simp [hu0, hps0]
  have hYs_eq : Ys p s = (∑ u ∈ Finset.Ico 1 (p ^ s), Adiff (p ^ s) (u - 1)) +
      Adiff (p ^ s) (p ^ s - 1) := by
    simp only [Ys]
    have hps1 : p ^ s = (p ^ s - 1) + 1 := by omega
    conv_lhs => rw [hps1, Finset.sum_range_succ, ← hps1]
    congr 1
    refine Finset.sum_bij (fun j _ => j + 1)
      (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun a _ b _ h => by omega)
      (fun u hu => ⟨u - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hu; omega), by rw [Finset.mem_Ico] at hu; omega⟩)
      (fun _ _ => by simp)
  rw [hZs_eq, hYs_eq]
  have hrew : ((∑ u ∈ Finset.Ico 1 (p ^ s), Adiff (p ^ s) (u - 1)) +
        ∑ u ∈ Finset.Ico 1 (p ^ s), ((p : ℚ) ^ s / (u : ℚ)) * W (p ^ s) (u - 1)) -
      ((∑ u ∈ Finset.Ico 1 (p ^ s), Adiff (p ^ s) (u - 1)) + Adiff (p ^ s) (p ^ s - 1)) =
      2 * ((p : ℚ) ^ s * ∑ u ∈ Finset.Ico 1 (p ^ s), (u : ℚ)⁻¹) +
      (∑ u ∈ Finset.Ico 1 (p ^ s), ((p : ℚ) ^ s / (u : ℚ)) * (W (p ^ s) (u - 1) - 2)) -
      Adiff (p ^ s) (p ^ s - 1) := by
    have hsplitW : (∑ u ∈ Finset.Ico 1 (p ^ s), ((p : ℚ) ^ s / (u : ℚ)) * W (p ^ s) (u - 1)) =
        2 * ((p : ℚ) ^ s * ∑ u ∈ Finset.Ico 1 (p ^ s), (u : ℚ)⁻¹) +
        ∑ u ∈ Finset.Ico 1 (p ^ s), ((p : ℚ) ^ s / (u : ℚ)) * (W (p ^ s) (u - 1) - 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    linarith
  rw [hrew]
  have t1 : PDiv p 3 (2 * ((p : ℚ) ^ s * ∑ u ∈ Finset.Ico 1 (p ^ s), (u : ℚ)⁻¹)) := by
    have := (PDiv.intCast p 2).zero_mul (sum_Ico_p_pow_inv_pdiv hp hp5 s hs)
    push_cast at this; exact this
  have t2 : PDiv p 3 (∑ u ∈ Finset.Ico 1 (p ^ s), ((p : ℚ) ^ s / (u : ℚ)) * (W (p ^ s) (u - 1) - 2)) := by
    apply PDiv.sum hp; intro u hu; rw [Finset.mem_Ico] at hu
    have hW := (W_Adiff_pdiv hp hp5 s (u - 1) (by omega)).1
    -- u = m * p^v with p ∤ m and v < s, so p^s / u = p^(s - v) / m has PDiv p 1!
    have hpu : PDiv p 1 ((p : ℚ) ^ s / (u : ℚ)) := by
      have hu0 : u ≠ 0 := by omega
      set v := padicValNat p u
      set m := u / p ^ v
      have hdvd : p ^ v ∣ u := pow_padicValNat_dvd
      have hm_eq : u = p ^ v * m := (Nat.mul_div_cancel' hdvd).symm
      have hv_lt : v < s := by
        by_contra hge
        have : p ^ s ∣ u := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
        have := Nat.le_of_dvd (by omega) this; omega
      have hnd_m : ¬ p ∣ m := by
        intro hd
        have hd1 : p ^ (v + 1) ∣ u := by
          rw [hm_eq, pow_succ]; exact mul_dvd_mul_left (p ^ v) hd
        have : Fact p.Prime := ⟨hp⟩
        have hle := (padicValNat_dvd_iff_le hu0).mp hd1
        omega
      have hcm : Nat.Coprime m p := coprime_of_not_dvd hp hnd_m
      have hrew_u : (p : ℚ) ^ s / (u : ℚ) = (p : ℚ) ^ (s - v) / (m : ℚ) := by
        rw [hm_eq, Nat.cast_mul, Nat.cast_pow]
        have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by by_contra h0; rw [h0, mul_zero] at hm_eq; omega)
        have hps_eq : (p : ℚ) ^ s = (p : ℚ) ^ v * (p : ℚ) ^ (s - v) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : v ≤ s)]
        rw [hps_eq]; field_simp [hpv0, hm0]
      rw [hrew_u]
      exact ((PDiv.pow_p p (s - v)).mono (by omega : 1 ≤ s - v)).div_nat_coprime hcm
    simpa [show 1 + 2 = 3 by omega] using hpu.mul hW
  have t3 : PDiv p 3 (Adiff (p ^ s) (p ^ s - 1)) := by
    have hodd : Odd (p ^ s) := (hp.odd_of_ne_two (by omega)).pow
    have heven : Even (p ^ s - 1) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have hsign : (-1 : ℚ) ^ (p ^ s - 1) = 1 := heven.neg_one_pow
    have hch : ((2 * p ^ s - 1).choose (p ^ s - 1) : ℚ) = ((2 * p ^ s).choose (p ^ s) : ℚ) / 2 := by
      have h := Nat.add_one_mul_choose_eq (2 * p ^ s - 1) (p ^ s - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * p ^ s), Nat.sub_add_cancel hps_pos] at h
      have hQ : (2 * (p : ℚ) ^ s) * ((2 * p ^ s - 1).choose (p ^ s - 1) : ℚ) =
          ((2 * p ^ s).choose (p ^ s) : ℚ) * (p : ℚ) ^ s := by exact_mod_cast h
      have hps0 : (p : ℚ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hp.ne_zero)
      field_simp [hps0] at hQ ⊢; linarith
    have hAd_eq : Adiff (p ^ s) (p ^ s - 1) =
        (((2 * p ^ s).choose (p ^ s) : ℚ) / 2) * (1 - ((2 * p ^ s).choose (p ^ s) : ℚ) / 2) := by
      simp only [Adiff, Ap, Am, Nat.choose_self, hsign, one_mul]
      rw [show p ^ s + (p ^ s - 1) = 2 * p ^ s - 1 by omega, hch]; ring
    rw [hAd_eq]
    have hC := choose_two_mul_p_pow_sub_two hp hp5 s hs
    have h0 : PDiv p 0 (((2 * p ^ s).choose (p ^ s) : ℚ) / 2) :=
      (PDiv.natCast p ((2 * p ^ s).choose (p ^ s))).div_nat_coprime (coprime_two_of_ge_five hp hp5)
    have h3 : PDiv p 3 (1 - ((2 * p ^ s).choose (p ^ s) : ℚ) / 2) := by
      have hrew1 : 1 - ((2 * p ^ s).choose (p ^ s) : ℚ) / 2 = -((((2 * p ^ s).choose (p ^ s) : ℚ) - 2) / 2) := by ring
      rw [hrew1]; exact (hC.div_nat_coprime (coprime_two_of_ge_five hp hp5)).neg
    exact h0.zero_mul h3
  exact (t1.add hp t2).sub hp t3

-- ============================================================
-- Step 12: Part 2 Pieces Q1, lead_rem, and P2
-- ============================================================

private lemma inv_add_sq_trunc (K : ℕ) (hK : 1 ≤ K) {u x : ℚ} (hu : u ≠ 0) (hux : u + x ≠ 0) :
    ((u + x) ^ 2)⁻¹ =
      (∑ t ∈ Finset.range K, (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * x ^ t / u ^ (t + 2)) +
      (-1 : ℚ) ^ K * x ^ K * (((K + 1 : ℕ) : ℚ) * u + (K : ℚ) * x) / (u ^ (K + 1) * (u + x) ^ 2) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      simp only [Finset.sum_range_one, pow_zero, Nat.cast_one,
        zero_add, mul_one, one_mul]
      field_simp [hu, hux]; ring
    · rw [Finset.sum_range_succ, ih (by omega)]
      rw [add_assoc]
      congr 1
      have huK : u ^ (K + 2) ≠ 0 := pow_ne_zero (K + 2) hu
      have huK1 : u ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) hu
      have hux2 : (u + x) ^ 2 ≠ 0 := pow_ne_zero 2 hux
      field_simp [hu, huK, huK1, hux2]
      push_cast
      rw [show u ^ (K + 2) = u ^ (K + 1) * u by rw [pow_succ]]
      ring

private lemma Q1_pdiv {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDiv p (3 * r + 3) (((2 * p ^ r).choose (p ^ r) : ℚ) -
      ((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℚ) + 2 * (p : ℚ) ^ (2 * r) * S2 p r) := by
  set M := p ^ (r - 1)
  have hpr : p * M = p ^ r := by simp only [M]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hcent : ((2 * p ^ r).choose (p ^ r) : ℚ) =
      ((2 * M).choose M : ℚ) * ∏ t ∈ USet p 1 r, (1 + (p : ℚ) ^ r / (t : ℚ)) := by
    have h := choose_p_mul_eq_choose_mul_prod p (2 * M) M hp (by omega)
    have h1 : p * (2 * M) = 2 * p ^ r := by rw [← hpr]; ring
    have h3 : 2 * M - M = M := by omega
    have h4 : USet p M 1 = USet p 1 r := by
      simp only [USet, M, one_mul, pow_one]
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h1, hpr, h3, h4] at h
    have h5 : ∀ t, (p : ℚ) * (M : ℚ) / (t : ℚ) = (p : ℚ) ^ r / (t : ℚ) := fun t => by
      rw [← Nat.cast_mul, hpr, Nat.cast_pow]
    simpa [h5] using h
  rw [hcent]
  set P := ∏ t ∈ USet p 1 r, (1 + (p : ℚ) ^ r / (t : ℚ))
  have hrew : ((2 * M).choose M : ℚ) * P - ((2 * M).choose M : ℚ) + 2 * (p : ℚ) ^ (2 * r) * S2 p r =
      ((2 * M).choose M : ℚ) * (P - 1 + (p : ℚ) ^ (2 * r) * S2 p r) -
      (((2 * M).choose M : ℚ) - 2) * ((p : ℚ) ^ (2 * r) * S2 p r) := by ring
  rw [hrew]
  have hP := (prod_one_add_USet_pdiv (p := p) (e := r) hp hp5 (by omega)).2 hr
  have t1 : PDiv p (3 * r + 3) (((2 * M).choose M : ℚ) * (P - 1 + (p : ℚ) ^ (2 * r) * S2 p r)) :=
    ((PDiv.natCast p ((2 * M).choose M)).zero_mul hP).mono (by omega)
  have hC := choose_two_mul_p_pow_sub_two hp hp5 (r - 1) (by omega)
  have hS2 : PDiv p (3 * r) ((p : ℚ) ^ (2 * r) * S2 p r) := by
    have := (PDiv.pow_p p (2 * r)).mul (sum_USet_inv_sq (e := r) hp hp5 (by omega))
    rwa [show 2 * r + r = 3 * r by omega] at this
  have t2 : PDiv p (3 * r + 3) ((((2 * M).choose M : ℚ) - 2) * ((p : ℚ) ^ (2 * r) * S2 p r)) := by
    simpa [M, show 3 + 3 * r = 3 * r + 3 by omega] using hC.mul hS2
  exact t1.sub hp t2

private lemma lead_rem_sub_main {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r)
    (hcase : (r = 2 ∧ 7 ≤ p) ∨ 3 ≤ r) :
    PDiv p (3 * r + 3)
      ((∑ j ∈ Finset.range (p ^ (r - 1)), ∑ u ∈ Finset.Ico 1 p,
          ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * (W (p ^ (r - 1)) j - 2)) -
       (p : ℚ) ^ (2 * r) * S2 p 1 * Xs p (r - 1)) := by
  set s := r - 1
  have hs1 : 1 ≤ s := by omega
  set K := r + 3
  have hK1 : 1 ≤ K := by omega
  -- Apply inv_add_sq_trunc K to each 1/(p*j + u)^2!
  have hsplit : (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
        ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * (W (p ^ s) j - 2)) -
      (p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s =
      (p : ℚ) ^ (2 * r) *
        (∑ t ∈ Finset.Ico 1 K,
          (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t *
            (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ (t + 2)) *
            (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t)) +
      (p : ℚ) ^ (2 * r) *
        (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
          (W (p ^ s) j - 2) * ((-1 : ℚ) ^ K * ((p : ℚ) * (j : ℚ)) ^ K *
            (((K + 1 : ℕ) : ℚ) * (u : ℚ) + (K : ℚ) * ((p : ℚ) * (j : ℚ))) /
            ((u : ℚ) ^ (K + 1) * ((p * j + u : ℕ) : ℚ) ^ 2))) := by
    have hterm : ∀ j ∈ Finset.range (p ^ s), ∀ u ∈ Finset.Ico 1 p,
        ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * (W (p ^ s) j - 2) =
        (p : ℚ) ^ (2 * r) * (W (p ^ s) j - 2) * ((u : ℚ)⁻¹) ^ 2 +
        (p : ℚ) ^ (2 * r) * (∑ t ∈ Finset.Ico 1 K,
          (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t * ((u : ℚ)⁻¹) ^ (t + 2) *
            ((W (p ^ s) j - 2) * (j : ℚ) ^ t)) +
        (p : ℚ) ^ (2 * r) * ((W (p ^ s) j - 2) * ((-1 : ℚ) ^ K * ((p : ℚ) * (j : ℚ)) ^ K *
          (((K + 1 : ℕ) : ℚ) * (u : ℚ) + (K : ℚ) * ((p : ℚ) * (j : ℚ))) /
          ((u : ℚ) ^ (K + 1) * ((p * j + u : ℕ) : ℚ) ^ 2))) := by
      intro j _ u hu; rw [Finset.mem_Ico] at hu
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hux0 : (u : ℚ) + (p : ℚ) * (j : ℚ) ≠ 0 := by
        have hnz : ((p * j + u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        intro h0; apply hnz; push_cast; linarith
      have htr := inv_add_sq_trunc K hK1 hu0 hux0
      have hcast : ((p * j + u : ℕ) : ℚ) = (u : ℚ) + (p : ℚ) * (j : ℚ) := by push_cast; ring
      rw [hcast, div_eq_mul_inv, htr]
      have hrange : (∑ t ∈ Finset.range K, (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * ((p : ℚ) * (j : ℚ)) ^ t / (u : ℚ) ^ (t + 2)) =
          ((u : ℚ)⁻¹) ^ 2 + ∑ t ∈ Finset.Ico 1 K,
            (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t * ((u : ℚ)⁻¹) ^ (t + 2) * (j : ℚ) ^ t := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hK1]
        simp only [pow_zero, zero_add, Nat.cast_one, mul_one, one_mul, inv_pow, div_eq_mul_inv]
        congr 1; refine Finset.sum_congr rfl fun t _ => by rw [mul_pow]; ring
      rw [hrange]
      have hsum_eq : (p : ℚ) ^ (2 * r) * (∑ t ∈ Finset.Ico 1 K,
            (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t * ((u : ℚ)⁻¹) ^ (t + 2) * (j : ℚ) ^ t) *
            (W (p ^ s) j - 2) =
          (p : ℚ) ^ (2 * r) * ∑ t ∈ Finset.Ico 1 K,
            (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t * ((u : ℚ)⁻¹) ^ (t + 2) *
              ((W (p ^ s) j - 2) * (j : ℚ) ^ t) := by
        rw [mul_assoc, mul_comm _ (W (p ^ s) j - 2), Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun t _ => by ring
      linear_combination hsum_eq
    have hL : (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
          ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * (W (p ^ s) j - 2)) =
        (p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s +
        (p : ℚ) ^ (2 * r) *
          (∑ t ∈ Finset.Ico 1 K,
            (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t *
              (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ (t + 2)) *
              (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t)) +
        (p : ℚ) ^ (2 * r) *
          (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            (W (p ^ s) j - 2) * ((-1 : ℚ) ^ K * ((p : ℚ) * (j : ℚ)) ^ K *
              (((K + 1 : ℕ) : ℚ) * (u : ℚ) + (K : ℚ) * ((p : ℚ) * (j : ℚ))) /
              ((u : ℚ) ^ (K + 1) * ((p * j + u : ℕ) : ℚ) ^ 2))) := by
      have h1 : ∀ j ∈ Finset.range (p ^ s),
          (∑ u ∈ Finset.Ico 1 p, ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * (W (p ^ s) j - 2)) =
          (p : ℚ) ^ (2 * r) * (W (p ^ s) j - 2) * S2 p 1 +
          (p : ℚ) ^ (2 * r) * (∑ t ∈ Finset.Ico 1 K,
            (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t *
              (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ (t + 2)) *
              ((W (p ^ s) j - 2) * (j : ℚ) ^ t)) +
          (p : ℚ) ^ (2 * r) * (∑ u ∈ Finset.Ico 1 p,
            (W (p ^ s) j - 2) * ((-1 : ℚ) ^ K * ((p : ℚ) * (j : ℚ)) ^ K *
              (((K + 1 : ℕ) : ℚ) * (u : ℚ) + (K : ℚ) * ((p : ℚ) * (j : ℚ))) /
              ((u : ℚ) ^ (K + 1) * ((p * j + u : ℕ) : ℚ) ^ 2))) := by
        intro j hj
        rw [Finset.sum_congr rfl (hterm j hj), Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 1; congr 1
        · rw [S2, USet_one_eq_Ico hp]
        · rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1; congr 1
      · simp only [Xs, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]
    linarith
  rw [hsplit]
  apply PDiv.add hp
  · -- Show each t ∈ Ico 1 K term has PDiv p (r + 3), then multiply by p^(2*r)!
    suffices hsum : PDiv p (r + 3)
        (∑ t ∈ Finset.Ico 1 K,
          (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t *
            (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ (t + 2)) *
            (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t)) by
      have hm := (PDiv.pow_p p (2 * r)).mul hsum
      rwa [show 2 * r + (r + 3) = 3 * r + 3 by omega] at hm
    apply PDiv.sum hp; intro t ht; rw [Finset.mem_Ico] at ht
    have hcoeff0 : PDiv p 0 ((-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ)) :=
      PDiv.of_int_eq ((-1 : ℤ) ^ t * ((t + 1 : ℕ) : ℤ)) (by push_cast; ring)
    have hH_0 : ∀ d, PDiv p 0 (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ d) := fun d =>
      PDiv.sum hp _ _ fun u hu => by
        rw [Finset.mem_Ico] at hu
        exact (PDiv.inv_nat_coprime (coprime_of_not_dvd hp fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)).pow d
    have hH_odd : ∀ d, Odd d → PDiv p 1 (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ d) := fun d hd => by
      rw [← USet_one_eq_Ico hp]; exact sum_USet_inv_pow_odd hp hp5 le_rfl hd
    have hW_2 : PDiv p 2 (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t) :=
      PDiv.sum hp _ _ fun j hj =>
        (W_Adiff_pdiv hp hp5 s j (Finset.mem_range.mp hj)).1.mul_zero ((PDiv.natCast p j).pow t)
    rcases hcase with ⟨rfl, hp7⟩ | hr3
    · -- r = 2, p >= 7, need PDiv p 5!
      have hrew : (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t *
          (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ (t + 2)) *
          (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t) =
          ((-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ)) *
          ((p : ℚ) ^ t * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ (t + 2)) *
            (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t)) := by ring
      rw [hrew]; apply hcoeff0.zero_mul
      by_cases ht1 : t = 1
      · subst ht1
        have hH3 : PDiv p 2 (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 3) := wolstenholme_H3 hp hp7
        exact (((PDiv.pow_p p 1).mul hH3).mul hW_2).mono (by omega)
      · by_cases ht2 : t = 2
        · subst ht2
          have hH4 : PDiv p 1 (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) := by
            rw [← USet_one_eq_Ico hp]; exact sum_inv_pow4_mod_p hp hp7
          exact (((PDiv.pow_p p 2).mul hH4).mul hW_2).mono (by omega)
        · have ht3 : 3 ≤ t := by omega
          exact ((((PDiv.pow_p p t).mul_zero (hH_0 (t + 2))).mul hW_2)).mono (by omega)
    · -- r >= 3, p >= 5, s = r - 1 >= 2, need PDiv p (r + 3) = PDiv p (s + 4)!
      have hs2 : 2 ≤ s := by omega
      have hrew : (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) * (p : ℚ) ^ t *
          (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ (t + 2)) *
          (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t) =
          ((-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ)) *
          ((p : ℚ) ^ t * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ (t + 2)) *
            (∑ j ∈ Finset.range (p ^ s), (W (p ^ s) j - 2) * (j : ℚ) ^ t)) := by ring
      rw [hrew]; apply hcoeff0.zero_mul
      by_cases ht1 : t = 1
      · subst ht1
        have hH3 := hH_odd 3 ⟨1, by norm_num⟩
        have hW12 := W_weighted_pdiv_12 hp hp5 s hs2 1 (Or.inl rfl)
        exact (((PDiv.pow_p p 1).mul hH3).mul hW12).mono (by omega)
      · by_cases ht2 : t = 2
        · subst ht2
          have hW12 := W_weighted_pdiv_12 hp hp5 s hs2 2 (Or.inr rfl)
          exact (((PDiv.pow_p p 2).mul_zero (hH_0 4)).mul hW12).mono (by omega)
        · by_cases ht3 : t = 3
          · subst ht3
            have hH5 := hH_odd 5 ⟨2, by norm_num⟩
            have hWall := W_weighted_pdiv_all hp hp5 s hs2 3
            exact (((PDiv.pow_p p 3).mul hH5).mul hWall).mono (by omega)
          · have ht4 : 4 ≤ t := by omega
            have hWall := W_weighted_pdiv_all hp hp5 s hs2 t
            exact (((PDiv.pow_p p t).mul_zero (hH_0 (t + 2))).mul hWall).mono (by omega)
  · -- Remainder term has p^(2*r) * p^K = p^(3*r + 3)!
    suffices hrem : PDiv p (r + 3)
        (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
          (W (p ^ s) j - 2) * ((-1 : ℚ) ^ K * ((p : ℚ) * (j : ℚ)) ^ K *
            (((K + 1 : ℕ) : ℚ) * (u : ℚ) + (K : ℚ) * ((p : ℚ) * (j : ℚ))) /
            ((u : ℚ) ^ (K + 1) * ((p * j + u : ℕ) : ℚ) ^ 2))) by
      have hm := (PDiv.pow_p p (2 * r)).mul hrem
      rwa [show 2 * r + (r + 3) = 3 * r + 3 by omega] at hm
    apply PDiv.sum hp; intro j hj; apply PDiv.sum hp; intro u hu
    rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hu
    have hW0 : PDiv p 0 (W (p ^ s) j - 2) := (W_Adiff_pdiv hp hp5 s j hj).1.mono (by omega)
    have hcu : Nat.Coprime u p := coprime_of_not_dvd hp fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hcpju : Nat.Coprime (p * j + u) p := coprime_of_not_dvd hp fun hd => by
      have hu_dvd : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p j)).mp hd
      have := Nat.le_of_dvd (by omega) hu_dvd; omega
    have hrew : (W (p ^ s) j - 2) * ((-1 : ℚ) ^ K * ((p : ℚ) * (j : ℚ)) ^ K *
        (((K + 1 : ℕ) : ℚ) * (u : ℚ) + (K : ℚ) * ((p : ℚ) * (j : ℚ))) /
        ((u : ℚ) ^ (K + 1) * ((p * j + u : ℕ) : ℚ) ^ 2)) =
        (W (p ^ s) j - 2) * ((p : ℚ) ^ K * ((-1 : ℚ) ^ K * (j : ℚ) ^ K *
          (((K + 1 : ℕ) : ℚ) * (u : ℚ) + (K : ℚ) * ((p : ℚ) * (j : ℚ)))) /
          (((u ^ (K + 1) * (p * j + u) ^ 2 : ℕ) : ℚ))) := by
      rw [mul_pow]; push_cast; ring
    rw [hrew]
    have hpoly : PDiv p 0 ((-1 : ℚ) ^ K * (j : ℚ) ^ K *
        (((K + 1 : ℕ) : ℚ) * (u : ℚ) + (K : ℚ) * ((p : ℚ) * (j : ℚ)))) :=
      PDiv.of_int_eq ((-1 : ℤ) ^ K * (j : ℤ) ^ K *
        (((K + 1 : ℕ) : ℤ) * (u : ℤ) + (K : ℤ) * ((p : ℤ) * (j : ℤ)))) (by push_cast; ring)
    exact hW0.zero_mul (((PDiv.pow_p p K).mul_zero hpoly).div_nat_coprime
      ((hcu.pow_left (K + 1)).mul_left (hcpju.pow_left 2)))

private lemma P2_sub_main {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r)
    (hcase : (r = 2 ∧ 7 ≤ p) ∨ 3 ≤ r) :
    PDiv p (3 * r + 3)
      ((∑ j ∈ Finset.range (p ^ (r - 1)), ∑ u ∈ Finset.Ico 1 p,
          ((Fk (p ^ r) (p * j + u) + Fk_neg (p ^ r) (p * j + u)) -
           ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * W (p ^ (r - 1)) j)) +
       (p : ℚ) ^ (3 * r) * Ys p (r - 1) * M12 p) := by
  set s := r - 1
  have hpr : p ^ r = p * p ^ s := by simp only [s]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  -- Rewrite each summand using Fk_add_eq_W_Adiff and W_split / Adiff_split at k - 1 = p*j + (u - 1)!
  have hterm_eq : ∀ j ∈ Finset.range (p ^ s), ∀ u ∈ Finset.Ico 1 p,
      (Fk (p ^ r) (p * j + u) + Fk_neg (p ^ r) (p * j + u)) -
        ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * W (p ^ s) j =
      ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
        (W (p ^ s) j * ((E_cop p r (p * j + (u - 1)) - 1) +
           ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * O_cop p r (p * j + (u - 1))) +
         Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
           ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1)))) := by
    intro j hj u hu; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hu
    have hk1 : 1 ≤ p * j + u := by omega
    have hkN : p * j + u < p ^ r := by rw [hpr]; nlinarith [hp.pos]
    rw [Fk_add_eq_W_Adiff hk1 hkN]
    have hsub1 : p * j + u - 1 = p * j + (u - 1) := by omega
    rw [hsub1, W_split hp (by omega) hj (by omega), Adiff_split hp (by omega) hj (by omega)]
    push_cast
    rw [show ((p : ℚ) ^ r / ((p : ℚ) * (j : ℚ) + (u : ℚ))) ^ 2 =
        (p : ℚ) ^ (2 * r) / ((p : ℚ) * (j : ℚ) + (u : ℚ)) ^ 2 by
      rw [div_pow, ← pow_mul, mul_comm]]
    ring
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl (hterm_eq j hj)]
  have hsplit_sum : (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
        ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
          (W (p ^ s) j * ((E_cop p r (p * j + (u - 1)) - 1) +
             ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * O_cop p r (p * j + (u - 1))) +
           Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
             ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1))))) +
      (p : ℚ) ^ (3 * r) * Ys p s * M12 p =
      (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
        ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
          (W (p ^ s) j * ((E_cop p r (p * j + (u - 1)) - 1) +
            ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * O_cop p r (p * j + (u - 1))))) +
      ((∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
        ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
          (Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
            ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1))))) +
       (p : ℚ) ^ (3 * r) * Ys p s * M12 p) := by
    have h1 : ∀ j, (∑ u ∈ Finset.Ico 1 p,
        ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
          (W (p ^ s) j * ((E_cop p r (p * j + (u - 1)) - 1) +
             ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * O_cop p r (p * j + (u - 1))) +
           Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
             ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1))))) =
        (∑ u ∈ Finset.Ico 1 p, ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
          (W (p ^ s) j * ((E_cop p r (p * j + (u - 1)) - 1) +
            ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * O_cop p r (p * j + (u - 1))))) +
        (∑ u ∈ Finset.Ico 1 p, ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
          (Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
            ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1))))) := fun j => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib]; ring
  rw [hsplit_sum]
  apply PDiv.add hp
  · -- Part A: W(p^s, j) * ((E - 1) + (p^r / k) * O)
    rcases hcase with ⟨rfl, hp7⟩ | hr3
    · -- r = 2, p >= 7, target PDiv p 9!
      apply PDiv.sum hp; intro j hj; rw [Finset.mem_range] at hj
      -- Main term summed over u is p^8 * (M112 - 3*M22 - 2*M13) which has PDiv p 9!
      have hM_sum : PDiv p 9 ((p : ℚ) ^ 8 *
          ((∑ u ∈ Finset.Ico 1 p, (h1 u) ^ 2 / (u : ℚ) ^ 2) -
           3 * (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) -
           2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3))) := by
        have hM1 := M112_pdiv hp hp7
        have hM2 : PDiv p 1 (3 * ∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) := by
          have := (PDiv.intCast p 3).zero_mul (M22_pdiv hp hp7); push_cast at this; exact this
        have hM3 : PDiv p 1 (2 * ∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3) := by
          have := (PDiv.intCast p 2).zero_mul (by simpa [h1] using sum_H_div_cube hp hp7)
          push_cast at this; exact this
        have hm := (PDiv.pow_p p 8).mul ((hM1.sub hp hM2).sub hp hM3)
        rwa [show 8 + 1 = 9 by omega] at hm
      suffices hdiff : PDiv p 9
          ((∑ u ∈ Finset.Ico 1 p, ((p : ℚ) ^ 4 / ((p * j + u : ℕ) : ℚ) ^ 2) *
              (W (p ^ s) j * ((E_cop p 2 (p * j + (u - 1)) - 1) +
                ((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * O_cop p 2 (p * j + (u - 1))))) -
           (p : ℚ) ^ 8 *
             ((∑ u ∈ Finset.Ico 1 p, (h1 u) ^ 2 / (u : ℚ) ^ 2) -
              3 * (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) -
              2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3))) by
        simpa using hdiff.add hp hM_sum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro u hu; rw [Finset.mem_Ico] at hu
      have hcu : Nat.Coprime u p := coprime_of_not_dvd hp fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      have hcpju : Nat.Coprime (p * j + u) p := coprime_of_not_dvd hp fun hd => by
        have hu_dvd : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p j)).mp hd
        have := Nat.le_of_dvd (by omega) hu_dvd; omega
      have hW2 := (W_Adiff_pdiv hp hp5 s j hj).1
      rcases E_O_cop_approx (p := p) (s := 2) (n := p * j + (u - 1)) hp hp5 (by omega) with ⟨hE4, hO2, hO6, hE8⟩
      rcases H1_cop_approx (p := p) (m := j) (u := u - 1) hp hp5 (by omega) with ⟨h1c, _, h2c⟩
      rw [Nat.sub_add_cancel hu.1] at h1c h2c
      set H1C := ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹
      set H2C := ∑ t ∈ CopSet p (p * j + (u - 1)), ((t : ℚ)⁻¹) ^ 2
      have hH1_0 : PDiv p 0 H1C :=
        PDiv.sum hp _ _ fun t ht => PDiv.inv_nat_coprime (coprime_of_not_dvd hp (Finset.mem_filter.mp ht).2)
      -- Show (E - 1) + (p^2/k)*O - (p^4/2)*((h1 u)^2 - 3*h2 u - 2*h1 u / u) has PDiv p 5!
      have hinner : PDiv p 5
          ((E_cop p 2 (p * j + (u - 1)) - 1) + ((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * O_cop p 2 (p * j + (u - 1)) -
           (p : ℚ) ^ 4 * ((h1 u) ^ 2 - 3 * h2 u - 2 * (h1 u / (u : ℚ))) / 2) := by
        have hsq_d : PDiv p 1 (H1C ^ 2 - (h1 u) ^ 2) := by
          have : H1C ^ 2 - (h1 u) ^ 2 = (H1C - h1 u) * (H1C + h1 u) := by ring
          rw [this]; exact h1c.mul_zero (hH1_0.add hp (h1_pdiv_zero hp (by omega)))
        have hE_p5 : PDiv p 5 ((E_cop p 2 (p * j + (u - 1)) - 1) - (p : ℚ) ^ 4 * ((h1 u) ^ 2 - 3 * h2 u) / 2) := by
          have hE_d : PDiv p 5 ((p : ℚ) ^ 4 * ((H1C ^ 2 - (h1 u) ^ 2) - 3 * (H2C - h2 u)) / 2) := by
            have h3 : PDiv p 1 (3 * (H2C - h2 u)) := by
              have := (PDiv.intCast p 3).zero_mul h2c; push_cast at this; exact this
            have hm := ((PDiv.pow_p p 4).mul (hsq_d.sub hp h3)).div_nat_coprime (coprime_two_of_ge_five hp hp5)
            push_cast at hm; exact hm
          have hcomb := (hE8.mono (by omega : 5 ≤ 4 * 2)).add hp hE_d
          have heq : (E_cop p 2 (p * j + (u - 1)) - 1 - (p : ℚ) ^ (2 * 2) * (H1C ^ 2 - 3 * H2C) / 2) +
              (p : ℚ) ^ 4 * (H1C ^ 2 - (h1 u) ^ 2 - 3 * (H2C - h2 u)) / 2 =
              E_cop p 2 (p * j + (u - 1)) - 1 - (p : ℚ) ^ 4 * ((h1 u) ^ 2 - 3 * h2 u) / 2 := by ring
          rwa [heq] at hcomb
        have hO_p5 : PDiv p 5 (((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * O_cop p 2 (p * j + (u - 1)) +
            (p : ℚ) ^ 4 * (h1 u / (u : ℚ))) := by
          have hO_a : PDiv p 5 (((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * (O_cop p 2 (p * j + (u - 1)) + (p : ℚ) ^ 2 * H1C)) :=
            (((PDiv.pow_p p 2).div_nat_coprime hcpju).mul hO6).mono (by omega)
          have hO_b : PDiv p 5 ((p : ℚ) ^ 4 * (H1C / ((p * j + u : ℕ) : ℚ) - h1 u / (u : ℚ))) := by
            have hd : PDiv p 1 (H1C / ((p * j + u : ℕ) : ℚ) - h1 u / (u : ℚ)) := by
              have hrew1 : H1C / ((p * j + u : ℕ) : ℚ) - h1 u / (u : ℚ) =
                  (H1C - h1 u) / ((p * j + u : ℕ) : ℚ) -
                  h1 u * ((p : ℚ) * (j : ℚ) / (((u * (p * j + u) : ℕ) : ℚ))) := by
                have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hku0 : ((p * j + u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                push_cast; field_simp [hu0, hku0]; ring
              rw [hrew1]
              have ha := h1c.div_nat_coprime hcpju
              have hb := (h1_pdiv_zero (k := u) hp (by omega)).zero_mul
                (((PDiv.p p).mul_zero (PDiv.natCast p j)).div_nat_coprime (hcu.mul_left hcpju))
              exact ha.sub hp hb
            have hm := (PDiv.pow_p p 4).mul hd
            rwa [show 4 + 1 = 5 by omega] at hm
          have hcomb := hO_a.sub hp hO_b
          have heq : ((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * (O_cop p 2 (p * j + (u - 1)) + (p : ℚ) ^ 2 * H1C) -
              (p : ℚ) ^ 4 * (H1C / ((p * j + u : ℕ) : ℚ) - h1 u / (u : ℚ)) =
              ((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * O_cop p 2 (p * j + (u - 1)) + (p : ℚ) ^ 4 * (h1 u / (u : ℚ)) := by ring
          rwa [heq] at hcomb
        have hcomb := hE_p5.add hp hO_p5
        have heq : (E_cop p 2 (p * j + (u - 1)) - 1 - (p : ℚ) ^ 4 * ((h1 u) ^ 2 - 3 * h2 u) / 2) +
            (((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * O_cop p 2 (p * j + (u - 1)) + (p : ℚ) ^ 4 * (h1 u / (u : ℚ))) =
            (E_cop p 2 (p * j + (u - 1)) - 1) + ((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * O_cop p 2 (p * j + (u - 1)) -
            (p : ℚ) ^ 4 * ((h1 u) ^ 2 - 3 * h2 u - 2 * (h1 u / (u : ℚ))) / 2 := by ring
        rwa [heq] at hcomb
      set B := (E_cop p 2 (p * j + (u - 1)) - 1) + ((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * O_cop p 2 (p * j + (u - 1))
      have hB4 : PDiv p 4 B := by
        have h1 : PDiv p 4 (((p : ℚ) ^ 2 / ((p * j + u : ℕ) : ℚ)) * O_cop p 2 (p * j + (u - 1))) := by
          have := ((PDiv.pow_p p 2).div_nat_coprime hcpju).mul hO2
          rwa [show 2 + 2 = 4 by omega] at this
        exact hE4.add hp h1
      have hsq_inv : PDiv p 1 ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ - ((u : ℚ) ^ 2)⁻¹) := by
        have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hku0 : ((p * j + u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrew : (((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ - ((u : ℚ) ^ 2)⁻¹ =
            (p : ℚ) * (-(j : ℚ) * (2 * (u : ℚ) + (p : ℚ) * (j : ℚ))) / (((u ^ 2 * (p * j + u) ^ 2 : ℕ) : ℚ)) := by
          push_cast; field_simp [hu0, hku0]; ring
        rw [hrew]
        have hpoly : PDiv p 0 (-(j : ℚ) * (2 * (u : ℚ) + (p : ℚ) * (j : ℚ))) :=
          PDiv.of_int_eq (-(j : ℤ) * (2 * (u : ℤ) + (p : ℤ) * (j : ℤ))) (by push_cast; ring)
        exact ((PDiv.p p).mul_zero hpoly).div_nat_coprime ((hcu.pow_left 2).mul_left (hcpju.pow_left 2))
      have hrew_tot : ((p : ℚ) ^ 4 / ((p * j + u : ℕ) : ℚ) ^ 2) * (W (p ^ s) j * B) -
          (p : ℚ) ^ 8 * ((h1 u) ^ 2 / (u : ℚ) ^ 2 - 3 * (h2 u / (u : ℚ) ^ 2) - 2 * (h1 u / (u : ℚ) ^ 3)) =
          ((p : ℚ) ^ 4 / (((p * j + u) ^ 2 : ℕ) : ℚ)) * ((W (p ^ s) j - 2) * B) +
          2 * ((p : ℚ) ^ 4 / (((p * j + u) ^ 2 : ℕ) : ℚ)) *
            (B - (p : ℚ) ^ 4 * ((h1 u) ^ 2 - 3 * h2 u - 2 * (h1 u / (u : ℚ))) / 2) +
          (p : ℚ) ^ 8 * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ - ((u : ℚ) ^ 2)⁻¹) *
            ((h1 u) ^ 2 - 3 * h2 u - 2 * (h1 u / (u : ℚ))) := by
        push_cast; ring
      rw [hrew_tot]
      have t1 : PDiv p 9 (((p : ℚ) ^ 4 / (((p * j + u) ^ 2 : ℕ) : ℚ)) * ((W (p ^ s) j - 2) * B)) :=
        (((PDiv.pow_p p 4).div_nat_coprime (hcpju.pow_left 2)).mul (hW2.mul hB4)).mono (by omega)
      have t2 : PDiv p 9 (2 * ((p : ℚ) ^ 4 / (((p * j + u) ^ 2 : ℕ) : ℚ)) *
          (B - (p : ℚ) ^ 4 * ((h1 u) ^ 2 - 3 * h2 u - 2 * (h1 u / (u : ℚ))) / 2)) := by
        have h2p := (PDiv.intCast p 2).zero_mul ((PDiv.pow_p p 4).div_nat_coprime (hcpju.pow_left 2))
        push_cast at h2p
        simpa [show 4 + 5 = 9 by omega] using h2p.mul hinner
      have hM0 : PDiv p 0 ((h1 u) ^ 2 - 3 * h2 u - 2 * (h1 u / (u : ℚ))) := by
        have ha : PDiv p 0 ((h1 u) ^ 2) := by simpa using (h1_pdiv_zero (k := u) hp (by omega)).pow 2
        have hb := (PDiv.intCast p 3).zero_mul (h2_pdiv_zero (k := u) hp (by omega))
        have hc := (PDiv.intCast p 2).zero_mul ((h1_pdiv_zero (k := u) hp (by omega)).div_nat_coprime hcu)
        push_cast at hb hc
        exact (ha.sub hp hb).sub hp hc
      have t3 : PDiv p 9 ((p : ℚ) ^ 8 * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ - ((u : ℚ) ^ 2)⁻¹) *
          ((h1 u) ^ 2 - 3 * h2 u - 2 * (h1 u / (u : ℚ)))) := by
        have hm := ((PDiv.pow_p p 8).mul hsq_inv).mul_zero hM0
        rwa [show 8 + 1 = 9 by omega] at hm
      exact (t1.add hp t2).add hp t3
    · -- r >= 3: term-by-term PDiv p (2*r + 2*r) = PDiv p (4*r) >= PDiv p (3*r + 3)!
      apply PDiv.sum hp; intro j hj; apply PDiv.sum hp; intro u hu
      rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hu
      have hcpju : Nat.Coprime (p * j + u) p := coprime_of_not_dvd hp fun hd => by
        have hu_dvd : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p j)).mp hd
        have := Nat.le_of_dvd (by omega) hu_dvd; omega
      have hW0 : PDiv p 0 (W (p ^ s) j) := by
        simpa using ((W_Adiff_pdiv hp hp5 s j hj).1.mono (by omega : 0 ≤ 2)).add hp (PDiv.intCast p 2)
      rcases E_O_cop_approx (p := p) (s := r) (n := p * j + (u - 1)) hp hp5 (by omega) with ⟨hE2, hO1, _, _⟩
      have hfac1 : PDiv p (2 * r) ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) := by
        simpa using (PDiv.pow_p p (2 * r)).div_nat_coprime (hcpju.pow_left 2)
      have hfac2 : PDiv p (2 * r) ((E_cop p r (p * j + (u - 1)) - 1) +
          ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * O_cop p r (p * j + (u - 1))) := by
        have h2 : PDiv p (2 * r) (((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * O_cop p r (p * j + (u - 1))) := by
          have := ((PDiv.pow_p p r).div_nat_coprime hcpju).mul hO1
          rwa [show r + r = 2 * r by omega] at this
        exact hE2.add hp h2
      exact (hfac1.mul (hW0.zero_mul hfac2)).mono (by omega)
  · -- Part B: Adiff(p^s, j) * (O + (p^r / k) * E) + p^(3*r) * Ys p s * M12 p
    -- First replace O + (p^r/k)*E with p^r * (1/k - H1C) (error has PDiv p (3*r) -> with Adiff & p^(2*r): 5*r + 1 >= 3*r + 3!)
    have hstep1 : PDiv p (3 * r + 3)
        ((∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
              (Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
                ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1))))) -
         (p : ℚ) ^ (3 * r) * ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            Adiff (p ^ s) j * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
              ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro j hj; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro u hu; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hu
      have hcpju : Nat.Coprime (p * j + u) p := coprime_of_not_dvd hp fun hd => by
        have hu_dvd : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p j)).mp hd
        have := Nat.le_of_dvd (by omega) hu_dvd; omega
      have hA := (W_Adiff_pdiv hp hp5 s j hj).2
      rcases E_O_cop_approx (p := p) (s := r) (n := p * j + (u - 1)) hp hp5 (by omega) with ⟨hE2, _, hO3, _⟩
      have hrew : ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
            (Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
              ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1)))) -
          (p : ℚ) ^ (3 * r) * (Adiff (p ^ s) j * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
            ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹))) =
          ((p : ℚ) ^ (2 * r) / (((p * j + u) ^ 2 : ℕ) : ℚ)) * Adiff (p ^ s) j *
            ((O_cop p r (p * j + (u - 1)) + (p : ℚ) ^ r * ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹) +
             ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * (E_cop p r (p * j + (u - 1)) - 1)) := by
        push_cast
        rw [show (p : ℚ) ^ (3 * r) = (p : ℚ) ^ (2 * r) * (p : ℚ) ^ r by rw [← pow_add, show 2 * r + r = 3 * r by omega]]
        ring
      rw [hrew]
      have h1 : PDiv p (2 * r + 1) (((p : ℚ) ^ (2 * r) / (((p * j + u) ^ 2 : ℕ) : ℚ)) * Adiff (p ^ s) j) :=
        ((PDiv.pow_p p (2 * r)).div_nat_coprime (hcpju.pow_left 2)).mul hA
      have h2 : PDiv p (3 * r) ((O_cop p r (p * j + (u - 1)) + (p : ℚ) ^ r * ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹) +
          ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * (E_cop p r (p * j + (u - 1)) - 1)) := by
        have hb : PDiv p (3 * r) (((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * (E_cop p r (p * j + (u - 1)) - 1)) := by
          have := ((PDiv.pow_p p r).div_nat_coprime hcpju).mul hE2
          rwa [show r + 2 * r = 3 * r by omega] at this
        exact hO3.add hp hb
      exact (h1.mul h2).mono (by omega)
    -- Now just show PDiv p 3 of (∑_j Adiff(p^s, j) * ∑_u (1/k^2)*(1/k - H1C)) + Ys p s * M12 p!
    suffices hstep2 : PDiv p 3
        ((∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            Adiff (p ^ s) j * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
              ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹))) +
         Ys p s * M12 p) by
      have hm := (PDiv.pow_p p (3 * r)).mul hstep2
      have hcomb := hstep1.add hp hm
      have heq : ((∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
              (Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
                ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1))))) -
          (p : ℚ) ^ (3 * r) * ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            Adiff (p ^ s) j * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
              ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹))) +
          (p : ℚ) ^ (3 * r) * ((∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            Adiff (p ^ s) j * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
              ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹))) +
           Ys p s * M12 p) =
          (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) *
              (Adiff (p ^ s) j * (O_cop p r (p * j + (u - 1)) +
                ((p : ℚ) ^ r / ((p * j + u : ℕ) : ℚ)) * E_cop p r (p * j + (u - 1))))) +
          (p : ℚ) ^ (3 * r) * Ys p s * M12 p := by ring
      rwa [heq] at hcomb
    -- Expand (1/k^2)*(1/k - H1C) to O(p^2):
    -- = (1/u^3 - h1 u / u^2) + (p*j)*(-3/u^4 + h2 u / u^2 + 2*h1 u / u^3) + O(p^2)
    have hlin_err : PDiv p 3
        ((∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            Adiff (p ^ s) j * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
              ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹))) -
         (Ys p s * ((∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 3) - M12 p) +
          (p : ℚ) * (∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j * (j : ℚ) ^ 1) *
            (-3 * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) +
             (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) +
             2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3)))) := by
      have hR_eq : Ys p s * ((∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 3) - M12 p) +
          (p : ℚ) * (∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j * (j : ℚ) ^ 1) *
            (-3 * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) +
             (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) +
             2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3)) =
          ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
            Adiff (p ^ s) j * ((((u : ℚ)⁻¹) ^ 3 - h1 u / (u : ℚ) ^ 2) +
              (p : ℚ) * (j : ℚ) * (-3 * ((u : ℚ)⁻¹) ^ 4 + h2 u / (u : ℚ) ^ 2 + 2 * (h1 u / (u : ℚ) ^ 3))) := by
        have hY1 : Ys p s * ((∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 3) - M12 p) =
            ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
              Adiff (p ^ s) j * (((u : ℚ)⁻¹) ^ 3 - h1 u / (u : ℚ) ^ 2) := by
          simp only [Ys, M12, ← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        have hY2 : (p : ℚ) * (∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j * (j : ℚ) ^ 1) *
            (-3 * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) +
             (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) +
             2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3)) =
            ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
              Adiff (p ^ s) j * ((p : ℚ) * (j : ℚ) * (-3 * ((u : ℚ)⁻¹) ^ 4 + h2 u / (u : ℚ) ^ 2 + 2 * (h1 u / (u : ℚ) ^ 3))) := by
          have hinner_u : -3 * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) +
              (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) +
              2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3) =
              ∑ u ∈ Finset.Ico 1 p, (-3 * ((u : ℚ)⁻¹) ^ 4 + h2 u / (u : ℚ) ^ 2 + 2 * (h1 u / (u : ℚ) ^ 3)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          rw [hinner_u, show (p : ℚ) * (∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j * (j : ℚ) ^ 1) =
              ∑ j ∈ Finset.range (p ^ s), (p : ℚ) * (Adiff (p ^ s) j * (j : ℚ) ^ 1) from Finset.mul_sum _ _ _,
              Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        rw [hY1, hY2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
      rw [hR_eq, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro j hj; rw [← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro u hu; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hu
      have hA := (W_Adiff_pdiv hp hp5 s j hj).2
      have hcu : Nat.Coprime u p := coprime_of_not_dvd hp fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      have hcpju : Nat.Coprime (p * j + u) p := coprime_of_not_dvd hp fun hd => by
        have hu_dvd : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p j)).mp hd
        have := Nat.le_of_dvd (by omega) hu_dvd; omega
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hku0 : ((p * j + u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_sub]
      suffices hinner2 : PDiv p 2
          ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
              ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹) -
           ((((u : ℚ)⁻¹) ^ 3 - h1 u / (u : ℚ) ^ 2) +
              (p : ℚ) * (j : ℚ) * (-3 * ((u : ℚ)⁻¹) ^ 4 + h2 u / (u : ℚ) ^ 2 + 2 * (h1 u / (u : ℚ) ^ 3)))) by
        simpa [show 1 + 2 = 3 by omega] using hA.mul hinner2
      have hH_err := (H1_cop_approx (p := p) (m := j) (u := u - 1) hp hp5 (by omega)).2.1
      rw [Nat.sub_add_cancel hu.1] at hH_err
      set H1C := ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹
      have hinv3 : PDiv p 2 ((((p * j + u : ℕ) : ℚ) ^ 3)⁻¹ - (((u : ℚ)⁻¹) ^ 3 - 3 * (p : ℚ) * (j : ℚ) * ((u : ℚ)⁻¹) ^ 4)) := by
        have hrew : (((p * j + u : ℕ) : ℚ) ^ 3)⁻¹ - (((u : ℚ)⁻¹) ^ 3 - 3 * (p : ℚ) * (j : ℚ) * ((u : ℚ)⁻¹) ^ 4) =
            (p : ℚ) ^ 2 * ((j : ℚ) ^ 2 * (6 * (u : ℚ) ^ 2 + 8 * (p : ℚ) * (j : ℚ) * (u : ℚ) + 3 * (p : ℚ) ^ 2 * (j : ℚ) ^ 2)) /
              (((u ^ 4 * (p * j + u) ^ 3 : ℕ) : ℚ)) := by
          push_cast; field_simp [hu0, hku0]; ring
        rw [hrew]
        have hpoly : PDiv p 0 ((j : ℚ) ^ 2 * (6 * (u : ℚ) ^ 2 + 8 * (p : ℚ) * (j : ℚ) * (u : ℚ) + 3 * (p : ℚ) ^ 2 * (j : ℚ) ^ 2)) :=
          PDiv.of_int_eq ((j : ℤ) ^ 2 * (6 * (u : ℤ) ^ 2 + 8 * (p : ℤ) * (j : ℤ) * (u : ℤ) + 3 * (p : ℤ) ^ 2 * (j : ℤ) ^ 2))
            (by push_cast; ring)
        exact ((PDiv.pow_p p 2).mul_zero hpoly).div_nat_coprime ((hcu.pow_left 4).mul_left (hcpju.pow_left 3))
      have hinv2 : PDiv p 2 ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ - (((u : ℚ)⁻¹) ^ 2 - 2 * (p : ℚ) * (j : ℚ) * ((u : ℚ)⁻¹) ^ 3)) := by
        have hrew : (((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ - (((u : ℚ)⁻¹) ^ 2 - 2 * (p : ℚ) * (j : ℚ) * ((u : ℚ)⁻¹) ^ 3) =
            (p : ℚ) ^ 2 * ((j : ℚ) ^ 2 * (3 * (u : ℚ) + 2 * (p : ℚ) * (j : ℚ))) /
              (((u ^ 3 * (p * j + u) ^ 2 : ℕ) : ℚ)) := by
          push_cast; field_simp [hu0, hku0]; ring
        rw [hrew]
        have hpoly : PDiv p 0 ((j : ℚ) ^ 2 * (3 * (u : ℚ) + 2 * (p : ℚ) * (j : ℚ))) :=
          PDiv.of_int_eq ((j : ℤ) ^ 2 * (3 * (u : ℤ) + 2 * (p : ℤ) * (j : ℤ))) (by push_cast; ring)
        exact ((PDiv.pow_p p 2).mul_zero hpoly).div_nat_coprime ((hcu.pow_left 3).mul_left (hcpju.pow_left 2))
      have hprod_err : PDiv p 2
          ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ * H1C -
            (h1 u / (u : ℚ) ^ 2 - (p : ℚ) * (j : ℚ) * (h2 u / (u : ℚ) ^ 2 + 2 * (h1 u / (u : ℚ) ^ 3)))) := by
        have hrew : (((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ * H1C -
            (h1 u / (u : ℚ) ^ 2 - (p : ℚ) * (j : ℚ) * (h2 u / (u : ℚ) ^ 2 + 2 * (h1 u / (u : ℚ) ^ 3))) =
            ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ - (((u : ℚ)⁻¹) ^ 2 - 2 * (p : ℚ) * (j : ℚ) * ((u : ℚ)⁻¹) ^ 3)) * H1C +
            (((u : ℚ)⁻¹) ^ 2 - 2 * (p : ℚ) * (j : ℚ) * ((u : ℚ)⁻¹) ^ 3) * (H1C - (h1 u - (p : ℚ) * (j : ℚ) * h2 u)) +
            (p : ℚ) ^ 2 * (2 * (j : ℚ) ^ 2 * h2 u / (((u ^ 3 : ℕ) : ℚ))) := by push_cast; ring
        rw [hrew]
        have hH1_0 : PDiv p 0 H1C :=
          PDiv.sum hp _ _ fun t ht => PDiv.inv_nat_coprime (coprime_of_not_dvd hp (Finset.mem_filter.mp ht).2)
        have hu2_0 : PDiv p 0 (((u : ℚ)⁻¹) ^ 2 - 2 * (p : ℚ) * (j : ℚ) * ((u : ℚ)⁻¹) ^ 3) := by
          have ha := (PDiv.inv_nat_coprime hcu).pow 2
          have h2pj : PDiv p 0 (2 * (p : ℚ) * (j : ℚ)) := PDiv.of_int_eq (2 * (p : ℤ) * (j : ℤ)) (by push_cast; ring)
          have hb := h2pj.zero_mul ((PDiv.inv_nat_coprime hcu).pow 3)
          exact ha.sub hp hb
        have h2j2 : PDiv p 0 (2 * (j : ℚ) ^ 2 * h2 u / (((u ^ 3 : ℕ) : ℚ))) :=
          ((PDiv.of_int_eq (2 * (j : ℤ) ^ 2) (by push_cast; ring)).zero_mul (h2_pdiv_zero hp (by omega))).div_nat_coprime
            (hcu.pow_left 3)
        exact ((hinv2.mul_zero hH1_0).add hp (hu2_0.zero_mul hH_err)).add hp ((PDiv.pow_p p 2).mul_zero h2j2)
      have hrew_f : (((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ * ((((p * j + u : ℕ) : ℚ))⁻¹ - H1C) -
          ((((u : ℚ)⁻¹) ^ 3 - h1 u / (u : ℚ) ^ 2) +
            (p : ℚ) * (j : ℚ) * (-3 * ((u : ℚ)⁻¹) ^ 4 + h2 u / (u : ℚ) ^ 2 + 2 * (h1 u / (u : ℚ) ^ 3))) =
          ((((p * j + u : ℕ) : ℚ) ^ 3)⁻¹ - (((u : ℚ)⁻¹) ^ 3 - 3 * (p : ℚ) * (j : ℚ) * ((u : ℚ)⁻¹) ^ 4)) -
          ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ * H1C -
            (h1 u / (u : ℚ) ^ 2 - (p : ℚ) * (j : ℚ) * (h2 u / (u : ℚ) ^ 2 + 2 * (h1 u / (u : ℚ) ^ 3)))) := by ring
      rw [hrew_f]; exact hinv3.sub hp hprod_err
    -- Show both remaining pieces (Ys * H_3(p) and p * (∑ Adiff * j) * (-3*H_4 + M22 + 2*M13)) have PDiv p 3!
    have hrem1 : PDiv p 3 (Ys p s * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 3)) := by
      rcases hcase with ⟨rfl, hp7⟩ | hr3
      · have hY := Ys_pdiv hp hp5 1 le_rfl
        have hH3 := wolstenholme_H3 hp hp7
        simpa [s, show 1 + 2 = 3 by omega] using hY.mul hH3
      · have hY := Ys_pdiv hp hp5 s (by omega)
        have hH3 : PDiv p 1 (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 3) := by
          rw [← USet_one_eq_Ico hp]; exact sum_USet_inv_pow_odd hp hp5 le_rfl ⟨1, by norm_num⟩
        exact (hY.mul hH3).mono (by omega)
    have hrem2 : PDiv p 3 ((p : ℚ) * (∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j * (j : ℚ) ^ 1) *
        (-3 * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) +
         (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) +
         2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3))) := by
      rcases hcase with ⟨rfl, hp7⟩ | hr3
      · have hAj := Ys_weighted_pdiv hp hp5 1 le_rfl 1 (by omega)
        have hH4 : PDiv p 1 (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) := by
          rw [← USet_one_eq_Ico hp]; exact sum_inv_pow4_mod_p hp hp7
        have hM1 : PDiv p 1 (-3 * ∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) := by
          have := (PDiv.intCast p (-3)).zero_mul hH4; push_cast at this; exact this
        have hM2 := M22_pdiv hp hp7
        have hM3 : PDiv p 1 (2 * ∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3) := by
          have := (PDiv.intCast p 2).zero_mul (by simpa [h1] using sum_H_div_cube hp hp7)
          push_cast at this; exact this
        have hm := ((PDiv.p p).mul hAj).mul ((hM1.add hp hM2).add hp hM3)
        simpa [s, show 1 + 1 + 1 = 3 by omega] using hm
      · have hAj := Ys_weighted_pdiv hp hp5 s (by omega) 1 (by omega)
        have h0 : PDiv p 0 (-3 * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) +
            (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) +
            2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3)) := by
          have ha : PDiv p 0 (-3 * ∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) := by
            have h4 : PDiv p 0 (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) := PDiv.sum hp _ _ fun u hu => by
              rw [Finset.mem_Ico] at hu
              exact (PDiv.inv_nat_coprime (coprime_of_not_dvd hp fun hd => by
                have := Nat.le_of_dvd (by omega) hd; omega)).pow 4
            have := (PDiv.intCast p (-3)).zero_mul h4; push_cast at this; exact this
          have hb : PDiv p 0 (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) := PDiv.sum hp _ _ fun u hu => by
            rw [Finset.mem_Ico] at hu
            have hcu : Nat.Coprime u p := coprime_of_not_dvd hp fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
            simpa using (h2_pdiv_zero hp (by omega)).div_nat_coprime (hcu.pow_left 2)
          have hc : PDiv p 0 (2 * ∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3) := by
            have h13 : PDiv p 0 (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3) := PDiv.sum hp _ _ fun u hu => by
              rw [Finset.mem_Ico] at hu
              have hcu : Nat.Coprime u p := coprime_of_not_dvd hp fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
              simpa using (h1_pdiv_zero hp (by omega)).div_nat_coprime (hcu.pow_left 3)
            have := (PDiv.intCast p 2).zero_mul h13; push_cast at this; exact this
          exact (ha.add hp hb).add hp hc
        exact (((PDiv.p p).mul hAj).mul_zero h0).mono (by omega)
    have hcomb := (hlin_err.add hp hrem1).add hp hrem2
    have heq : ((∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
          Adiff (p ^ s) j * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
            ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹))) -
        (Ys p s * ((∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 3) - M12 p) +
          (p : ℚ) * (∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j * (j : ℚ) ^ 1) *
            (-3 * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) +
             (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) +
             2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3)))) +
        Ys p s * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 3) +
        (p : ℚ) * (∑ j ∈ Finset.range (p ^ s), Adiff (p ^ s) j * (j : ℚ) ^ 1) *
          (-3 * (∑ u ∈ Finset.Ico 1 p, ((u : ℚ)⁻¹) ^ 4) +
           (∑ u ∈ Finset.Ico 1 p, h2 u / (u : ℚ) ^ 2) +
           2 * (∑ u ∈ Finset.Ico 1 p, h1 u / (u : ℚ) ^ 3)) =
        (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
          Adiff (p ^ s) j * ((((p * j + u : ℕ) : ℚ) ^ 2)⁻¹ *
            ((((p * j + u : ℕ) : ℚ))⁻¹ - ∑ t ∈ CopSet p (p * j + (u - 1)), (t : ℚ)⁻¹))) +
        Ys p s * M12 p := by ring
    rwa [heq] at hcomb

-- ============================================================
-- Step 13: S2_lift, E1_u_cong, P3, and Part 2 Assembly
-- ============================================================

private lemma S2_step {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    (7 ≤ p → PDiv p (3 * e + 1) (S2 p (e + 1) - (p : ℚ) * S2 p e)) ∧
    PDiv p (3 * e) (S2 p (e + 1) - (p : ℚ) * S2 p e) := by
  have hUS : USet p 1 (e + 1) = USet p p e := by
    simp only [USet, one_mul, pow_succ']
  have hsplit : S2 p (e + 1) - (p : ℚ) * S2 p e =
      ∑ q ∈ Finset.range p, ∑ t ∈ USet p 1 e, ((((q * p ^ e + t : ℕ) : ℚ)⁻¹) ^ 2 - ((t : ℚ)⁻¹) ^ 2) := by
    simp only [S2, hUS]
    rw [sum_USet_split_blocks p p e he]
    have hpS : (p : ℚ) * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2 =
        ∑ _q ∈ Finset.range p, ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hpS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_sub_distrib]
  -- Expand 1/(q*p^e + t)^2 - 1/t^2 = -2*q*p^e/t^3 + 3*q^2*p^(2e)/t^4 + O(p^(3e))!
  have htrunc : PDiv p (3 * e + 1)
      ((S2 p (e + 1) - (p : ℚ) * S2 p e) +
       2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) -
       3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) ∨
      PDiv p (3 * e)
      ((S2 p (e + 1) - (p : ℚ) * S2 p e) +
       2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) -
       3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
    right
    rw [hsplit]
    have hR1 : 2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) =
        ∑ q ∈ Finset.range p, ∑ t ∈ USet p 1 e, 2 * (q : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 3 := by
      rw [show 2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) =
          ∑ q ∈ Finset.range p, 2 * (p : ℚ) ^ e * (q : ℚ) from Finset.mul_sum _ _ _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    have hR2 : 3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) =
        ∑ q ∈ Finset.range p, ∑ t ∈ USet p 1 e, 3 * (q : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 4 := by
      rw [show 3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) =
          ∑ q ∈ Finset.range p, 3 * (p : ℚ) ^ (2 * e) * (q : ℚ) ^ 2 from Finset.mul_sum _ _ _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hR1, hR2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp; intro q _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply PDiv.sum hp; intro t ht
    have htm := mem_USet.mp ht
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hnd_qt : ¬ p ∣ (q * p ^ e + t) := by
      intro hd
      have hpe : p ∣ q * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
      exact htm.2 ((Nat.dvd_add_right hpe).mp hd)
    have hcqt : Nat.Coprime (q * p ^ e + t) p := coprime_of_not_dvd hp hnd_qt
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hqt0 : ((q * p ^ e + t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hrew : (((q * p ^ e + t : ℕ) : ℚ)⁻¹) ^ 2 - ((t : ℚ)⁻¹) ^ 2 +
        2 * (q : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 3 -
        3 * (q : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 4 =
        (p : ℚ) ^ (3 * e) * (-(q : ℚ) ^ 3 * (4 * (t : ℚ) + 3 * (q : ℚ) * (p : ℚ) ^ e)) /
          (((t ^ 4 * (q * p ^ e + t) ^ 2 : ℕ) : ℚ)) := by
      push_cast; field_simp [ht0, hqt0]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (3 * e) = ((p : ℚ) ^ e) ^ 3 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 (-(q : ℚ) ^ 3 * (4 * (t : ℚ) + 3 * (q : ℚ) * (p : ℚ) ^ e)) :=
      PDiv.of_int_eq (-(q : ℤ) ^ 3 * (4 * (t : ℤ) + 3 * (q : ℤ) * (p : ℤ) ^ e)) (by push_cast; ring)
    exact ((PDiv.pow_p p (3 * e)).mul_zero hpoly).div_nat_coprime ((hct.pow_left 4).mul_left (hcqt.pow_left 2))
  -- Also prove the stronger PDiv p (3*e + 1) when 7 ≤ p (adding the q^3 * p^(3e) / t^5 term which has PDiv p (3e+1) since H5 is odd!)
  have htrunc_ge7 : 7 ≤ p → PDiv p (3 * e + 1)
      ((S2 p (e + 1) - (p : ℚ) * S2 p e) +
       2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) -
       3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
    intro hp7
    have hq3 : PDiv p (3 * e + 1)
        (4 * (p : ℚ) ^ (3 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 3) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 5)) := by
      have hH5 : PDiv p e (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 5) :=
        sum_USet_inv_pow_odd hp hp5 he ⟨2, by norm_num⟩
      have h0 : PDiv p 0 (4 * ∑ q ∈ Finset.range p, (q : ℚ) ^ 3) :=
        (PDiv.intCast p 4).zero_mul (PDiv.sum hp _ _ fun q _ => (PDiv.natCast p q).pow 3)
      have hrew : 4 * (p : ℚ) ^ (3 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 3) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 5) =
          (4 * ∑ q ∈ Finset.range p, (q : ℚ) ^ 3) * ((p : ℚ) ^ (3 * e) * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 5) := by ring
      rw [hrew]; exact (h0.zero_mul ((PDiv.pow_p p (3 * e)).mul hH5)).mono (by omega)
    have hrem4 : PDiv p (3 * e + 1)
        ((S2 p (e + 1) - (p : ℚ) * S2 p e) +
         2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) -
         3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) +
         4 * (p : ℚ) ^ (3 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 3) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 5)) := by
      rw [hsplit]
      have hR1 : 2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) =
          ∑ q ∈ Finset.range p, ∑ t ∈ USet p 1 e, 2 * (q : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 3 := by
        rw [show 2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) =
            ∑ q ∈ Finset.range p, 2 * (p : ℚ) ^ e * (q : ℚ) from Finset.mul_sum _ _ _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have hR2 : 3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) =
          ∑ q ∈ Finset.range p, ∑ t ∈ USet p 1 e, 3 * (q : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 4 := by
        rw [show 3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) =
            ∑ q ∈ Finset.range p, 3 * (p : ℚ) ^ (2 * e) * (q : ℚ) ^ 2 from Finset.mul_sum _ _ _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have hR3 : 4 * (p : ℚ) ^ (3 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 3) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 5) =
          ∑ q ∈ Finset.range p, ∑ t ∈ USet p 1 e, 4 * (q : ℚ) ^ 3 * (p : ℚ) ^ (3 * e) * ((t : ℚ)⁻¹) ^ 5 := by
        rw [show 4 * (p : ℚ) ^ (3 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 3) =
            ∑ q ∈ Finset.range p, 4 * (p : ℚ) ^ (3 * e) * (q : ℚ) ^ 3 from Finset.mul_sum _ _ _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [hR1, hR2, hR3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply PDiv.sum hp; intro q _
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply PDiv.sum hp; intro t ht
      have htm := mem_USet.mp ht
      have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
      have hnd_qt : ¬ p ∣ (q * p ^ e + t) := by
        intro hd
        have hpe : p ∣ q * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
        exact htm.2 ((Nat.dvd_add_right hpe).mp hd)
      have hcqt : Nat.Coprime (q * p ^ e + t) p := coprime_of_not_dvd hp hnd_qt
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
      have hqt0 : ((q * p ^ e + t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
      have hrew : (((q * p ^ e + t : ℕ) : ℚ)⁻¹) ^ 2 - ((t : ℚ)⁻¹) ^ 2 +
          2 * (q : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 3 -
          3 * (q : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 4 +
          4 * (q : ℚ) ^ 3 * (p : ℚ) ^ (3 * e) * ((t : ℚ)⁻¹) ^ 5 =
          (p : ℚ) ^ (4 * e) * ((q : ℚ) ^ 4 * (5 * (t : ℚ) + 4 * (q : ℚ) * (p : ℚ) ^ e)) /
            (((t ^ 5 * (q * p ^ e + t) ^ 2 : ℕ) : ℚ)) := by
        push_cast; field_simp [ht0, hqt0]
        rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
            show (p : ℚ) ^ (3 * e) = ((p : ℚ) ^ e) ^ 3 by rw [← pow_mul, mul_comm],
            show (p : ℚ) ^ (4 * e) = ((p : ℚ) ^ e) ^ 4 by rw [← pow_mul, mul_comm]]
        ring
      rw [hrew]
      have hpoly : PDiv p 0 ((q : ℚ) ^ 4 * (5 * (t : ℚ) + 4 * (q : ℚ) * (p : ℚ) ^ e)) :=
        PDiv.of_int_eq ((q : ℤ) ^ 4 * (5 * (t : ℤ) + 4 * (q : ℤ) * (p : ℤ) ^ e)) (by push_cast; ring)
      exact (((PDiv.pow_p p (4 * e)).mul_zero hpoly).div_nat_coprime
        ((hct.pow_left 5).mul_left (hcqt.pow_left 2))).mono (by omega)
    simpa using hrem4.sub hp hq3
  rcases sum_range_p_pow_dvd hp hp5 with ⟨hq1, hq2⟩
  -- H3_USet has PDiv p (2*e) for p >= 7 and PDiv p (2*e - 1) for all p >= 5!
  have hH3_rel : PDiv p (2 * e) (2 * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) +
      3 * (p : ℚ) ^ e * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
    have hpair3 : (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) =
        ∑ t ∈ USet p 1 e, (((p ^ e - t : ℕ) : ℚ)⁻¹) ^ 3 := by
      refine Finset.sum_bij (fun t _ => p ^ e - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [mem_USet, one_mul] at ht ⊢
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        refine ⟨by have := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht)); omega, fun hsub => ht.2 ?_⟩
        exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
      · intro a ha b hb hab; rw [mem_USet, one_mul] at ha hb; omega
      · intro t ht; rw [mem_USet, one_mul] at ht
        have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact ht))
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        refine ⟨p ^ e - t, mem_USet.mpr ⟨by rw [one_mul]; omega, fun hsub => ht.2 ?_⟩, by omega⟩
        exact (Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd)
      · intro t ht; rw [mem_USet, one_mul] at ht; rw [Nat.sub_sub_self (by omega)]
    have hrew0 : 2 * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) =
        (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) + ∑ t ∈ USet p 1 e, (((p ^ e - t : ℕ) : ℚ)⁻¹) ^ 3 := by
      rw [two_mul, ← hpair3]
    rw [hrew0, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp; intro t ht
    have htm := mem_USet.mp ht; rw [one_mul] at htm
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hcsub : Nat.Coprime (p ^ e - t) p := coprime_of_not_dvd hp fun hsub =>
      htm.2 ((Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel (by omega : t ≤ p ^ e)).symm ▸ hpe_dvd))
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((p ^ e - t : ℕ) : ℚ) = (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ p ^ e); simpa [Nat.cast_pow] using this
    have hrew : ((t : ℚ)⁻¹) ^ 3 + (((p ^ e - t : ℕ) : ℚ)⁻¹) ^ 3 +
        3 * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 4 =
        (p : ℚ) ^ (2 * e) * (3 * (p : ℚ) ^ (2 * e) - 8 * (p : ℚ) ^ e * (t : ℚ) + 6 * (t : ℚ) ^ 2) /
          (((t ^ 4 * (p ^ e - t) ^ 3 : ℕ) : ℚ)) := by
      push_cast; field_simp [ht0, hsub0]; rw [hsub_cast]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm]]; ring
    rw [hrew]
    have hpoly : PDiv p 0 (3 * (p : ℚ) ^ (2 * e) - 8 * (p : ℚ) ^ e * (t : ℚ) + 6 * (t : ℚ) ^ 2) :=
      PDiv.of_int_eq (3 * (p : ℤ) ^ (2 * e) - 8 * (p : ℤ) ^ e * (t : ℤ) + 6 * (t : ℤ) ^ 2) (by push_cast; ring)
    exact ((PDiv.pow_p p (2 * e)).mul_zero hpoly).div_nat_coprime ((hct.pow_left 4).mul_left (hcsub.pow_left 3))
  constructor
  · intro hp7
    have h4 := H4_USet_pdiv_ge7 hp hp7 he
    have h3 : PDiv p (2 * e) (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) := by
      have h34 : PDiv p (2 * e) (3 * (p : ℚ) ^ e * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
        have h1 := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p e); push_cast at h1
        simpa [two_mul] using h1.mul h4
      exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
        (by simpa using hH3_rel.sub hp h34)
    have ht1 : PDiv p (3 * e + 1) (2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3)) := by
      have ha := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p e); push_cast at ha
      exact ((ha.mul hq1).mul h3).mono (by omega)
    have ht2 : PDiv p (3 * e + 1) (3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
      have ha := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p (2 * e)); push_cast at ha
      exact ((ha.mul hq2).mul h4).mono (by omega)
    have hcomb := ((htrunc_ge7 hp7).sub hp ht1).add hp ht2
    have heq : ((S2 p (e + 1) - (p : ℚ) * S2 p e) +
        2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) -
        3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) -
        2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) +
        3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) =
        S2 p (e + 1) - (p : ℚ) * S2 p e := by ring
    rwa [heq] at hcomb
  · have htr : PDiv p (3 * e) ((S2 p (e + 1) - (p : ℚ) * S2 p e) +
        2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) -
        3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
      rcases htrunc with h | h
      · exact h.mono (by omega)
      · exact h
    have h4 := H4_USet_pdiv_all hp hp5 he
    have h3 : PDiv p (2 * e - 1) (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) := by
      have h34 : PDiv p (2 * e - 1) (3 * (p : ℚ) ^ e * ∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) := by
        have h1 := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p e); push_cast at h1
        have hm := h1.mul h4; rwa [show e + (e - 1) = 2 * e - 1 by omega] at hm
      exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
        (by simpa using (hH3_rel.mono (by omega : 2 * e - 1 ≤ 2 * e)).sub hp h34)
    have ht1 : PDiv p (3 * e) (2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3)) := by
      have ha := (PDiv.intCast p 2).zero_mul (PDiv.pow_p p e); push_cast at ha
      exact ((ha.mul hq1).mul h3).mono (by omega)
    have ht2 : PDiv p (3 * e) (3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) := by
      have ha := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p (2 * e)); push_cast at ha
      exact ((ha.mul hq2).mul h4).mono (by omega)
    have hcomb := (htr.sub hp ht1).add hp ht2
    have heq : ((S2 p (e + 1) - (p : ℚ) * S2 p e) +
        2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) -
        3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4)) -
        2 * (p : ℚ) ^ e * (∑ q ∈ Finset.range p, (q : ℚ)) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 3) +
        3 * (p : ℚ) ^ (2 * e) * (∑ q ∈ Finset.range p, (q : ℚ) ^ 2) * (∑ t ∈ USet p 1 e, ((t : ℚ)⁻¹) ^ 4) =
        S2 p (e + 1) - (p : ℚ) * S2 p e := by ring
    rwa [heq] at hcomb

private lemma S2_lift_ge7 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∀ v, PDiv p (v + 3) (S2 p (v + 1) - (p : ℚ) ^ v * S2 p 1) := by
  have hp5 : 5 ≤ p := by omega
  intro v
  induction v with
  | zero => simp [PDiv.zero]
  | succ v ih =>
    have hst := ((S2_step (p := p) (e := v + 1) hp hp5 (by omega)).1 hp7).mono (by omega : v + 4 ≤ 3 * (v + 1) + 1)
    have hpih : PDiv p (v + 4) ((p : ℚ) * (S2 p (v + 1) - (p : ℚ) ^ v * S2 p 1)) := by
      have := (PDiv.p p).mul ih; rwa [show 1 + (v + 3) = v + 4 by omega] at this
    have hcomb := hst.add hp hpih
    have heq : (S2 p (v + 1 + 1) - (p : ℚ) * S2 p (v + 1)) + (p : ℚ) * (S2 p (v + 1) - (p : ℚ) ^ v * S2 p 1) =
        S2 p (v + 1 + 1) - (p : ℚ) ^ (v + 1) * S2 p 1 := by rw [pow_succ']; ring
    rwa [heq] at hcomb

private lemma S2_lift_5 :
    ∀ v, 1 ≤ v → PDiv 5 (v + 3) (S2 5 (v + 1) - (5 : ℚ) ^ v * (S2 5 1 - 100)) := by
  have hp5 : Nat.Prime 5 := by decide
  intro v hv
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases hv0 : v = 0
    · subst hv0
      simp only [zero_add, pow_one]
      refine ⟨18513213202314065, 23402258693409024, by decide, ?_⟩
      have hU1 : USet 5 1 1 = {1, 2, 3, 4} := by decide
      have hU2 : USet 5 1 2 = {1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24} := by decide
      simp only [S2, hU1, hU2]
      norm_num
    · have hst := ((S2_step (p := 5) (e := v + 1) hp5 (by omega) (by omega)).2).mono
        (by omega : v + 1 + 3 ≤ 3 * (v + 1))
      have hpih : PDiv 5 (v + 1 + 3) ((5 : ℚ) * (S2 5 (v + 1) - (5 : ℚ) ^ v * (S2 5 1 - 100))) := by
        have := (PDiv.p 5).mul (ih (by omega)); push_cast at this; rwa [show 1 + (v + 3) = v + 1 + 3 by omega] at this
      push_cast at hst
      have hcomb := hst.add hp5 hpih
      have heq : (S2 5 (v + 1 + 1) - 5 * S2 5 (v + 1)) +
          5 * (S2 5 (v + 1) - (5 : ℚ) ^ v * (S2 5 1 - 100)) =
          S2 5 (v + 1 + 1) - (5 : ℚ) ^ (v + 1) * (S2 5 1 - 100) := by rw [pow_succ']; ring
      rwa [heq] at hcomb

private lemma E1_u_cong_ge7 {p u : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (_hu : 1 ≤ u) :
    PDiv p (2 * padicValNat p u + 4) (2 * E1 p u + (p : ℚ) * (u : ℚ) ^ 2 * S2 p 1) := by
  have hp5 : 5 ≤ p := by omega
  set v := padicValNat p u
  set m := u / p ^ v
  have hu_eq : u = m * p ^ v := by
    have := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := u))
    rw [mul_comm] at this; exact this.symm
  by_cases hv0 : v = 0
  · simp only [hv0, mul_zero, zero_add]
    have h5 := E1_cong_v0 (p := p) (m := u) hp hp5
    set A1 : ℚ := ∑ j ∈ Finset.Ico 1 p, (((j * (p - j) : ℕ) : ℚ))⁻¹
    set A2 : ℚ := ∑ j ∈ Finset.Ico 1 p, ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹
    have hpA1 : (p : ℚ) * A1 = 2 * E1 p 1 := by
      have hpair : (∑ a ∈ Finset.Ico 1 p, (a : ℚ)⁻¹) = ∑ a ∈ Finset.Ico 1 p, ((p - a : ℕ) : ℚ)⁻¹ := by
        refine Finset.sum_bij (fun a _ => p - a)
          (fun a ha => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega))
          (fun x hx y hy hxy => by rw [Finset.mem_Ico] at hx hy; omega)
          (fun a ha => ⟨p - a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega), by rw [Finset.mem_Ico] at ha; omega⟩)
          (fun a ha => by rw [Finset.mem_Ico] at ha; rw [Nat.sub_sub_self (by omega)])
      simp only [A1, E1, USet_one_eq_Ico hp]
      rw [two_mul]
      conv_rhs => arg 2; rw [hpair]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpj0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hadd : (j : ℚ) + ((p - j : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast Nat.add_sub_cancel' (by omega : j ≤ p)
      push_cast; field_simp [hj0, hpj0]; linarith
    have hA1_rel : PDiv p 4 ((p : ℚ) * A1 + (p : ℚ) * S2 p 1) := by
      rw [hpA1]
      have h := (H1_add_half_S2_pdiv (p := p) (e := 1) hp hp5 le_rfl).1 hp7
      simpa using h
    have hA2_rel : PDiv p 1 A2 := by
      have hdiff : PDiv p 1 (A2 - ∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4) := by
        simp only [A2, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro j hj; rw [Finset.mem_Ico] at hj
        have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpj0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcj : Nat.Coprime j p := coprime_of_not_dvd hp fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        have hcpj : Nat.Coprime (p - j) p := coprime_of_not_dvd hp fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by exact_mod_cast Nat.cast_sub (by omega : j ≤ p)
        have hrew : ((((j * (p - j) : ℕ) : ℚ)) ^ 2)⁻¹ - ((j : ℚ)⁻¹) ^ 4 =
            (p : ℚ) * (2 * (j : ℚ) - (p : ℚ)) / (((j ^ 4 * (p - j) ^ 2 : ℕ) : ℚ)) := by
          push_cast; field_simp [hj0, hpj0]; rw [hsub]; ring
        rw [hrew]
        have hpoly : PDiv p 0 (2 * (j : ℚ) - (p : ℚ)) := PDiv.of_int_eq (2 * (j : ℤ) - (p : ℤ)) (by push_cast; ring)
        exact ((PDiv.p p).mul_zero hpoly).div_nat_coprime ((hcj.pow_left 4).mul_left (hcpj.pow_left 2))
      have hH4 : PDiv p 1 (∑ j ∈ Finset.Ico 1 p, ((j : ℚ)⁻¹) ^ 4) := by
        rw [← USet_one_eq_Ico hp]; exact sum_inv_pow4_mod_p hp hp7
      simpa using hdiff.add hp hH4
    have ht1 : PDiv p 4 (((p : ℚ) * A1 + (p : ℚ) * S2 p 1) * (u : ℚ) ^ 2) :=
      hA1_rel.mul_zero ((PDiv.natCast p u).pow 2)
    have ht2 : PDiv p 4 ((p : ℚ) ^ 3 * A2 * ((u : ℚ) ^ 2 * ((u : ℚ) ^ 2 - 1) / 2)) := by
      have h0 : PDiv p 0 ((u : ℚ) ^ 2 * ((u : ℚ) ^ 2 - 1) / 2) := by
        have h : PDiv p 0 ((u : ℚ) ^ 2 * ((u : ℚ) ^ 2 - 1)) :=
          PDiv.of_int_eq ((u : ℤ) ^ 2 * ((u : ℤ) ^ 2 - 1)) (by push_cast; ring)
        simpa using h.div_nat_coprime (coprime_two_of_ge_five hp hp5)
      have hm := ((PDiv.pow_p p 3).mul hA2_rel).mul_zero h0
      rwa [show 3 + 1 = 4 by omega] at hm
    have hcomb := ((h5.mono (by omega : 4 ≤ 5)).add hp ht1).sub hp ht2
    have heq : (2 * E1 p u - (p : ℚ) * A1 * (u : ℚ) ^ 2 + (p : ℚ) ^ 3 * A2 * ((u : ℚ) ^ 2 * ((u : ℚ) ^ 2 - 1) / 2)) +
        ((p : ℚ) * A1 + (p : ℚ) * S2 p 1) * (u : ℚ) ^ 2 -
        (p : ℚ) ^ 3 * A2 * ((u : ℚ) ^ 2 * ((u : ℚ) ^ 2 - 1) / 2) =
        2 * E1 p u + (p : ℚ) * (u : ℚ) ^ 2 * S2 p 1 := by ring
    rwa [heq] at hcomb
  · have hv1 : 1 ≤ v := by omega
    rw [hu_eq]
    have hgen := (E1_cong_general (p := p) (m := m) (v := v) hp hp5).mono (by omega : 2 * v + 4 ≤ 3 * (v + 1))
    have hlift := S2_lift_ge7 hp hp7 v
    have h2 : PDiv p (2 * v + 4) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * (S2 p (v + 1) - (p : ℚ) ^ v * S2 p 1)) := by
      have ha := ((PDiv.natCast p m).pow 2).zero_mul (PDiv.pow_p p (v + 1))
      have hm := ha.mul hlift
      rwa [show v + 1 + (v + 3) = 2 * v + 4 by omega] at hm
    have hcomb := hgen.sub hp h2
    have heq : (2 * E1 p (m * p ^ v) + (m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) -
        (m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * (S2 p (v + 1) - (p : ℚ) ^ v * S2 p 1) =
        2 * E1 p (m * p ^ v) + (p : ℚ) * ((m * p ^ v : ℕ) : ℚ) ^ 2 * S2 p 1 := by
      push_cast; rw [pow_succ]; ring
    rwa [heq] at hcomb

private lemma E1_u_cong_5 {u : ℕ} (_hu : 1 ≤ u) :
    PDiv 5 (2 * padicValNat 5 u + 4)
      (2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) := by
  have hp5 : Nat.Prime 5 := by decide
  set v := padicValNat 5 u
  set m := u / 5 ^ v
  have hu_eq : u = m * 5 ^ v := by
    have := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := 5) (n := u))
    rw [mul_comm] at this; exact this.symm
  by_cases hv0 : v = 0
  · simp only [hv0, mul_zero, zero_add]
    have h5 := (E1_cong_v0 (p := 5) (m := u) hp5 (by omega)).mono (by omega : 4 ≤ 5)
    have hA1 : (∑ j ∈ Finset.Ico 1 5, (((j * (5 - j) : ℕ) : ℚ))⁻¹) = 5 / 6 := by
      norm_num [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide]
    have hA2 : (∑ j ∈ Finset.Ico 1 5, ((((j * (5 - j) : ℕ) : ℚ)) ^ 2)⁻¹) = 13 / 72 := by
      norm_num [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide]
    have hS2 : S2 5 1 = 205 / 144 := by
      rw [S2, USet_one_eq_Ico hp5]; norm_num [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide]
    rw [hA1, hA2] at h5
    push_cast at h5
    have hdiff : PDiv 5 4 (5 * (5 / 6) * (u : ℚ) ^ 2 -
        5 ^ 3 * (13 / 72) * ((u : ℚ) ^ 2 * ((u : ℚ) ^ 2 - 1) / 2) +
        5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) := by
      rw [hS2]
      refine ⟨55 * (u : ℤ) ^ 2 * ((u : ℤ) ^ 2 - 2), 144, by decide, ?_⟩
      push_cast; ring
    have hcomb := h5.add hp5 hdiff
    have heq : (2 * E1 5 u - 5 * (5 / 6) * (u : ℚ) ^ 2 +
          5 ^ 3 * (13 / 72) * ((u : ℚ) ^ 2 * ((u : ℚ) ^ 2 - 1) / 2)) +
        (5 * (5 / 6) * (u : ℚ) ^ 2 -
          5 ^ 3 * (13 / 72) * ((u : ℚ) ^ 2 * ((u : ℚ) ^ 2 - 1) / 2) +
          5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) =
        2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4 := by ring
    rwa [heq] at hcomb
  · have hv1 : 1 ≤ v := by omega
    rw [hu_eq]
    have hgen := (E1_cong_general (p := 5) (m := m) (v := v) hp5 (by omega)).mono (by omega : 2 * v + 4 ≤ 3 * (v + 1))
    push_cast at hgen
    have hlift := S2_lift_5 v hv1
    have h2 : PDiv 5 (2 * v + 4) ((m : ℚ) ^ 2 * (5 : ℚ) ^ (v + 1) * (S2 5 (v + 1) - (5 : ℚ) ^ v * (S2 5 1 - 100))) := by
      have ha := ((PDiv.natCast 5 m).pow 2).zero_mul (PDiv.pow_p 5 (v + 1))
      push_cast at ha
      have hm := ha.mul hlift
      rwa [show v + 1 + (v + 3) = 2 * v + 4 by omega] at hm
    have h4 : PDiv 5 (2 * v + 4) (250 * ((m * 5 ^ v : ℕ) : ℚ) ^ 4) := by
      have hrew : 250 * ((m * 5 ^ v : ℕ) : ℚ) ^ 4 =
          (2 * (m : ℚ) ^ 4) * (5 : ℚ) ^ (4 * v + 3) := by
        push_cast; rw [mul_pow, show ((5 : ℚ) ^ v) ^ 4 = (5 : ℚ) ^ (4 * v) by rw [← pow_mul, mul_comm],
          pow_add]; norm_num; ring
      rw [hrew]
      have h0 : PDiv 5 0 (2 * (m : ℚ) ^ 4) := PDiv.of_int_eq (2 * (m : ℤ) ^ 4) (by push_cast; ring)
      have hm := (h0.zero_mul (PDiv.pow_p 5 (4 * v + 3))).mono (by omega : 2 * v + 4 ≤ 4 * v + 3)
      push_cast at hm; exact hm
    have hcomb := (hgen.sub hp5 h2).add hp5 h4
    have heq : (2 * E1 5 (m * 5 ^ v) + (m : ℚ) ^ 2 * (5 : ℚ) ^ (v + 1) * S2 5 (v + 1)) -
        (m : ℚ) ^ 2 * (5 : ℚ) ^ (v + 1) * (S2 5 (v + 1) - (5 : ℚ) ^ v * (S2 5 1 - 100)) +
        250 * ((m * 5 ^ v : ℕ) : ℚ) ^ 4 =
        2 * E1 5 (m * 5 ^ v) + 5 * ((m * 5 ^ v : ℕ) : ℚ) ^ 2 * S2 5 1 -
        500 * ((m * 5 ^ v : ℕ) : ℚ) ^ 2 + 250 * ((m * 5 ^ v : ℕ) : ℚ) ^ 4 := by
      push_cast; rw [pow_succ]; ring
    rwa [heq] at hcomb

private lemma Fk_split_mul {p r u : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (hu1 : 1 ≤ u) (huM : u < p ^ (r - 1)) :
    Fk (p ^ r) (p * u) = Fk (p ^ (r - 1)) u * Cp_cop p r (p * u) ∧
    Fk_neg (p ^ r) (p * u) = Fk_neg (p ^ (r - 1)) u * Cm_cop p r (p * u) := by
  have hpr : p ^ r = p * p ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpu1 : 1 ≤ p * u := by nlinarith [hp.pos]
  have hpuN : p * u < p ^ r := by rw [hpr]; exact Nat.mul_lt_mul_of_pos_left huM hp.pos
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : ((p ^ r : ℕ) : ℚ) / ((p * u : ℕ) : ℚ) = ((p ^ (r - 1) : ℕ) : ℚ) / (u : ℚ) := by
    rw [hpr]; push_cast; field_simp [hp0, hu0]
  have hCop_eq : CopSet p (p * u - 1) = CopSet p (p * u) := by
    ext x; simp only [CopSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnd⟩; exact ⟨⟨h1, by omega⟩, hnd⟩
    · rintro ⟨⟨h1, h2⟩, hnd⟩
      refine ⟨⟨h1, ?_⟩, hnd⟩
      by_contra hgt
      have : x = p * u := by omega
      exact hnd (this ▸ dvd_mul_right p u)
  constructor
  · rw [Fk_eq_Ap hpu1 hpuN, Fk_eq_Ap hu1 huM, hrat]
    have hsub : p * u - 1 = p * (u - 1) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have : p * u = p * (u - 1) + p := by rw [← mul_add_one, Nat.sub_add_cancel hu1]
      omega
    rw [hsub, Ap_split hp (by omega) (by omega) (by have := hp.pos; omega), ← hsub, Cp_cop, hCop_eq]
    simp only [Cp_cop]; ring
  · rw [Fk_neg_eq_Am hpu1 hpuN, Fk_neg_eq_Am hu1 huM, hrat]
    have hsub : p * u - 1 = p * (u - 1) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have : p * u = p * (u - 1) + p := by rw [← mul_add_one, Nat.sub_add_cancel hu1]
      omega
    rw [hsub, Am_split hp (by omega) (by omega) (by have := hp.pos; omega), ← hsub, Cm_cop, hCop_eq]
    simp only [Cm_cop]; ring

private lemma CopSet_p_mul_eq_USet {p u : ℕ} (_hp : p.Prime) :
    CopSet p (p * u) = USet p u 1 := by
  ext x; simp only [CopSet, USet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, pow_one, mul_comm u p]
  constructor
  · rintro ⟨⟨_, h2⟩, hnd⟩
    refine ⟨?_, hnd⟩
    by_contra hge
    have : x = p * u := by omega
    exact hnd (this ▸ dvd_mul_right p u)
  · rintro ⟨h2, hnd⟩
    refine ⟨⟨?_, by omega⟩, hnd⟩
    by_contra h0
    have hx0 : x = 0 := by omega
    exact hnd (hx0 ▸ dvd_zero p)

private lemma P3_sub_main {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r)
    (hcase : (r = 2 ∧ 7 ≤ p) ∨ 3 ≤ r) :
    PDiv p (3 * r + 3)
      ((∑ u ∈ Finset.Ico 1 (p ^ (r - 1)),
          ((Fk (p ^ r) (p * u) + Fk_neg (p ^ r) (p * u)) -
           (Fk (p ^ (r - 1)) u + Fk_neg (p ^ (r - 1)) u))) -
       (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p (r - 1) / 2) := by
  set s := r - 1
  have hs1 : 1 ≤ s := by omega
  have hsplit : (∑ u ∈ Finset.Ico 1 (p ^ s),
        ((Fk (p ^ r) (p * u) + Fk_neg (p ^ r) (p * u)) - (Fk (p ^ s) u + Fk_neg (p ^ s) u))) =
      (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u + Fk_neg (p ^ s) u) * (E_cop p r (p * u) - 1)) +
      (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * O_cop p r (p * u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Ico] at hu
    rcases Fk_split_mul hp hr hu.1 hu.2 with ⟨h1, h2⟩
    rw [h1, h2]; simp only [E_cop, O_cop]; ring
  rw [hsplit]
  have hrew_top : ∀ a b c : ℚ, a + b - c = a + (b - c) := fun _ _ _ => by ring
  rw [hrew_top]
  apply PDiv.add hp
  · -- Part 1: tot_E = ∑_{u ∈ Ico 1 (p^s)} (Fk(p^s, u) + Fk_neg(p^s, u)) * (E_cop p r (p * u) - 1) has PDiv p (3*r + 3)!
    -- First replace E_cop p r (p * u) - 1 with -(3/2) * p^(2r) * H2(USet p u 1) (error has PDiv p (4*r) + E1^2 which has 2r + 4v + 4!)
    -- Actually, split Ico 1 (p^s) by v = padicValNat p u ∈ range s, u = m * p^v with m ∈ USet p 1 (s - v)!
    have hE_to_H2 : PDiv p (3 * r + 3)
        ((∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u + Fk_neg (p ^ s) u) * (E_cop p r (p * u) - 1)) +
         (3 / 2 : ℚ) * (p : ℚ) ^ (2 * r) * ∑ u ∈ Finset.Ico 1 (p ^ s),
           (Fk (p ^ s) u + Fk_neg (p ^ s) u) * (∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply PDiv.sum hp; intro u hu; rw [Finset.mem_Ico] at hu
      have hu0 : u ≠ 0 := by omega
      set v := padicValNat p u
      set m := u / p ^ v
      have hdvd : p ^ v ∣ u := pow_padicValNat_dvd
      have hu_eq : u = m * p ^ v := by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
      have hv_lt : v < s := by
        by_contra hge; have : p ^ s ∣ u := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
        have := Nat.le_of_dvd (by omega) this; omega
      have hnd_m : ¬ p ∣ m := by
        intro hd
        have hd1 : p ^ (v + 1) ∣ u := by
          rw [hu_eq, pow_succ']; exact mul_dvd_mul_right hd (p ^ v)
        have : Fact p.Prime := ⟨hp⟩
        have hle := (padicValNat_dvd_iff_le hu0).mp hd1
        omega
      have hcm : Nat.Coprime m p := coprime_of_not_dvd hp hnd_m
      have hFk_pdiv : PDiv p (2 * (s - v)) (Fk (p ^ s) u + Fk_neg (p ^ s) u) := by
        rw [Fk_add_eq_W_Adiff hu.1 hu.2]
        have hpu : PDiv p (s - v) (((p ^ s : ℕ) : ℚ) / (u : ℚ)) := by
          rw [hu_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
          have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by by_contra h0; rw [h0, zero_mul] at hu_eq; omega)
          have hps : (p : ℚ) ^ s = (p : ℚ) ^ v * (p : ℚ) ^ (s - v) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : v ≤ s)]
          have hrew : (p : ℚ) ^ s / ((m : ℚ) * (p : ℚ) ^ v) = (p : ℚ) ^ (s - v) / (m : ℚ) := by
            rw [hps]; field_simp [hpv0, hm0]
          rw [hrew]; exact (PDiv.pow_p p (s - v)).div_nat_coprime hcm
        rcases W_Adiff_pdiv hp hp5 s (u - 1) (by omega) with ⟨hW, hA⟩
        have hW0 : PDiv p 0 (W (p ^ s) (u - 1)) := by
          simpa using (hW.mono (by omega : 0 ≤ 2)).add hp (PDiv.intCast p 2)
        have hA0 : PDiv p 0 ((((p ^ s : ℕ) : ℚ) / (u : ℚ)) * Adiff (p ^ s) (u - 1)) :=
          (hpu.mul hA).mono (by omega)
        exact (hpu.pow 2).mul_zero (hW0.add hp hA0)
      have hE4 := (E_O_cop_approx (p := p) (s := r) (n := p * u) hp hp5 (by omega)).2.2.2
      rw [CopSet_p_mul_eq_USet hp] at hE4
      have hE1_sq : PDiv p (2 * r + 4 * v + 4) ((p : ℚ) ^ (2 * r) * (E1 p u) ^ 2 / 2) := by
        have hE1 := E1_pdiv_bound (p := p) (m := m) (v := v) hp hp5
        rw [← hu_eq] at hE1
        have hm := ((PDiv.pow_p p (2 * r)).mul (hE1.pow 2)).div_nat_coprime (coprime_two_of_ge_five hp hp5)
        rwa [show 2 * r + 2 * (2 * v + 2) = 2 * r + 4 * v + 4 by omega] at hm
      have hrew : (Fk (p ^ s) u + Fk_neg (p ^ s) u) * (E_cop p r (p * u) - 1) +
          3 / 2 * (p : ℚ) ^ (2 * r) * ((Fk (p ^ s) u + Fk_neg (p ^ s) u) * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) =
          (Fk (p ^ s) u + Fk_neg (p ^ s) u) *
            ((E_cop p r (p * u) - 1 - (p : ℚ) ^ (2 * r) * ((E1 p u) ^ 2 - 3 * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2) +
             (p : ℚ) ^ (2 * r) * (E1 p u) ^ 2 / 2) := by ring
      rw [hrew]
      have h1 : PDiv p (3 * r + 3) ((Fk (p ^ s) u + Fk_neg (p ^ s) u) *
          (E_cop p r (p * u) - 1 - (p : ℚ) ^ (2 * r) * ((E1 p u) ^ 2 - 3 * ∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2) / 2)) :=
        (hFk_pdiv.mul hE4).mono (by omega)
      have h2 : PDiv p (3 * r + 3) ((Fk (p ^ s) u + Fk_neg (p ^ s) u) * ((p : ℚ) ^ (2 * r) * (E1 p u) ^ 2 / 2)) :=
        (hFk_pdiv.mul hE1_sq).mono (by omega)
      rw [mul_add]; exact h1.add hp h2
    -- Now show (3/2) * p^(2r) * ∑_{u ∈ Ico 1 (p^s)} (Fk(p^s, u) + Fk_neg(p^s, u)) * H2(USet p u 1) has PDiv p (3*r + 3)!
    -- Partition Ico 1 (p^s) by v ∈ range s and m ∈ USet p 1 (s - v)!
    have hH2_sum : PDiv p (3 * r + 3)
        ((3 / 2 : ℚ) * (p : ℚ) ^ (2 * r) * ∑ u ∈ Finset.Ico 1 (p ^ s),
          (Fk (p ^ s) u + Fk_neg (p ^ s) u) * (∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2)) := by
      have hpart : (∑ u ∈ Finset.Ico 1 (p ^ s),
            (Fk (p ^ s) u + Fk_neg (p ^ s) u) * (∑ t ∈ USet p u 1, ((t : ℚ)⁻¹) ^ 2)) =
          ∑ v ∈ Finset.range s, ∑ m ∈ USet p 1 (s - v),
            (Fk (p ^ s) (m * p ^ v) + Fk_neg (p ^ s) (m * p ^ v)) * (∑ t ∈ USet p (m * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2) := by
        have hsig : (∑ v ∈ Finset.range s, ∑ m ∈ USet p 1 (s - v),
              (Fk (p ^ s) (m * p ^ v) + Fk_neg (p ^ s) (m * p ^ v)) * (∑ t ∈ USet p (m * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2)) =
            ∑ x ∈ (Finset.range s).sigma (fun v => USet p 1 (s - v)),
              (Fk (p ^ s) (x.2 * p ^ x.1) + Fk_neg (p ^ s) (x.2 * p ^ x.1)) *
                (∑ t ∈ USet p (x.2 * p ^ x.1) 1, ((t : ℚ)⁻¹) ^ 2) :=
          Finset.sum_sigma' _ _ _
        rw [hsig]
        refine Finset.sum_bij (fun u _ => ⟨padicValNat p u, u / p ^ padicValNat p u⟩) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_Ico] at hu
          have hu0 : u ≠ 0 := by omega
          set v := padicValNat p u
          set m := u / p ^ v
          have hdvd : p ^ v ∣ u := pow_padicValNat_dvd
          have hu_eq : u = m * p ^ v := by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
          have hv_lt : v < s := by
            by_contra hge; have : p ^ s ∣ u := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
            have := Nat.le_of_dvd (by omega) this; omega
          have hnd_m : ¬ p ∣ m := by
            intro hd
            have hd1 : p ^ (v + 1) ∣ u := by
              rw [hu_eq, pow_succ']; exact mul_dvd_mul_right hd (p ^ v)
            have : Fact p.Prime := ⟨hp⟩
            have hle := (padicValNat_dvd_iff_le hu0).mp hd1; omega
          rw [Finset.mem_sigma, Finset.mem_range, mem_USet, one_mul]
          refine ⟨hv_lt, ?_, hnd_m⟩
          have hlt : m * p ^ v < p ^ (s - v) * p ^ v := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : v ≤ s), ← hu_eq]; exact hu.2
          exact Nat.lt_of_mul_lt_mul_right hlt
        · intro a ha b hb hab
          have h1 : padicValNat p a = padicValNat p b := congrArg Sigma.fst hab
          have h2 : a / p ^ padicValNat p a = b / p ^ padicValNat p b := by
            simpa [h1] using eq_of_heq (Sigma.mk.inj_iff.mp hab).2
          have ha' := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := a))
          have hb' := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := b))
          rw [← ha', ← hb', h2, h1]
        · rintro ⟨v, m⟩ hvm
          rw [Finset.mem_sigma, Finset.mem_range, mem_USet, one_mul] at hvm
          dsimp only at hvm
          have hm1 : 1 ≤ m := pos_of_mem_USet (mem_USet.mpr (by rw [one_mul]; exact hvm.2))
          have hm0 : m ≠ 0 := by omega
          have hlt : m * p ^ v < p ^ s := by
            have := Nat.mul_lt_mul_of_pos_right hvm.2.1 (pow_pos hp.pos v)
            rwa [← pow_add, Nat.sub_add_cancel (by omega : v ≤ s)] at this
          have : Fact p.Prime := ⟨hp⟩
          have hval : padicValNat p (m * p ^ v) = v := by
            rw [padicValNat.mul hm0 (pow_ne_zero v hp.ne_zero), padicValNat.prime_pow,
                padicValNat.eq_zero_of_not_dvd hvm.2.2, zero_add]
          refine ⟨m * p ^ v, Finset.mem_Ico.mpr ⟨Nat.mul_pos hm1 (pow_pos hp.pos v), hlt⟩, ?_⟩
          refine Sigma.ext hval (heq_of_eq ?_)
          rw [hval, Nat.mul_div_cancel m (pow_pos hp.pos v)]
        · intro u _
          have hu_eq : u / p ^ padicValNat p u * p ^ padicValNat p u = u := by
            rw [mul_comm]; exact Nat.mul_div_cancel' pow_padicValNat_dvd
          simp only [hu_eq]
      rw [hpart, Finset.mul_sum]
      apply PDiv.sum hp; intro v hv; rw [Finset.mem_range] at hv
      -- For fixed v < s: main term is 3 * p^(2r) * p^(2*(s-v)) * S2 p (v+1) * E1 p (p^(s-v-1))!
      have hmain_v : PDiv p (3 * r + 3)
          (3 * (p : ℚ) ^ (2 * r) * (p : ℚ) ^ (2 * (s - v)) * S2 p (v + 1) * E1 p (p ^ (s - v - 1))) := by
        have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
        have hE1 : PDiv p (2 * (s - v)) (E1 p (p ^ (s - v - 1))) := by
          have := E1_pdiv_bound (p := p) (m := 1) (v := s - v - 1) hp hp5
          simpa [one_mul, show 2 * (s - v - 1) + 2 = 2 * (s - v) by omega] using this
        have h3 := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p (2 * r)); push_cast at h3
        exact (((h3.mul (PDiv.pow_p p (2 * (s - v)))).mul hS2).mul hE1).mono (by omega)
      suffices herr_v : PDiv p (3 * r + 3)
          ((3 / 2 : ℚ) * (p : ℚ) ^ (2 * r) *
            (∑ m ∈ USet p 1 (s - v),
              (Fk (p ^ s) (m * p ^ v) + Fk_neg (p ^ s) (m * p ^ v)) *
                (∑ t ∈ USet p (m * p ^ v) 1, ((t : ℚ)⁻¹) ^ 2)) -
           3 * (p : ℚ) ^ (2 * r) * (p : ℚ) ^ (2 * (s - v)) * S2 p (v + 1) * E1 p (p ^ (s - v - 1))) by
        simpa using herr_v.add hp hmain_v
      have hE1_eq : E1 p (p ^ (s - v - 1)) = ∑ m ∈ USet p 1 (s - v), (m : ℚ)⁻¹ := by
        simp only [E1, USet, one_mul, pow_one]
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s - v)]
      rw [hE1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply PDiv.sum hp; intro m hm
      have hmm := mem_USet.mp hm; rw [one_mul] at hmm
      have hcm : Nat.Coprime m p := coprime_of_not_dvd hp hmm.2
      have hm1 : 1 ≤ m := pos_of_mem_USet hm
      have hlt : m * p ^ v < p ^ s := by
        have := Nat.mul_lt_mul_of_pos_right hmm.1 (pow_pos hp.pos v)
        rwa [← pow_add, Nat.sub_add_cancel (by omega : v ≤ s)] at this
      have hUS_eq : USet p (m * p ^ v) 1 = USet p m (v + 1) := by
        simp only [USet, pow_succ, pow_zero, one_mul, mul_assoc]
      rw [hUS_eq, Fk_add_eq_W_Adiff (Nat.mul_pos hm1 (pow_pos hp.pos v)) hlt]
      have hrat : ((p ^ s : ℕ) : ℚ) / ((m * p ^ v : ℕ) : ℚ) = (p : ℚ) ^ (s - v) / (m : ℚ) := by
        push_cast
        have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hps : (p : ℚ) ^ s = (p : ℚ) ^ v * (p : ℚ) ^ (s - v) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : v ≤ s)]
        rw [hps]; field_simp [hpv0, hm0]
      rw [hrat]
      set H2m := ∑ t ∈ USet p m (v + 1), ((t : ℚ)⁻¹) ^ 2
      set delta := (W (p ^ s) (m * p ^ v - 1) - 2) + ((p : ℚ) ^ (s - v) / (m : ℚ)) * Adiff (p ^ s) (m * p ^ v - 1)
      have hdelta : PDiv p 2 delta := by
        rcases W_Adiff_pdiv hp hp5 s (m * p ^ v - 1) (by omega) with ⟨hW, hA⟩
        have h2 : PDiv p 2 (((p : ℚ) ^ (s - v) / (m : ℚ)) * Adiff (p ^ s) (m * p ^ v - 1)) :=
          (((PDiv.pow_p p (s - v)).div_nat_coprime hcm).mul hA).mono (by omega)
        exact hW.add hp h2
      have hH2_diff : PDiv p (2 * (v + 1)) (H2m - (m : ℚ) * S2 p (v + 1)) :=
        sum_USet_inv_sq_blocks hp hp5 (by omega)
      -- Stronger bound at r = 2, p >= 7 (where v = 0, need PDiv p 3 of H2m - m * S2 p 1!)
      have hH2_diff_strong : (r = 2 ∧ 7 ≤ p) → PDiv p 3 (H2m - (m : ℚ) * S2 p (v + 1)) := by
        rintro ⟨rfl, hp7⟩
        have hv0 : v = 0 := by omega
        subst hv0
        simp only [H2m, zero_add]
        rw [sum_USet_split_blocks p m 1 le_rfl]
        have hmS : (m : ℚ) * S2 p 1 = ∑ _q ∈ Finset.range m, S2 p 1 := by simp
        rw [hmS, ← Finset.sum_sub_distrib]
        apply PDiv.sum hp; intro q _
        simp only [S2, USet_one_eq_Ico hp]
        -- 1/(q*p + a)^2 - 1/a^2 = -2*q*p/a^3 + 3*q^2*p^2/a^4 + O(p^3)
        have hlin : PDiv p 3 (2 * (q : ℚ) * (p : ℚ) * ∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 3) := by
          have h2q : PDiv p 0 (2 * (q : ℚ)) := PDiv.of_int_eq (2 * (q : ℤ)) (by push_cast; ring)
          have ha := h2q.zero_mul (PDiv.p p)
          have hm1 := ha.mul (wolstenholme_H3 hp hp7); rwa [show 1 + 2 = 3 by omega] at hm1
        have hquad : PDiv p 3 (3 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 * ∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 4) := by
          have h3q : PDiv p 0 (3 * (q : ℚ) ^ 2) := PDiv.of_int_eq (3 * (q : ℤ) ^ 2) (by push_cast; ring)
          have ha := h3q.zero_mul (PDiv.pow_p p 2)
          have h4 : PDiv p 1 (∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 4) := by
            rw [← USet_one_eq_Ico hp]; exact sum_inv_pow4_mod_p hp hp7
          have hm1 := ha.mul h4; rwa [show 2 + 1 = 3 by omega] at hm1
        have hrem : PDiv p 3
            (((∑ a ∈ Finset.Ico 1 p, (((q * p ^ 1 + a : ℕ) : ℚ)⁻¹) ^ 2) - ∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 2) +
              2 * (q : ℚ) * (p : ℚ) * (∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 3) -
              3 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 * (∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 4)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply PDiv.sum hp; intro a ha; rw [Finset.mem_Ico] at ha
          have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hqa0 : ((q * p ^ 1 + a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hca : Nat.Coprime a p := coprime_of_not_dvd hp fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
          have hcqa : Nat.Coprime (q * p ^ 1 + a) p := coprime_of_not_dvd hp fun hd => by
            have ha_dvd : p ∣ a := (Nat.dvd_add_right (dvd_mul_of_dvd_right (by simp) q)).mp hd
            have := Nat.le_of_dvd (by omega) ha_dvd; omega
          have hrew : (((q * p ^ 1 + a : ℕ) : ℚ)⁻¹) ^ 2 - ((a : ℚ)⁻¹) ^ 2 +
              2 * (q : ℚ) * (p : ℚ) * ((a : ℚ)⁻¹) ^ 3 - 3 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 * ((a : ℚ)⁻¹) ^ 4 =
              (p : ℚ) ^ 3 * (-(q : ℚ) ^ 3 * (4 * (a : ℚ) + 3 * (q : ℚ) * (p : ℚ))) /
                (((a ^ 4 * (q * p ^ 1 + a) ^ 2 : ℕ) : ℚ)) := by
            push_cast; field_simp [ha0, hqa0]; ring
          rw [hrew]
          have hpoly : PDiv p 0 (-(q : ℚ) ^ 3 * (4 * (a : ℚ) + 3 * (q : ℚ) * (p : ℚ))) :=
            PDiv.of_int_eq (-(q : ℤ) ^ 3 * (4 * (a : ℤ) + 3 * (q : ℤ) * (p : ℤ))) (by push_cast; ring)
          exact ((PDiv.pow_p p 3).mul_zero hpoly).div_nat_coprime ((hca.pow_left 4).mul_left (hcqa.pow_left 2))
        have hcomb := (hrem.sub hp hlin).add hp hquad
        have heq : (((∑ a ∈ Finset.Ico 1 p, (((q * p ^ 1 + a : ℕ) : ℚ)⁻¹) ^ 2) - ∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 2) +
            2 * (q : ℚ) * (p : ℚ) * (∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 3) -
            3 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 * (∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 4)) -
            2 * (q : ℚ) * (p : ℚ) * (∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 3) +
            3 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 * (∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 4) =
            (∑ a ∈ Finset.Ico 1 p, (((q * p ^ 1 + a : ℕ) : ℚ)⁻¹) ^ 2) - ∑ a ∈ Finset.Ico 1 p, ((a : ℚ)⁻¹) ^ 2 := by ring
        rwa [heq] at hcomb
      have hH2_val : PDiv p (v + 1) H2m := by
        have h1 := hH2_diff.mono (by omega : v + 1 ≤ 2 * (v + 1))
        have h2 := (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega : 1 ≤ v + 1))
        simpa [S2] using h1.add hp h2
      have hrew_m : 3 / 2 * (p : ℚ) ^ (2 * r) *
            (((p : ℚ) ^ (s - v) / (m : ℚ)) ^ 2 *
              (W (p ^ s) (m * p ^ v - 1) + (p : ℚ) ^ (s - v) / (m : ℚ) * Adiff (p ^ s) (m * p ^ v - 1)) * H2m) -
          3 * (p : ℚ) ^ (2 * r) * (p : ℚ) ^ (2 * (s - v)) * S2 p (v + 1) * (m : ℚ)⁻¹ =
          (3 * (p : ℚ) ^ (2 * r) * (p : ℚ) ^ (2 * (s - v)) / (((m ^ 2 : ℕ) : ℚ))) *
            ((H2m - (m : ℚ) * S2 p (v + 1)) + delta * H2m / 2) := by
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [delta]; push_cast
        rw [div_pow, show ((p : ℚ) ^ (s - v)) ^ 2 = (p : ℚ) ^ (2 * (s - v)) by rw [← pow_mul, mul_comm]]
        field_simp [hm0]; ring
      rw [hrew_m]
      have hfac : PDiv p (2 * r + 2 * (s - v)) (3 * (p : ℚ) ^ (2 * r) * (p : ℚ) ^ (2 * (s - v)) / (((m ^ 2 : ℕ) : ℚ))) := by
        have h3 := (PDiv.intCast p 3).zero_mul (PDiv.pow_p p (2 * r)); push_cast at h3
        exact (h3.mul (PDiv.pow_p p (2 * (s - v)))).div_nat_coprime (hcm.pow_left 2)
      have ht_delta : PDiv p (3 * r + 3)
          ((3 * (p : ℚ) ^ (2 * r) * (p : ℚ) ^ (2 * (s - v)) / (((m ^ 2 : ℕ) : ℚ))) * (delta * H2m / 2)) := by
        have hdH := (hdelta.mul hH2_val).div_nat_coprime (coprime_two_of_ge_five hp hp5)
        exact (hfac.mul hdH).mono (by omega)
      have ht_H2 : PDiv p (3 * r + 3)
          ((3 * (p : ℚ) ^ (2 * r) * (p : ℚ) ^ (2 * (s - v)) / (((m ^ 2 : ℕ) : ℚ))) * (H2m - (m : ℚ) * S2 p (v + 1))) := by
        rcases hcase with h27 | hr3
        · exact (hfac.mul (hH2_diff_strong h27)).mono (by omega)
        · exact (hfac.mul hH2_diff).mono (by omega)
      rw [mul_add]; exact ht_H2.add hp ht_delta
    simpa using hE_to_H2.sub hp hH2_sum
  · -- Part 2: tot_O - p^(3*r - 1) * S2 p 1 * Zs p s / 2 has PDiv p (3*r + 3)!
    -- First replace O_cop p r (p * u) with -(p^r) * E1 p u (error has PDiv p (3*r), and Fk - Fk_neg has PDiv p 3!)
    have hO_to_E1 : PDiv p (3 * r + 3)
        ((∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * O_cop p r (p * u)) +
         (p : ℚ) ^ r * ∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * E1 p u) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply PDiv.sum hp; intro u hu; rw [Finset.mem_Ico] at hu
      have hO3 := (E_O_cop_approx (p := p) (s := r) (n := p * u) hp hp5 (by omega)).2.2.1
      rw [CopSet_p_mul_eq_USet hp] at hO3
      have hFk_diff3 : PDiv p 3 (Fk (p ^ s) u - Fk_neg (p ^ s) u) := by
        rw [Fk_sub_eq_Adiff_W hu.1 hu.2]
        have hu0 : u ≠ 0 := by omega
        set v := padicValNat p u
        set m := u / p ^ v
        have hdvd : p ^ v ∣ u := pow_padicValNat_dvd
        have hu_eq : u = m * p ^ v := by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
        have hv_lt : v < s := by
          by_contra hge; have : p ^ s ∣ u := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
          have := Nat.le_of_dvd (by omega) this; omega
        have hnd_m : ¬ p ∣ m := by
          intro hd
          have hd1 : p ^ (v + 1) ∣ u := by
            rw [hu_eq, pow_succ']; exact mul_dvd_mul_right hd (p ^ v)
          have : Fact p.Prime := ⟨hp⟩
          have hle := (padicValNat_dvd_iff_le hu0).mp hd1; omega
        have hcm : Nat.Coprime m p := coprime_of_not_dvd hp hnd_m
        have hpu : PDiv p 1 (((p ^ s : ℕ) : ℚ) / (u : ℚ)) := by
          rw [hu_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
          have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by by_contra h0; rw [h0, zero_mul] at hu_eq; omega)
          have hps : (p : ℚ) ^ s = (p : ℚ) ^ v * (p : ℚ) ^ (s - v) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : v ≤ s)]
          have hrew : (p : ℚ) ^ s / ((m : ℚ) * (p : ℚ) ^ v) = (p : ℚ) ^ (s - v) / (m : ℚ) := by
            rw [hps]; field_simp [hpv0, hm0]
          rw [hrew]; exact ((PDiv.pow_p p (s - v)).mono (by omega : 1 ≤ s - v)).div_nat_coprime hcm
        rcases W_Adiff_pdiv hp hp5 s (u - 1) (by omega) with ⟨hW, hA⟩
        have hW0 : PDiv p 0 (W (p ^ s) (u - 1)) := by
          simpa using (hW.mono (by omega : 0 ≤ 2)).add hp (PDiv.intCast p 2)
        have h1 : PDiv p 1 (Adiff (p ^ s) (u - 1) + (((p ^ s : ℕ) : ℚ) / (u : ℚ)) * W (p ^ s) (u - 1)) :=
          hA.add hp (hpu.mul_zero hW0)
        simpa [show 2 * 1 + 1 = 3 by omega] using (hpu.pow 2).mul h1
      have hrew : (Fk (p ^ s) u - Fk_neg (p ^ s) u) * O_cop p r (p * u) +
          (p : ℚ) ^ r * ((Fk (p ^ s) u - Fk_neg (p ^ s) u) * E1 p u) =
          (Fk (p ^ s) u - Fk_neg (p ^ s) u) * (O_cop p r (p * u) + (p : ℚ) ^ r * E1 p u) := by ring
      rw [hrew]
      simpa [E1, show 3 + 3 * r = 3 * r + 3 by omega] using hFk_diff3.mul hO3
    -- Now show -(p^r) * ∑ (Fk - Fk_neg) * E1 p u - p^(3*r - 1) * S2 p 1 * Zs p s / 2 has PDiv p (3*r + 3)!
    suffices hE1_main : PDiv p (3 * r + 3)
        ((p : ℚ) ^ r * (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * E1 p u) +
         (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2) by
      have hcomb := hO_to_E1.sub hp hE1_main
      have heq : ((∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * O_cop p r (p * u)) +
          (p : ℚ) ^ r * ∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * E1 p u) -
          ((p : ℚ) ^ r * (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * E1 p u) +
           (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2) =
          (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * O_cop p r (p * u)) -
          (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2 := by ring
      rwa [heq] at hcomb
    -- Helper: for any u ∈ Ico 1 (p^s), let z_u := (u / p^s)^2 * (Fk(p^s, u) - Fk_neg(p^s, u)) (has PDiv p 1!)
    have hz_pdiv : ∀ u ∈ Finset.Ico 1 (p ^ s),
        PDiv p 1 (((u : ℚ) / (p : ℚ) ^ s) ^ 2 * (Fk (p ^ s) u - Fk_neg (p ^ s) u)) := by
      intro u hu; rw [Finset.mem_Ico] at hu
      rw [Fk_sub_eq_Adiff_W hu.1 hu.2]
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hps0 : (p : ℚ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hrew : ((u : ℚ) / (p : ℚ) ^ s) ^ 2 * (((p ^ s : ℕ) : ℚ) / (u : ℚ)) ^ 2 *
          (Adiff (p ^ s) (u - 1) + (((p ^ s : ℕ) : ℚ) / (u : ℚ)) * W (p ^ s) (u - 1)) =
          Adiff (p ^ s) (u - 1) + ((p : ℚ) ^ s / (u : ℚ)) * W (p ^ s) (u - 1) := by
        push_cast; field_simp [hu0, hps0]
      rw [← mul_assoc, hrew]
      rcases W_Adiff_pdiv hp hp5 s (u - 1) (by omega) with ⟨hW, hA⟩
      have hW0 : PDiv p 0 (W (p ^ s) (u - 1)) := by
        simpa using (hW.mono (by omega : 0 ≤ 2)).add hp (PDiv.intCast p 2)
      have hpu : PDiv p 1 ((p : ℚ) ^ s / (u : ℚ)) := by
        have hu0' : u ≠ 0 := by omega
        set v := padicValNat p u
        set m := u / p ^ v
        have hdvd : p ^ v ∣ u := pow_padicValNat_dvd
        have hu_eq : u = m * p ^ v := by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
        have hv_lt : v < s := by
          by_contra hge; have : p ^ s ∣ u := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
          have := Nat.le_of_dvd (by omega) this; omega
        have hnd_m : ¬ p ∣ m := by
          intro hd
          have hd1 : p ^ (v + 1) ∣ u := by
            rw [hu_eq, pow_succ']; exact mul_dvd_mul_right hd (p ^ v)
          have : Fact p.Prime := ⟨hp⟩
          have hle := (padicValNat_dvd_iff_le hu0').mp hd1; omega
        have hcm : Nat.Coprime m p := coprime_of_not_dvd hp hnd_m
        rw [hu_eq, Nat.cast_mul, Nat.cast_pow]
        have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by by_contra h0; rw [h0, zero_mul] at hu_eq; omega)
        have hps : (p : ℚ) ^ s = (p : ℚ) ^ v * (p : ℚ) ^ (s - v) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : v ≤ s)]
        have hrew2 : (p : ℚ) ^ s / ((m : ℚ) * (p : ℚ) ^ v) = (p : ℚ) ^ (s - v) / (m : ℚ) := by
          rw [hps]; field_simp [hpv0, hm0]
        rw [hrew2]; exact ((PDiv.pow_p p (s - v)).mono (by omega : 1 ≤ s - v)).div_nat_coprime hcm
      exact hA.add hp (hpu.mul_zero hW0)
    by_cases hp7 : 7 ≤ p
    · -- p >= 7: term-by-term from E1_u_cong_ge7!
      have hrew : (p : ℚ) ^ r * (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u - Fk_neg (p ^ s) u) * E1 p u) +
          (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2 =
          ((p : ℚ) ^ (3 * r - 2) / 2) * ∑ u ∈ Finset.Ico 1 (p ^ s),
            (((u : ℚ) / (p : ℚ) ^ s) ^ 2 * (Fk (p ^ s) u - Fk_neg (p ^ s) u)) *
              ((2 * E1 p u + (p : ℚ) * (u : ℚ) ^ 2 * S2 p 1) / (u : ℚ) ^ 2) := by
        simp only [Zs, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_Ico] at hu
        have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hps0 : (p : ℚ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hpow1 : (p : ℚ) ^ (3 * r - 2) = (p : ℚ) ^ r * ((p : ℚ) ^ s) ^ 2 := by
          rw [← pow_mul, ← pow_add, show r + s * 2 = 3 * r - 2 by omega]
        have hpow2 : (p : ℚ) ^ (3 * r - 1) = (p : ℚ) ^ (3 * r - 2) * (p : ℚ) := by
          rw [← pow_succ, show 3 * r - 2 + 1 = 3 * r - 1 by omega]
        rw [hpow2, hpow1]; field_simp [hu0, hps0]
      rw [hrew]
      have hfac : PDiv p (3 * r - 2) ((p : ℚ) ^ (3 * r - 2) / 2) :=
        (PDiv.pow_p p (3 * r - 2)).div_nat_coprime (coprime_two_of_ge_five hp hp5)
      suffices hsum5 : PDiv p 5 (∑ u ∈ Finset.Ico 1 (p ^ s),
          (((u : ℚ) / (p : ℚ) ^ s) ^ 2 * (Fk (p ^ s) u - Fk_neg (p ^ s) u)) *
            ((2 * E1 p u + (p : ℚ) * (u : ℚ) ^ 2 * S2 p 1) / (u : ℚ) ^ 2)) by
        have hm := hfac.mul hsum5
        rwa [show 3 * r - 2 + 5 = 3 * r + 3 by omega] at hm
      apply PDiv.sum hp; intro u hu
      have hu' := Finset.mem_Ico.mp hu
      have hz := hz_pdiv u hu
      have hE := E1_u_cong_ge7 hp hp7 hu'.1
      set v := padicValNat p u
      set m := u / p ^ v
      have hu0 : u ≠ 0 := by omega
      have hdvd : p ^ v ∣ u := pow_padicValNat_dvd
      have hu_eq : u = m * p ^ v := by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
      have hnd_m : ¬ p ∣ m := by
        intro hd
        have hd1 : p ^ (v + 1) ∣ u := by
          rw [hu_eq, pow_succ']; exact mul_dvd_mul_right hd (p ^ v)
        have : Fact p.Prime := ⟨hp⟩
        have hle := (padicValNat_dvd_iff_le hu0).mp hd1; omega
      have hcm : Nat.Coprime m p := coprime_of_not_dvd hp hnd_m
      have hdiv4 : PDiv p 4 ((2 * E1 p u + (p : ℚ) * (u : ℚ) ^ 2 * S2 p 1) / (u : ℚ) ^ 2) := by
        have hcan : PDiv p (2 * v + 4) ((p : ℚ) ^ (2 * v) *
            ((2 * E1 p u + (p : ℚ) * (u : ℚ) ^ 2 * S2 p 1) / (u : ℚ) ^ 2)) := by
          have hrew_u : (p : ℚ) ^ (2 * v) * ((2 * E1 p u + (p : ℚ) * (u : ℚ) ^ 2 * S2 p 1) / (u : ℚ) ^ 2) =
              (2 * E1 p u + (p : ℚ) * (u : ℚ) ^ 2 * S2 p 1) / (((m ^ 2 : ℕ) : ℚ)) := by
            rw [hu_eq]; push_cast
            have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
            have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by by_contra h0; rw [h0, zero_mul] at hu_eq; omega)
            rw [mul_pow, ← pow_mul, mul_comm v 2]; field_simp [hpv0, hm0]
          rw [hrew_u]; exact hE.div_nat_coprime (hcm.pow_left 2)
        exact PDiv.cancel_p_pow (k := 4) (m := 2 * v) hp (by rwa [show 4 + 2 * v = 2 * v + 4 by omega])
      simpa [show 1 + 4 = 5 by omega] using hz.mul hdiv4
    · -- p = 5, so r >= 3 (s >= 2)!
      have hp_eq : p = 5 := by
        have : p = 5 ∨ p = 6 := by omega
        rcases this with rfl | rfl
        · rfl
        · exfalso; exact absurd hp (by decide)
      have hr3 : 3 ≤ r := by rcases hcase with ⟨_, h7⟩ | h3; omega; exact h3
      have hs2 : 2 ≤ s := by omega
      subst hp_eq
      push_cast at hz_pdiv ⊢
      have hrew : (5 : ℚ) ^ r * (∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ), (Fk (5 ^ s) u - Fk_neg (5 ^ s) u) * E1 5 u) +
          (5 : ℚ) ^ (3 * r - 1) * S2 5 1 * Zs 5 s / 2 =
          ((5 : ℚ) ^ (3 * r - 2) / 2) * (∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ),
            (((u : ℚ) / (5 : ℚ) ^ s) ^ 2 * (Fk (5 ^ s) u - Fk_neg (5 ^ s) u)) *
              ((2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) / (u : ℚ) ^ 2)) +
          250 * (5 : ℚ) ^ (3 * r - 2) * Zs 5 s -
          125 * (5 : ℚ) ^ (3 * r - 2) * ∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ),
            (((u : ℚ) / (5 : ℚ) ^ s) ^ 2 * (Fk (5 ^ s) u - Fk_neg (5 ^ s) u)) * (u : ℚ) ^ 2 := by
        simp only [Zs, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_Ico] at hu
        have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hps0 : (5 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
        have hpow1 : (5 : ℚ) ^ (3 * r - 2) = (5 : ℚ) ^ r * ((5 : ℚ) ^ s) ^ 2 := by
          rw [← pow_mul, ← pow_add, show r + s * 2 = 3 * r - 2 by omega]
        have hpow2 : (5 : ℚ) ^ (3 * r - 1) = (5 : ℚ) ^ (3 * r - 2) * 5 := by
          rw [← pow_succ, show 3 * r - 2 + 1 = 3 * r - 1 by omega]
        rw [hpow2, hpow1]; field_simp [hu0, hps0]; ring
      rw [hrew]
      have h1 : PDiv 5 (3 * r + 3) (((5 : ℚ) ^ (3 * r - 2) / 2) * (∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ),
          (((u : ℚ) / (5 : ℚ) ^ s) ^ 2 * (Fk (5 ^ s) u - Fk_neg (5 ^ s) u)) *
            ((2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) / (u : ℚ) ^ 2))) := by
        have hfac : PDiv 5 (3 * r - 2) ((5 : ℚ) ^ (3 * r - 2) / 2) :=
          (PDiv.pow_p 5 (3 * r - 2)).div_nat_coprime (by decide)
        suffices hsum5 : PDiv 5 5 (∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ),
            (((u : ℚ) / (5 : ℚ) ^ s) ^ 2 * (Fk (5 ^ s) u - Fk_neg (5 ^ s) u)) *
              ((2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) / (u : ℚ) ^ 2)) by
          have hm := hfac.mul hsum5; rwa [show 3 * r - 2 + 5 = 3 * r + 3 by omega] at hm
        apply PDiv.sum hp; intro u hu
        have hu' := Finset.mem_Ico.mp hu
        have hz := hz_pdiv u hu
        have hE := E1_u_cong_5 hu'.1
        set v := padicValNat 5 u
        set m := u / 5 ^ v
        have hu0 : u ≠ 0 := by omega
        have hdvd : 5 ^ v ∣ u := pow_padicValNat_dvd
        have hu_eq : u = m * 5 ^ v := by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
        have hnd_m : ¬ 5 ∣ m := by
          intro hd
          have hd1 : 5 ^ (v + 1) ∣ u := by
            rw [hu_eq, pow_succ']; exact mul_dvd_mul_right hd (5 ^ v)
          have : Fact (Nat.Prime 5) := ⟨hp⟩
          have hle := (padicValNat_dvd_iff_le hu0).mp hd1; omega
        have hcm : Nat.Coprime m 5 := coprime_of_not_dvd hp hnd_m
        have hdiv4 : PDiv 5 4 ((2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) / (u : ℚ) ^ 2) := by
          have hcan : PDiv 5 (2 * v + 4) ((5 : ℚ) ^ (2 * v) *
              ((2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) / (u : ℚ) ^ 2)) := by
            have hrew_u : (5 : ℚ) ^ (2 * v) * ((2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) / (u : ℚ) ^ 2) =
                (2 * E1 5 u + 5 * (u : ℚ) ^ 2 * S2 5 1 - 500 * (u : ℚ) ^ 2 + 250 * (u : ℚ) ^ 4) / (((m ^ 2 : ℕ) : ℚ)) := by
              rw [hu_eq]; push_cast
              have hpv0 : (5 : ℚ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
              have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by by_contra h0; rw [h0, zero_mul] at hu_eq; omega)
              rw [mul_pow, ← pow_mul, mul_comm v 2]; field_simp [hpv0, hm0]
            rw [hrew_u]; exact hE.div_nat_coprime (hcm.pow_left 2)
          exact PDiv.cancel_p_pow (k := 4) (m := 2 * v) hp (by rwa [show 4 + 2 * v = 2 * v + 4 by omega])
        simpa [show 1 + 4 = 5 by omega] using hz.mul hdiv4
      have h2 : PDiv 5 (3 * r + 3) (250 * (5 : ℚ) ^ (3 * r - 2) * Zs 5 s) := by
        have hZs2 : PDiv 5 2 (Zs 5 s) := by
          have hY := (Ys_pdiv hp (by omega) s (by omega)).mono (by omega : 2 ≤ s)
          have hZY := (Zs_sub_Ys_pdiv hp (by omega) (by omega)).mono (by omega : 2 ≤ 3)
          simpa using hZY.add hp hY
        have h250 : PDiv 5 (3 * r + 1) (250 * (5 : ℚ) ^ (3 * r - 2)) := by
          have hrew2 : 250 * (5 : ℚ) ^ (3 * r - 2) = ((2 : ℤ) : ℚ) * (5 : ℚ) ^ (3 * r + 1) := by
            push_cast; rw [show 3 * r + 1 = (3 * r - 2) + 3 by omega, pow_add]; norm_num; ring
          rw [hrew2]; exact (PDiv.intCast 5 2).zero_mul (PDiv.pow_p 5 (3 * r + 1))
        simpa [show 3 * r + 1 + 2 = 3 * r + 3 by omega] using h250.mul hZs2
      have h3 : PDiv 5 (3 * r + 3) (125 * (5 : ℚ) ^ (3 * r - 2) * ∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ),
          (((u : ℚ) / (5 : ℚ) ^ s) ^ 2 * (Fk (5 ^ s) u - Fk_neg (5 ^ s) u)) * (u : ℚ) ^ 2) := by
        have h125 : PDiv 5 (3 * r + 1) (125 * (5 : ℚ) ^ (3 * r - 2)) := by
          have hrew3 : 125 * (5 : ℚ) ^ (3 * r - 2) = (5 : ℚ) ^ (3 * r + 1) := by
            rw [show 3 * r + 1 = (3 * r - 2) + 3 by omega, pow_add]; norm_num; ring
          rw [hrew3]; exact PDiv.pow_p 5 (3 * r + 1)
        suffices hzu2 : PDiv 5 2 (∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ),
            (((u : ℚ) / (5 : ℚ) ^ s) ^ 2 * (Fk (5 ^ s) u - Fk_neg (5 ^ s) u)) * (u : ℚ) ^ 2) by
          simpa [show 3 * r + 1 + 2 = 3 * r + 3 by omega] using h125.mul hzu2
        have hsplit_u : (∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ),
              (((u : ℚ) / (5 : ℚ) ^ s) ^ 2 * (Fk (5 ^ s) u - Fk_neg (5 ^ s) u)) * (u : ℚ) ^ 2) =
            (∑ j ∈ Finset.range (5 ^ s), Adiff (5 ^ s) j * ((j : ℚ) + 1) ^ 2) -
            Adiff (5 ^ s) (5 ^ s - 1) * ((5 : ℚ) ^ s) ^ 2 +
            (5 : ℚ) ^ s * ∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ), W (5 ^ s) (u - 1) * (u : ℚ) := by
          have hterm : ∀ u ∈ Finset.Ico 1 (5 ^ s : ℕ),
              (((u : ℚ) / (5 : ℚ) ^ s) ^ 2 * (Fk (5 ^ s) u - Fk_neg (5 ^ s) u)) * (u : ℚ) ^ 2 =
              Adiff (5 ^ s) (u - 1) * (u : ℚ) ^ 2 + (5 : ℚ) ^ s * (W (5 ^ s) (u - 1) * (u : ℚ)) := by
            intro u hu; rw [Finset.mem_Ico] at hu
            rw [Fk_sub_eq_Adiff_W hu.1 hu.2]
            have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hps0 : (5 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
            push_cast; field_simp [hu0, hps0]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          have hps1 : 5 ^ s = (5 ^ s - 1) + 1 := by have := Nat.one_le_pow s 5 (by omega); omega
          have hshift : (∑ j ∈ Finset.range (5 ^ s), Adiff (5 ^ s) j * ((j : ℚ) + 1) ^ 2) =
              (∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ), Adiff (5 ^ s) (u - 1) * (u : ℚ) ^ 2) +
              Adiff (5 ^ s) (5 ^ s - 1) * ((5 : ℚ) ^ s) ^ 2 := by
            conv_lhs => rw [hps1, Finset.sum_range_succ, ← hps1]
            have hlast : (((5 ^ s - 1 : ℕ) : ℚ) + 1) = (5 : ℚ) ^ s := by
              have : (5 ^ s - 1) + 1 = 5 ^ s := hps1.symm
              exact_mod_cast this
            rw [hlast]
            congr 1
            refine Finset.sum_bij (fun j _ => j + 1)
              (fun j hj => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hj; omega))
              (fun a _ b _ h => by omega)
              (fun u hu => ⟨u - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hu; omega), by rw [Finset.mem_Ico] at hu; omega⟩)
              (fun j _ => by push_cast; simp)
          linarith
        rw [hsplit_u]
        have ha : PDiv 5 2 (∑ j ∈ Finset.range (5 ^ s), Adiff (5 ^ s) j * ((j : ℚ) + 1) ^ 2) := by
          have hexp : (∑ j ∈ Finset.range (5 ^ s), Adiff (5 ^ s) j * ((j : ℚ) + 1) ^ 2) =
              (∑ j ∈ Finset.range (5 ^ s), Adiff (5 ^ s) j * (j : ℚ) ^ 2) +
              2 * (∑ j ∈ Finset.range (5 ^ s), Adiff (5 ^ s) j * (j : ℚ) ^ 1) +
              (∑ j ∈ Finset.range (5 ^ s), Adiff (5 ^ s) j * (j : ℚ) ^ 0) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hexp]
          have h2w := (Ys_weighted_pdiv hp (by omega) s (by omega) 2 (by omega)).mono hs2
          have h1w : PDiv 5 2 (2 * ∑ j ∈ Finset.range (5 ^ s), Adiff (5 ^ s) j * (j : ℚ) ^ 1) := by
            have := (PDiv.intCast 5 2).zero_mul ((Ys_weighted_pdiv hp (by omega) s (by omega) 1 (by omega)).mono hs2)
            push_cast at this; exact this
          have h0w := (Ys_weighted_pdiv hp (by omega) s (by omega) 0 (by omega)).mono hs2
          exact (h2w.add hp h1w).add hp h0w
        have hb : PDiv 5 2 (Adiff (5 ^ s) (5 ^ s - 1) * ((5 : ℚ) ^ s) ^ 2) := by
          have hA0 : PDiv 5 0 (Adiff (5 ^ s) (5 ^ s - 1)) :=
            (W_Adiff_pdiv hp (by omega) s (5 ^ s - 1) (by have := Nat.one_le_pow s 5 (by omega); omega)).2.mono (by omega)
          exact hA0.zero_mul (((PDiv.pow_p 5 s).pow 2).mono (by omega))
        have hc : PDiv 5 2 ((5 : ℚ) ^ s * ∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ), W (5 ^ s) (u - 1) * (u : ℚ)) := by
          have hW0 : PDiv 5 0 (∑ u ∈ Finset.Ico 1 (5 ^ s : ℕ), W (5 ^ s) (u - 1) * (u : ℚ)) :=
            PDiv.sum hp _ _ fun u hu => by
              rw [Finset.mem_Ico] at hu
              have hW := (W_Adiff_pdiv hp (by omega) s (u - 1) (by omega)).1
              have hW' : PDiv 5 0 (W (5 ^ s) (u - 1)) := by
                simpa using (hW.mono (by omega : 0 ≤ 2)).add hp (PDiv.intCast 5 2)
              exact hW'.zero_mul (PDiv.natCast 5 u)
          exact ((PDiv.pow_p 5 s).mono hs2).mul_zero hW0
        exact (ha.sub hp hb).add hp hc
      exact (h1.add hp h2).sub hp h3

private lemma choose_step {n k v w : ℕ} (hk : n.choose k = v)
    (h : w * (k + 1) = v * (n - k)) : n.choose (k + 1) = w := by
  have h1 := Nat.choose_succ_right_eq n k
  rw [hk] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (h1.trans h.symm)

private lemma choose_diag_step {m k v w : ℕ} (hk : m.choose k = v)
    (h : w * (k + 1) = v * (m + 1)) : (m + 1).choose (k + 1) = w := by
  have h1 := Nat.add_one_mul_choose_eq m k
  rw [hk] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (by linarith)

private lemma apery_25_eq : apery 25 = 1863199580733462135011253 := by
  have hc0 : (25 : ℕ).choose 0 = 1 := rfl
  have hc1 : (25 : ℕ).choose 1 = 25 := choose_step hc0 (by norm_num)
  have hc2 : (25 : ℕ).choose 2 = 300 := choose_step hc1 (by norm_num)
  have hc3 : (25 : ℕ).choose 3 = 2300 := choose_step hc2 (by norm_num)
  have hc4 : (25 : ℕ).choose 4 = 12650 := choose_step hc3 (by norm_num)
  have hc5 : (25 : ℕ).choose 5 = 53130 := choose_step hc4 (by norm_num)
  have hc6 : (25 : ℕ).choose 6 = 177100 := choose_step hc5 (by norm_num)
  have hc7 : (25 : ℕ).choose 7 = 480700 := choose_step hc6 (by norm_num)
  have hc8 : (25 : ℕ).choose 8 = 1081575 := choose_step hc7 (by norm_num)
  have hc9 : (25 : ℕ).choose 9 = 2042975 := choose_step hc8 (by norm_num)
  have hc10 : (25 : ℕ).choose 10 = 3268760 := choose_step hc9 (by norm_num)
  have hc11 : (25 : ℕ).choose 11 = 4457400 := choose_step hc10 (by norm_num)
  have hc12 : (25 : ℕ).choose 12 = 5200300 := choose_step hc11 (by norm_num)
  have hc13 : (25 : ℕ).choose 13 = 5200300 := choose_step hc12 (by norm_num)
  have hc14 : (25 : ℕ).choose 14 = 4457400 := choose_step hc13 (by norm_num)
  have hc15 : (25 : ℕ).choose 15 = 3268760 := choose_step hc14 (by norm_num)
  have hc16 : (25 : ℕ).choose 16 = 2042975 := choose_step hc15 (by norm_num)
  have hc17 : (25 : ℕ).choose 17 = 1081575 := choose_step hc16 (by norm_num)
  have hc18 : (25 : ℕ).choose 18 = 480700 := choose_step hc17 (by norm_num)
  have hc19 : (25 : ℕ).choose 19 = 177100 := choose_step hc18 (by norm_num)
  have hc20 : (25 : ℕ).choose 20 = 53130 := choose_step hc19 (by norm_num)
  have hc21 : (25 : ℕ).choose 21 = 12650 := choose_step hc20 (by norm_num)
  have hc22 : (25 : ℕ).choose 22 = 2300 := choose_step hc21 (by norm_num)
  have hc23 : (25 : ℕ).choose 23 = 300 := choose_step hc22 (by norm_num)
  have hc24 : (25 : ℕ).choose 24 = 25 := choose_step hc23 (by norm_num)
  have hc25 : (25 : ℕ).choose 25 = 1 := choose_step hc24 (by norm_num)
  have hd0 : (25 : ℕ).choose 0 = 1 := rfl
  have hd1 : (26 : ℕ).choose 1 = 26 := choose_diag_step hd0 (by norm_num)
  have hd2 : (27 : ℕ).choose 2 = 351 := choose_diag_step hd1 (by norm_num)
  have hd3 : (28 : ℕ).choose 3 = 3276 := choose_diag_step hd2 (by norm_num)
  have hd4 : (29 : ℕ).choose 4 = 23751 := choose_diag_step hd3 (by norm_num)
  have hd5 : (30 : ℕ).choose 5 = 142506 := choose_diag_step hd4 (by norm_num)
  have hd6 : (31 : ℕ).choose 6 = 736281 := choose_diag_step hd5 (by norm_num)
  have hd7 : (32 : ℕ).choose 7 = 3365856 := choose_diag_step hd6 (by norm_num)
  have hd8 : (33 : ℕ).choose 8 = 13884156 := choose_diag_step hd7 (by norm_num)
  have hd9 : (34 : ℕ).choose 9 = 52451256 := choose_diag_step hd8 (by norm_num)
  have hd10 : (35 : ℕ).choose 10 = 183579396 := choose_diag_step hd9 (by norm_num)
  have hd11 : (36 : ℕ).choose 11 = 600805296 := choose_diag_step hd10 (by norm_num)
  have hd12 : (37 : ℕ).choose 12 = 1852482996 := choose_diag_step hd11 (by norm_num)
  have hd13 : (38 : ℕ).choose 13 = 5414950296 := choose_diag_step hd12 (by norm_num)
  have hd14 : (39 : ℕ).choose 14 = 15084504396 := choose_diag_step hd13 (by norm_num)
  have hd15 : (40 : ℕ).choose 15 = 40225345056 := choose_diag_step hd14 (by norm_num)
  have hd16 : (41 : ℕ).choose 16 = 103077446706 := choose_diag_step hd15 (by norm_num)
  have hd17 : (42 : ℕ).choose 17 = 254661927156 := choose_diag_step hd16 (by norm_num)
  have hd18 : (43 : ℕ).choose 18 = 608359048206 := choose_diag_step hd17 (by norm_num)
  have hd19 : (44 : ℕ).choose 19 = 1408831480056 := choose_diag_step hd18 (by norm_num)
  have hd20 : (45 : ℕ).choose 20 = 3169870830126 := choose_diag_step hd19 (by norm_num)
  have hd21 : (46 : ℕ).choose 21 = 6943526580276 := choose_diag_step hd20 (by norm_num)
  have hd22 : (47 : ℕ).choose 22 = 14833897694226 := choose_diag_step hd21 (by norm_num)
  have hd23 : (48 : ℕ).choose 23 = 30957699535776 := choose_diag_step hd22 (by norm_num)
  have hd24 : (49 : ℕ).choose 24 = 63205303218876 := choose_diag_step hd23 (by norm_num)
  have hd25 : (50 : ℕ).choose 25 = 126410606437752 := choose_diag_step hd24 (by norm_num)
  simp only [apery, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17, hd18, hd19, hd20, hd21, hd22, hd23, hd24, hd25]

private lemma apery_24_eq : apery 24 = 174924168566476732188751 := by
  have hc0 : (24 : ℕ).choose 0 = 1 := rfl
  have hc1 : (24 : ℕ).choose 1 = 24 := choose_step hc0 (by norm_num)
  have hc2 : (24 : ℕ).choose 2 = 276 := choose_step hc1 (by norm_num)
  have hc3 : (24 : ℕ).choose 3 = 2024 := choose_step hc2 (by norm_num)
  have hc4 : (24 : ℕ).choose 4 = 10626 := choose_step hc3 (by norm_num)
  have hc5 : (24 : ℕ).choose 5 = 42504 := choose_step hc4 (by norm_num)
  have hc6 : (24 : ℕ).choose 6 = 134596 := choose_step hc5 (by norm_num)
  have hc7 : (24 : ℕ).choose 7 = 346104 := choose_step hc6 (by norm_num)
  have hc8 : (24 : ℕ).choose 8 = 735471 := choose_step hc7 (by norm_num)
  have hc9 : (24 : ℕ).choose 9 = 1307504 := choose_step hc8 (by norm_num)
  have hc10 : (24 : ℕ).choose 10 = 1961256 := choose_step hc9 (by norm_num)
  have hc11 : (24 : ℕ).choose 11 = 2496144 := choose_step hc10 (by norm_num)
  have hc12 : (24 : ℕ).choose 12 = 2704156 := choose_step hc11 (by norm_num)
  have hc13 : (24 : ℕ).choose 13 = 2496144 := choose_step hc12 (by norm_num)
  have hc14 : (24 : ℕ).choose 14 = 1961256 := choose_step hc13 (by norm_num)
  have hc15 : (24 : ℕ).choose 15 = 1307504 := choose_step hc14 (by norm_num)
  have hc16 : (24 : ℕ).choose 16 = 735471 := choose_step hc15 (by norm_num)
  have hc17 : (24 : ℕ).choose 17 = 346104 := choose_step hc16 (by norm_num)
  have hc18 : (24 : ℕ).choose 18 = 134596 := choose_step hc17 (by norm_num)
  have hc19 : (24 : ℕ).choose 19 = 42504 := choose_step hc18 (by norm_num)
  have hc20 : (24 : ℕ).choose 20 = 10626 := choose_step hc19 (by norm_num)
  have hc21 : (24 : ℕ).choose 21 = 2024 := choose_step hc20 (by norm_num)
  have hc22 : (24 : ℕ).choose 22 = 276 := choose_step hc21 (by norm_num)
  have hc23 : (24 : ℕ).choose 23 = 24 := choose_step hc22 (by norm_num)
  have hc24 : (24 : ℕ).choose 24 = 1 := choose_step hc23 (by norm_num)
  have hd0 : (24 : ℕ).choose 0 = 1 := rfl
  have hd1 : (25 : ℕ).choose 1 = 25 := choose_diag_step hd0 (by norm_num)
  have hd2 : (26 : ℕ).choose 2 = 325 := choose_diag_step hd1 (by norm_num)
  have hd3 : (27 : ℕ).choose 3 = 2925 := choose_diag_step hd2 (by norm_num)
  have hd4 : (28 : ℕ).choose 4 = 20475 := choose_diag_step hd3 (by norm_num)
  have hd5 : (29 : ℕ).choose 5 = 118755 := choose_diag_step hd4 (by norm_num)
  have hd6 : (30 : ℕ).choose 6 = 593775 := choose_diag_step hd5 (by norm_num)
  have hd7 : (31 : ℕ).choose 7 = 2629575 := choose_diag_step hd6 (by norm_num)
  have hd8 : (32 : ℕ).choose 8 = 10518300 := choose_diag_step hd7 (by norm_num)
  have hd9 : (33 : ℕ).choose 9 = 38567100 := choose_diag_step hd8 (by norm_num)
  have hd10 : (34 : ℕ).choose 10 = 131128140 := choose_diag_step hd9 (by norm_num)
  have hd11 : (35 : ℕ).choose 11 = 417225900 := choose_diag_step hd10 (by norm_num)
  have hd12 : (36 : ℕ).choose 12 = 1251677700 := choose_diag_step hd11 (by norm_num)
  have hd13 : (37 : ℕ).choose 13 = 3562467300 := choose_diag_step hd12 (by norm_num)
  have hd14 : (38 : ℕ).choose 14 = 9669554100 := choose_diag_step hd13 (by norm_num)
  have hd15 : (39 : ℕ).choose 15 = 25140840660 := choose_diag_step hd14 (by norm_num)
  have hd16 : (40 : ℕ).choose 16 = 62852101650 := choose_diag_step hd15 (by norm_num)
  have hd17 : (41 : ℕ).choose 17 = 151584480450 := choose_diag_step hd16 (by norm_num)
  have hd18 : (42 : ℕ).choose 18 = 353697121050 := choose_diag_step hd17 (by norm_num)
  have hd19 : (43 : ℕ).choose 19 = 800472431850 := choose_diag_step hd18 (by norm_num)
  have hd20 : (44 : ℕ).choose 20 = 1761039350070 := choose_diag_step hd19 (by norm_num)
  have hd21 : (45 : ℕ).choose 21 = 3773655750150 := choose_diag_step hd20 (by norm_num)
  have hd22 : (46 : ℕ).choose 22 = 7890371113950 := choose_diag_step hd21 (by norm_num)
  have hd23 : (47 : ℕ).choose 23 = 16123801841550 := choose_diag_step hd22 (by norm_num)
  have hd24 : (48 : ℕ).choose 24 = 32247603683100 := choose_diag_step hd23 (by norm_num)
  simp only [apery, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17, hd18, hd19, hd20, hd21, hd22, hd23, hd24]

private lemma part2_p5_r2 :
    ∃ z : ℤ, a (5 ^ 2) - a (5 ^ (2 - 1)) = (5 : ℚ) ^ (3 * 2 + 3) * z := by
  refine ⟨521759679820784350, ?_⟩
  have h5 : apery 5 = 11253 := by norm_num [apery, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
  have h4 : apery 4 = 1251 := by norm_num [apery, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
  simp only [a, show 5 ^ 2 = 25 by norm_num, show 25 - 1 = 24 by norm_num,
    show 2 - 1 = 1 by norm_num, pow_one, show 5 - 1 = 4 by norm_num,
    apery_25_eq, apery_24_eq, h5, h4]
  norm_num

private lemma part2_general {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r)
    (hcase : (r = 2 ∧ 7 ≤ p) ∨ 3 ≤ r) :
    ∃ z : ℤ, a (p ^ r) - a (p ^ (r - 1)) = (p : ℚ) ^ (3 * r + 3) * z := by
  set s := r - 1
  have hs1 : 1 ≤ s := by omega
  have hpr : p ^ r = p * p ^ s := by simp only [s]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hodd_r : Odd (p ^ r) := (hp.odd_of_ne_two (by omega)).pow
  have hodd_s : Odd (p ^ s) := (hp.odd_of_ne_two (by omega)).pow
  rcases exists_int_a (p ^ r) with ⟨aN, haN⟩
  rcases exists_int_a (p ^ s) with ⟨aM, haM⟩
  suffices h : PDiv p (3 * r + 3) (2 * (a (p ^ r) - a (p ^ s))) by
    have h1 : PDiv p (3 * r + 3) (a (p ^ r) - a (p ^ s)) :=
      PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5) (by simpa using h)
    have h2 : PDiv p (3 * r + 3) (((aN - aM : ℤ) : ℚ)) := by
      simpa [haN, haM] using h1
    rcases PDiv.int_dvd_of_pdiv hp h2 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [haN, haM]
    have hzQ : ((aN - aM : ℤ) : ℚ) = (p : ℚ) ^ (3 * r + 3) * (z : ℚ) := by exact_mod_cast hz
    simpa using hzQ
  -- Split 2*(a N - a M) = Q1 + lead_rem + P2 + P3
  have hsplit_Ico : (∑ k ∈ Finset.Ico 1 (p ^ r), (Fk (p ^ r) k + Fk_neg (p ^ r) k)) =
      (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ r) (p * u) + Fk_neg (p ^ r) (p * u))) +
      ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
        (Fk (p ^ r) (p * j + u) + Fk_neg (p ^ r) (p * j + u)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (p ^ r)) (fun k => p ∣ k)]
    congr 1
    · refine Finset.sum_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        rcases hk.2 with ⟨q, rfl⟩
        rw [Nat.mul_div_cancel_left q hp.pos]
        have hlt : p * q < p * p ^ s := by rw [← hpr]; exact hk.1.2
        refine ⟨?_, Nat.lt_of_mul_lt_mul_left hlt⟩
        by_contra h0; have : q = 0 := by omega
        subst this; omega
      · intro a ha b hb hab; simp only [Finset.mem_filter] at ha hb
        rcases ha.2 with ⟨qa, rfl⟩; rcases hb.2 with ⟨qb, rfl⟩
        rw [Nat.mul_div_cancel_left qa hp.pos, Nat.mul_div_cancel_left qb hp.pos] at hab
        rw [hab]
      · intro u hu; rw [Finset.mem_Ico] at hu
        refine ⟨p * u, ?_, Nat.mul_div_cancel_left u hp.pos⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by nlinarith [hp.pos], by rw [hpr]; exact Nat.mul_lt_mul_of_pos_left hu.2 hp.pos⟩, dvd_mul_right p u⟩
      · intro k hk; simp only [Finset.mem_filter] at hk
        rcases hk.2 with ⟨q, rfl⟩; rw [Nat.mul_div_cancel_left q hp.pos]
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun k _ => (k / p, k % p)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
        refine ⟨Nat.div_lt_of_lt_mul (by rw [← hpr]; exact hk.1.2), ?_, Nat.mod_lt k hp.pos⟩
        by_contra h0; exact hk.2 (Nat.dvd_of_mod_eq_zero (by omega))
      · intro a _ b _ hab
        have h1 : a / p = b / p := congrArg Prod.fst hab
        have h2 : a % p = b % p := congrArg Prod.snd hab
        have ha := Nat.div_add_mod a p; have hb := Nat.div_add_mod b p; rw [← ha, ← hb, h1, h2]
      · rintro ⟨j, u⟩ hju; rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hju
        refine ⟨p * j + u, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by rw [hpr]; nlinarith [hp.pos]⟩, fun hd => ?_⟩
          have hu_dvd : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p j)).mp hd
          have := Nat.le_of_dvd (by omega) hu_dvd; omega
        · ext
          · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hju.2.2, add_zero]
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hju.2.2]
      · intro k _; rw [Nat.div_add_mod]
  have hS2_split : 2 * (p : ℚ) ^ (2 * r) * S2 p r =
      ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
        2 * ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) := by
    rw [S2, Finset.mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun t _ => (t / p, t % p)) ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_USet, one_mul] at ht
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      refine ⟨Nat.div_lt_of_lt_mul (by rw [← hpr]; exact ht.1), ?_, Nat.mod_lt t hp.pos⟩
      by_contra h0; exact ht.2 (Nat.dvd_of_mod_eq_zero (by omega))
    · intro a _ b _ hab
      have h1 : a / p = b / p := congrArg Prod.fst hab
      have h2 : a % p = b % p := congrArg Prod.snd hab
      have ha := Nat.div_add_mod a p; have hb := Nat.div_add_mod b p; rw [← ha, ← hb, h1, h2]
    · rintro ⟨j, u⟩ hju; rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hju
      refine ⟨p * j + u, ?_, ?_⟩
      · rw [mem_USet, one_mul]
        refine ⟨by rw [hpr]; nlinarith [hp.pos], fun hd => ?_⟩
        have hu_dvd : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p j)).mp hd
        have := Nat.le_of_dvd (by omega) hu_dvd; omega
      · ext
        · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hju.2.2, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hju.2.2]
    · intro t _; rw [Nat.div_add_mod]; ring
  set Q1 := ((2 * p ^ r).choose (p ^ r) : ℚ) - ((2 * p ^ s).choose (p ^ s) : ℚ) + 2 * (p : ℚ) ^ (2 * r) * S2 p r
  set lead_rem := ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
      ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * (W (p ^ s) j - 2)
  set P2 := ∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
      ((Fk (p ^ r) (p * j + u) + Fk_neg (p ^ r) (p * j + u)) -
       ((p : ℚ) ^ (2 * r) / ((p * j + u : ℕ) : ℚ) ^ 2) * W (p ^ s) j)
  set P3 := ∑ u ∈ Finset.Ico 1 (p ^ s),
      ((Fk (p ^ r) (p * u) + Fk_neg (p ^ r) (p * u)) - (Fk (p ^ s) u + Fk_neg (p ^ s) u))
  have h2a_eq : 2 * (a (p ^ r) - a (p ^ s)) = Q1 + lead_rem + P2 + P3 := by
    have hN := two_mul_a_eq_symm hodd_r
    have hM := two_mul_a_eq_symm hodd_s
    have hP_ndiv : (∑ j ∈ Finset.range (p ^ s), ∑ u ∈ Finset.Ico 1 p,
          (Fk (p ^ r) (p * j + u) + Fk_neg (p ^ r) (p * j + u))) =
        2 * (p : ℚ) ^ (2 * r) * S2 p r + lead_rem + P2 := by
      rw [hS2_split]
      simp only [lead_rem, P2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun u _ => by ring
    have hP3_eq : P3 = (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ r) (p * u) + Fk_neg (p ^ r) (p * u))) -
        (∑ u ∈ Finset.Ico 1 (p ^ s), (Fk (p ^ s) u + Fk_neg (p ^ s) u)) := by
      simp only [P3, Finset.sum_sub_distrib]
    simp only [Q1]
    linarith
  rw [h2a_eq]
  have hQ1 : PDiv p (3 * r + 3) Q1 := Q1_pdiv hp hp5 hr
  have hLR : PDiv p (3 * r + 3) (lead_rem - (p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s) :=
    lead_rem_sub_main hp hp5 hr hcase
  have hP2 : PDiv p (3 * r + 3) (P2 + (p : ℚ) ^ (3 * r) * Ys p s * M12 p) :=
    P2_sub_main hp hp5 hr hcase
  have hP3 : PDiv p (3 * r + 3) (P3 - (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2) :=
    P3_sub_main hp hp5 hr hcase
  -- Show the main terms cancel: p^(2r)*S2(p,1)*Xs(p,s) - p^(3r)*Ys(p,s)*M12(p) + p^(3r-1)*S2(p,1)*Zs(p,s)/2 has PDiv p (3r+3)!
  suffices hmain_cancel : PDiv p (3 * r + 3)
      ((p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s -
       (p : ℚ) ^ (3 * r) * Ys p s * M12 p +
       (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2) by
    have hcomb := (((hQ1.add hp hLR).add hp hP2).add hp hP3).add hp hmain_cancel
    have heq : Q1 + (lead_rem - (p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s) +
        (P2 + (p : ℚ) ^ (3 * r) * Ys p s * M12 p) +
        (P3 - (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2) +
        ((p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s - (p : ℚ) ^ (3 * r) * Ys p s * M12 p +
          (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2) = Q1 + lead_rem + P2 + P3 := by ring
    rwa [heq] at hcomb
  have hS2_1 : PDiv p 1 (S2 p 1) := sum_USet_inv_sq hp hp5 le_rfl
  have hM12_0 : PDiv p 0 (M12 p) := PDiv.sum hp _ _ fun k hk => by
    rw [Finset.mem_Ico] at hk
    have hck : Nat.Coprime k p := coprime_of_not_dvd hp fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    simpa using (h1_pdiv_zero hp (by omega)).div_nat_coprime (hck.pow_left 2)
  have hZY : PDiv p (3 * r + 3) ((p : ℚ) ^ (3 * r - 1) * S2 p 1 * (Zs p s - Ys p s) / 2) := by
    have h1 := (((PDiv.pow_p p (3 * r - 1)).mul hS2_1).mul (Zs_sub_Ys_pdiv hp hp5 hs1)).div_nat_coprime
      (coprime_two_of_ge_five hp hp5)
    rwa [show 3 * r - 1 + 1 + 3 = 3 * r + 3 by omega] at h1
  by_cases hr2 : r = 2
  · subst hr2
    have hp7 : 7 ≤ p := by rcases hcase with ⟨_, h7⟩ | h3; exact h7; omega
    simp only [s, show 2 - 1 = 1 by norm_num, show 3 * 2 + 3 = 9 by norm_num,
      show 2 * 2 = 4 by norm_num, show 3 * 2 = 6 by norm_num, show 3 * 2 - 1 = 5 by norm_num] at hZY ⊢
    have t1 : PDiv p 9 ((p : ℚ) ^ 4 * S2 p 1 * (Xs p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ) ^ 2)) := by
      have hm := ((PDiv.pow_p p 4).mul hS2_1).mul (X1_cong hp hp5)
      rwa [show 4 + 1 + 4 = 9 by omega] at hm
    have t2 : PDiv p 9 ((p : ℚ) ^ 6 * (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ)) * M12 p) := by
      have hm := ((PDiv.pow_p p 6).mul (Y1_cong hp hp5)).mul_zero hM12_0
      rwa [show 6 + 3 = 9 by omega] at hm
    have t3 : PDiv p 9 (((p : ℚ) - 1) * (p : ℚ) ^ 6 * (2 * (p : ℚ) * M12 p - 3 * S2 p 1)) := by
      have hpm1 : PDiv p 0 ((p : ℚ) - 1) := PDiv.of_int_eq ((p : ℤ) - 1) (by push_cast; ring)
      have ha := hpm1.zero_mul (PDiv.pow_p p 6)
      have hm := ha.mul (M12_cong_p_sq hp hp7)
      rwa [show 6 + 3 = 9 by omega] at hm
    have t4 : PDiv p 9 ((p : ℚ) ^ 5 * S2 p 1 * (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ)) / 2) := by
      have hm := (((PDiv.pow_p p 5).mul hS2_1).mul (Y1_cong hp hp5)).div_nat_coprime (coprime_two_of_ge_five hp hp5)
      rwa [show 5 + 1 + 3 = 9 by omega] at hm
    have hcomb := (((t1.sub hp t2).sub hp t3).add hp t4).add hp hZY
    have heq : (p : ℚ) ^ 4 * S2 p 1 * (Xs p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ) ^ 2) -
        (p : ℚ) ^ 6 * (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ)) * M12 p -
        ((p : ℚ) - 1) * (p : ℚ) ^ 6 * (2 * (p : ℚ) * M12 p - 3 * S2 p 1) +
        (p : ℚ) ^ 5 * S2 p 1 * (Ys p 1 - 2 * ((p : ℚ) - 1) * (p : ℚ)) / 2 +
        (p : ℚ) ^ 5 * S2 p 1 * (Zs p 1 - Ys p 1) / 2 =
        (p : ℚ) ^ 4 * S2 p 1 * Xs p 1 - (p : ℚ) ^ 6 * Ys p 1 * M12 p + (p : ℚ) ^ 5 * S2 p 1 * Zs p 1 / 2 := by ring
    rwa [heq] at hcomb
  · by_cases hr3 : r = 3
    · subst hr3
      simp only [s, show 3 - 1 = 2 by norm_num, show 3 * 3 + 3 = 12 by norm_num,
        show 2 * 3 = 6 by norm_num, show 3 * 3 = 9 by norm_num, show 3 * 3 - 1 = 8 by norm_num] at hZY ⊢
      have t1 : PDiv p 12 ((p : ℚ) ^ 6 * S2 p 1 * (Xs p 2 + 2 * (p : ℚ) ^ 4)) := by
        have hm := ((PDiv.pow_p p 6).mul hS2_1).mul (X2_cong hp hp5)
        rwa [show 6 + 1 + 5 = 12 by omega] at hm
      have t2 : PDiv p 12 ((p : ℚ) ^ 9 * (Ys p 2 + 2 * (p : ℚ) ^ 2) * M12 p) := by
        have hm := ((PDiv.pow_p p 9).mul (Y2_cong hp hp5)).mul_zero hM12_0
        rwa [show 9 + 3 = 12 by omega] at hm
      have t3 : PDiv p 12 ((p : ℚ) ^ 10 * (2 * (p : ℚ) * M12 p - 3 * S2 p 1)) := by
        have hm := (PDiv.pow_p p 10).mul (M12_cong_p hp hp5)
        rwa [show 10 + 2 = 12 by omega] at hm
      have t4 : PDiv p 12 ((p : ℚ) ^ 8 * S2 p 1 * (Ys p 2 + 2 * (p : ℚ) ^ 2) / 2) := by
        have hm := (((PDiv.pow_p p 8).mul hS2_1).mul (Y2_cong hp hp5)).div_nat_coprime (coprime_two_of_ge_five hp hp5)
        rwa [show 8 + 1 + 3 = 12 by omega] at hm
      have hcomb := (((t1.sub hp t2).add hp t3).add hp t4).add hp hZY
      have heq : (p : ℚ) ^ 6 * S2 p 1 * (Xs p 2 + 2 * (p : ℚ) ^ 4) -
          (p : ℚ) ^ 9 * (Ys p 2 + 2 * (p : ℚ) ^ 2) * M12 p +
          (p : ℚ) ^ 10 * (2 * (p : ℚ) * M12 p - 3 * S2 p 1) +
          (p : ℚ) ^ 8 * S2 p 1 * (Ys p 2 + 2 * (p : ℚ) ^ 2) / 2 +
          (p : ℚ) ^ 8 * S2 p 1 * (Zs p 2 - Ys p 2) / 2 =
          (p : ℚ) ^ 6 * S2 p 1 * Xs p 2 - (p : ℚ) ^ 9 * Ys p 2 * M12 p + (p : ℚ) ^ 8 * S2 p 1 * Zs p 2 / 2 := by ring
      rwa [heq] at hcomb
    · have hr4 : 4 ≤ r := by omega
      have hs3 : 3 ≤ s := by omega
      have t1 : PDiv p (3 * r + 3) ((p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s) := by
        have hm := ((PDiv.pow_p p (2 * r)).mul hS2_1).mul (Xs_pdiv hp hp5 s hs3)
        exact hm.mono (by omega)
      have t2 : PDiv p (3 * r + 3) ((p : ℚ) ^ (3 * r) * Ys p s * M12 p) := by
        have hm := ((PDiv.pow_p p (3 * r)).mul (Ys_pdiv hp hp5 s (by omega))).mul_zero hM12_0
        exact hm.mono (by omega)
      have t3 : PDiv p (3 * r + 3) ((p : ℚ) ^ (3 * r - 1) * S2 p 1 * Ys p s / 2) := by
        have hm := (((PDiv.pow_p p (3 * r - 1)).mul hS2_1).mul (Ys_pdiv hp hp5 s (by omega))).div_nat_coprime
          (coprime_two_of_ge_five hp hp5)
        exact hm.mono (by omega)
      have hcomb := ((t1.sub hp t2).add hp t3).add hp hZY
      have heq : (p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s - (p : ℚ) ^ (3 * r) * Ys p s * M12 p +
          (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Ys p s / 2 +
          (p : ℚ) ^ (3 * r - 1) * S2 p 1 * (Zs p s - Ys p s) / 2 =
          (p : ℚ) ^ (2 * r) * S2 p 1 * Xs p s - (p : ℚ) ^ (3 * r) * Ys p s * M12 p +
          (p : ℚ) ^ (3 * r - 1) * S2 p 1 * Zs p s / 2 := by ring
      rwa [heq] at hcomb

private lemma part2_main (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    ∃ z : ℤ, a (p ^ r) - a (p ^ (r - 1)) = (p : ℚ) ^ (3 * r + 3) * z := by
  by_cases hcase : (r = 2 ∧ 7 ≤ p) ∨ 3 ≤ r
  · exact part2_general hp hp5 hr hcase
  · have hr2 : r = 2 := by omega
    have hp_eq : p = 5 := by
      have : p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl
      · rfl
      · exfalso; exact absurd hp (by decide)
    subst hr2; subst hp_eq
    simpa using part2_p5_r2

theorem solution_main :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∃ z : ℤ, a p - 2 = (p : ℚ) ^ 5 * z) ∧
      ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
        ∃ z : ℤ, a (p ^ r) - a (p ^ (r - 1)) = (p : ℚ) ^ (3 * r + 3) * z :=
  ⟨part1_main, part2_main⟩

end OeisA352655Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a352655.main :=
  OeisA352655Proof.solution_main

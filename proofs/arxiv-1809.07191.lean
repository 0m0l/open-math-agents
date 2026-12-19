import OMAStatements.S_arxiv_1809_07191
import Mathlib

open OMA.S_arxiv_1809_07191

private lemma end_apply_eq_mul (G : AddSubgroup ℚ) (h1 : (1 : ℚ) ∈ G)
    (φ : AddMonoid.End G) (x : G) :
    (φ x : ℚ) = (φ ⟨1, h1⟩ : ℚ) * (x : ℚ) := by
  have hden_pos : (0 : ℚ) < (x : ℚ).den := Nat.cast_pos.mpr (x : ℚ).pos
  have hmul : ((x : ℚ).den : ℕ) • x = (x : ℚ).num • (⟨1, h1⟩ : G) := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul, zsmul_eq_mul, mul_one]
    exact Rat.den_mul_eq_num (x : ℚ)
  have hφ := congrArg (fun y : G => (φ y : ℚ)) hmul
  simp only [map_nsmul, map_zsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul,
    nsmul_eq_mul, zsmul_eq_mul] at hφ
  have hrat : (x : ℚ) = ((x : ℚ).num : ℚ) / ((x : ℚ).den : ℚ) := (Rat.num_div_den (x : ℚ)).symm
  have hden_ne : ((x : ℚ).den : ℚ) ≠ 0 := hden_pos.ne'
  rw [hrat]
  field_simp
  linarith

private lemma mem_closure_of_mul_mem (G : AddSubgroup ℚ) (r : ℚ)
    (hr : ∀ x ∈ G, r * x ∈ G) :
    r ∈ Subring.closure (invertedPrimes G) := by
  have hpow : ∀ n : ℕ, ∀ x ∈ G, r ^ n * x ∈ G := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ', mul_assoc]
      exact hr _ (ih x hx)
  have hprime_inv : ∀ p : ℕ, p.Prime → p ∣ r.den → (p : ℚ)⁻¹ ∈ invertedPrimes G := by
    intro p hp hdvd
    refine ⟨p, hp, rfl, fun x hx n => ?_⟩
    rcases hdvd with ⟨q, hq⟩
    have hcop : Nat.Coprime r.num.natAbs p := by
      have h1 : Nat.Coprime r.num.natAbs r.den := r.reduced
      rw [hq] at h1
      exact h1.coprime_mul_right_right
    have hcopZ : IsCoprime (r.num ^ n) ((p : ℤ) ^ n) := by
      have h1 : IsCoprime r.num (p : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
      exact (h1.pow_left).pow_right
    rcases hcopZ with ⟨u, v, huv⟩
    have h1 : r ^ n * x ∈ G := hpow n x hx
    have h2 : (q ^ n : ℕ) • (r ^ n * x) ∈ G := G.nsmul_mem h1 (q ^ n)
    have h3 : (r.num ^ n : ℚ) * (x / (p : ℚ) ^ n) ∈ G := by
      have heq : (q ^ n : ℕ) • (r ^ n * x) = (r.num ^ n : ℚ) * (x / (p : ℚ) ^ n) := by
        have hreq : r = (r.num : ℚ) / ((p : ℚ) * (q : ℚ)) := by
          rw [← Nat.cast_mul, ← hq, Rat.num_div_den]
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hq0 : (q : ℚ) ≠ 0 := by
          intro hq0'
          have : q = 0 := Nat.cast_eq_zero.mp hq0'
          rw [this, mul_zero] at hq
          exact r.pos.ne' hq
        rw [nsmul_eq_mul, Nat.cast_pow]
        conv_lhs => rw [hreq]
        rw [div_pow, mul_pow]
        field_simp
      rwa [← heq]
    have h4 : u • ((r.num ^ n : ℚ) * (x / (p : ℚ) ^ n)) + v • x ∈ G :=
      G.add_mem (G.zsmul_mem h3 u) (G.zsmul_mem hx v)
    have hcomb : u • ((r.num ^ n : ℚ) * (x / (p : ℚ) ^ n)) + v • x = x / (p : ℚ) ^ n := by
      simp only [zsmul_eq_mul]
      have huvQ : (u : ℚ) * (r.num : ℚ) ^ n + (v : ℚ) * (p : ℚ) ^ n = 1 := by
        exact_mod_cast huv
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp at huvQ ⊢
      linear_combination x * huvQ
    rwa [← hcomb]
  have hden_inv : ∀ d : ℕ, d ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ d → (p : ℚ)⁻¹ ∈ invertedPrimes G) →
      (d : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd0 hdp
      by_cases hd1 : d = 1
      · subst hd1; simp
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
        rcases hpd with ⟨q, rfl⟩
        have hq0 : q ≠ 0 := fun h0 => hd0 (by simp [h0])
        have hqlt : q < p * q := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq0) hp.one_lt
        have hp_mem : (p : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) :=
          Subring.subset_closure (hdp p hp (dvd_mul_right p q))
        have hq_mem : (q : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) :=
          ih q hqlt hq0 (fun r hr hrq => hdp r hr (dvd_mul_of_dvd_right hrq p))
        rw [Nat.cast_mul, mul_inv]
        exact Subring.mul_mem _ hp_mem hq_mem
  have hden_mem : (r.den : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) :=
    hden_inv r.den r.pos.ne' hprime_inv
  have hnum_mem : (r.num : ℚ) ∈ Subring.closure (invertedPrimes G) :=
    intCast_mem _ r.num
  have hreq : r = (r.num : ℚ) * (r.den : ℚ)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.num_div_den]
  rw [hreq]
  exact Subring.mul_mem _ hnum_mem hden_mem

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := by
  intro G h1
  let R := Subring.closure (invertedPrimes G)
  have hR_mul : ∀ r ∈ R, ∀ x ∈ G, r * x ∈ G := by
    intro r hr
    refine Subring.closure_induction (s := invertedPrimes G)
      (p := fun r _ => ∀ x ∈ G, r * x ∈ G) ?_ ?_ ?_ ?_ ?_ ?_ hr
    · rintro r ⟨p, _, rfl, hp⟩ x hx
      simpa [div_eq_mul_inv, mul_comm] using hp x hx 1
    · intro x _; simp
    · intro x hx; simpa using hx
    · intro a b _ _ ha hb x hx
      rw [add_mul]
      exact G.add_mem (ha x hx) (hb x hx)
    · intro a _ ha x hx
      rw [neg_mul]
      exact G.neg_mem (ha x hx)
    · intro a b _ _ ha hb x hx
      rw [mul_assoc]
      exact ha _ (hb x hx)
  refine ⟨{
    toFun := fun r =>
      { toFun := fun x => ⟨(r : ℚ) * (x : ℚ), hR_mul r.1 r.2 x.1 x.2⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp [mul_add]) }
    invFun := fun φ => ⟨(φ ⟨1, h1⟩ : ℚ), mem_closure_of_mul_mem G _ fun x hx => by
      have h := end_apply_eq_mul G h1 φ ⟨x, hx⟩
      rw [← h]
      exact (φ ⟨x, hx⟩).2⟩
    left_inv := fun r => Subtype.ext (by change (r : ℚ) * 1 = (r : ℚ); simp)
    right_inv := fun φ => by
      ext x
      exact (end_apply_eq_mul G h1 φ x).symm
    map_mul' := fun r s => by
      ext x
      change ((r : ℚ) * (s : ℚ)) * (x : ℚ) = (r : ℚ) * ((s : ℚ) * (x : ℚ))
      ring
    map_add' := fun r s => by
      ext x
      change ((r : ℚ) + (s : ℚ)) * (x : ℚ) = (r : ℚ) * (x : ℚ) + (s : ℚ) * (x : ℚ)
      ring
  }⟩

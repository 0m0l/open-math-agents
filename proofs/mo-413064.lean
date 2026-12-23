import OMAStatements.S_mo_413064

-- Problem: Submodules of direct sums of Verma modules for the Virasoro algebra
-- Upstream: formal-conjectures statements/mo-413064.lean:0 (declaration OMA.S_mo_413064.main)
-- Credit: @magician-blue
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace VirFock

open MvPolynomial

abbrev V := MvPolynomial ℕ ℂ
abbrev E := Module.End ℂ V

noncomputable section

/-- commutator -/
def cm (A B : E) : E := A * B - B * A

lemma cm_add (A B C : E) : cm A (B + C) = cm A B + cm A C := by simp only [cm, mul_add, add_mul]; abel
lemma add_cm (A B C : E) : cm (A + B) C = cm A C + cm B C := by simp only [cm, mul_add, add_mul]; abel
lemma cm_smul (z : ℂ) (A B : E) : cm A (z • B) = z • cm A B := by
  simp only [cm, mul_smul_comm, smul_mul_assoc, smul_sub]
lemma smul_cm (z : ℂ) (A B : E) : cm (z • A) B = z • cm A B := by
  simp only [cm, mul_smul_comm, smul_mul_assoc, smul_sub]
lemma cm_swap (A B : E) : cm A B = -cm B A := by simp [cm]
lemma cm_one (A : E) : cm A 1 = 0 := by simp [cm]
lemma one_cm (A : E) : cm 1 A = 0 := by simp [cm]
lemma cm_zero (A : E) : cm A 0 = 0 := by simp [cm]
lemma zero_cm (A : E) : cm 0 A = 0 := by simp [cm]
lemma mul_cm (A B C : E) : cm (A * B) C = A * cm B C + cm A C * B := by
  simp only [cm, mul_sub, sub_mul, mul_assoc]; abel
lemma sum_cm {ι : Type*} (s : Finset ι) (f : ι → E) (C : E) :
    cm (∑ i ∈ s, f i) C = ∑ i ∈ s, cm (f i) C := by
  simp only [cm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
lemma jacobi (A B C : E) : cm (cm A B) C = cm A (cm B C) - cm B (cm A C) := by
  simp only [cm, mul_sub, sub_mul, mul_assoc]; abel

/-- multiplication operator -/
def mu (f : V) : E := LinearMap.mulLeft ℂ f
lemma mu_apply (f p : V) : mu f p = f * p := rfl
lemma mu_zero : mu 0 = 0 := by apply LinearMap.ext; intro p; simp [mu_apply]
lemma mu_one : mu 1 = 1 := by apply LinearMap.ext; intro p; simp [mu_apply]
lemma mu_smul (z : ℂ) (f : V) : mu (z • f) = z • mu f := by
  apply LinearMap.ext; intro p; simp [mu_apply]

/-- derivation as an operator -/
def dr (D : Derivation ℂ V V) : E := D.toLinearMap
lemma dr_apply (D : Derivation ℂ V V) (p : V) : dr D p = D p := rfl

/-- Heisenberg modes: `a_0 = β`, `a_{-(k+1)} = X k`, `a_{k+1} = (k+1) ∂_k`. -/
def a (β : ℂ) : ℤ → E
  | Int.ofNat 0 => β • 1
  | Int.ofNat (k+1) => ((k:ℂ)+1) • dr (pderiv k)
  | Int.negSucc k => mu (X k)

lemma a_zero (β : ℂ) : a β 0 = β • 1 := rfl
lemma a_pos (β : ℂ) (k : ℕ) : a β ((k:ℤ)+1) = ((k:ℂ)+1) • dr (pderiv k) := rfl
lemma a_neg (β : ℂ) (k : ℕ) : a β (-((k:ℤ)+1)) = mu (X k) := by
  rw [show -((k:ℤ)+1) = Int.negSucc k by omega]; rfl

lemma tri (n : ℤ) : n = 0 ∨ (∃ k : ℕ, n = (k:ℤ)+1) ∨ (∃ k : ℕ, n = -((k:ℤ)+1)) := by
  rcases lt_trichotomy n 0 with h | h | h
  · exact Or.inr (Or.inr ⟨(-n-1).toNat, by omega⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨(n-1).toNat, by omega⟩)

lemma cm_dr_mu (D : Derivation ℂ V V) (f : V) : cm (dr D) (mu f) = mu (D f) := by
  apply LinearMap.ext; intro p
  simp only [cm, LinearMap.sub_apply, Module.End.mul_apply, mu_apply, dr_apply, D.leibniz, smul_eq_mul]
  ring

lemma cm_mu_mu (f g : V) : cm (mu f) (mu g) = 0 := by
  apply LinearMap.ext; intro p
  simp only [cm, LinearMap.sub_apply, Module.End.mul_apply, mu_apply, LinearMap.zero_apply]
  ring

lemma cm_dr_dr (D D' : Derivation ℂ V V) (D'' : Derivation ℂ V V)
    (h : ∀ i, D (D' (X i)) - D' (D (X i)) = D'' (X i)) :
    cm (dr D) (dr D') = dr D'' := by
  have : ⁅D, D'⁆ = D'' := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply, h i]
  apply LinearMap.ext; intro p
  rw [dr_apply, ← this, Derivation.commutator_apply]; rfl

lemma dr_zero : dr 0 = 0 := rfl
lemma der_smul (D : Derivation ℂ V V) (z : ℂ) (p : V) : D (z • p) = z • D p := D.map_smul z p
lemma pd_X (j l : ℕ) : pderiv j (X l : V) = if l = j then (1:V) else 0 := by
  rw [pderiv_X, Pi.single_apply]
lemma dr_smul (z : ℂ) (D : Derivation ℂ V V) : dr (z • D) = z • dr D := rfl

theorem heis (β : ℂ) (m n : ℤ) :
    cm (a β m) (a β n) = if m + n = 0 then (m:ℂ) • (1:E) else 0 := by
  rcases tri m with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases tri n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [a_zero, cm_smul, cm_one]
  · rw [a_zero, smul_cm, one_cm]; split_ifs <;> simp
  · rw [a_zero, smul_cm, one_cm]; split_ifs <;> simp
  · rw [a_zero, cm_smul, cm_one, if_neg (by omega), smul_zero]
  · rw [a_pos, a_pos, smul_cm, cm_smul, cm_dr_dr _ _ 0, if_neg (by omega), dr_zero]
    · simp
    · intro i; simp only [pderiv_X, Pi.single_apply]; split_ifs <;> simp
  · rw [a_pos, a_neg, smul_cm, cm_dr_mu, pderiv_X]
    by_cases h : j = k
    · subst h; rw [if_pos (by omega), Pi.single_eq_same, mu_one]; push_cast; rfl
    · rw [if_neg (by omega), Pi.single_eq_of_ne (by omega), mu_zero, smul_zero]
  · rw [a_zero, cm_smul, cm_one, if_neg (by omega), smul_zero]
  · rw [a_pos, a_neg, cm_swap, smul_cm, cm_dr_mu, pderiv_X]
    by_cases h : k = j
    · subst h; rw [if_pos (by omega), Pi.single_eq_same, mu_one]; push_cast; module
    · rw [if_neg (by omega), Pi.single_eq_of_ne (by omega), mu_zero, smul_zero, neg_zero]
  · rw [a_neg, a_neg, cm_mu_mu, if_neg (by omega)]

/-- image of the generator `X i = a_{-(i+1)}` under the derivation part of `L_n` -/
def dg (n : ℤ) (i : ℕ) : V := if n ≤ i then ((i:ℂ)+1) • X ((i:ℤ) - n).toNat else 0

/-- the derivation part `∑_{k ≥ 1, k + n ≥ 1} a_{-k} a_{n+k}` of `L_n` -/
def Dn (n : ℤ) : Derivation ℂ V V := mkDerivation ℂ (dg n)

lemma Dn_X (n : ℤ) (i : ℕ) : Dn n (X i) = dg n i := mkDerivation_X _ _ _

/-- `Dn` against the modes: only the modes with `k` and `n+k` of the same strict sign survive. -/
lemma cm_Dn (β : ℂ) (n k : ℤ) :
    cm (dr (Dn n)) (a β k) = if 0 < k * (n + k) then (-(k:ℂ)) • a β (n + k) else 0 := by
  rcases tri k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [a_zero, cm_smul, cm_one]
  · rw [a_pos, cm_smul]
    by_cases h : 0 < n + (j + 1)
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, n + ((j:ℤ) + 1) = (i:ℤ) + 1 := ⟨(n + j).toNat, by omega⟩
      rw [if_pos (by positivity), hi, a_pos, cm_dr_dr _ _ ((-((i:ℂ)+1)) • pderiv i)]
      · rw [dr_smul]; push_cast; module
      · intro l
        simp only [pd_X, Dn_X, dg, Derivation.smul_apply]
        have hz : Dn n (if l = j then (1:V) else 0) = 0 := by split_ifs <;> simp
        rw [hz, zero_sub]
        by_cases hl : l = i
        · subst hl
          rw [if_pos (by omega), der_smul, pd_X, show ((l:ℤ) - n).toNat = j by omega]
          simp only [if_true]; module
        · rw [if_neg hl]
          split_ifs with h3
          · rw [der_smul, pd_X, if_neg (by omega)]; simp
          · simp
    · rw [if_neg (by nlinarith), cm_dr_dr _ _ 0, dr_zero, smul_zero]
      intro l
      simp only [pd_X, Dn_X, dg]
      have hz : Dn n (if l = j then (1:V) else 0) = 0 := by split_ifs <;> simp
      rw [hz, zero_sub]
      split_ifs with h3
      · rw [der_smul, pd_X, if_neg (by omega)]; simp
      · simp
  · rw [a_neg, cm_dr_mu, Dn_X, dg]
    by_cases h : n ≤ j
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, n + -((j:ℤ) + 1) = -((i:ℤ) + 1) := ⟨(j - n).toNat, by omega⟩
      rw [if_pos h, if_pos (by nlinarith), hi, a_neg, mu_smul, show ((j:ℤ) - n).toNat = i by omega]
      push_cast; module
    · rw [if_neg h, if_neg (by nlinarith), mu_zero]

/-- the finite quadratic part `½ ∑ a_j a_{n-j}`, `j` strictly between `0` and `n` -/
def Qn (β : ℂ) (n : ℤ) : E := ∑ j ∈ Finset.Ioo (min 0 n) (max 0 n), a β j * a β (n - j)

lemma cm_Qn (β : ℂ) (n k : ℤ) :
    cm (Qn β n) (a β k) = if -k ∈ Finset.Ioo (min 0 n) (max 0 n) then (-2*(k:ℂ)) • a β (n + k) else 0 := by
  have h1 : ∀ j ∈ Finset.Ioo (min 0 n) (max 0 n), cm (a β j * a β (n - j)) (a β k) =
      (if j = -k then (-(k:ℂ)) • a β (n + k) else 0) + (if j = n + k then (-(k:ℂ)) • a β (n + k) else 0) := by
    intro j _
    rw [mul_cm, heis, heis, add_comm]
    congr 1
    · by_cases h : j = -k
      · rw [if_pos (by omega), if_pos h, h, sub_neg_eq_add, smul_mul_assoc, one_mul]; push_cast; rfl
      · rw [if_neg (by omega), if_neg h, zero_mul]
    · by_cases h : j = n + k
      · rw [if_pos (by omega), if_pos h, h, mul_smul_comm, mul_one]; push_cast; module
      · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [Qn, sum_cm, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have : n + k ∈ Finset.Ioo (min 0 n) (max 0 n) ↔ -k ∈ Finset.Ioo (min 0 n) (max 0 n) := by
    simp only [Finset.mem_Ioo]; omega
  simp only [this]
  split_ifs
  · module
  · simp

/-- Virasoro modes with background charge `ℓ` on the Fock space of charge `β` -/
def Lf (ℓ β : ℂ) (n : ℤ) : E :=
  dr (Dn n) + (1/2 : ℂ) • Qn β n +
    (if n = 0 then (β^2/2) • (1:E) else β • a β n) + (-(ℓ * (n + 1))) • a β n

theorem cm_Lf (ℓ β : ℂ) (n k : ℤ) :
    cm (Lf ℓ β n) (a β k) = (-(k:ℂ)) • a β (n + k) +
      (if n + k = 0 then (-(ℓ * n * (n + 1))) • (1:E) else 0) := by
  have h3 : cm (if n = 0 then (β^2/2) • (1:E) else β • a β n) (a β k) =
      if n + k = 0 then (β * n) • (1:E) else 0 := by
    by_cases h : n = 0
    · rw [if_pos h, smul_cm, one_cm, smul_zero, h]; simp
    · rw [if_neg h, smul_cm, heis]; split_ifs <;> simp [smul_smul]
  rw [Lf, add_cm, add_cm, add_cm, h3, smul_cm, smul_cm, cm_Dn, cm_Qn, heis]
  by_cases h : n + k = 0
  · obtain rfl : n = -k := by omega
    rw [if_neg (by simp), if_neg (by simp only [Finset.mem_Ioo]; omega)]
    simp only [neg_add_cancel, if_true, a_zero]
    push_cast; module
  · simp only [if_neg h]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases h5 : 0 < k * (n + k)
      · rw [if_pos h5, if_neg]
        · module
        · simp only [Finset.mem_Ioo]
          rcases pos_and_pos_or_neg_and_neg_of_mul_pos h5 with h6 | h6 <;> omega
      · rw [if_neg h5, if_pos]
        · module
        · simp only [Finset.mem_Ioo]
          rcases lt_or_gt_of_ne hk with h6 | h6
          · have : 0 < n + k := by
              by_contra h7
              exact h5 (mul_pos_of_neg_of_neg h6 (by omega))
            omega
          · have : n + k < 0 := by
              by_contra h7
              exact h5 (mul_pos h6 (by omega))
            omega

lemma eq_const (p : V) (hp : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  · have hex : ∃ i, d i ≠ 0 := by
      by_contra! hh
      exact hd (by ext i; exact hh i)
    obtain ⟨i, hi⟩ := hex
    have he : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
      Finsupp.sub_add_single_one_cancel hi
    have hh := congrArg (fun q : V => q.coeff (d - Finsupp.single i 1)) (hp i)
    rw [coeff_pderiv, he] at hh
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hh
    have hfactor : (((d i - 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d i - 1)
    have hc : p.coeff d = 0 := (mul_eq_zero.mp hh).resolve_right hfactor
    simpa [coeff_C, Ne.symm hd] using hc

/-- the vacuum functional -/
def ev : V →ₗ[ℂ] ℂ := (lcoeff ℂ 0)
lemma ev_apply (p : V) : ev p = p.coeff 0 := rfl

lemma eq_zero_of_cm (β : ℂ) (T : E) (h : ∀ k, cm T (a β k) = 0) (h1 : ev (T 1) = 0) : T = 0 := by
  have hc : ∀ k p, T (a β k p) = a β k (T p) := fun k p => by
    have := LinearMap.congr_fun (h k) p
    simpa [cm, sub_eq_zero] using this
  have h0 : T 1 = 0 := by
    rw [eq_const (T 1), ← ev_apply, h1, C_0]
    intro i
    have := hc (i+1) 1
    rw [a_pos] at this
    simp only [LinearMap.smul_apply, dr_apply, Derivation.map_one_eq_zero, map_zero, smul_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero i)
  apply LinearMap.ext; intro p
  induction p using MvPolynomial.induction_on with
  | C z => rw [← mul_one (C z), ← smul_eq_C_mul, map_smul, h0]; simp
  | add p q hp hq => rw [map_add, hp, hq]; simp
  | mul_X p i hp =>
    have := hc (-(i+1)) p
    rw [a_neg, mu_apply, mu_apply, hp] at this
    rw [mul_comm, this]; simp

lemma ev_mul (p q : V) : ev (p * q) = ev p * ev q := by
  simp only [ev_apply, ← constantCoeff_eq, map_mul]
lemma ev_one : ev 1 = 1 := by simp [ev_apply]
lemma ev_X (i : ℕ) : ev (X i) = 0 := by simp [ev_apply]

lemma ev_a_neg (β : ℂ) {n : ℤ} (hn : n < 0) (p : V) : ev (a β n p) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k:ℤ)+1) := ⟨(-n-1).toNat, by omega⟩
  rw [a_neg, mu_apply, ev_mul, ev_X, zero_mul]

lemma a_pos_one (β : ℂ) {n : ℤ} (hn : 0 < n) : a β n 1 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k:ℤ)+1 := ⟨(n-1).toNat, by omega⟩
  rw [a_pos, LinearMap.smul_apply, dr_apply, Derivation.map_one_eq_zero, smul_zero]

lemma ev_Dn {n : ℤ} (hn : n ≤ 0) (p : V) : ev (Dn n p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C z => rw [← mul_one (C z), ← smul_eq_C_mul, der_smul, Derivation.map_one_eq_zero]; simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, ev_mul, ev_mul, ev_X, Dn_X, dg]
    split_ifs
    · rw [map_smul, ev_X]; simp
    · simp

lemma Lf_apply (ℓ β : ℂ) (n : ℤ) (p : V) : Lf ℓ β n p = Dn n p +
    (1/2 : ℂ) • ∑ j ∈ Finset.Ioo (min 0 n) (max 0 n), a β j (a β (n - j) p) +
    (if n = 0 then (β^2/2) • p else β • a β n p) + (-(ℓ * (n + 1))) • a β n p := by
  simp only [Lf, Qn, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, dr_apply,
    Module.End.mul_apply]
  split_ifs <;> rfl

theorem Lf_pos_one (ℓ β : ℂ) {n : ℤ} (hn : 0 < n) : Lf ℓ β n 1 = 0 := by
  rw [Lf_apply, Derivation.map_one_eq_zero, a_pos_one β hn, if_neg hn.ne', Finset.sum_eq_zero]
  · simp
  · intro j hj
    rw [Finset.mem_Ioo] at hj
    rw [a_pos_one β (by omega), map_zero]

theorem Lf_zero_apply (ℓ β : ℂ) (p : V) : Lf ℓ β 0 p = Dn 0 p + (β^2/2 - ℓ*β) • p := by
  rw [Lf_apply, a_zero]
  simp only [min_self, max_self, Finset.Ioo_self, Finset.sum_empty, if_true, LinearMap.smul_apply,
    Module.End.one_apply]
  push_cast; module

theorem Lf_zero_one (ℓ β : ℂ) : Lf ℓ β 0 1 = (β^2/2 - ℓ*β) • (1:V) := by
  rw [Lf_zero_apply, Derivation.map_one_eq_zero, zero_add]

lemma ev_Lf_neg (ℓ β : ℂ) {n : ℤ} (hn : n < 0) (p : V) : ev (Lf ℓ β n p) = 0 := by
  rw [Lf_apply, map_add, map_add, map_add, ev_Dn hn.le, if_neg hn.ne, map_smul, map_smul, map_smul,
    ev_a_neg β hn, map_sum, Finset.sum_eq_zero]
  · simp
  · intro j hj
    rw [Finset.mem_Ioo] at hj
    exact ev_a_neg β (by omega) _

lemma ev_aa (β : ℂ) {m n : ℤ} (hn : n < 0) :
    ev (a β m (a β n 1)) = if m + n = 0 then (m:ℂ) else 0 := by
  have h2 := congrArg ev (LinearMap.congr_fun (heis β m n) 1)
  simp only [cm, LinearMap.sub_apply, Module.End.mul_apply, map_sub, ev_a_neg β hn, sub_zero] at h2
  rw [h2]; split_ifs <;> simp [ev_one]

lemma ev_La (ℓ β : ℂ) {n : ℤ} (hn : n < 0) (m : ℤ) (p : V) : ev (Lf ℓ β m (a β n p)) =
    -(n:ℂ) * ev (a β (m + n) p) + if m + n = 0 then -(ℓ * m * (m + 1)) * ev p else 0 := by
  have h2 := congrArg ev (LinearMap.congr_fun (cm_Lf ℓ β m n) p)
  simp only [cm, LinearMap.sub_apply, Module.End.mul_apply, map_sub, ev_a_neg β hn, sub_zero] at h2
  rw [h2]; split_ifs <;> simp

lemma sum_aux (M : ℂ) (m : ℕ) : ∑ i ∈ Finset.range m, (i:ℂ) * (M - i) =
    M * (m * (m - 1) / 2) - (m - 1) * m * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_aux2 (m : ℕ) : ∑ j ∈ Finset.Ioo (-(m:ℤ)) 0, -(j:ℂ) * (m + j) = ((m:ℂ)^3 - m) / 6 := by
  have h1 : ∑ j ∈ Finset.Ioo (-(m:ℤ)) 0, -(j:ℂ) * (m + j) =
      ∑ i ∈ (Finset.range m).erase 0, (i:ℂ) * (m - i) := by
    refine Finset.sum_nbij' (fun j => (-j).toNat) (fun i => -(i:ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ioo, Finset.mem_erase, Finset.mem_range] at *; omega
    · intro j hj; simp only [Finset.mem_Ioo, Finset.mem_erase, Finset.mem_range] at *; omega
    · intro j hj; simp only [Finset.mem_Ioo] at *; omega
    · intro j hj; simp
    · intro j hj
      rw [Finset.mem_Ioo] at hj
      have : (((-j).toNat : ℕ) : ℂ) = -(j:ℂ) := by
        have : (((-j).toNat : ℕ) : ℤ) = -j := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
      rw [this]; ring
  rw [h1, Finset.sum_erase _ (by simp), sum_aux]; ring

lemma ev_LL_pos (ℓ β : ℂ) {m n : ℤ} (hm : 0 < m) (hn : n < 0) : ev (Lf ℓ β m (Lf ℓ β n 1)) =
    if m + n = 0 then 2 * m * (β^2/2 - ℓ*β) + (1-12*ℓ^2) * ((m:ℂ)^3 - m) / 12 else 0 := by
  have hs : ∀ j ∈ Finset.Ioo (min 0 n) (max 0 n), ev (Lf ℓ β m (a β j (a β (n - j) 1))) =
      if m + n = 0 then -(j:ℂ) * (m + j) else 0 := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    rw [ev_La ℓ β (by omega), ev_a_neg β (show n - j < 0 by omega),
      ev_aa β (show n - j < 0 by omega), show m + j + (n - j) = m + n by ring]
    split_ifs <;> push_cast <;> ring
  have h1 : ev (Lf ℓ β m (a β n 1)) = if m + n = 0 then m * β - ℓ * m * (m + 1) else 0 := by
    rw [ev_La ℓ β hn, ev_one]
    split_ifs with h
    · rw [h, a_zero, LinearMap.smul_apply, Module.End.one_apply, map_smul, ev_one]
      obtain rfl : n = -m := by omega
      push_cast; simp only [smul_eq_mul]; ring
    · rcases lt_or_gt_of_ne h with h | h
      · rw [ev_a_neg β h]; simp
      · rw [a_pos_one β h]; simp
  rw [Lf_apply ℓ β n, Derivation.map_one_eq_zero, zero_add, if_neg hn.ne]
  simp only [map_add, map_smul, map_sum, h1, Finset.sum_congr rfl hs]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain rfl : n = -(k:ℤ) := by omega
    rw [min_eq_right hn.le, max_eq_left hn.le]
    have := sum_aux2 k
    simp only [Int.cast_natCast] at *
    rw [this]; push_cast; simp only [smul_eq_mul]; ring
  · simp

lemma ev_Lf_one (ℓ β : ℂ) (n : ℤ) : ev (Lf ℓ β n 1) = if n = 0 then β^2/2 - ℓ*β else 0 := by
  rcases lt_trichotomy n 0 with h | h | h
  · rw [ev_Lf_neg ℓ β h, if_neg h.ne]
  · subst h; rw [Lf_zero_one, map_smul, ev_one]; simp
  · rw [Lf_pos_one ℓ β h, if_neg h.ne', map_zero]

lemma ev_Lf_zero (ℓ β : ℂ) (p : V) : ev (Lf ℓ β 0 p) = (β^2/2 - ℓ*β) * ev p := by
  rw [Lf_zero_apply, map_add, ev_Dn le_rfl, map_smul, zero_add, smul_eq_mul]

/-- the central term -/
def cen (ℓ : ℂ) (m n : ℤ) : ℂ := if m + n = 0 then (1-12*ℓ^2) * ((m:ℂ)^3 - m) / 12 else 0

lemma ev_comm (ℓ β : ℂ) (m n : ℤ) : ev (cm (Lf ℓ β m) (Lf ℓ β n) 1) =
    ((m:ℂ) - n) * ev (Lf ℓ β (m + n) 1) + cen ℓ m n := by
  simp only [cm, LinearMap.sub_apply, Module.End.mul_apply, map_sub, ev_Lf_one, cen]
  rcases lt_trichotomy m 0 with hm | hm | hm <;> rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [ev_Lf_neg ℓ β hm, ev_Lf_neg ℓ β hn, if_neg (by omega), if_neg (by omega)]; simp
  · subst hn
    rw [ev_Lf_neg ℓ β hm, ev_Lf_zero, ev_Lf_neg ℓ β hm, if_neg (by omega), if_neg (by omega)]; simp
  · rw [ev_Lf_neg ℓ β hm, ev_LL_pos ℓ β hn hm, add_comm n m]
    split_ifs with h
    · obtain rfl : m = -n := by omega
      push_cast; ring
    · simp
  · subst hm
    rw [ev_Lf_neg ℓ β hn, ev_Lf_zero, ev_Lf_neg ℓ β hn, if_neg (by omega), if_neg (by omega)]; simp
  · subst hm; subst hn; simp
  · subst hm
    rw [Lf_zero_one, map_smul, Lf_pos_one ℓ β hn, if_neg (by omega), if_neg (by omega)]; simp
  · rw [ev_Lf_neg ℓ β hn, ev_LL_pos ℓ β hm hn]
    split_ifs with h
    · obtain rfl : n = -m := by omega
      push_cast; ring
    · simp
  · subst hn
    rw [Lf_zero_one, map_smul, Lf_pos_one ℓ β hm, if_neg (by omega), if_neg (by omega)]; simp
  · rw [Lf_pos_one ℓ β hn, Lf_pos_one ℓ β hm, if_neg (by omega), if_neg (by omega)]; simp

theorem virasoro (ℓ β : ℂ) (m n : ℤ) :
    Lf ℓ β m * Lf ℓ β n - Lf ℓ β n * Lf ℓ β m = ((m:ℂ) - n) • Lf ℓ β (m + n) +
      (if m + n = 0 then ((1-12*ℓ^2) * ((m:ℂ)^3 - m) / 12) • (1:E) else 0) := by
  have key : cm (Lf ℓ β m) (Lf ℓ β n) +
      (((n:ℂ) - m) • Lf ℓ β (m + n) + (-cen ℓ m n) • (1:E)) = 0 := by
    apply eq_zero_of_cm β
    · intro k
      have e1 : ∀ (A : E) (P : Prop) [Decidable P] (z : ℂ),
          cm A (if P then z • (1:E) else 0) = 0 := by
        intro A P _ z; split_ifs
        · rw [cm_smul, cm_one, smul_zero]
        · rw [cm_zero]
      rw [add_cm, add_cm, smul_cm, smul_cm, one_cm, smul_zero, add_zero, jacobi, cm_Lf, cm_Lf, cm_Lf,
        cm_add, cm_add, e1, e1, cm_smul, cm_smul, cm_Lf, cm_Lf,
        show m + (n + k) = m + n + k by ring, show n + (m + k) = m + n + k by ring]
      by_cases h : m + n + k = 0
      · simp only [if_pos h]
        obtain rfl : k = -(m + n) := by omega
        push_cast; module
      · simp only [if_neg h]
        push_cast; module
    · rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_add, map_add, map_smul, map_smul, ev_comm, ev_one]
      simp only [smul_eq_mul]; ring
  have h2 := eq_neg_of_add_eq_zero_left key
  change cm _ _ = _
  rw [h2, cen]
  split_ifs <;> module

end

end VirFock

namespace VirCount

open Polynomial Finset

/-- (i) corank at `t0` bounds the order of vanishing of the determinant from below. -/
theorem pow_dvd_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ[X]) (t0 : ℂ) (k : ℕ)
    (h : (A.map (eval t0)).rank + k ≤ Fintype.card n) : (X - C t0) ^ k ∣ A.det := by
  classical
  set A0 : Matrix n n ℂ := A.map (eval t0) with hA0
  set K := LinearMap.ker A0.mulVecLin with hK
  have hKr : k ≤ Module.finrank ℂ K := by
    have := LinearMap.finrank_range_add_finrank_ker A0.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    have h2 : A0.rank = Module.finrank ℂ (LinearMap.range A0.mulVecLin) := rfl
    rw [← hK] at this
    omega
  obtain ⟨W, hW⟩ := K.exists_isCompl
  let b0 := ((Module.finBasis ℂ K).prod (Module.finBasis ℂ W)).map
    (Submodule.prodEquivOfIsCompl K W hW)
  have hc : Fintype.card (Fin (Module.finrank ℂ K) ⊕ Fin (Module.finrank ℂ W)) = Fintype.card n := by
    rw [← Module.finrank_eq_card_basis b0, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq hc
  let b := b0.reindex e
  let P : Matrix n n ℂ := (Pi.basisFun ℂ n).toMatrix b
  have hP : IsUnit P.det := by
    rw [← Module.Basis.det_apply]
    exact (Pi.basisFun ℂ n).isUnit_det b
  let S : Finset n := univ.image fun i : Fin (Module.finrank ℂ K) => e (Sum.inl i)
  have hS : S.card = Module.finrank ℂ K := by
    have := Finset.card_image_of_injective (univ : Finset (Fin (Module.finrank ℂ K)))
      (f := fun i => e (Sum.inl i)) (e.injective.comp Sum.inl_injective)
    simpa [S] using this
  have hcol : ∀ j ∈ S, ∀ i, (X - C t0) ∣ (A * P.map C) i j := by
    intro j hj i
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hj
    rw [dvd_iff_isRoot, IsRoot.def]
    have hb : b (e (Sum.inl a)) = ((Module.finBasis ℂ K a : K) : n → ℂ) := by
      simp [b, b0, Module.Basis.prod_apply]
    have hz : A0.mulVec (b (e (Sum.inl a))) = 0 := by
      rw [hb]; exact (Module.finBasis ℂ K a).2
    have := congrFun hz i
    simpa [Matrix.mul_apply, eval_finsetSum, Matrix.mulVec, dotProduct, P, hA0,
      Module.Basis.toMatrix_apply] using this
  have hdvd : ∀ i j, (if j ∈ S then (X - C t0) else 1) ∣ (A * P.map C) i j := by
    intro i j
    by_cases hj : j ∈ S
    · simpa [hj] using hcol j hj i
    · simp [hj]
  choose B hB using hdvd
  have hdet : (A * P.map C).det = (X - C t0) ^ S.card * (Matrix.of B).det := by
    have : A * P.map C = Matrix.of fun i j => (if j ∈ S then (X - C t0) else 1) * B i j := by
      ext1 i j; exact hB i j
    rw [this]
    refine (Matrix.det_mul_row (fun j => if j ∈ S then (X - C t0) else 1) (Matrix.of B)).trans ?_
    simp [Finset.prod_ite]
  have hPC : (P.map C).det = C P.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have h1 : (X - C t0) ^ k ∣ A.det * C P.det := by
    rw [← hPC, ← Matrix.det_mul, hdet]
    exact (pow_dvd_pow _ (hS ▸ hKr)).mul_right _
  exact ((hP.map C).dvd_mul_right).1 h1

/-- removing `s` copies of `r` -/
def removeEquiv (n r s : ℕ) (hr : 0 < r) (h : r * s ≤ n) :
    {l : n.Partition // s ≤ l.parts.count r} ≃ (n - r * s).Partition where
  toFun l := ⟨l.1.parts - Multiset.replicate s r,
    fun hi => l.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi), by
      have h1 : Multiset.replicate s r ≤ l.1.parts := Multiset.le_count_iff_replicate_le.1 l.2
      have h2 := congrArg Multiset.sum (Multiset.sub_add_cancel h1)
      rw [Multiset.sum_add, l.1.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm] at h2
      omega⟩
  invFun m := ⟨⟨m.parts + Multiset.replicate s r, by
      intro i hi
      rcases Multiset.mem_add.1 hi with hi | hi
      · exact m.parts_pos hi
      · rw [Multiset.eq_of_mem_replicate hi]; exact hr, by
      rw [Multiset.sum_add, m.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm s r]
      omega⟩, by simp⟩
  left_inv l := by
    apply Subtype.ext; apply Nat.Partition.ext
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.1 l.2)
  right_inv m := by
    apply Nat.Partition.ext
    exact Multiset.add_sub_cancel_right

theorem mul_count_le {n : ℕ} (l : n.Partition) (r : ℕ) : r * l.parts.count r ≤ n := by
  have h1 : Multiset.replicate (l.parts.count r) r ≤ l.parts :=
    Multiset.le_count_iff_replicate_le.1 le_rfl
  have h2 := congrArg Multiset.sum (Multiset.sub_add_cancel h1)
  rw [Multiset.sum_add, l.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm] at h2
  omega

/-- (ii) the degree of the Kac determinant -/
theorem sum_card_parts (n : ℕ) :
    ∑ l : n.Partition, l.parts.card =
      ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n,
        if r * s ≤ n then Fintype.card (n - r * s).Partition else 0 := by
  have h1 : ∀ l : n.Partition, l.parts.card =
      ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, if s ≤ l.parts.count r then 1 else 0 := by
    intro l
    have hs : ∀ r ∈ Icc 1 n, (∑ s ∈ Icc 1 n, if s ≤ l.parts.count r then 1 else 0)
        = l.parts.count r := by
      intro r hr
      have hle : l.parts.count r ≤ n :=
        (Nat.le_mul_of_pos_left _ (mem_Icc.1 hr).1).trans (mul_count_le l r)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have : (Icc 1 n).filter (fun s => s ≤ l.parts.count r) = Icc 1 (l.parts.count r) := by
        ext s; simp only [mem_filter, mem_Icc]; omega
      rw [this, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hs]
    refine (Multiset.sum_count_eq_card fun a ha => ?_).symm
    exact mem_Icc.2 ⟨l.parts_pos ha, l.parts_sum ▸ Multiset.le_sum_of_mem ha⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  split_ifs with h
  · rw [← Fintype.card_congr (removeEquiv n r s (mem_Icc.1 hr).1 h), Fintype.card_subtype]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hl
    exact h ((Nat.mul_le_mul_left r hl).trans (mul_count_le l r))

/-! ### (iii) the T7 set identities. `N` is the integer weight label, `k = p/q`,
`ε = 1` for `k > 0`, `ε = -1` for `k < 0`. -/

def Same (T A B : ℤ) : Prop := 2 * T ∣ A - B ∨ 2 * T ∣ A + B

def Opp (p q N M : ℤ) : Prop :=
  (2 * p ∣ M - N ∧ 2 * q ∣ M + N) ∨ (2 * p ∣ M + N ∧ 2 * q ∣ M - N)

/-- labels of the reflection submodules of the Verma module with label `N` -/
def R (p q ε N : ℤ) : Set ℤ := {M | 0 ≤ M ∧ ε * N < ε * M ∧ Opp p q N M}

theorem Same.symm {T A B : ℤ} (h : Same T A B) : Same T B A := by
  rcases h with h | h
  · left; have := (dvd_neg (a := 2 * T)).2 h; simpa using this
  · right; rwa [add_comm]

theorem Same.trans {T A B D : ℤ} (h : Same T A B) (h' : Same T B D) : Same T A D := by
  rcases h with h | h <;> rcases h' with h' | h'
  · left; have := dvd_add h h'; rwa [show A - B + (B - D) = A - D by ring] at this
  · right; have := dvd_add h h'; rwa [show A - B + (B + D) = A + D by ring] at this
  · right; have := dvd_sub h h'; rwa [show A + B - (B - D) = A + D by ring] at this
  · left; have := dvd_sub h h'; rwa [show A + B - (B + D) = A - D by ring] at this

theorem same_refl' (T A j : ℤ) : Same T A (2 * j * T - A) := by
  right; exact ⟨j, by ring⟩

theorem same_neg (T A : ℤ) : Same T A (-A) := by right; simp

theorem Same.block {T A B j : ℤ} (hT : 0 < T) (h : Same T A B) (h1 : j * T ≤ A)
    (h2 : A ≤ (j + 1) * T) (h3 : j * T ≤ B) (h4 : B ≤ (j + 1) * T) : A = B := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · have a1 : k < 1 := by by_contra hh; nlinarith
    have a2 : -1 < k := by by_contra hh; nlinarith
    have : k = 0 := by omega
    subst this; linarith
  · have a1 : k < j + 2 := by by_contra hh; nlinarith
    have a2 : j - 1 < k := by by_contra hh; nlinarith
    have : k = j ∨ k = j + 1 := by omega
    rcases this with rfl | rfl <;> nlinarith

theorem exists_block {T : ℤ} (hT : 0 < T) (N j : ℤ) :
    ∃ c, Same T N c ∧ j * T ≤ c ∧ c ≤ (j + 1) * T := by
  have h1 := Int.emod_nonneg N hT.ne'
  have h2 := Int.emod_lt_of_pos N hT
  have h3 := Int.mul_ediv_add_emod N T
  set k := N / T
  rcases Int.even_or_odd' (j - k) with ⟨a, ha | ha⟩
  · have hj : j = k + 2 * a := by omega
    refine ⟨N + 2 * a * T, Or.inl ⟨-a, by ring⟩, ?_, ?_⟩ <;> rw [hj] <;> nlinarith
  · have hj : j = k + 2 * a + 1 := by omega
    refine ⟨2 * (k + a + 1) * T - N, same_refl' _ _ _, ?_, ?_⟩ <;> rw [hj] <;> nlinarith

theorem core_a {T N x y M : ℤ} (hT : 0 < T) (hx : ¬ T ∣ x) (hNM : Same T N M) (hNx : N < x)
    (h1 : ∀ d, Same T x d → ¬ (N < d ∧ d < x)) (h2 : ∀ d, Same T x d → ¬ (x < d ∧ d < y)) :
    ¬ (x < M ∧ M < y) := by
  rintro ⟨hxM, hMy⟩
  have e1 := Int.emod_nonneg x hT.ne'
  have e2 := Int.emod_lt_of_pos x hT
  have e3 := Int.mul_ediv_add_emod x T
  have e4 : x % T ≠ 0 := fun h => hx (Int.dvd_of_emod_eq_zero h)
  have e5 : 0 < x % T := by omega
  set j := x / T
  have a1 : j * T < x := by linarith [mul_comm T j]
  have a2 : x < (j + 1) * T := by linarith [mul_comm T j, add_mul j 1 T]
  have hu : y ≤ 2 * (j + 1) * T - x := by
    have := h2 _ (same_refl' T x (j + 1))
    by_contra hh; exact this ⟨by linarith, by linarith⟩
  obtain ⟨M', hM', b1, b2⟩ : ∃ M', Same T N M' ∧ x < M' ∧ M' ≤ (j + 1) * T := by
    rcases le_total M ((j + 1) * T) with h | h
    · exact ⟨M, hNM, hxM, h⟩
    · exact ⟨_, hNM.trans (same_refl' T M (j + 1)), by linarith, by linarith⟩
  rcases le_or_gt (j * T) N with h | h
  · have := hM'.block hT h (by linarith) (by linarith) b2
    linarith
  · have hd := h1 _ (same_refl' T x j)
    have hd' : 2 * j * T - x ≤ N := by
      by_contra hh; exact hd ⟨by linarith, by linarith⟩
    have := (hM'.trans (same_refl' T M' j)).block (j := j - 1) hT (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith

theorem core_b {T x y M : ℤ} (hT : 0 < T) (N : ℤ) (hxy : Same T x y) (hyM : Same T y M)
    (h1 : x < y) (h2 : y < M) : ∃ c, Same T N c ∧ x < c ∧ c < M := by
  have e1 := Int.emod_nonneg y hT.ne'
  have e2 := Int.emod_lt_of_pos y hT
  have e3 := Int.mul_ediv_add_emod y T
  set j := y / T
  have a1 : j * T ≤ y := by linarith [mul_comm T j]
  have a2 : y ≤ (j + 1) * T := by linarith [mul_comm T j, add_mul j 1 T]
  obtain ⟨c, hc, c1, c2⟩ := exists_block hT N j
  refine ⟨c, hc, ?_, ?_⟩
  · by_contra hh
    exact h1.ne (hxy.block hT (by linarith) (by linarith) a1 a2)
  · by_contra hh
    exact h2.ne (hyM.block hT a1 a2 (by linarith) (by linarith))

section opp
variable {p q N x y M : ℤ}

theorem two_mul_dvd (hc : IsCoprime p q) {a : ℤ} (h1 : 2 * p ∣ a) (h2 : 2 * q ∣ a) :
    2 * (p * q) ∣ a := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have h : q ∣ p * u := ⟨v, by linarith⟩
  obtain ⟨w, rfl⟩ := hc.symm.dvd_of_dvd_mul_left h
  exact ⟨w, by ring⟩

theorem Opp.symm (h : Opp p q N x) : Opp p q x N := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [← dvd_neg, neg_sub]; exact h1, by rwa [add_comm]⟩
  · exact Or.inr ⟨by rwa [add_comm], by rw [← dvd_neg, neg_sub]; exact h2⟩

theorem Opp.opp (hc : IsCoprime p q) (h : Opp p q N x) (h' : Opp p q N y) : Same (p * q) x y := by
  have e1 : x - N - (y - N) = x - y := by ring
  have e2 : x + N - (y + N) = x - y := by ring
  have e3 : x - N + (y + N) = x + y := by ring
  have e4 : x + N + (y - N) = x + y := by ring
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl (two_mul_dvd hc (e1 ▸ dvd_sub h1 h3) (e2 ▸ dvd_sub h2 h4))
  · exact Or.inr (two_mul_dvd hc (e3 ▸ dvd_add h1 h3) (e4 ▸ dvd_add h2 h4))
  · exact Or.inr (two_mul_dvd hc (e4 ▸ dvd_add h1 h3) (e3 ▸ dvd_add h2 h4))
  · exact Or.inl (two_mul_dvd hc (e2 ▸ dvd_sub h1 h3) (e1 ▸ dvd_sub h2 h4))

theorem Opp.same (h : Opp p q N x) (h' : Same (p * q) x y) : Opp p q N y := by
  have d1 : 2 * p ∣ 2 * (p * q) := ⟨q, by ring⟩
  have d2 : 2 * q ∣ 2 * (p * q) := ⟨p, by ring⟩
  have e1 : x - N - (x - y) = y - N := by ring
  have e2 : x + N - (x - y) = y + N := by ring
  have e3 : x + y - (x - N) = y + N := by ring
  have e4 : x + y - (x + N) = y - N := by ring
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with h | h
  · exact Or.inl ⟨e1 ▸ dvd_sub h1 (d1.trans h), e2 ▸ dvd_sub h2 (d2.trans h)⟩
  · exact Or.inr ⟨e3 ▸ dvd_sub (d1.trans h) h1, e4 ▸ dvd_sub (d2.trans h) h2⟩
  · exact Or.inr ⟨e2 ▸ dvd_sub h1 (d1.trans h), e1 ▸ dvd_sub h2 (d2.trans h)⟩
  · exact Or.inl ⟨e4 ▸ dvd_sub (d1.trans h) h1, e3 ▸ dvd_sub (d2.trans h) h2⟩

/-- the two classes are disjoint in the braid case -/
theorem Opp.not_same (hp : ¬ p ∣ N) (hq : ¬ q ∣ N) (h : Opp p q N x) : ¬ Same (p * q) N x := by
  intro h'
  have h3 := h.same h'.symm
  rcases h3 with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact hq ((mul_dvd_mul_iff_left (two_ne_zero (α := ℤ))).1 (by rwa [two_mul N]))
  · exact hp ((mul_dvd_mul_iff_left (two_ne_zero (α := ℤ))).1 (by rwa [two_mul N]))

theorem Opp.not_dvd (hp : ¬ p ∣ N) (h : Opp p q N x) : ¬ p * q ∣ x := by
  intro hx
  have hx : p ∣ x := (dvd_mul_right p q).trans hx
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hp ((dvd_sub_right hx).1 ((dvd_mul_left p 2).trans h1))
  · exact hp ((dvd_add_right hx).1 ((dvd_mul_left p 2).trans h1))

end opp

theorem same_eps {T ε A B : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Same (ε * T) (ε * A) (ε * B) ↔ Same T A B := by
  rcases hε with rfl | rfl
  · simp
  · unfold Same
    rw [show (2 : ℤ) * (-1 * T) = -(2 * T) by ring, neg_dvd, neg_dvd,
      show -1 * A - -1 * B = -(A - B) by ring, show -1 * A + -1 * B = -(A + B) by ring,
      dvd_neg, dvd_neg]

section steps
variable {p q ε N x y z : ℤ} (hε : ε = 1 ∨ ε = -1) (hT : 0 < ε * (p * q)) (hc : IsCoprime p q)
  (hp : ¬ p ∣ N) (hq : ¬ q ∣ N) (hN : 0 ≤ N)
include hε hT hp hN

theorem key_a (hx : x ∈ R p q ε N) (hxf : ∀ d ∈ R p q ε N, ε * x ≤ ε * d)
    (h2 : ∀ d, Opp p q N d → ¬ (ε * x < ε * d ∧ ε * d < ε * y)) {M : ℤ}
    (hM : Same (p * q) N M) : ¬ (ε * x < ε * M ∧ ε * M < ε * y) := by
  have back : ∀ d, ε * (ε * d) = d := fun d => by rcases hε with rfl | rfl <;> ring
  have conv : ∀ d, Same (ε * (p * q)) (ε * x) d → Opp p q N (ε * d) := fun d hd =>
    hx.2.2.same ((same_eps hε).1 (by rwa [back]))
  refine core_a hT ?_ ((same_eps hε).2 hM) hx.2.1 ?_ ?_
  · intro h
    refine hx.2.2.not_dvd hp ?_
    rcases hε with rfl | rfl <;> simpa using h
  · rintro d hd ⟨h1, h3⟩
    have hx0 := hx.1
    have := hxf (ε * d) ⟨by rcases hε with rfl | rfl <;> omega, by rwa [back], conv d hd⟩
    rw [back] at this; omega
  · intro d hd
    have := h2 _ (conv d hd)
    rwa [back] at this

include hq hc

/-- first two reflections have the same reflections -/
theorem R_first_two (hx : x ∈ R p q ε N) (hy : y ∈ R p q ε N) (hxy : ε * x < ε * y)
    (hf : ∀ d ∈ R p q ε N, d = x ∨ ε * y ≤ ε * d) : R p q ε x = R p q ε y := by
  have hxf : ∀ d ∈ R p q ε N, ε * x ≤ ε * d := fun d hd => by
    rcases hf d hd with rfl | h <;> omega
  have hx0 := hx.1
  have hy0 := hy.1
  have h2 : ∀ d, Opp p q N d → ¬ (ε * x < ε * d ∧ ε * d < ε * y) := by
    rintro d hd ⟨h1, h3⟩
    have hd0 : 0 ≤ d := by rcases hε with rfl | rfl <;> omega
    rcases hf d ⟨hd0, hx.2.1.trans h1, hd⟩ with rfl | h <;> omega
  ext M
  constructor
  · rintro ⟨h0, h1, h3⟩
    have hs : Same (p * q) N M := hx.2.2.symm.opp hc h3
    have := key_a (y := y) hε hT hp hN hx hxf h2 hs
    have hne : M ≠ y := by rintro rfl; exact hy.2.2.not_same hp hq hs
    have hne' : ε * M ≠ ε * y := by rcases hε with rfl | rfl <;> omega
    exact ⟨h0, by omega, hy.2.2.symm.same hs⟩
  · rintro ⟨h0, h1, h3⟩
    exact ⟨h0, by omega, hx.2.2.symm.same (hy.2.2.symm.opp hc h3)⟩

/-- beyond the first two elements of `R N` there is an element of `R y` before the next one -/
theorem exists_between (hx : x ∈ R p q ε N) (hy : y ∈ R p q ε N) (hxy : ε * x < ε * y)
    (hf : ∀ d ∈ R p q ε N, d = x ∨ ε * y ≤ ε * d) (hM : x ≠ M) (hM' : y ≠ M)
    (h : M ∈ R p q ε N) : ε * y < ε * M ∧ ∃ c ∈ R p q ε y, ε * c < ε * M := by
  have h3 : ε * y < ε * M := by
    have := (hf M h).resolve_left hM.symm
    rcases hε with rfl | rfl <;> omega
  refine ⟨h3, ?_⟩
  obtain ⟨c, hc1, hc2, hc3⟩ := core_b hT (ε * N) ((same_eps hε).2 (hx.2.2.opp hc hy.2.2))
    ((same_eps hε).2 (hy.2.2.opp hc h.2.2)) hxy h3
  have back : ε * (ε * c) = c := by rcases hε with rfl | rfl <;> ring
  have hx0 := hx.1
  have hM0 := h.1
  refine ⟨ε * c, ?_, by rwa [back]⟩
  rw [← R_first_two hε hT hc hp hq hN hx hy hxy hf]
  exact ⟨by rcases hε with rfl | rfl <;> omega, by rwa [back],
    hx.2.2.symm.same ((same_eps hε).1 (by rwa [back]))⟩

/-- `R(N) = {x, y} ∪ R(z)`, `z` the first element of `R(y)` -/
theorem R_step (hx : x ∈ R p q ε N) (hy : y ∈ R p q ε N) (hxy : ε * x < ε * y)
    (hf : ∀ d ∈ R p q ε N, d = x ∨ ε * y ≤ ε * d) (hz : z ∈ R p q ε y)
    (hzf : ∀ d ∈ R p q ε y, ε * z ≤ ε * d) : R p q ε N = {x, y} ∪ R p q ε z := by
  have hNz : Same (p * q) N z := hy.2.2.symm.opp hc hz.2.2
  ext M
  constructor
  · intro hM
    by_cases h1 : x = M
    · simp [h1]
    by_cases h2 : y = M
    · simp [h2]
    obtain ⟨-, c, hcR, hcM⟩ := exists_between hε hT hc hp hq hN hx hy hxy hf h1 h2 hM
    have := hzf c hcR
    exact Or.inr ⟨hM.1, by omega, (hM.2.2.symm.same hNz).symm⟩
  · rintro ((rfl | rfl) | hM)
    · exact hx
    · exact hy
    · have h1 := hM.2.1
      have h2 := hz.2.1
      have h3 := hy.2.1
      exact ⟨hM.1, by omega, (hM.2.2.symm.same hNz.symm).symm⟩

/-- the ends, only for `k < 0` -/
theorem R_end_two (hx : x ∈ R p q ε N) (hy : y ∈ R p q ε N) (hxy : ε * x < ε * y)
    (hf : ∀ d ∈ R p q ε N, d = x ∨ ε * y ≤ ε * d) (hz : R p q ε y = ∅) :
    R p q ε N = {x, y} := by
  ext M
  constructor
  · intro hM
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    obtain ⟨-, c, hcR, -⟩ :=
      exists_between hε hT hc hp hq hN hx hy hxy hf (Ne.symm h.1) (Ne.symm h.2) hM
    rw [hz] at hcR; exact hcR
  · rintro (rfl | rfl)
    · exact hx
    · exact hy

theorem R_end_one (hx : R p q ε N = {x}) : R p q ε x = ∅ := by
  have hx' : x ∈ R p q ε N := by rw [hx]; rfl
  have hx0 := hx'.1
  have hx1 := hx'.2.1
  rcases hε with rfl | rfl
  · -- for `k > 0` the set `R N` is infinite
    exfalso
    have hmem : x + 2 * (p * q) ∈ R p q 1 N :=
      ⟨by omega, by omega, hx'.2.2.same (Or.inl ⟨-1, by ring⟩)⟩
    rw [hx] at hmem
    have : x + 2 * (p * q) = x := hmem
    omega
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro M ⟨h0, h1, h3⟩
    have hs : Same (p * q) N M := hx'.2.2.symm.opp hc h3
    refine key_a (y := -x) (Or.inr rfl) hT hp hN hx' (fun d hd => ?_) ?_ hs ⟨h1, by omega⟩
    · rw [hx] at hd; rw [show d = x from hd]
    · rintro d hd ⟨h4, h5⟩
      have h6 : |d| ∈ R p q (-1) N := by
        refine ⟨abs_nonneg d, ?_, ?_⟩
        · rcases abs_cases d with h | h <;> omega
        · rcases abs_choice d with h | h <;> rw [h]
          · exact hd
          · exact hd.same (same_neg _ _)
      rw [hx] at h6
      have h7 : |d| = x := h6
      rcases abs_cases d with h | h <;> omega

end steps

/-- `R` in terms of the pairs `(r, s)`; the level of the sub is `r * s = (M^2 - N^2) / (4 p q)` -/
theorem mem_R_iff {p q ε N M : ℤ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q) (hp : 0 < ε * p)
    (hN : 0 ≤ N) (hM : 0 ≤ M) : M ∈ R p q ε N ↔
      ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ (q * r - p * s) ^ 2 = N ^ 2 ∧ (q * r + p * s) ^ 2 = M ^ 2 := by
  constructor
  · rintro ⟨-, h1, h2⟩
    rcases hε with rfl | rfl
    · rcases h2 with ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ | ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
      · refine ⟨r, s, by nlinarith, by nlinarith, ?_, ?_⟩
        · rw [show q * r - p * s = N by linarith]
        · rw [show q * r + p * s = M by linarith]
      · refine ⟨r, s, by nlinarith, by nlinarith, ?_, ?_⟩
        · rw [show q * r - p * s = -N by linarith]; ring
        · rw [show q * r + p * s = M by linarith]
    · rcases h2 with ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ | ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
      · refine ⟨r, s, by nlinarith, by nlinarith, ?_, ?_⟩
        · rw [show q * r - p * s = N by linarith]
        · rw [show q * r + p * s = M by linarith]
      · refine ⟨-r, -s, by nlinarith, by nlinarith, ?_, ?_⟩
        · rw [show q * -r - p * -s = N by linarith]
        · rw [show q * -r + p * -s = -M by linarith]; ring
  · rintro ⟨r, s, hr, hs, h1, h2⟩
    have hqr : 0 < q * r := mul_pos hq hr
    have hps : 0 < ε * (p * s) := by rw [← mul_assoc]; exact mul_pos hp hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h1 | h1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h2 | h2
    · exact ⟨hM, by rcases hε with rfl | rfl <;> omega,
        Or.inl ⟨⟨s, by linarith⟩, ⟨r, by linarith⟩⟩⟩
    · exact ⟨hM, by rcases hε with rfl | rfl <;> omega,
        Or.inr ⟨⟨-s, by linarith⟩, ⟨-r, by linarith⟩⟩⟩
    · exact ⟨hM, by rcases hε with rfl | rfl <;> omega,
        Or.inr ⟨⟨s, by linarith⟩, ⟨r, by linarith⟩⟩⟩
    · exact ⟨hM, by rcases hε with rfl | rfl <;> omega,
        Or.inl ⟨⟨-s, by linarith⟩, ⟨-r, by linarith⟩⟩⟩

/-- in the chain case the two classes coincide -/
theorem opp_iff_same {p q N M : ℤ} (hc : IsCoprime p q) (h : p ∣ N ∨ q ∣ N) :
    Opp p q N M ↔ Same (p * q) N M := by
  have key : Opp p q N N := by
    rcases h with h | h
    · exact Or.inr ⟨by rw [← two_mul]; exact mul_dvd_mul_left 2 h, by simp⟩
    · exact Or.inl ⟨by simp, by rw [← two_mul]; exact mul_dvd_mul_left 2 h⟩
  exact ⟨fun h' => key.opp hc h', fun h' => key.same h'⟩

/-- chain case: `R(N) = {x} ∪ R(x)`, `x` the first element of `R(N)` -/
theorem R_chain {p q ε N x : ℤ} (hε : ε = 1 ∨ ε = -1) (hc : IsCoprime p q) (h : p ∣ N ∨ q ∣ N)
    (hx : x ∈ R p q ε N) (hxf : ∀ d ∈ R p q ε N, ε * x ≤ ε * d) :
    R p q ε N = {x} ∪ R p q ε x := by
  ext M
  constructor
  · intro hM
    by_cases h1 : M = x
    · simp [h1]
    have := hxf M hM
    exact Or.inr ⟨hM.1, by rcases hε with rfl | rfl <;> omega,
      hx.2.2.symm.same ((opp_iff_same hc h).1 hM.2.2)⟩
  · rintro (rfl | hM)
    · exact hx
    · exact ⟨hM.1, hx.2.1.trans hM.2.1, (opp_iff_same hc h).2 (hx.2.2.symm.opp hc hM.2.2)⟩

/-- unless `p` and `q` both divide `N`, a level of `R(N)` comes from one pair `(r, s)` only -/
theorem pair_unique {p q N r s r' s' : ℤ} (hc : IsCoprime p q) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (h : ¬ (p ∣ N ∧ q ∣ N)) (hr : 0 < r) (hr' : 0 < r')
    (h1 : (q * r - p * s) ^ 2 = N ^ 2) (h2 : (q * r' - p * s') ^ 2 = N ^ 2)
    (h3 : r * s = r' * s') : r = r' ∧ s = s' := by
  have h4 : (q * r + p * s) ^ 2 = (q * r' + p * s') ^ 2 := by
    linear_combination h1 - h2 + 4 * p * q * h3
  have bad : ∀ e : ℤ, e = 1 ∨ e = -1 → q * r = e * (p * s') → p * s = e * (q * r') → False := by
    intro e he g1 g2
    have d1 : p ∣ r := hc.dvd_of_dvd_mul_left (g1 ▸ (dvd_mul_right p s').mul_left e)
    have d2 : q ∣ s := hc.symm.dvd_of_dvd_mul_left (g2 ▸ (dvd_mul_right q r').mul_left e)
    have a1 : p ∣ q * r - p * s := dvd_sub (d1.mul_left q) (dvd_mul_right p s)
    have a2 : q ∣ q * r - p * s := dvd_sub (dvd_mul_right q r) (d2.mul_left p)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with g | g <;> rw [g] at a1 a2
    · exact h ⟨a1, a2⟩
    · exact h ⟨(dvd_neg).1 a1, (dvd_neg).1 a2⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with g | g <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h2.symm) with g' | g'
  · exact ⟨mul_left_cancel₀ hq0 (by linarith), mul_left_cancel₀ hp0 (by linarith)⟩
  · exact (bad 1 (Or.inl rfl) (by linarith) (by linarith)).elim
  · exact (bad (-1) (Or.inr rfl) (by linarith) (by linarith)).elim
  · have : r = -r' := mul_left_cancel₀ hq0 (by linarith)
    omega

end VirCount

namespace VirFock

open MvPolynomial

noncomputable section

section Recip

variable {σ : Type} {K : Type} [CommRing K]

/-- `P(1/z) z^D = ε P(z)` with exponents `≤ D`, as explicit data -/
def SR (P : MvPolynomial σ K) (D : σ →₀ ℕ) (ε : K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → K) (a b : ι → σ →₀ ℕ), (∀ i, b i + a i = D) ∧
    P = ∑ i, monomial (a i) (c i) ∧ P = C ε * ∑ i, monomial (b i) (c i)

theorem SR.mul {P Q : MvPolynomial σ K} {D D' : σ →₀ ℕ} {ε ε' : K} (h : SR P D ε)
    (h' : SR Q D' ε') : SR (P * Q) (D + D') (ε * ε') := by
  obtain ⟨ι, _, c, a, b, hab, h1, h2⟩ := h
  obtain ⟨κ, _, c', a', b', hab', h1', h2'⟩ := h'
  refine ⟨ι × κ, inferInstance, fun x => c x.1 * c' x.2, fun x => a x.1 + a' x.2,
    fun x => b x.1 + b' x.2, fun x => ?_, ?_, ?_⟩
  · rw [← hab x.1, ← hab' x.2]; exact add_add_add_comm _ _ _ _
  · rw [h1, h1', Fintype.sum_mul_sum, Fintype.sum_prod_type]
    simp only [monomial_mul]
  · rw [h2, h2', Fintype.sum_prod_type]
    simp only [← monomial_mul]
    rw [← Fintype.sum_mul_sum, C_mul]
    ring

theorem SR.one : SR (1 : MvPolynomial σ K) 0 1 :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩

theorem SR.sub (i j : σ) : SR (X i - X j : MvPolynomial σ K)
    (Finsupp.single i 1 + Finsupp.single j 1) (-1) := by
  refine ⟨Bool, inferInstance, fun x => if x then 1 else -1,
    fun x => if x then Finsupp.single i 1 else Finsupp.single j 1,
    fun x => if x then Finsupp.single j 1 else Finsupp.single i 1, ?_, ?_, ?_⟩
  · intro x; cases x
    · simp
    · simp [add_comm]
  · simp [X, sub_eq_add_neg]
  · simp [X, sub_eq_add_neg, add_comm]

theorem SR.prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (D : ι → σ →₀ ℕ)
    (h : ∀ i, ∃ ε, SR (f i) (D i) ε) : ∃ ε, SR (∏ i ∈ s, f i) (∑ i ∈ s, D i) ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simpa using SR.one⟩
  | insert i s hi ih =>
    obtain ⟨ε, h1⟩ := ih
    obtain ⟨ε', h2⟩ := h i
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨_, h2.mul h1⟩

theorem SR.coeff_sq {P : MvPolynomial σ K} {D : σ →₀ ℕ} {ε : K} (h : SR P D ε) :
    coeff D (P * P) = ε * ∑ m ∈ P.support, coeff m P * coeff m P := by
  classical
  obtain ⟨ι, _, c, a, b, hab, h1, h2⟩ := h
  have e1 : coeff D (P * P) = ε * ∑ i, c i * coeff (a i) P := by
    have e0 : coeff D (P * P) = coeff D ((C ε * ∑ i, monomial (b i) (c i)) * P) := by rw [← h2]
    rw [e0, mul_assoc, coeff_C_mul, Finset.sum_mul, coeff_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hab i, coeff_monomial_mul]
  rw [e1]
  congr 1
  have e2 : ∀ m, coeff m P = ∑ i, if a i = m then c i else 0 := by
    intro m
    conv_lhs => rw [h1, coeff_sum]
    simp only [coeff_monomial]
  have e3 : ∀ m ∈ P.support, coeff m P * coeff m P =
      ∑ i, if a i = m then c i * coeff m P else 0 := by
    intro m _
    have e0 : coeff m P * coeff m P = (∑ i, if a i = m then c i else 0) * coeff m P := by
      rw [← e2 m]
    rw [e0, Finset.sum_mul]
    simp only [ite_mul, zero_mul]
  rw [Finset.sum_congr rfl e3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, mul_zero]

end Recip

theorem tri_sum {A : Type} [AddCommMonoid A] {r : ℕ} (f : Fin r → Fin r → A) :
    (∑ i, ∑ j, if i < j then f i j + f j i else 0) + ∑ i, f i i = ∑ i, ∑ j, f i j := by
  have h1 : (∑ i, ∑ j, if i < j then f j i else 0) = ∑ i, ∑ j, if j < i then f i j else 0 :=
    Finset.sum_comm
  have h2 : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) +
      (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · subst h; simp
    · simp [h, h.not_gt, h.ne']
  have h3 : ∀ i j, (if i < j then f i j + f j i else 0) =
      (if i < j then f i j else 0) + (if i < j then f j i else 0) := by
    intro i j; split_ifs <;> simp
  have h4 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i < j then f i j else 0) +
      (if j < i then f i j else 0) + (if i = j then f i j else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j
  rw [h4]
  simp only [h3, Finset.sum_add_distrib, h1]
  simp

/-- the Vandermonde product -/
def Vd (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (Fin r) K :=
  ∏ i, ∏ j, if i < j then X i - X j else 1

def D0 (r : ℕ) : Fin r →₀ ℕ :=
  ∑ i, ∑ j, if i < j then Finsupp.single i 1 + Finsupp.single j 1 else 0

def D1 (r : ℕ) : Fin r →₀ ℕ := ∑ i, Finsupp.single i 1

theorem D1_apply (r : ℕ) (l : Fin r) : D1 r l = 1 := by
  simp [D1, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem D0_apply (r : ℕ) (l : Fin r) : D0 r l + 1 = r := by
  have h := congrArg (fun F => F l) (tri_sum (r := r) (fun i _ => (Finsupp.single i 1 : Fin r →₀ ℕ)))
  simp only [Finsupp.add_apply] at h
  have h1 : (∑ i : Fin r, (Finsupp.single i 1 : Fin r →₀ ℕ)) l = 1 := D1_apply r l
  rw [h1] at h
  refine h.trans ?_
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem Vd_SR (K : Type) [CommRing K] (r : ℕ) : ∃ ε, SR (Vd K r) (D0 r) ε := by
  refine SR.prod _ _ _ fun i => SR.prod _ _ _ fun j => ?_
  split_ifs
  · exact ⟨_, SR.sub i j⟩
  · exact ⟨_, SR.one⟩

theorem Vd_ne (r : ℕ) : Vd ℤ r ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ?_
  split_ifs with h
  · exact sub_ne_zero.2 fun e => h.ne (X_injective e)
  · exact one_ne_zero

/-- the constant term `CT(∏ z_i^{-k(r-1)} Δ^{2k})` does not vanish -/
theorem CT_ne (k r : ℕ) : coeff (k • D0 r) (Vd ℂ r ^ (2 * k)) ≠ 0 := by
  have hmap : Vd ℂ r = map (Int.castRingHom ℂ) (Vd ℤ r) := by
    simp only [Vd, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hmap, ← map_pow, coeff_map]
  have h1 : ∃ ε, SR (Vd ℤ r ^ k) (k • D0 r) ε := by
    have := SR.prod (Finset.range k) (fun _ => Vd ℤ r) (fun _ => D0 r) (fun _ => Vd_SR ℤ r)
    simpa using this
  obtain ⟨ε, h1⟩ := h1
  have hP : Vd ℤ r ^ k ≠ 0 := pow_ne_zero _ (Vd_ne r)
  have h2 := h1.coeff_sq
  have hε : ε ≠ 0 := by
    rintro rfl
    obtain ⟨ι, _, c, a, b, _, _, h3⟩ := h1
    rw [C_0, zero_mul] at h3
    exact hP h3
  have h3 : 0 < ∑ m ∈ (Vd ℤ r ^ k).support, coeff m (Vd ℤ r ^ k) * coeff m (Vd ℤ r ^ k) :=
    Finset.sum_pos (fun m hm => mul_self_pos.2 (mem_support_iff.1 hm))
      (support_nonempty.2 hP)
  rw [two_mul, pow_add, h2]
  exact (map_ne_zero_iff _ (RingHom.injective_int (Int.castRingHom ℂ))).2 (mul_ne_zero hε h3.ne')

section Der

variable {r : ℕ}


/-- `∑ z_i^{N+1} ∂_i` -/
def DD (r N : ℕ) : Derivation ℂ (MvPolynomial (Fin r) ℂ) (MvPolynomial (Fin r) ℂ) :=
  ∑ i, (X i ^ (N + 1) : MvPolynomial (Fin r) ℂ) • pderiv i

/-- power sums -/
def PS (r N : ℕ) : MvPolynomial (Fin r) ℂ := ∑ i, X i ^ N

theorem DD_apply (N : ℕ) (F : MvPolynomial (Fin r) ℂ) : DD r N F = ∑ i, X i ^ (N + 1) * pderiv i F := by
  simp only [DD, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem DD_X (N : ℕ) (j : Fin r) : DD r N (X j) = X j ^ (N + 1) := by
  rw [DD_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [pderiv_X_of_ne hi.symm, mul_zero]
  · simp

theorem DD_PS (N n : ℕ) : DD r N (PS r (n + 1)) = ((n : ℂ) + 1) • PS r (n + 1 + N) := by
  rw [PS, map_sum, PS, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz_pow, DD_X, smul_eq_mul, Nat.add_sub_cancel, ← pow_add,
    ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  congr 2
  ring

theorem der_prod {ι : Type} (D : Derivation ℂ (MvPolynomial (Fin r) ℂ) (MvPolynomial (Fin r) ℂ)) (s : Finset ι) (f q : ι → (MvPolynomial (Fin r) ℂ))
    (h : ∀ i, D (f i) = f i * q i) : D (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, h, ih, smul_eq_mul, smul_eq_mul]
    ring

def hh (N : ℕ) (x y : MvPolynomial (Fin r) ℂ) : (MvPolynomial (Fin r) ℂ) := ∑ a ∈ Finset.range (N + 1), x ^ a * y ^ (N - a)

theorem hh_symm (N : ℕ) (x y : MvPolynomial (Fin r) ℂ) : hh N x y = hh N y x := by
  unfold hh
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ N := by simpa [Nat.lt_succ_iff] using ha
  rw [show N + 1 - 1 - a = N - a by omega, show N - (N - a) = a by omega, mul_comm]

theorem DD_Vd (N : ℕ) : DD r N (Vd ℂ r) =
    Vd ℂ r * ∑ i, ∑ j, if i < j then hh N (X i) (X j) else 0 := by
  refine der_prod _ _ _ _ fun i => der_prod _ _ _ _ fun j => ?_
  split_ifs
  · rw [map_sub, DD_X, DD_X, ← (Commute.all (X i : MvPolynomial (Fin r) ℂ) (X j)).mul_geom_sum₂ (N + 1)]
    rfl
  · simp

theorem two_S (N : ℕ) (hN : 1 ≤ N) : 2 * (∑ i : Fin r, ∑ j, if i < j then hh N (X i : MvPolynomial (Fin r) ℂ) (X j) else 0) =
    ∑ a ∈ Finset.Ico 1 N, PS r a * PS r (N - a) + (2 * (r : MvPolynomial (Fin r) ℂ) - (N + 1)) * PS r N := by
  have h := tri_sum (fun i j : Fin r => hh N (X i : MvPolynomial (Fin r) ℂ) (X j))
  have h1 : ∑ i, hh N (X i : MvPolynomial (Fin r) ℂ) (X i) = ((N : MvPolynomial (Fin r) ℂ) + 1) * PS r N := by
    rw [PS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hh, Finset.sum_congr rfl (g := fun _ => (X i : MvPolynomial (Fin r) ℂ) ^ N)]
    · simp
    · intro a ha
      rw [← pow_add]; congr 1
      have : a < N + 1 := by simpa using ha
      omega
  have h2 : ∑ i, ∑ j, hh N (X i : MvPolynomial (Fin r) ℂ) (X j) = ∑ a ∈ Finset.range (N + 1), PS r a * PS r (N - a) := by
    simp only [hh, PS, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  have h3 : 2 * (∑ i : Fin r, ∑ j, if i < j then hh N (X i : MvPolynomial (Fin r) ℂ) (X j) else 0) =
      ∑ i : Fin r, ∑ j, if i < j then hh N (X i : MvPolynomial (Fin r) ℂ) (X j) + hh N (X j : MvPolynomial (Fin r) ℂ) (X i) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [hh_symm N (X j) (X i)]; ring
    · simp
  have h4 : PS r 0 = (r : MvPolynomial (Fin r) ℂ) := by simp [PS]
  have h5 : ∑ a ∈ Finset.range (N + 1), PS r a * PS r (N - a) =
      ∑ a ∈ Finset.Ico 1 N, PS r a * PS r (N - a) + 2 * (r : MvPolynomial (Fin r) ℂ) * PS r N := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Nat.sub_self, Nat.sub_zero, h4]
    ring
  rw [h3]
  rw [h1, h2, h5] at h
  linear_combination h

theorem coeff_euler (A : Fin r →₀ ℕ) (i : Fin r) (F : MvPolynomial (Fin r) ℂ) :
    coeff A (X i * pderiv i F) = (A i : ℂ) * coeff A F := by
  induction F using MvPolynomial.induction_on' with
  | monomial u z =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial]
    split_ifs with h
    · subst h; simp
    · simp
  | add p q hp hq => rw [map_add, mul_add, coeff_add, hp, hq, coeff_add]; ring

theorem by_parts (A : Fin r →₀ ℕ) (A0 : ℂ) (hA : ∀ i, (A i : ℂ) = A0) (m : ℕ) (F : MvPolynomial (Fin r) ℂ) :
    coeff A (DD r (m + 1) F) = (A0 - (m + 1)) * coeff A (PS r (m + 1) * F) := by
  have h1 : ∑ i, X i * pderiv i (X i ^ (m + 1) * F) =
      DD r (m + 1) F + C ((m : ℂ) + 1) * (PS r (m + 1) * F) := by
    rw [DD_apply, PS, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_one, map_natCast]
    push_cast
    ring
  have h2 := congrArg (coeff A) h1
  rw [coeff_sum, coeff_add, coeff_C_mul] at h2
  simp only [coeff_euler, hA] at h2
  rw [← Finset.mul_sum, ← coeff_sum, ← Finset.sum_mul, ← PS] at h2
  linear_combination -h2

/-- `a_{-n} ↦ t p_n(z)` -/
def psi (r : ℕ) (t : ℂ) : V →ₐ[ℂ] MvPolynomial (Fin r) ℂ := aeval fun j => C t * PS r (j + 1)

theorem psi_X (t : ℂ) (j : ℕ) : psi r t (X j) = C t * PS r (j + 1) := by simp [psi]

theorem psi_a (t β : ℂ) (n : ℕ) (hn : 1 ≤ n) (q : V) :
    psi r t (a β (-(n : ℤ)) q) = C t * PS r n * psi r t q := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : (-((j + 1 : ℕ) : ℤ)) = -((j : ℤ) + 1) := by push_cast; ring
  rw [this, a_neg, mu_apply, map_mul, psi_X]

theorem psi_Dn (t : ℂ) (m : ℕ) (p : V) :
    psi r t (Dn (-((m + 1 : ℕ) : ℤ)) p) = DD r (m + 1) (psi r t p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [show (C z : V) = algebraMap ℂ V z from rfl, Derivation.map_algebraMap, map_zero,
      AlgHom.commutes, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, Dn_X, dg, if_pos (by omega),
      show ((i : ℤ) - (-((m + 1 : ℕ) : ℤ))).toNat = i + 1 + m by omega, map_smul, psi_X, psi_X,
      Derivation.leibniz, show (C t : MvPolynomial (Fin r) ℂ) = algebraMap ℂ (MvPolynomial (Fin r) ℂ) t from rfl, Derivation.map_algebraMap,
      DD_PS, smul_eq_mul, smul_zero, add_zero, show i + 1 + (m + 1) = i + 1 + m + 1 by ring]
    simp only [smul_eq_C_mul]
    ring

theorem psi_Q (t β : ℂ) (m : ℕ) (p : V) :
    psi r t (∑ j ∈ Finset.Ioo (min 0 (-((m + 1 : ℕ) : ℤ))) (max 0 (-((m + 1 : ℕ) : ℤ))),
      a β j (a β (-((m + 1 : ℕ) : ℤ) - j) p)) =
    C (t ^ 2) * (∑ b ∈ Finset.Ico 1 (m + 1), PS r b * PS r (m + 1 - b)) * psi r t p := by
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun j => (-j).toNat) (fun b => -(b : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ioo, Finset.mem_Ico] at *; omega
  · intro j hj; simp only [Finset.mem_Ioo, Finset.mem_Ico] at *; omega
  · intro j hj; simp only [Finset.mem_Ioo] at hj; omega
  · intro j _; simp
  · intro j hj
    simp only [Finset.mem_Ioo] at hj
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, j = -(b : ℤ) := ⟨(-j).toNat, by omega⟩
    have hb : 1 ≤ b ∧ b < m + 1 := by omega
    rw [psi_a t β b hb.1, show -((m + 1 : ℕ) : ℤ) - -(b : ℤ) = -((m + 1 - b : ℕ) : ℤ) by omega,
      psi_a t β _ (by omega)]
    simp only [neg_neg, Int.toNat_natCast, map_pow]
    ring

theorem DD_Vd_pow (N k : ℕ) : DD r N (Vd ℂ r ^ (2 * k)) =
    Vd ℂ r ^ (2 * k) * (C (k : ℂ) * (2 * ∑ i, ∑ j, if i < j then hh N (X i) (X j) else 0)) := by
  have := der_prod (DD r N) (Finset.range (2 * k)) (fun _ => Vd ℂ r) _ (fun _ => DD_Vd N)
  simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] at this
  rw [this, map_natCast]
  push_cast
  ring

/-- the exponent `(k(r-1)+s, …, k(r-1)+s)` -/
def AA (k r s : ℕ) : Fin r →₀ ℕ := k • D0 r + s • D1 r

theorem AA_apply (k s : ℕ) (i : Fin r) : ((AA k r s i : ℕ) : ℂ) = k * (r - 1) + s := by
  have h : ((D0 r i : ℕ) : ℂ) + 1 = r := by exact_mod_cast D0_apply r i
  simp only [AA, Finsupp.add_apply, Finsupp.smul_apply, D1_apply, smul_eq_mul]
  push_cast
  linear_combination (k : ℂ) * h

/-- the screening functional `f ↦ CT(∏ z_i^{-k(r-1)-s} Δ^{2k} f(t p_1, t p_2, …))` -/
def Phi (k r s : ℕ) (t : ℂ) : V →ₗ[ℂ] ℂ :=
  (lcoeff ℂ (AA k r s)).comp ((LinearMap.mulLeft ℂ (Vd ℂ r ^ (2 * k))).comp (psi r t).toLinearMap)

theorem Phi_apply (k s : ℕ) (t : ℂ) (p : V) :
    Phi k r s t p = coeff (AA k r s) (Vd ℂ r ^ (2 * k) * psi r t p) := rfl

/-- `Phi` kills the image of every negative mode -/
theorem Phi_Lf_neg (k s : ℕ) (t ℓ β : ℂ) (ht : t ^ 2 = 2 * k) (hℓ : t * ℓ = 1 - k)
    (hβ : t * β = 1 - s + k * (r - 1)) {n : ℤ} (hn : n < 0) (p : V) :
    Phi k r s t (Lf ℓ β n p) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
  set G := Vd ℂ r ^ (2 * k) with hG
  set u := psi r t p with hu
  have h1 : psi r t (Lf ℓ β (-((m + 1 : ℕ) : ℤ)) p) = DD r (m + 1) u +
      C (k : ℂ) * (∑ b ∈ Finset.Ico 1 (m + 1), PS r b * PS r (m + 1 - b)) * u +
      C (t * β + t * ℓ * m) * PS r (m + 1) * u := by
    rw [Lf_apply, map_add, map_add, map_add, map_smul, psi_Q, psi_Dn, if_neg hn.ne, map_smul,
      map_smul, psi_a t β (m + 1) (by omega), ht, ← hu]
    simp only [smul_eq_C_mul, map_add, map_mul, map_neg, map_one]
    push_cast
    have : (C (1 / 2 : ℂ) : MvPolynomial (Fin r) ℂ) * C 2 = 1 := by rw [← C_mul]; norm_num
    simp only [map_natCast, map_neg, map_add, map_one]
    linear_combination ((k : MvPolynomial (Fin r) ℂ) * (∑ b ∈ Finset.Ico 1 (m + 1), PS r b * PS r (m + 1 - b)) * u) * this
  have h2 : G * psi r t (Lf ℓ β (-((m + 1 : ℕ) : ℤ)) p) = DD r (m + 1) (G * u) +
      C (t * β + t * ℓ * m - k * (2 * r - (m + 2))) * (PS r (m + 1) * (G * u)) := by
    rw [h1, Derivation.leibniz, hG, DD_Vd_pow, two_S _ (by omega), smul_eq_mul, smul_eq_mul]
    simp only [map_sub, map_add, map_mul, map_natCast, map_ofNat]
    push_cast
    ring
  rw [Phi_apply, ← hG, h2, coeff_add, coeff_C_mul, by_parts _ _ (AA_apply k s), hℓ, hβ]
  ring

/-- `e_j(z)` is a polynomial in the power sums, homogeneous of weight `j` -/
theorem exists_E (r : ℕ) (t : ℂ) (ht : t ≠ 0) (j : ℕ) :
    ∃ E : V, psi r t E = esymm (Fin r) ℂ j ∧ Dn 0 E = (j : ℂ) • E := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨1, by simp, by simp⟩
    have h1 : ∀ b, ∃ E : V, b < j → psi r t E = esymm (Fin r) ℂ b ∧ Dn 0 E = (b : ℂ) • E := by
      intro b
      by_cases hb : b < j
      · obtain ⟨E, hE⟩ := ih b hb; exact ⟨E, fun _ => hE⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose F hF using h1
    have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    refine ⟨((j : ℂ)⁻¹ * (-1) ^ (j + 1) * t⁻¹) •
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal j with b.1 < j, ((-1 : ℂ) ^ b.1) • (F b.1 * X (b.2 - 1)), ?_, ?_⟩
    · have h2 := mul_esymm_eq_sum (Fin r) ℂ j
      have h3 : esymm (Fin r) ℂ j = C ((j : ℂ)⁻¹) * ((j : MvPolynomial (Fin r) ℂ) * esymm (Fin r) ℂ j) := by
        rw [← mul_assoc, ← map_natCast (C : ℂ →+* MvPolynomial (Fin r) ℂ) j, ← C_mul, inv_mul_cancel₀ hj0, C_1, one_mul]
      rw [h3, h2, map_smul, map_sum, Finset.smul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hb
      have hb2 : b.2 - 1 + 1 = b.2 := by omega
      have h4 : psum (Fin r) ℂ b.2 = PS r b.2 := rfl
      have h5 : (C (t⁻¹) : MvPolynomial (Fin r) ℂ) * C t = 1 := by rw [← C_mul, inv_mul_cancel₀ ht, C_1]
      rw [map_smul, map_mul, (hF b.1 hb.2).1, psi_X, hb2, h4]
      simp only [smul_eq_C_mul, C_mul, map_pow, map_neg, map_one]
      linear_combination (C ((j : ℂ)⁻¹) * (-1) ^ (j + 1) * (-1) ^ b.1 * esymm (Fin r) ℂ b.1 *
        PS r b.2) * h5
    · rw [Derivation.map_smul, map_sum, smul_comm (j : ℂ), Finset.smul_sum (r := (j : ℂ))]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hb
      rw [Derivation.map_smul, smul_comm (j : ℂ), Derivation.leibniz, (hF b.1 hb.2).2, Dn_X, dg,
        if_pos (by omega), show (((b.2 - 1 : ℕ) : ℤ) - 0).toNat = b.2 - 1 by omega]
      congr 1
      have h6 : ((b.2 - 1 : ℕ) : ℂ) + 1 = b.2 := by
        have : b.2 - 1 + 1 = b.2 := by omega
        exact_mod_cast this
      have h7 : (j : ℂ) = b.1 + b.2 := by exact_mod_cast hb.1.symm
      rw [h6, h7]
      simp only [smul_eq_mul, smul_eq_C_mul, C_add]
      ring

theorem esymm_top (r : ℕ) : esymm (Fin r) ℂ r = monomial (D1 r) 1 := by
  have h : Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin r))
  rw [esymm, h, Finset.sum_singleton, D1, monomial_sum_one]
  rfl

theorem Phi_ne (k r s : ℕ) (t : ℂ) (ht : t ≠ 0) :
    ∃ f : V, Dn 0 f = ((r : ℂ) * s) • f ∧ Phi k r s t f ≠ 0 := by
  obtain ⟨E, hE, hD⟩ := exists_E r t ht r
  refine ⟨E ^ s, ?_, ?_⟩
  · rw [Derivation.leibniz_pow, hD]
    rcases s with _ | s
    · simp
    · rw [Nat.add_sub_cancel, smul_eq_mul, mul_smul_comm, ← pow_succ, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, mul_comm (r : ℂ)]
  · rw [Phi_apply, map_pow, hE, esymm_top, monomial_pow, one_pow, AA, coeff_mul_monomial, mul_one]
    exact CT_ne k r

/-- T4: for `k ∈ ℕ`, the Fock module of highest weight `((kr-s)^2-(k-1)^2)/(4k)` has a vector `f`
of level `r s` outside the span of the images of the negative modes, detected by `Φ`. -/
theorem exists_screening (k r s : ℕ) (hk : 1 ≤ k) : ∃ ℓ β : ℂ,
    1 - 12 * ℓ ^ 2 = 13 - 6 * k - 6 / k ∧
    β ^ 2 / 2 - ℓ * β = ((k * r - s) ^ 2 - (k - 1) ^ 2) / (4 * k) ∧
    ∃ (Φ : V →ₗ[ℂ] ℂ) (f : V), (∀ n : ℤ, n < 0 → ∀ p, Φ (Lf ℓ β n p) = 0) ∧
      Lf ℓ β 0 f = (β ^ 2 / 2 - ℓ * β + r * s) • f ∧ Φ f ≠ 0 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (2 * k : ℂ) (n := 2) two_pos
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hk0
    linear_combination -(1 / 2 : ℂ) * ht
  refine ⟨(1 - k) / t, (1 - s + k * (r - 1)) / t, ?_, ?_, ?_⟩
  · rw [div_pow, ht]; field_simp; ring
  · have h : ((1 - s + k * (r - 1)) / t) ^ 2 / 2 - (1 - k) / t * ((1 - s + k * (r - 1)) / t) =
        ((1 - s + k * (r - 1) : ℂ) ^ 2 / 2 - (1 - k) * (1 - s + k * (r - 1))) / t ^ 2 := by
      field_simp
    rw [h, ht]; field_simp; ring
  · obtain ⟨f, hf, hΦ⟩ := Phi_ne k r s t ht0
    refine ⟨Phi k r s t, f, fun n hn p => Phi_Lf_neg k s t _ _ ht (mul_div_cancel₀ _ ht0)
      (mul_div_cancel₀ _ ht0) hn p, ?_, hΦ⟩
    rw [Lf_zero_apply, hf, ← add_smul, add_comm]

end Der

end

end VirFock

namespace OMA.Vir

open OMA.S_mo_413064

theorem L_comm (c : ℂ) (m n : ℤ) :
    L c m * L c n = L c n * L c m + ((m : ℂ) - n) • L c (m + n) +
      (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : U c) else 0) := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := commutation c) ⟨m, n, rfl, rfl⟩
  rw [map_sub, map_mul, map_mul, map_add, map_smul] at h
  have h2 : (RingQuot.mkAlgHom ℂ (commutation c))
      (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : Words) else 0) =
      (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : U c) else 0) := by
    split_ifs
    · rw [map_smul, map_one]
    · rw [map_zero]
  rw [h2] at h
  unfold L
  rw [add_assoc, ← h]
  abel

section Mod

variable {c : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (U c) M]
  [IsScalarTower ℂ (U c) M]

theorem L_comm_smul (m n : ℤ) (x : M) :
    L c m • L c n • x = L c n • L c m • x + ((m : ℂ) - n) • L c (m + n) • x +
      (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • x else 0) := by
  rw [← mul_smul, L_comm, add_smul, add_smul, mul_smul, smul_assoc]
  congr 1
  split_ifs
  · rw [smul_assoc, one_smul]
  · rw [zero_smul]

/-- A complex subspace stable under all `L n` is stable under `U c`. -/
theorem smul_mem_of_L (S : Submodule ℂ M) (h : ∀ n : ℤ, ∀ x ∈ S, L c n • x ∈ S)
    (u : U c) (x : M) (hx : x ∈ S) : u • x ∈ S := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (commutation c) u
  induction w using FreeAlgebra.induction generalizing x with
  | grade0 r =>
    rw [AlgHom.commutes, algebraMap_smul]
    exact S.smul_mem r hx
  | grade1 n => exact h n x hx
  | mul a b ha hb =>
    rw [map_mul, mul_smul]
    exact ha _ (hb _ hx)
  | add a b ha hb =>
    rw [map_add, add_smul]
    exact S.add_mem (ha _ hx) (hb _ hx)

variable (c M) in
/-- weight spaces -/
def wt (μ : ℂ) : Submodule ℂ M :=
  Module.End.eigenspace (Algebra.lsmul ℂ ℂ M (L c 0)) μ

theorem mem_wt {μ : ℂ} {x : M} : x ∈ wt c M μ ↔ L c 0 • x = μ • x := by
  unfold wt
  rw [Module.End.mem_eigenspace_iff]
  rfl

theorem L_mem_wt {μ : ℂ} {x : M} (n : ℤ) (hx : x ∈ wt c M μ) :
    L c n • x ∈ wt c M (μ - n) := by
  rw [mem_wt] at hx ⊢
  rw [L_comm_smul, hx, smul_comm (L c n) μ x]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg (by omega), zero_add, add_zero, ← add_smul]
    congr 1
    push_cast
    ring

theorem wt_indep : iSupIndep (wt c M) :=
  Module.End.eigenspaces_iSupIndep _

theorem eq_zero_of_mem_wt {μ : ℂ} {x : M} (hx : x ∈ wt c M μ)
    (hx' : x ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), wt c M ν) : x = 0 :=
  (Submodule.disjoint_def.1 (wt_indep (c := c) (M := M) μ)) x hx hx'

variable (c) in
/-- singular vectors of weight `μ`, together with `0` -/
def sing (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (U c) M]
    [IsScalarTower ℂ (U c) M] (μ : ℂ) : Submodule ℂ M where
  carrier := {v | L c 0 • v = μ • v ∧ ∀ n : ℤ, 0 < n → L c n • v = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [smul_add, ha, hb, smul_add], fun n hn => ?_⟩
    rw [smul_add, ha' n hn, hb' n hn, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    refine ⟨by rw [smul_comm, ha, smul_comm], fun n hn => ?_⟩
    rw [smul_comm, ha' n hn, smul_zero]

theorem mem_sing {μ : ℂ} {v : M} :
    v ∈ sing c M μ ↔ L c 0 • v = μ • v ∧ ∀ n : ℤ, 0 < n → L c n • v = 0 := Iff.rfl

variable (c) in
/-- `NegW v j x`: `x` is a word of total degree `j` in the negative modes applied to `v` -/
inductive NegW (v : M) : ℕ → M → Prop
  | base : NegW v 0 v
  | step (j k : ℕ) (x : M) : NegW v j x → NegW v (j + k + 1) (L c (-((k : ℤ) + 1)) • x)

variable (c) in
/-- the subspace spanned by words in the negative modes applied to `v` -/
def negSpan (v : M) : Submodule ℂ M := Submodule.span ℂ {x | ∃ j, NegW c v j x}

theorem neg_mem_negSpan (v : M) (k : ℕ) (x : M) (hx : x ∈ negSpan c v) :
    L c (-((k : ℤ) + 1)) • x ∈ negSpan c v := by
  unfold negSpan at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, hj⟩ := hx; exact Submodule.subset_span ⟨_, NegW.step j k x hj⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

theorem L_mem_negSpan {μ : ℂ} {v : M} (hv : v ∈ sing c M μ) {j : ℕ} {x : M}
    (hx : NegW c v j x) : ∀ n : ℤ, L c n • x ∈ negSpan c v := by
  induction hx with
  | base =>
    intro n
    have hv0 : v ∈ negSpan c v := Submodule.subset_span ⟨0, NegW.base⟩
    rcases lt_trichotomy n 0 with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      rw [hk]; exact neg_mem_negSpan v k v hv0
    · rw [h, hv.1]; exact Submodule.smul_mem _ _ hv0
    · rw [hv.2 n h]; exact Submodule.zero_mem _
  | step j k x hx ih =>
    intro n
    rw [L_comm_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (neg_mem_negSpan v k _ (ih n))
      (Submodule.smul_mem _ _ (ih _))) ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hx⟩)
    · exact Submodule.zero_mem _

theorem smul_mem_negSpan {μ : ℂ} {v : M} (hv : v ∈ sing c M μ) (u : U c) :
    u • v ∈ negSpan c v := by
  refine smul_mem_of_L _ (fun n x hx => ?_) u v (Submodule.subset_span ⟨0, NegW.base⟩)
  unfold negSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, hj⟩ := hx; exact L_mem_negSpan hv hj n
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

theorem NegW.mem_wt {μ : ℂ} {v : M} (hv : v ∈ wt c M μ) {j : ℕ} {x : M}
    (hx : NegW c v j x) : x ∈ wt c M (μ + j) := by
  induction hx with
  | base => simpa using hv
  | step j k x hx ih =>
    have := L_mem_wt (-((k : ℤ) + 1)) ih
    convert this using 1
    push_cast
    ring

theorem NegW.eq_or {v : M} {j : ℕ} {x : M} (hx : NegW c v j x) : x = v ∨ 1 ≤ j := by
  cases hx with
  | base => exact Or.inl rfl
  | step j k x hx => exact Or.inr (by omega)

/-- `U v = ℂ v + (higher weights)` for a singular vector -/
theorem smul_sing_mem {μ : ℂ} {v : M} (hv : v ∈ sing c M μ) (u : U c) :
    u • v ∈ Submodule.span ℂ {v} ⊔ ⨆ k : ℕ, wt c M (μ + ((k : ℂ) + 1)) := by
  refine (Submodule.span_le.2 ?_ : negSpan c v ≤ _) (smul_mem_negSpan hv u)
  rintro x ⟨j, hj⟩
  rcases hj.eq_or with rfl | h
  · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k ?_)
    have := hj.mem_wt (mem_wt.2 hv.1)
    simpa using this

variable (c M) in
/-- every submodule is generated by its singular vectors -/
def FF : Prop := ∀ N : Submodule (U c) M,
  N ≤ Submodule.span (U c) {v | v ∈ N ∧ ∃ μ, v ∈ sing c M μ}

variable (c M) in
def WtSpanned : Prop := (⨆ μ, wt c M μ) = ⊤

theorem wt_le_iSup {μ ν : ℂ} (h : ν ≠ μ) :
    wt c M ν ≤ ⨆ ν', ⨆ (_ : ν' ≠ μ), wt c M ν' := le_iSup₂_of_le ν h le_rfl

theorem mk_mem_wt (B : Submodule (U c) M) {μ : ℂ} {x : M} (hx : x ∈ wt c M μ) :
    (Submodule.Quotient.mk x : M ⧸ B) ∈ wt c (M ⧸ B) μ := by
  rw [mem_wt] at hx ⊢
  rw [← Submodule.Quotient.mk_smul, hx]
  rfl

theorem not_nat_succ (μ : ℂ) (k : ℕ) : μ + ((k : ℂ) + 1) ≠ μ := by
  intro h
  have : ((k + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

end Mod

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section Mod

variable {c : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (U c) M]
  [IsScalarTower ℂ (U c) M]

/-- singular vectors of quotients lift, if all submodules are generated by singular vectors -/
theorem lift_sing' (B : Submodule (U c) M) {μ : ℂ} {b : M}
    (hM : b ∈ Submodule.span (U c)
      {v | v ∈ B ⊔ Submodule.span (U c) {b} ∧ ∃ ν, v ∈ sing c M ν})
    (hb : b ∈ wt c M μ) (hB : ∀ n : ℤ, 0 < n → L c n • b ∈ B) :
    ∃ b' ∈ sing c M μ, b - b' ∈ B := by
  classical
  let q : M →ₗ[ℂ] (M ⧸ B) := (B.mkQ).restrictScalars ℂ
  have hq : ∀ x, q x = 0 ↔ x ∈ B := fun x => Submodule.Quotient.mk_eq_zero B
  have hqs : ∀ (u : U c) x, q (u • x) = u • q x := fun u x => map_smul B.mkQ u x
  have hqw : ∀ {ν : ℂ} {x : M}, x ∈ wt c M ν → q x ∈ wt c (M ⧸ B) ν :=
    fun hx => mk_mem_wt B hx
  let E : Submodule ℂ (M ⧸ B) := ⨆ ν, ⨆ (_ : ν ≠ μ), wt c (M ⧸ B) ν
  have hE : ∀ {ν : ℂ}, ν ≠ μ → wt c (M ⧸ B) ν ≤ E := fun {ν} h =>
    le_iSup₂_of_le ν h le_rfl
  have hbs : q b ∈ sing c (M ⧸ B) μ := by
    refine ⟨mem_wt.1 (hqw hb), fun n hn => ?_⟩
    rw [← hqs, hq]; exact hB n hn
  -- the good subspace
  let D : Submodule ℂ M := sing c M μ ⊔ E.comap q
  have key : ∀ x ∈ Submodule.span (U c)
      {v | v ∈ B ⊔ Submodule.span (U c) {b} ∧ ∃ ν, v ∈ sing c M ν}, x ∈ D := by
    intro x hx
    induction hx using Submodule.closure_induction with
    | zero => exact D.zero_mem
    | add x y _ _ hx hy => exact D.add_mem hx hy
    | smul_mem u s hs =>
      obtain ⟨hsC, ν, hsν⟩ := hs
      have hus := smul_sing_mem hsν u
      by_cases hν : ν = μ
      · subst hν
        refine (sup_le ?_ ?_ : _ ≤ D) hus
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.mem_sup_left hsν
        · refine iSup_le fun k => le_trans ?_ le_sup_right
          intro z hz
          exact hE (not_nat_succ ν k) (hqw hz)
      · refine Submodule.mem_sup_right ?_
        by_cases hs0 : q s = 0
        · have : q (u • s) = 0 := by rw [hqs, hs0, smul_zero]
          change q (u • s) ∈ E
          rw [this]; exact E.zero_mem
        · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hsC
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
          have h1 : q (y + r • b) = r • q b := by
            rw [map_add, hqs, (hq y).2 hy, zero_add]
          have h2 := smul_sing_mem hbs r
          rw [← h1] at h2
          have hk : ∃ k : ℕ, ν = μ + ((k : ℂ) + 1) := by
            by_contra hcon
            push Not at hcon
            refine hs0 (eq_zero_of_mem_wt (hqw (mem_wt.2 hsν.1)) (SetLike.le_def.1 (sup_le ?_ ?_) h2))
            · rw [Submodule.span_singleton_le_iff_mem]
              exact wt_le_iSup (fun h => hν h.symm) (hqw hb)
            · exact iSup_le fun k => wt_le_iSup (fun h => hcon k h.symm)
          obtain ⟨k, rfl⟩ := hk
          refine (sup_le ?_ ?_ : _ ≤ E.comap q) hus
          · rw [Submodule.span_singleton_le_iff_mem]
            exact hE hν (hqw (mem_wt.2 hsν.1))
          · refine iSup_le fun j => ?_
            intro z hz
            refine hE ?_ (hqw hz)
            have := not_nat_succ μ (k + 1 + j)
            intro h
            apply this
            push_cast
            linear_combination h
  have hbD : b ∈ D := key b hM
  obtain ⟨σ, hσ, e, he, hbe⟩ := Submodule.mem_sup.1 hbD
  refine ⟨σ, hσ, ?_⟩
  have h3 : b - σ = e := by rw [← hbe]; abel
  rw [h3, ← hq]
  refine eq_zero_of_mem_wt (μ := μ) ?_ he
  rw [← h3]
  exact hqw ((wt c M μ).sub_mem hb (mem_wt.2 hσ.1))

theorem lift_sing (hM : FF c M) (B : Submodule (U c) M) {μ : ℂ} {b : M}
    (hb : b ∈ wt c M μ) (hB : ∀ n : ℤ, 0 < n → L c n • b ∈ B) :
    ∃ b' ∈ sing c M μ, b - b' ∈ B :=
  lift_sing' B (hM _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))) hb hB

end Mod

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section Mod

variable {c : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (U c) M]
  [IsScalarTower ℂ (U c) M]

section Prod

variable {M' : Type*} [AddCommGroup M'] [Module ℂ M'] [Module (U c) M']
  [IsScalarTower ℂ (U c) M']

/-- weight components in the second coordinate -/
theorem exists_wt_comp (hM' : WtSpanned c M') (N : Submodule (U c) (M × M')) {μ : ℂ} {a : M}
    {b : M'} (ha : a ∈ wt c M μ) (hab : (a, b) ∈ N) :
    ∃ b' ∈ wt c M' μ, (a, b') ∈ N := by
  have hb : b ∈ wt c M' μ ⊔ ⨆ ν, ⨆ (_ : ν ≠ μ), wt c M' ν := by
    have h : b ∈ (⊤ : Submodule ℂ M') := trivial
    rw [← hM'] at h
    refine SetLike.le_def.1 (iSup_le fun ν => ?_) h
    by_cases hν : ν = μ
    · subst hν; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le ν hν le_rfl)
  obtain ⟨b', hb', e, he, rfl⟩ := Submodule.mem_sup.1 hb
  refine ⟨b', hb', ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero N]
  let j : M' →ₗ[ℂ] ((M × M') ⧸ N) :=
    ((N.mkQ).restrictScalars ℂ).comp (LinearMap.inr ℂ M M')
  have hj : ∀ {ν : ℂ}, wt c M' ν ≤ (wt c ((M × M') ⧸ N) ν).comap j := by
    intro ν x hx
    refine mk_mem_wt N (mem_wt.2 ?_)
    change (L c 0 • (0 : M), L c 0 • x) = (ν • (0 : M), ν • x)
    rw [mem_wt.1 hx, smul_zero, smul_zero]
  refine eq_zero_of_mem_wt (μ := μ) (mk_mem_wt N (mem_wt.2 ?_)) ?_
  · change (L c 0 • a, L c 0 • b') = (μ • a, μ • b')
    rw [mem_wt.1 ha, mem_wt.1 hb']
  · have h1 : (Submodule.Quotient.mk (a, b') : (M × M') ⧸ N) = - j e := by
      have h2 : (Submodule.Quotient.mk (a, b' + e) : (M × M') ⧸ N) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).2 hab
      have h3 : ((a, b' + e) : M × M') = (a, b') + (0, e) := by simp
      rw [h3, Submodule.Quotient.mk_add] at h2
      exact eq_neg_of_add_eq_zero_left h2
    rw [h1]
    refine Submodule.neg_mem _ ?_
    refine (show (⨆ ν, ⨆ (_ : ν ≠ μ), wt c M' ν) ≤ Submodule.comap j
      (⨆ ν, ⨆ (_ : ν ≠ μ), wt c ((M × M') ⧸ N) ν) from iSup₂_le fun ν hν => ?_) he
    exact le_trans hj (Submodule.comap_mono (le_iSup₂_of_le ν hν le_rfl))

/-- T9: the two-summand statement follows from the one-summand statement -/
theorem FF_prod (hM : FF c M) (hM' : FF c M') (hw : WtSpanned c M') : FF c (M × M') := by
  intro N
  set N' := Submodule.span (U c) {v | v ∈ N ∧ ∃ μ, v ∈ sing c (M × M') μ} with hN'
  let B : Submodule (U c) M' := N.comap (LinearMap.inr (U c) M M')
  have h1 : N.map (LinearMap.fst (U c) M M') ≤ N'.map (LinearMap.fst (U c) M M') := by
    refine le_trans (hM _) (Submodule.span_le.2 ?_)
    rintro a ⟨⟨⟨a', b⟩, hab, rfl⟩, μ, haμ⟩
    change a' ∈ sing c M μ at haμ
    obtain ⟨b1, hb1, hab1⟩ := exists_wt_comp hw N (mem_wt.2 haμ.1) hab
    obtain ⟨b2, hb2, hB⟩ := lift_sing hM' B hb1 (fun n hn => by
      have := N.smul_mem (L c n) hab1
      change (L c n • a', L c n • b1) ∈ N at this
      rw [haμ.2 n hn] at this
      exact this)
    refine ⟨(a', b2), Submodule.subset_span ⟨?_, μ, ?_, fun n hn => ?_⟩, rfl⟩
    · have h2 : ((0 : M), b1 - b2) ∈ N := hB
      have h3 := N.sub_mem hab1 h2
      simpa using h3
    · change (L c 0 • a', L c 0 • b2) = (μ • a', μ • b2)
      rw [haμ.1, hb2.1]
    · change (L c n • a', L c n • b2) = (0, 0)
      rw [haμ.2 n hn, hb2.2 n hn]
  have h2 : B ≤ N'.comap (LinearMap.inr (U c) M M') := by
    refine le_trans (hM' B) (Submodule.span_le.2 ?_)
    rintro b ⟨hb, μ, hbμ⟩
    refine Submodule.subset_span ⟨hb, μ, ?_, fun n hn => ?_⟩
    · change (L c 0 • (0 : M), L c 0 • b) = (μ • (0 : M), μ • b)
      rw [hbμ.1, smul_zero, smul_zero]
    · change (L c n • (0 : M), L c n • b) = (0, 0)
      rw [hbμ.2 n hn, smul_zero]
  have hle : N' ≤ N := Submodule.span_le.2 fun v hv => hv.1
  rintro ⟨x, y⟩ hxy
  obtain ⟨⟨x', y'⟩, hn, hx⟩ := h1 ⟨(x, y), hxy, rfl⟩
  change x' = x at hx
  subst hx
  have h3 : ((0 : M), y - y') ∈ N := by simpa using N.sub_mem hxy (hle hn)
  have h4 : ((0 : M), y - y') ∈ N' := h2 h3
  simpa using N'.add_mem h4 hn

end Prod

end Mod

/-- the highest weight vector -/
noncomputable def vac (c h : ℂ) : Verma c h := Submodule.Quotient.mk 1

theorem vac_sing (c h : ℂ) : vac c h ∈ sing c (Verma c h) h := by
  constructor
  · rw [← sub_eq_zero, vac, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span (Or.inl ?_)
    rw [smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]
  · intro n hn
    rw [vac, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
    exact Submodule.subset_span (Or.inr ⟨n, hn, rfl⟩)

theorem exists_smul_vac {c h : ℂ} (x : Verma c h) : ∃ u : U c, x = u • vac c h := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨u, by rw [vac, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩

theorem Verma_wtSpanned (c h : ℂ) : WtSpanned c (Verma c h) := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨u, rfl⟩ := exists_smul_vac x
  refine SetLike.le_def.1 (sup_le ?_ ?_) (smul_sing_mem (vac_sing c h) u)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_iSup_of_mem h (mem_wt.2 (vac_sing c h).1)
  · exact iSup_le fun k => le_iSup (fun μ => wt c (Verma c h) μ) _

/-- the target follows from Feigin–Fuchs for one Verma module -/
theorem main_of_FF (hFF : ∀ c h : ℂ, FF c (Verma c h)) :
    ∀ (c h₁ h₂ : ℂ) (N : Submodule (U c) (Verma c h₁ × Verma c h₂)),
      Submodule.span (U c) {v | v ∈ N ∧ Singular v} = N := by
  intro c h₁ h₂ N
  refine le_antisymm (Submodule.span_le.2 fun v hv => hv.1) ?_
  refine le_trans (FF_prod (hFF c h₁) (hFF c h₂) (Verma_wtSpanned c h₂) N)
    (Submodule.span_le.2 ?_)
  rintro v ⟨hvN, μ, hv0, hv⟩
  by_cases h : v = 0
  · rw [h]; exact Submodule.zero_mem _
  · refine Submodule.subset_span ⟨hvN, h, ⟨μ, ?_⟩, hv⟩
    rw [hv0, algebraMap_smul]

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section Mod

variable {c : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (U c) M]
  [IsScalarTower ℂ (U c) M]

variable (c) in
/-- the submodule generated by the singular vectors of `N` -/
def SG (N : Submodule (U c) M) : Submodule (U c) M :=
  Submodule.span (U c) {v | v ∈ N ∧ ∃ μ, v ∈ sing c M μ}

theorem SG_le (N : Submodule (U c) M) : SG c N ≤ N := Submodule.span_le.2 fun _ hv => hv.1

theorem SG_mono {N N' : Submodule (U c) M} (h : N ≤ N') : SG c N ≤ SG c N' :=
  Submodule.span_mono fun _ hv => ⟨h hv.1, hv.2⟩

theorem mem_SG {N : Submodule (U c) M} {μ : ℂ} {v : M} (h : v ∈ N) (hv : v ∈ sing c M μ) :
    v ∈ SG c N := Submodule.subset_span ⟨h, μ, hv⟩

theorem split_wt (hw : WtSpanned c M) (μ : ℂ) (x : M) :
    ∃ y ∈ wt c M μ, ∃ e ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), wt c M ν, y + e = x := by
  have h : x ∈ (⊤ : Submodule ℂ M) := trivial
  rw [← hw] at h
  refine Submodule.mem_sup.1 (SetLike.le_def.1 (iSup_le fun ν => ?_) h)
  by_cases hν : ν = μ
  · subst hν; exact le_sup_left
  · exact le_sup_of_le_right (wt_le_iSup hν)

/-- submodules contain the weight components of their elements -/
theorem exists_comp (hw : WtSpanned c M) (P : Submodule (U c) M) (μ : ℂ) {x : M} (hx : x ∈ P) :
    ∃ y ∈ P, y ∈ wt c M μ ∧ x - y ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), wt c M ν := by
  obtain ⟨y, hy, e, he, rfl⟩ := split_wt hw μ x
  refine ⟨y, ?_, hy, by simpa using he⟩
  rw [← Submodule.Quotient.mk_eq_zero P]
  let j : M →ₗ[ℂ] (M ⧸ P) := (P.mkQ).restrictScalars ℂ
  have hj : ∀ {ν : ℂ}, wt c M ν ≤ (wt c (M ⧸ P) ν).comap j := fun {ν} z hz => mk_mem_wt P hz
  refine eq_zero_of_mem_wt (μ := μ) (mk_mem_wt P hy) ?_
  have h1 : (Submodule.Quotient.mk y : M ⧸ P) = - j e := by
    have h2 : (Submodule.Quotient.mk (y + e) : M ⧸ P) = 0 :=
      (Submodule.Quotient.mk_eq_zero P).2 hx
    rw [Submodule.Quotient.mk_add] at h2
    exact eq_neg_of_add_eq_zero_left h2
  rw [h1]
  refine Submodule.neg_mem _ ?_
  refine (show (⨆ ν, ⨆ (_ : ν ≠ μ), wt c M ν) ≤ Submodule.comap j
      (⨆ ν, ⨆ (_ : ν ≠ μ), wt c (M ⧸ P) ν) from iSup₂_le fun ν hν => ?_) he
  exact le_trans hj (Submodule.comap_mono (wt_le_iSup hν))

theorem mem_sup_wt (hw : WtSpanned c M) (P Q : Submodule (U c) M) {μ : ℂ} {x : M}
    (hx : x ∈ P ⊔ Q) (hxμ : x ∈ wt c M μ) :
    ∃ p ∈ P, p ∈ wt c M μ ∧ ∃ q ∈ Q, q ∈ wt c M μ ∧ x = p + q := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨p', hp', hpw, hpe⟩ := exists_comp hw P μ hp
  obtain ⟨q', hq', hqw, hqe⟩ := exists_comp hw Q μ hq
  refine ⟨p', hp', hpw, q', hq', hqw, ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_wt (μ := μ) (Submodule.sub_mem _ hxμ (Submodule.add_mem _ hpw hqw)) ?_
  have : p + q - (p' + q') = (p - p') + (q - q') := by abel
  rw [this]
  exact Submodule.add_mem _ hpe hqe

variable (c M) in
/-- the Feigin–Fuchs property in weight `μ` -/
def FFw (μ : ℂ) : Prop := ∀ N : Submodule (U c) M, ∀ u ∈ N, u ∈ wt c M μ → u ∈ SG c N

theorem FF_of_FFw (hw : WtSpanned c M) (h : ∀ μ, FFw c M μ) : FF c M := by
  intro N x hx
  have hx' : x ∈ (⊤ : Submodule ℂ M) := trivial
  rw [← hw] at hx'
  -- pass to the quotient by `SG N`, in which every weight component of `x` dies
  classical
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hx'
  obtain ⟨f, hf, rfl⟩ := hx'
  refine Submodule.sum_mem _ fun ν _ => ?_
  obtain ⟨y, hyN, hyw, hye⟩ := exists_comp hw N ν hx
  have h1 : f ν - y = 0 := by
    refine eq_zero_of_mem_wt (μ := ν) (Submodule.sub_mem _ (hf ν) hyw) ?_
    have h2 : (f.sum fun _ x => x) = f ν + ∑ i ∈ f.support.erase ν, f i := by
      by_cases hν : ν ∈ f.support
      · exact (Finset.add_sum_erase _ _ hν).symm
      · rw [Finset.erase_eq_of_notMem hν, Finsupp.notMem_support_iff.1 hν, zero_add]; rfl
    have h3 : f ν - y = ((f.sum fun _ x => x) - y) - ∑ i ∈ f.support.erase ν, f i := by
      rw [h2]; abel
    rw [h3]
    refine Submodule.sub_mem _ hye (Submodule.sum_mem _ fun i hi => ?_)
    exact wt_le_iSup (Finset.ne_of_mem_erase hi) (hf i)
  rw [sub_eq_zero.1 h1]
  exact h ν N y hyN hyw

/-- the map from a Verma module given by a singular vector -/
noncomputable def ofSing {ν : ℂ} (w : M) (hw : w ∈ sing c M ν) : Verma c ν →ₗ[U c] M :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton (U c) M w) (by
    refine Submodule.span_le.2 ?_
    rintro x (rfl | ⟨n, hn, rfl⟩)
    · change (L c 0 - algebraMap ℂ (U c) ν) • w = 0
      rw [sub_smul, hw.1, algebraMap_smul, sub_self]
    · exact hw.2 n hn)

theorem ofSing_smul_vac {ν : ℂ} (w : M) (hw : w ∈ sing c M ν) (u : U c) :
    ofSing w hw (u • vac c ν) = u • w := by
  rw [map_smul]
  congr 1
  change (1 : U c) • w = w
  rw [one_smul]

theorem map_mem_wt {M' : Type*} [AddCommGroup M'] [Module ℂ M'] [Module (U c) M']
    [IsScalarTower ℂ (U c) M'] (φ : M →ₗ[U c] M') {μ : ℂ} {x : M} (hx : x ∈ wt c M μ) :
    φ x ∈ wt c M' μ := by
  rw [mem_wt] at hx ⊢
  rw [← map_smul, hx, ← algebraMap_smul (U c) μ x, map_smul, algebraMap_smul]

theorem map_mem_sing {M' : Type*} [AddCommGroup M'] [Module ℂ M'] [Module (U c) M']
    [IsScalarTower ℂ (U c) M'] (φ : M →ₗ[U c] M') {μ : ℂ} {x : M} (hx : x ∈ sing c M μ) :
    φ x ∈ sing c M' μ :=
  ⟨mem_wt.1 (map_mem_wt φ (mem_wt.2 hx.1)), fun n hn => by rw [← map_smul, hx.2 n hn, map_zero]⟩

theorem FFw_sub {ν μ : ℂ} {w : M} (hw : w ∈ sing c M ν) (hV : FFw c (Verma c ν) μ)
    (N : Submodule (U c) M) {u : M} (huN : u ∈ N) (huw : u ∈ Submodule.span (U c) {w})
    (hu : u ∈ wt c M μ) : u ∈ SG c N := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 huw
  rw [← ofSing_smul_vac w hw] at huN hu ⊢
  set φ := ofSing w hw
  obtain ⟨y, hyN, hyw, hye⟩ := exists_comp (Verma_wtSpanned c ν) (N.comap φ) μ
    (x := r • vac c ν) huN
  have h1 : φ (r • vac c ν) - φ y = 0 := by
    refine eq_zero_of_mem_wt (μ := μ) (Submodule.sub_mem _ hu (map_mem_wt φ hyw)) ?_
    rw [← map_sub]
    refine (show (⨆ ν', ⨆ (_ : ν' ≠ μ), wt c (Verma c ν) ν') ≤
      Submodule.comap (φ.restrictScalars ℂ) (⨆ ν', ⨆ (_ : ν' ≠ μ), wt c M ν') from
      iSup₂_le fun ν' hν' => ?_) hye
    exact le_trans (fun z hz => map_mem_wt φ hz) (Submodule.comap_mono (wt_le_iSup hν'))
  rw [sub_eq_zero.1 h1]
  have h2 := hV _ y hyN hyw
  refine (show SG c (N.comap φ) ≤ (SG c N).comap φ from Submodule.span_le.2 ?_) h2
  rintro v ⟨hv, κ, hvκ⟩
  exact mem_SG hv (map_mem_sing φ hvκ)

end Mod

theorem wt_Verma_eq_zero {c h μ : ℂ} (hμ : ∀ k : ℕ, h + k ≠ μ) {x : Verma c h}
    (hx : x ∈ wt c (Verma c h) μ) : x = 0 := by
  refine eq_zero_of_mem_wt hx ?_
  obtain ⟨u, rfl⟩ := exists_smul_vac x
  refine SetLike.le_def.1 (sup_le ?_ ?_) (smul_sing_mem (vac_sing c h) u)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact wt_le_iSup (by simpa using hμ 0) (mem_wt.2 (vac_sing c h).1)
  · exact iSup_le fun k => wt_le_iSup (by simpa using hμ (k + 1))

/-- uniqueness of singular vectors in each level (T3) -/
def Uniq (c h : ℂ) : Prop := ∀ (n : ℕ) (s t : Verma c h), s ∈ sing c (Verma c h) (h + n) →
  t ∈ sing c (Verma c h) (h + n) → s ≠ 0 → ∃ r : ℂ, t = r • s

/-- the radical is generated by at most two singular vectors (T1–T7) -/
def RadGen (c h : ℂ) : Prop := ∃ (m₁ m₂ : ℕ) (w₁ w₂ : Verma c h), 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
  w₁ ∈ sing c (Verma c h) (h + m₁) ∧ w₂ ∈ sing c (Verma c h) (h + m₂) ∧
  ∀ (n : ℕ) (u : Verma c h), u ∈ wt c (Verma c h) (h + n) →
    vac c h ∉ Submodule.span (U c) {u} →
    u ∈ Submodule.span (U c) {w₁} ⊔ Submodule.span (U c) {w₂}

/-- T8 -/
theorem FF_of_RadGen (c : ℂ) (hU : ∀ h, Uniq c h) (hR : ∀ h, RadGen c h) (h : ℂ) :
    FF c (Verma c h) := by
  have main : ∀ n : ℕ, ∀ h : ℂ, FFw c (Verma c h) (h + n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h N u huN huw
      by_cases hvac : vac c h ∈ Submodule.span (U c) {u}
      · have h1 : vac c h ∈ N :=
          (Submodule.span_le.2 (Set.singleton_subset_iff.2 huN)) hvac
        obtain ⟨r, rfl⟩ := exists_smul_vac u
        exact Submodule.smul_mem _ _ (mem_SG h1 (vac_sing c h))
      obtain ⟨m₁, m₂, w₁, w₂, hm₁, hm₂, hw₁, hw₂, hrad⟩ := hR h
      have hsub : ∀ (m : ℕ) (w : Verma c h), 1 ≤ m → w ∈ sing c (Verma c h) (h + m) →
          ∀ (N : Submodule (U c) (Verma c h)) (u : Verma c h), u ∈ N →
          u ∈ Submodule.span (U c) {w} → u ∈ wt c (Verma c h) (h + n) → u ∈ SG c N := by
        intro m w hm hw N u huN huw hu
        refine FFw_sub hw ?_ N huN huw hu
        by_cases hmn : m ≤ n
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
          have := ih j (by omega) (h + m)
          convert this using 1
          push_cast; ring
        · intro N' x _ hx
          rw [wt_Verma_eq_zero (fun k hk => ?_) hx]
          · exact Submodule.zero_mem _
          · have h2 : ((m + k : ℕ) : ℂ) = (n : ℂ) := by push_cast; linear_combination hk
            have := Nat.cast_injective h2
            omega
      have hw := Verma_wtSpanned c h
      have hLu : ∀ k : ℤ, 0 < k → L c k • u ∈ SG c N := by
        intro k hk
        have h1 := L_mem_wt k huw
        by_cases hkn : k ≤ n
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, (n : ℤ) = j + k := ⟨(n - k).toNat, by omega⟩
          refine ih j (by omega) h N _ (N.smul_mem _ huN) ?_
          convert h1 using 1
          have : (n : ℂ) = j + k := by exact_mod_cast hj
          rw [this]; ring
        · rw [wt_Verma_eq_zero (fun j hj => ?_) h1]
          · exact Submodule.zero_mem _
          · have h2 : ((j + k : ℤ) : ℂ) = ((n : ℤ) : ℂ) := by push_cast; linear_combination hj
            have := Int.cast_injective h2
            omega
      obtain ⟨a, ha, haw, b, hb, hbw, hab⟩ := mem_sup_wt hw _ _ (hrad n u huw hvac) huw
      -- the lifting step, for either summand
      have step : ∀ (P Q : Submodule (U c) (Verma c h)) (m : ℕ) (w x y : Verma c h), 1 ≤ m →
          w ∈ sing c (Verma c h) (h + m) → Q = Submodule.span (U c) {w} → x ∈ P → y ∈ Q →
          y ∈ wt c (Verma c h) (h + n) → u = x + y →
          ∃ s ∈ sing c (Verma c h) (h + n), s ∈ Q ∧ y - s ∈ SG c N ⊔ P := by
        intro P Q m w x y hm hws hQ hx hy hyw huxy
        have hB : ∀ k : ℤ, 0 < k → L c k • y ∈ (SG c N ⊔ P) ⊓ Q := by
          intro k hk
          refine ⟨?_, Q.smul_mem _ hy⟩
          have : L c k • y = L c k • u - L c k • x := by rw [huxy, smul_add]; abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left (hLu k hk))
            (Submodule.mem_sup_right (P.smul_mem _ hx))
        obtain ⟨s, hs, hys⟩ := lift_sing' ((SG c N ⊔ P) ⊓ Q)
          (hsub m w hm hws _ y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
            (hQ ▸ hy) hyw) hyw hB
        refine ⟨s, hs, ?_, hys.1⟩
        have := Q.sub_mem hy hys.2
        simpa using this
      -- finishing step
      have fin : ∀ (m : ℕ) (w : Verma c h), 1 ≤ m → w ∈ sing c (Verma c h) (h + m) →
          u ∈ SG c N ⊔ Submodule.span (U c) {w} → u ∈ SG c N := by
        intro m w hm hws hu
        obtain ⟨p, hp, hpw, z, hz, hzw, hpz⟩ := mem_sup_wt hw _ _ hu huw
        have hzN : z ∈ N := by
          have : z = u - p := by rw [hpz]; abel
          rw [this]; exact N.sub_mem huN (SG_le N hp)
        rw [hpz]
        exact Submodule.add_mem _ hp (hsub m w hm hws N z hzN hz hzw)
      obtain ⟨t, ht, htQ, hbt⟩ := step _ _ m₂ w₂ a b hm₂ hw₂ rfl ha hb hbw hab
      obtain ⟨s, hs, hsQ, has⟩ := step _ _ m₁ w₁ b a hm₁ hw₁ rfl hb ha haw
        (by rw [hab, add_comm])
      by_cases hs0 : s = 0
      · refine fin m₂ w₂ hm₂ hw₂ ?_
        rw [hs0, sub_zero] at has
        rw [hab]
        exact Submodule.add_mem _ has (Submodule.mem_sup_right hb)
      · obtain ⟨r, rfl⟩ := hU h n s t hs ht hs0
        refine fin m₁ w₁ hm₁ hw₁ ?_
        have h1 : r • s ∈ Submodule.span (U c) {w₁} := by
          rw [← algebraMap_smul (U c) r s]
          exact Submodule.smul_mem _ _ hsQ
        have h2 : b = (b - r • s) + r • s := by abel
        rw [hab]
        refine Submodule.add_mem _ (Submodule.mem_sup_right ha) ?_
        rw [h2]
        exact Submodule.add_mem _ hbt (Submodule.mem_sup_right h1)
  refine FF_of_FFw (Verma_wtSpanned c h) fun μ => ?_
  by_cases hμ : ∃ k : ℕ, h + k = μ
  · obtain ⟨k, rfl⟩ := hμ
    exact main k h
  · push Not at hμ
    intro N x _ hx
    rw [wt_Verma_eq_zero hμ hx]
    exact Submodule.zero_mem _

theorem main_of_RadGen (hU : ∀ c h, Uniq c h) (hR : ∀ c h, RadGen c h) :
    ∀ (c h₁ h₂ : ℂ) (N : Submodule (U c) (Verma c h₁ × Verma c h₂)),
      Submodule.span (U c) {v | v ∈ N ∧ Singular v} = N :=
  main_of_FF fun c h => FF_of_RadGen c (hU c) (hR c) h

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

/-- algebra maps out of `U c` -/
noncomputable def liftU {c : ℂ} {B : Type*} [Ring B] [Algebra ℂ B] (g : ℤ → B)
    (hg : ∀ m n : ℤ, g m * g n - g n * g m = ((m : ℂ) - n) • g (m + n) +
      (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : B) else 0)) : U c →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ g, by
    rintro x y ⟨m, n, rfl, rfl⟩
    have h1 : FreeAlgebra.lift ℂ g
        (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : Words) else 0) =
        (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : B) else 0) := by
      split_ifs
      · rw [map_smul, map_one]
      · rw [map_zero]
    rw [map_add, h1, map_sub, map_mul, map_mul, map_smul]
    simp only [X, FreeAlgebra.lift_ι_apply]
    exact hg m n⟩

theorem liftU_L {c : ℂ} {B : Type*} [Ring B] [Algebra ℂ B] (g : ℤ → B) (hg) (n : ℤ) :
    liftU (c := c) g hg (L c n) = g n := by
  unfold liftU L
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp only [X, FreeAlgebra.lift_ι_apply]

/-- complex-linear maps out of a cyclic module `U c ⧸ P` -/
noncomputable def liftC {c : ℂ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (P : Submodule (U c) (U c)) (f : U c →ₗ[ℂ] W) (hf : ∀ u ∈ P, f u = 0) :
    (U c ⧸ P) →ₗ[ℂ] W :=
  ((P.restrictScalars ℂ).liftQ f hf).comp
    (Submodule.Quotient.restrictScalarsEquiv ℂ P).symm.toLinearMap

theorem liftC_mk {c : ℂ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (P : Submodule (U c) (U c)) (f : U c →ₗ[ℂ] W) (hf : ∀ u ∈ P, f u = 0) (u : U c) :
    liftC P f hf (Submodule.Quotient.mk u) = f u := rfl

theorem smul_vac (c h : ℂ) (u : U c) : u • vac c h = Submodule.Quotient.mk u := by
  rw [vac, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- the vacuum functional, from the Fock module with background charge -/
theorem exists_eps (c h : ℂ) : ∃ e : Verma c h →ₗ[ℂ] ℂ, e (vac c h) = 1 ∧
    (∀ x, e (L c 0 • x) = h * e x) ∧ ∀ n : ℤ, n < 0 → ∀ x, e (L c n • x) = 0 := by
  obtain ⟨ℓ, hℓ⟩ := IsAlgClosed.exists_pow_nat_eq ((1 - c) / 12) (n := 2) (by norm_num)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (2 * h + ℓ ^ 2) (n := 2) (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β, β = ℓ + t := ⟨_, rfl⟩
  have hc : c = 1 - 12 * ℓ ^ 2 := by rw [hℓ]; ring
  have hh : h = β ^ 2 / 2 - ℓ * β := by rw [hβ]; linear_combination (-1 / 2) * ht
  let ρ : U c →ₐ[ℂ] VirFock.E := liftU (VirFock.Lf ℓ β) (by
    intro m n; rw [hc]; exact VirFock.virasoro ℓ β m n)
  have hρ : ∀ n, ρ (L c n) = VirFock.Lf ℓ β n := liftU_L _ _
  let K : Submodule (U c) (U c) :=
    { carrier := {u | ρ u 1 = 0}
      add_mem' := by
        intro a b ha hb
        change ρ (a + b) 1 = 0
        rw [map_add, LinearMap.add_apply, show ρ a 1 = 0 from ha, show ρ b 1 = 0 from hb, add_zero]
      zero_mem' := by
        change ρ 0 1 = 0
        rw [map_zero, LinearMap.zero_apply]
      smul_mem' := by
        intro r a ha
        change ρ (r * a) 1 = 0
        rw [map_mul, Module.End.mul_apply, show ρ a 1 = 0 from ha, map_zero] }
  have hK : highestWeightRelations c h ≤ K := by
    refine Submodule.span_le.2 ?_
    rintro x (rfl | ⟨n, hn, rfl⟩)
    · change ρ (L c 0 - algebraMap ℂ (U c) h) 1 = 0
      rw [map_sub, hρ, AlgHom.commutes, LinearMap.sub_apply, VirFock.Lf_zero_one, ← hh,
        Module.algebraMap_end_apply, sub_self]
    · change ρ (L c n) 1 = 0
      rw [hρ]; exact VirFock.Lf_pos_one ℓ β hn
  let f : U c →ₗ[ℂ] ℂ := VirFock.ev.comp ((LinearMap.applyₗ (1 : VirFock.V)).comp ρ.toLinearMap)
  have hf : ∀ u, f u = VirFock.ev (ρ u 1) := fun u => rfl
  refine ⟨liftC _ f fun u hu => ?_, ?_, fun x => ?_, fun n hn x => ?_⟩
  · rw [hf, show ρ u 1 = 0 from hK hu, map_zero]
  · rw [vac, liftC_mk, hf, map_one ρ, Module.End.one_apply, VirFock.ev_one]
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, liftC_mk, liftC_mk, hf, hf, smul_eq_mul, map_mul,
      Module.End.mul_apply, hρ, VirFock.ev_Lf_zero, ← hh]
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, liftC_mk, hf, smul_eq_mul, map_mul,
      Module.End.mul_apply, hρ, VirFock.ev_Lf_neg ℓ β hn]

noncomputable def eps (c h : ℂ) : Verma c h →ₗ[ℂ] ℂ := (exists_eps c h).choose

theorem eps_vac (c h : ℂ) : eps c h (vac c h) = 1 := (exists_eps c h).choose_spec.1

theorem eps_L0 {c h : ℂ} (x : Verma c h) : eps c h (L c 0 • x) = h * eps c h x :=
  (exists_eps c h).choose_spec.2.1 x

theorem eps_neg {c h : ℂ} {n : ℤ} (hn : n < 0) (x : Verma c h) : eps c h (L c n • x) = 0 :=
  (exists_eps c h).choose_spec.2.2 n hn x

theorem vac_ne_zero (c h : ℂ) : vac c h ≠ 0 := by
  intro h0
  have := eps_vac c h
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem eps_wt {c h μ : ℂ} (hμ : μ ≠ h) {x : Verma c h} (hx : x ∈ wt c (Verma c h) μ) :
    eps c h x = 0 := by
  have h1 := eps_L0 x
  rw [mem_wt.1 hx, map_smul, smul_eq_mul] at h1
  have h2 : (μ - h) * eps c h x = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hμ)

theorem eps_iSup {c h : ℂ} {x : Verma c h}
    (hx : x ∈ ⨆ ν, ⨆ (_ : ν ≠ h), wt c (Verma c h) ν) : eps c h x = 0 :=
  (show (⨆ ν, ⨆ (_ : ν ≠ h), wt c (Verma c h) ν) ≤ LinearMap.ker (eps c h) from
    iSup₂_le fun _ hν _ hz => eps_wt hν hz) hx

/-- `x = eps x • vac + (higher weights)` -/
theorem sub_eps_mem {c h : ℂ} (x : Verma c h) :
    x - eps c h x • vac c h ∈ ⨆ ν, ⨆ (_ : ν ≠ h), wt c (Verma c h) ν := by
  obtain ⟨u, hu⟩ := exists_smul_vac x
  have h1 := smul_sing_mem (vac_sing c h) u
  rw [← hu] at h1
  obtain ⟨y, hy, e, he, hx⟩ := Submodule.mem_sup.1 h1
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have he' := SetLike.le_def.1
    (iSup_le fun k : ℕ => wt_le_iSup (c := c) (M := Verma c h) (not_nat_succ h k)) he
  have h2 : eps c h x = r := by
    rw [← hx, map_add, map_smul, eps_vac, eps_iSup he', add_zero, smul_eq_mul, mul_one]
  rw [h2, ← hx, add_sub_cancel_left]
  exact he'

/-- the anti-automorphism `L n ↦ L (-n)` -/
noncomputable def tau (c : ℂ) : U c →ₐ[ℂ] (U c)ᵐᵒᵖ :=
  liftU (fun n => MulOpposite.op (L c (-n))) (by
    intro m n
    have h := L_comm c (-n) (-m)
    apply MulOpposite.unop_injective
    have h1 : MulOpposite.unop (if m + n = 0 then
        (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : (U c)ᵐᵒᵖ) else 0) =
        (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : U c) else 0) := by
      split_ifs <;> rfl
    have h2 : (if -n + -m = 0 then (c * (((-n : ℤ) : ℂ) ^ 3 - ((-n : ℤ) : ℂ)) / 12) • (1 : U c)
        else 0) = (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : U c) else 0) := by
      by_cases hmn : m + n = 0
      · rw [if_pos hmn, if_pos (by omega), show -n = m by omega]
      · rw [if_neg hmn, if_neg (by omega)]
    rw [h2, show -n + -m = -(m + n) by ring] at h
    rw [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_add,
      MulOpposite.unop_smul, h1]
    simp only [MulOpposite.unop_op]
    rw [h]
    have h3 : ((-n : ℤ) : ℂ) - ((-m : ℤ) : ℂ) = (m : ℂ) - n := by push_cast; ring
    rw [h3]
    abel)

theorem tau_L (c : ℂ) (n : ℤ) : (tau c (L c n)).unop = L c (-n) := by
  unfold tau
  rw [liftU_L]; rfl

theorem tau_mul (c : ℂ) (a b : U c) : (tau c (a * b)).unop = (tau c b).unop * (tau c a).unop := by
  rw [map_mul, MulOpposite.unop_mul]

/-- the form before passing to the quotient in the first variable -/
noncomputable def shapU (c h : ℂ) : U c →ₗ[ℂ] Verma c h →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u y => eps c h ((tau c u).unop • y))
    (fun u v y => by rw [map_add, MulOpposite.unop_add, add_smul, map_add])
    (fun r u y => by rw [map_smul (tau c) r u, MulOpposite.unop_smul, smul_assoc, map_smul])
    (fun u x y => by rw [smul_add, map_add])
    (fun r u y => by rw [smul_comm, map_smul])

theorem shapU_apply {c h : ℂ} (u : U c) (y : Verma c h) :
    shapU c h u y = eps c h ((tau c u).unop • y) := rfl

/-- the Shapovalov form -/
noncomputable def shap (c h : ℂ) : Verma c h →ₗ[ℂ] Verma c h →ₗ[ℂ] ℂ :=
  liftC _ (shapU c h) (by
    let K : Submodule (U c) (U c) :=
      { carrier := {u | ∀ y, shapU c h u y = 0}
        add_mem' := by
          intro a b ha hb y
          rw [map_add, LinearMap.add_apply, ha y, hb y, add_zero]
        zero_mem' := by intro y; rw [map_zero, LinearMap.zero_apply]
        smul_mem' := by
          intro r a ha y
          rw [smul_eq_mul, shapU_apply, tau_mul, mul_smul, ← shapU_apply]
          exact ha _ }
    have hK : highestWeightRelations c h ≤ K := by
      refine Submodule.span_le.2 ?_
      rintro x (rfl | ⟨n, hn, rfl⟩)
      · intro y
        rw [map_sub, LinearMap.sub_apply, shapU_apply, shapU_apply, tau_L, neg_zero, eps_L0,
          AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op, algebraMap_smul,
          map_smul, smul_eq_mul, sub_self]
      · intro y
        have hn' : (0 : ℤ) < n := hn
        rw [shapU_apply, tau_L, eps_neg (by omega)]
    intro u hu
    exact LinearMap.ext (hK hu))

theorem shap_smul_vac {c h : ℂ} (u : U c) (y : Verma c h) :
    shap c h (u • vac c h) y = eps c h ((tau c u).unop • y) := by
  rw [smul_vac]; rfl

theorem shap_vac {c h : ℂ} (y : Verma c h) : shap c h (vac c h) y = eps c h y := by
  have := shap_smul_vac (1 : U c) y
  rwa [one_smul, map_one, MulOpposite.unop_one, one_smul] at this

theorem shap_vac_vac (c h : ℂ) : shap c h (vac c h) (vac c h) = 1 := by
  rw [shap_vac, eps_vac]

theorem shap_smul {c h : ℂ} (a : U c) (x y : Verma c h) :
    shap c h (a • x) y = shap c h x ((tau c a).unop • y) := by
  obtain ⟨u, rfl⟩ := exists_smul_vac x
  rw [← mul_smul, shap_smul_vac, shap_smul_vac, tau_mul, mul_smul]

theorem shap_L {c h : ℂ} (n : ℤ) (x y : Verma c h) :
    shap c h (L c n • x) y = shap c h x (L c (-n) • y) := by
  rw [shap_smul, tau_L]

/-- different weights are orthogonal -/
theorem shap_orth {c h μ ν : ℂ} (hμν : μ ≠ ν) {x y : Verma c h}
    (hx : x ∈ wt c (Verma c h) μ) (hy : y ∈ wt c (Verma c h) ν) : shap c h x y = 0 := by
  have h1 := shap_L 0 x y
  rw [neg_zero, mem_wt.1 hx, mem_wt.1 hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul] at h1
  have h2 : (μ - ν) * shap c h x y = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hμν)

theorem shap_orth_iSup {c h μ : ℂ} {x y : Verma c h} (hx : x ∈ wt c (Verma c h) μ)
    (hy : y ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), wt c (Verma c h) ν) : shap c h x y = 0 :=
  (show (⨆ ν, ⨆ (_ : ν ≠ μ), wt c (Verma c h) ν) ≤ LinearMap.ker (shap c h x) from
    iSup₂_le fun _ hν _ hz => shap_orth (Ne.symm hν) hx hz) hy

theorem shap_vac_right {c h : ℂ} (x : Verma c h) : shap c h x (vac c h) = eps c h x := by
  have h1 : shap c h (x - eps c h x • vac c h) (vac c h) = 0 :=
    (show (⨆ ν, ⨆ (_ : ν ≠ h), wt c (Verma c h) ν) ≤
      LinearMap.ker ((shap c h).flip (vac c h)) from
      iSup₂_le fun _ hν _ hz => shap_orth hν hz (mem_wt.2 (vac_sing c h).1)) (sub_eps_mem x)
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, shap_vac_vac, smul_eq_mul,
    mul_one, sub_eq_zero] at h1
  exact h1

theorem shap_symm {c h : ℂ} (x y : Verma c h) : shap c h x y = shap c h y x := by
  let S : Submodule ℂ (Verma c h) :=
    { carrier := {y | ∀ x, shap c h x y = shap c h y x}
      add_mem' := by
        intro a b ha hb x
        rw [map_add, map_add, LinearMap.add_apply, ha x, hb x]
      zero_mem' := by intro x; rw [map_zero, map_zero, LinearMap.zero_apply]
      smul_mem' := by
        intro r a ha x
        rw [map_smul, map_smul, LinearMap.smul_apply, ha x] }
  obtain ⟨u, rfl⟩ := exists_smul_vac y
  refine smul_mem_of_L S (fun n z hz x => ?_) u (vac c h) (fun x => ?_) x
  · have h1 := shap_L (-n) x z
    rw [neg_neg] at h1
    rw [← h1, hz, shap_L]
  · rw [shap_vac_right, shap_vac]

/-- `u` generates a proper submodule iff it lies in the radical of the form -/
theorem vac_notMem_iff {c h : ℂ} (u : Verma c h) :
    vac c h ∉ Submodule.span (U c) {u} ↔ ∀ y, shap c h u y = 0 := by
  constructor
  · intro hv y
    by_contra hne
    apply hv
    obtain ⟨v, rfl⟩ := exists_smul_vac y
    rw [shap_symm, shap_smul_vac] at hne
    set z := (tau c v).unop • u with hz
    have hzu : z ∈ Submodule.span (U c) {u} :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    obtain ⟨y', hy', hyw, hye⟩ := exists_comp (Verma_wtSpanned c h) _ h hzu
    have h1 : eps c h y' = eps c h z := by
      have := eps_iSup hye
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    have h2 : y' - eps c h y' • vac c h = 0 :=
      eq_zero_of_mem_wt (μ := h) (Submodule.sub_mem _ hyw
        (Submodule.smul_mem _ _ (mem_wt.2 (vac_sing c h).1))) (sub_eps_mem y')
    have h3 : vac c h = algebraMap ℂ (U c) (eps c h z)⁻¹ • y' := by
      rw [sub_eq_zero.1 h2, h1, algebraMap_smul]
      exact (inv_smul_smul₀ hne (vac c h)).symm
    rw [h3]
    exact Submodule.smul_mem _ _ hy'
  · intro hu hv
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 hv
    have h1 : shap c h (v • u) (vac c h) = 0 := by rw [shap_smul]; exact hu _
    rw [hv, shap_vac_vac] at h1
    exact one_ne_zero h1

/-- radical criterion, tested inside one weight space -/
theorem vac_notMem_iff_wt {c h μ : ℂ} {u : Verma c h} (hu : u ∈ wt c (Verma c h) μ) :
    vac c h ∉ Submodule.span (U c) {u} ↔ ∀ y ∈ wt c (Verma c h) μ, shap c h u y = 0 := by
  rw [vac_notMem_iff]
  refine ⟨fun H y _ => H y, fun H y => ?_⟩
  obtain ⟨y', hy', e, he, rfl⟩ := split_wt (Verma_wtSpanned c h) μ y
  rw [map_add, H y' hy', shap_orth_iSup hu he, add_zero]

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

/-- `L_{-(k_1+1)} ⋯ L_{-(k_r+1)} vac` for `l = [k_1, …, k_r]` -/
noncomputable def word (c h : ℂ) (l : List ℕ) : Verma c h :=
  l.foldr (fun (k : ℕ) x => L c (-((k:ℤ)+1)) • x) (vac c h)

theorem word_cons (c h : ℂ) (k : ℕ) (l : List ℕ) :
    word c h (k :: l) = L c (-((k:ℤ)+1)) • word c h l := rfl

/-- span of the words of length `< N` -/
noncomputable def wordLt (c h : ℂ) (N : ℕ) : Submodule ℂ (Verma c h) :=
  Submodule.span ℂ {x | ∃ l : List ℕ, l.length < N ∧ word c h l = x}

theorem wordLt_mono (c h : ℂ) {N N' : ℕ} (hN : N ≤ N') : wordLt c h N ≤ wordLt c h N' :=
  Submodule.span_mono fun _ ⟨l, hl, e⟩ => ⟨l, by omega, e⟩

theorem L_mem_wordLt (c h : ℂ) (k N : ℕ) {x : Verma c h} (hx : x ∈ wordLt c h N) :
    L c (-((k:ℤ)+1)) • x ∈ wordLt c h (N + 1) := by
  unfold wordLt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact Submodule.subset_span ⟨k :: l, by simpa using hl, rfl⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

theorem word_perm (c h : ℂ) {l l' : List ℕ} (hl : l.Perm l') :
    word c h l - word c h l' ∈ wordLt c h l.length := by
  induction hl with
  | nil => rw [sub_self]; exact Submodule.zero_mem _
  | cons k _ ih =>
    rw [word_cons, word_cons, ← smul_sub]
    exact L_mem_wordLt c h k _ ih
  | swap a b l =>
    rw [word_cons, word_cons, word_cons, word_cons, L_comm_smul, if_neg (by omega), add_zero,
      add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b + a + 1) :: l, by simp, ?_⟩)
    rw [word_cons]
    congr 2
  | @trans l₁ l₂ l₃ h1 _ ih1 ih2 =>
    rw [← h1.length_eq] at ih2
    have := Submodule.add_mem _ ih1 ih2
    simpa using this

theorem pbw_span (c h : ℂ) : ⊤ ≤ Submodule.span ℂ
    (Set.range fun p : {l : List ℕ // l.Pairwise (· ≥ ·)} => word c h p.1) := by
  set S := Submodule.span ℂ
    (Set.range fun p : {l : List ℕ // l.Pairwise (· ≥ ·)} => word c h p.1)
  have key : ∀ N, wordLt c h N ≤ S := by
    intro N
    induction N with
    | zero => exact Submodule.span_le.2 (by rintro x ⟨l, hl, _⟩; omega)
    | succ N ih =>
      refine Submodule.span_le.2 ?_
      rintro x ⟨l, hl, rfl⟩
      have h1 := word_perm c h (List.perm_insertionSort (· ≥ ·) l).symm
      have h2 : word c h (l.insertionSort (· ≥ ·)) ∈ S :=
        Submodule.subset_span ⟨⟨_, List.pairwise_insertionSort (· ≥ ·) l⟩, rfl⟩
      have h3 := S.add_mem (ih (wordLt_mono c h (by omega) h1)) h2
      simpa using h3
  intro x _
  obtain ⟨u, rfl⟩ := exists_smul_vac x
  refine (Submodule.span_le.2 ?_ : negSpan c (vac c h) ≤ S) (smul_mem_negSpan (vac_sing c h) u)
  rintro x ⟨j, hj⟩
  have : ∃ l, word c h l = x := by
    induction hj with
    | base => exact ⟨[], rfl⟩
    | step j k x _ ih => obtain ⟨l, rfl⟩ := ih; exact ⟨k :: l, rfl⟩
  obtain ⟨l, rfl⟩ := this
  exact key (l.length + 1) (Submodule.subset_span ⟨l, by omega, rfl⟩)

/-- the Virasoro relations for a family of operators -/
def VirRel {W : Type*} [AddCommGroup W] [Module ℂ W] (c : ℂ) (T : ℤ → Module.End ℂ W) : Prop :=
  ∀ m n : ℤ, T m * T n - T n * T m = ((m:ℂ) - n) • T (m + n) +
    (if m + n = 0 then (c * ((m:ℂ)^3 - m) / 12) • 1 else 0)

/-- the algebra map from a family of operators satisfying the Virasoro relations -/
noncomputable def rep {W : Type*} [AddCommGroup W] [Module ℂ W] (c : ℂ) (T : ℤ → Module.End ℂ W)
    (hT : VirRel c T) :
    U c →ₐ[ℂ] Module.End ℂ W :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ T, by
    rintro _ _ ⟨m, n, rfl, rfl⟩
    have hX : ∀ k, FreeAlgebra.lift ℂ T (X k) = T k := fun k => FreeAlgebra.lift_ι_apply _ _
    rw [map_sub, map_mul, map_mul, map_add, map_smul, hX, hX, hX, hT]
    split_ifs
    · rw [map_smul, map_one]
    · rw [map_zero]⟩

theorem rep_L {W : Type*} [AddCommGroup W] [Module ℂ W] (c : ℂ) (T : ℤ → Module.End ℂ W)
    (hT : VirRel c T) (n : ℤ) : rep c T hT (L c n) = T n := by
  unfold rep L
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

/-- a relation between words in `Verma c h` holds for every highest weight vector -/
theorem word_rel {W : Type*} [AddCommGroup W] [Module ℂ W] (c h : ℂ) (T : ℤ → Module.End ℂ W)
    (hT : VirRel c T) (w : W) (hw0 : T 0 w = h • w) (hw : ∀ n : ℤ, 0 < n → T n w = 0)
    {ι : Type*} (s : Finset ι) (a : ι → ℂ) (f : ι → List ℕ)
    (hs : ∑ l ∈ s, a l • word c h (f l) = 0) :
    ∑ l ∈ s, a l • (f l).foldr (fun (k : ℕ) x => T (-((k:ℤ)+1)) x) w = 0 := by
  have h1 : ∀ x ∈ highestWeightRelations c h, rep c T hT x w = 0 := by
    intro x hx
    unfold highestWeightRelations at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨n, hn, rfl⟩
      · rw [map_sub, rep_L, AlgHom.commutes, LinearMap.sub_apply, hw0]
        simp
      · rw [rep_L]; exact hw n hn
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul u x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  let wU : List ℕ → U c := fun l => l.foldr (fun (k : ℕ) x => L c (-((k:ℤ)+1)) * x) 1
  have h2 : ∀ l, word c h l = Submodule.Quotient.mk (wU l) := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => rw [word_cons, ih]; rfl
  have h3 : ∀ l, rep c T hT (wU l) w = l.foldr (fun (k : ℕ) x => T (-((k:ℤ)+1)) x) w := by
    intro l
    induction l with
    | nil => simp [wU]
    | cons k l ih =>
      change rep c T hT (L c (-((k:ℤ)+1)) * wU l) w = _
      rw [map_mul, Module.End.mul_apply, ih, rep_L]; rfl
  have h4 : ∑ l ∈ s, a l • wU (f l) ∈ highestWeightRelations c h := by
    rw [← Submodule.Quotient.mk_eq_zero, ← hs]
    change (highestWeightRelations c h).mkQ.restrictScalars ℂ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, h2]; rfl
  have h5 := h1 _ h4
  rw [map_sum, LinearMap.sum_apply] at h5
  rw [← h5]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, LinearMap.smul_apply, h3]

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064 VirFock MvPolynomial
open scoped TensorProduct

theorem exists_charge (c h : ℂ) : ∃ ℓ β : ℂ, 1 - 12 * ℓ^2 = c ∧ β^2/2 - ℓ*β = h := by
  obtain ⟨ℓ, hℓ⟩ := IsAlgClosed.exists_pow_nat_eq ((1 - c)/12) (n := 2) (by norm_num)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ^2 + 2*h) (n := 2) (by norm_num)
  exact ⟨ℓ, ℓ + t, by rw [hℓ]; ring, by linear_combination ht / 2⟩

/-- tensor product of two Fock modules -/
noncomputable def TT (ℓ β ℓ' β' : ℂ) (n : ℤ) : Module.End ℂ (V ⊗[ℂ] V) :=
  LinearMap.rTensor V (Lf ℓ β n) + LinearMap.lTensor V (Lf ℓ' β' n)

theorem TT_tmul (ℓ β ℓ' β' : ℂ) (n : ℤ) (x y : V) :
    TT ℓ β ℓ' β' n (x ⊗ₜ y) = (Lf ℓ β n x) ⊗ₜ y + x ⊗ₜ (Lf ℓ' β' n y) := by
  simp [TT]

theorem TT_rel (ℓ β ℓ' β' : ℂ) :
    VirRel ((1 - 12*ℓ^2) + (1 - 12*ℓ'^2)) (TT ℓ β ℓ' β') := by
  intro m n
  refine TensorProduct.ext' fun x y => ?_
  have h1 := LinearMap.congr_fun (virasoro ℓ β m n) x
  have h2 := LinearMap.congr_fun (virasoro ℓ' β' m n) y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply] at h1 h2 ⊢
  simp only [TT_tmul, map_add]
  rw [show ∀ a p q b r s : V ⊗[ℂ] V, a + p + (q + b) - (r + q + (p + s)) = (a - r) + (b - s) by
    intros; abel, ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub, h1, h2]
  split_ifs
  · simp only [LinearMap.smul_apply, Module.End.one_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    module
  · simp only [LinearMap.zero_apply, add_zero, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add]

/-- words in the c = 1 Fock module of momentum `β` -/
noncomputable def fw (β : ℂ) (l : List ℕ) : V :=
  l.foldr (fun (k : ℕ) x => Lf 0 β (-((k:ℤ)+1)) x) 1

theorem fock_rel (c h β : ℂ) {ι : Type*} (s : Finset ι) (a : ι → ℂ) (f : ι → List ℕ)
    (hs : ∑ l ∈ s, a l • word c h (f l) = 0) : ∑ l ∈ s, a l • fw β (f l) = 0 := by
  obtain ⟨ℓ, b, hc, hh⟩ := exists_charge (c - 1) (h - β^2/2)
  have hrel : VirRel c (TT ℓ b 0 β) := by
    have := TT_rel ℓ b 0 β
    convert this using 1
    rw [hc]; ring
  have h1 := word_rel c h (TT ℓ b 0 β) hrel (1 ⊗ₜ 1)
    (by rw [TT_tmul, Lf_zero_one, Lf_zero_one, hh, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, ← add_smul]; congr 1; ring)
    (fun n hn => by rw [TT_tmul, Lf_pos_one _ _ hn, Lf_pos_one _ _ hn]; simp) s a f hs
  let q : V ⊗[ℂ] V →ₗ[ℂ] V := (TensorProduct.lid ℂ V).toLinearMap ∘ₗ LinearMap.rTensor V ev
  have hq : ∀ x y, q (x ⊗ₜ y) = ev x • y := fun x y => by simp [q]
  have hT : ∀ (k : ℕ) z, q (TT ℓ b 0 β (-((k:ℤ)+1)) z) = Lf 0 β (-((k:ℤ)+1)) (q z) := by
    intro k z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [TT_tmul, map_add, hq, hq, hq, ev_Lf_neg _ _ (by omega), zero_smul, zero_add, map_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hw : ∀ l : List ℕ,
      q (l.foldr (fun (k : ℕ) x => TT ℓ b 0 β (-((k:ℤ)+1)) x) (1 ⊗ₜ 1)) = fw β l := by
    intro l
    induction l with
    | nil => change q (1 ⊗ₜ 1) = 1; rw [hq, ev_one, one_smul]
    | cons k l ih => rw [List.foldr_cons, hT, ih]; rfl
  have h2 := congrArg q h1
  rw [map_sum, map_zero] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hw]

theorem a_ne (β : ℂ) {j : ℤ} (hj : j ≠ 0) : a β j = a 0 j := by
  rcases tri j with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact absurd rfl hj
  · rfl
  · rw [a_neg, a_neg]

/-- the dependence of the negative modes on the momentum is affine -/
theorem Lf_split (β : ℂ) (k : ℕ) (x : V) :
    Lf 0 β (-((k:ℤ)+1)) x = Lf 0 0 (-((k:ℤ)+1)) x + β • (MvPolynomial.X k * x) := by
  have hn : (-((k:ℤ)+1)) ≠ 0 := by omega
  rw [Lf_apply, Lf_apply, if_neg hn, if_neg hn, a_neg, a_neg, mu_apply]
  have : ∑ j ∈ Finset.Ioo (min 0 (-((k:ℤ)+1))) (max 0 (-((k:ℤ)+1))),
      a β j (a β (-((k:ℤ)+1) - j) x) =
      ∑ j ∈ Finset.Ioo (min 0 (-((k:ℤ)+1))) (max 0 (-((k:ℤ)+1))),
      a 0 j (a 0 (-((k:ℤ)+1) - j) x) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ioo] at hj
    rw [a_ne β (j := j) (by omega), a_ne β (j := -((k:ℤ)+1) - j) (by omega)]
  rw [this]
  module

theorem exists_poly (l : List ℕ) : ∃ P : Polynomial V,
    (∀ β : ℂ, P.eval (C β) = fw β l) ∧ (∀ i, l.length < i → P.coeff i = 0) ∧
      P.coeff l.length = (l.map (fun k => (MvPolynomial.X k : V))).prod := by
  classical
  induction l with
  | nil =>
    refine ⟨1, fun β => by rw [Polynomial.eval_one]; rfl, fun i hi => ?_, by simp⟩
    rw [Polynomial.coeff_one, if_neg]
    simp at hi; omega
  | cons k l ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    set A := Lf 0 0 (-((k:ℤ)+1))
    let Q : Polynomial V := ∑ i ∈ P.support, Polynomial.monomial i (A (P.coeff i))
    have hQ : ∀ i, Q.coeff i = A (P.coeff i) := by
      intro i
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' P.support i]
      split_ifs with hi
      · rfl
      · rw [Polynomial.notMem_support_iff.1 hi, map_zero]
    refine ⟨Q + Polynomial.X * (Polynomial.C (MvPolynomial.X k) * P), fun β => ?_,
      fun i hi => ?_, ?_⟩
    · have h4 : ∀ (v : V) (i : ℕ), v * (C β)^i = β^i • v := fun v i => by
        rw [← map_pow, mul_comm, ← smul_eq_C_mul]
      have h5 : Q.eval (C β) = A (fw β l) := by
        rw [← h1, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_monomial, h4, h4, map_smul]
      rw [Polynomial.eval_add, h5, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, h1]
      change _ = Lf 0 β (-((k:ℤ)+1)) (fw β l)
      rw [Lf_split β k (fw β l), smul_eq_C_mul]
    · rw [List.length_cons] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Polynomial.coeff_add, hQ, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        h2 _ (by omega), h2 _ (by omega), map_zero, mul_zero, add_zero]
    · rw [List.length_cons, Polynomial.coeff_add, hQ, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, h2 _ (by omega), h3, map_zero, zero_add, List.map_cons,
        List.prod_cons]

/-- exponent vector of a word -/
noncomputable def ex (l : List ℕ) : ℕ →₀ ℕ := (l.map (fun k => Finsupp.single k 1)).sum

theorem prod_X (l : List ℕ) :
    (l.map (fun k => (MvPolynomial.X k : V))).prod = monomial (ex l) 1 := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    change monomial (Finsupp.single k 1) 1 * monomial (ex l) 1 = _
    rw [monomial_mul, one_mul]
    simp [ex]

theorem ex_apply (l : List ℕ) (k : ℕ) : ex l k = l.count k := by
  classical
  induction l with
  | nil => rfl
  | cons j l ih =>
    have : ex (j :: l) = Finsupp.single j 1 + ex l := by simp [ex]
    rw [this, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply, add_comm]
    simp

theorem ex_inj {l l' : List ℕ} (hl : l.Pairwise (· ≥ ·)) (hl' : l'.Pairwise (· ≥ ·))
    (h : ex l = ex l') : l = l' := by
  have h1 : l.Perm l' := by
    rw [List.perm_iff_count]
    intro k
    rw [← ex_apply, ← ex_apply, h]
  exact h1.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hl hl'

theorem pbw_indep (c h : ℂ) : LinearIndependent ℂ
    (fun p : {l : List ℕ // l.Pairwise (· ≥ ·)} => word c h p.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hs
  by_contra hcon
  push Not at hcon
  obtain ⟨i, his, hi⟩ := hcon
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image (s.filter fun p => g p ≠ 0)
    (fun p => p.1.length) ⟨i, Finset.mem_filter.2 ⟨his, hi⟩⟩
  rw [Finset.mem_filter] at hp₀
  choose P hP1 hP2 hP3 using exists_poly
  let R : Polynomial V := ∑ p ∈ s, Polynomial.C (C (g p)) * P p.1
  have hR : R = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot R
      ((Set.infinite_range_of_injective (C_injective ℕ ℂ)).mono ?_)
    rintro _ ⟨β, rfl⟩
    change R.eval (C β) = 0
    rw [Polynomial.eval_finsetSum, ← fock_rel c h β s g (fun p => p.1) hs]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP1, smul_eq_C_mul]
  have h1 : (R.coeff p₀.1.length).coeff (ex p₀.1) = 0 := by rw [hR]; simp
  rw [Polynomial.finsetSum_coeff, coeff_sum, Finset.sum_eq_single p₀] at h1
  · rw [Polynomial.coeff_C_mul, coeff_C_mul, hP3, prod_X, coeff_monomial, if_pos rfl,
      mul_one] at h1
    exact hp₀.2 h1
  · intro p hp hne
    rw [Polynomial.coeff_C_mul, coeff_C_mul]
    by_cases hg : g p = 0
    · rw [hg, zero_mul]
    · have h2 := hmax p (Finset.mem_filter.2 ⟨hp, hg⟩)
      rcases h2.lt_or_eq with h3 | h3
      · rw [hP2 _ _ h3, coeff_zero, mul_zero]
      · rw [← h3, hP3, prod_X, coeff_monomial, if_neg, mul_zero]
        exact fun h4 => hne (Subtype.ext (ex_inj p.2 p₀.2 h4))
  · exact fun h2 => absurd hp₀.1 h2

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section T3

theorem alg_aux {M : Type*} [AddCommGroup M] [Module ℂ M] (a1 a2 a3 : M) (j n : ℂ) :
    a1 + (j + j + 1) • a2 - ((2 * j + 1) * (n + 1)) • a3 =
      a1 - (2 * j + 1) • n • a3 + (2 * j + 1) • (a2 - a3) := by module

variable {c h : ℂ}

theorem zs (x : Verma c h) : (0:ℂ) • x = 0 := zero_smul ℂ x

variable (c h) in
/-- span of words with at most `a` letters `L₋₁` -/
def Fil (a : ℕ) : Submodule ℂ (Verma c h) :=
  Submodule.span ℂ {x | ∃ l : List ℕ, l.count 0 ≤ a ∧ word c h l = x}

theorem word_mem_Fil {l : List ℕ} {a : ℕ} (hl : l.count 0 ≤ a) : word c h l ∈ Fil c h a :=
  Submodule.subset_span ⟨l, hl, rfl⟩

theorem Fil_mono {a b : ℕ} (hab : a ≤ b) : Fil c h a ≤ Fil c h b :=
  Submodule.span_mono fun _ ⟨l, hl, hx⟩ => ⟨l, hl.trans hab, hx⟩

theorem Fil_step (k : ℕ) {a b : ℕ} (hab : ∀ l : List ℕ, l.count 0 ≤ a → (k :: l).count 0 ≤ b)
    {x : Verma c h} (hx : x ∈ Fil c h a) : L c (-((k:ℤ)+1)) • x ∈ Fil c h b := by
  unfold Fil at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [← word_cons]; exact word_mem_Fil (hab l hl)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

theorem Fil_neg {k : ℕ} (hk : k ≠ 0) {a : ℕ} {x : Verma c h} (hx : x ∈ Fil c h a) :
    L c (-((k:ℤ)+1)) • x ∈ Fil c h a :=
  Fil_step k (fun l hl => by rw [List.count_cons_of_ne hk]; exact hl) hx

theorem Fil_any (k : ℕ) {a : ℕ} {x : Verma c h} (hx : x ∈ Fil c h a) :
    L c (-((k:ℤ)+1)) • x ∈ Fil c h (a + 1) :=
  Fil_step k (fun l hl => by
    have := List.count_cons (a := 0) (b := k) (l := l)
    rw [this]; split_ifs <;> omega) hx

/-- moving a mode past the first letter of a word -/
theorem L_word_cons (n : ℤ) (i : ℕ) (l : List ℕ) :
    L c n • word c h (i :: l) = L c (-((i:ℤ)+1)) • L c n • word c h l +
      ((n:ℂ) + i + 1) • L c (n - (i + 1)) • word c h l +
      (if n = i + 1 then (c * ((n : ℂ) ^ 3 - n) / 12) • word c h l else 0) := by
  rw [word_cons, L_comm_smul]
  have h1 : ((n:ℂ) - ((-((i:ℤ)+1) : ℤ) : ℂ)) = (n:ℂ) + i + 1 := by push_cast; ring
  have h2 : n + -((i:ℤ)+1) = n - (i + 1) := by ring
  have h3 : (n + -((i:ℤ)+1) = 0) ↔ (n = i + 1) := by omega
  rw [h1, if_congr h3 rfl rfl, h2]

theorem L_neg_one_word (l : List ℕ) :
    L c (-1) • word c h l - word c h (l ++ [0]) ∈ Fil c h (l.count 0) := by
  induction l with
  | nil =>
    have : L c (-1) • word c h [] - word c h ([] ++ [0]) = 0 := by
      change L c (-1) • word c h [] - L c (-(((0:ℕ):ℤ)+1)) • word c h [] = 0
      norm_num
    rw [this]; exact Submodule.zero_mem _
  | cons i l ih =>
    have hc : l.count 0 ≤ (i :: l).count 0 := List.count_le_count_cons
    rw [L_word_cons, if_neg (by omega), add_zero, List.cons_append, word_cons]
    have e : L c (-((i:ℤ)+1)) • L c (-1) • word c h l + (((-1 : ℤ):ℂ) + i + 1) •
        L c (-1 - ((i:ℤ) + 1)) • word c h l - L c (-((i:ℤ)+1)) • word c h (l ++ [0]) =
        L c (-((i:ℤ)+1)) • (L c (-1) • word c h l - word c h (l ++ [0])) +
        (i:ℂ) • word c h ((i+1) :: l) := by
      rw [smul_sub, word_cons]
      have h1 : (((-1 : ℤ):ℂ) + i + 1) = (i:ℂ) := by push_cast; ring
      have h2 : (-1 - ((i:ℤ) + 1)) = -(((i+1 : ℕ):ℤ)+1) := by push_cast; ring
      rw [h1, h2]; abel
    rw [e]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (word_mem_Fil ?_))
    · exact Fil_step i (fun l' hl' => by
        rw [List.count_cons, List.count_cons]; omega) ih
    · rw [List.count_cons_of_ne (by omega)]; exact hc

/-- nonnegative modes raise the number of `L₋₁` by at most one -/
theorem L_nonneg_word (l : List ℕ) : ∀ n : ℕ, L c n • word c h l ∈ Fil c h (l.count 0 + 1) := by
  induction l with
  | nil =>
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := (vac_sing c h).1
      change L c 0 • vac c h ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (word_mem_Fil (l := []) (by simp))
    · change L c n • vac c h ∈ _
      rw [(vac_sing c h).2 n (by exact_mod_cast hn)]; exact Submodule.zero_mem _
  | cons i l ih =>
    intro n
    have hc : l.count 0 ≤ (i :: l).count 0 := List.count_le_count_cons
    rw [L_word_cons]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)) ?_
    · exact Fil_step i (fun l' hl' => by
        rw [List.count_cons, List.count_cons]; omega) (ih n)
    · by_cases hni : i + 1 ≤ n
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hni
        have : (((i + 1 + m : ℕ) : ℤ) - (i + 1)) = m := by push_cast; ring
        rw [this]
        exact Fil_mono (by omega) (ih m)
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, i = n + m := ⟨i - n, by omega⟩
        have : ((n : ℤ) - (i + 1)) = -((m:ℤ)+1) := by rw [hm]; push_cast; ring
        rw [this]
        exact Fil_mono (by omega) (Fil_any m (word_mem_Fil le_rfl))
    · split_ifs
      · exact Submodule.smul_mem _ _ (word_mem_Fil (by omega))
      · exact Submodule.zero_mem _

/-- on powers of `L₋₁` nonnegative modes do not raise the number of `L₋₁` -/
theorem L_nonneg_zeros (l : List ℕ) (hl : ∀ x ∈ l, x = 0) :
    ∀ n : ℕ, L c n • word c h l ∈ Fil c h (l.count 0) := by
  induction l with
  | nil =>
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · change L c 0 • vac c h ∈ _
      rw [(vac_sing c h).1]
      exact Submodule.smul_mem _ _ (word_mem_Fil (l := []) (by simp))
    · change L c n • vac c h ∈ _
      rw [(vac_sing c h).2 n (by exact_mod_cast hn)]; exact Submodule.zero_mem _
  | cons i l ih =>
    intro n
    obtain rfl : i = 0 := hl i (by simp)
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hc : (0 :: l).count 0 = l.count 0 + 1 := by simp
    rw [L_word_cons, hc]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Fil_any 0 (ih' n))
      (Submodule.smul_mem _ _ ?_)) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : (((0:ℕ):ℤ) - (((0:ℕ):ℤ) + 1)) = -(((0:ℕ):ℤ)+1) := by norm_num
        rw [this]
        exact Fil_any 0 (word_mem_Fil le_rfl)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have : (((m + 1 : ℕ):ℤ) - (((0:ℕ):ℤ) + 1)) = m := by push_cast; ring
        rw [this]
        exact Fil_mono (by omega) (ih' m)
    · split_ifs
      · exact Submodule.smul_mem _ _ (word_mem_Fil (by omega))
      · exact Submodule.zero_mem _

/-- the leading term of `L_j` on a sorted word whose nonzero letters are `≥ j` -/
theorem L_lead {j : ℕ} (hj : 1 ≤ j) (l : List ℕ) (hs : l.Pairwise (· ≥ ·))
    (hl : ∀ x ∈ l, x = 0 ∨ j ≤ x) :
    L c j • word c h l - ((2 * (j:ℂ) + 1) * (l.count j : ℕ)) • word c h (l.erase j ++ [0]) ∈
      Fil c h (l.count 0) := by
  induction l with
  | nil =>
    have : L c j • word c h [] = 0 := (vac_sing c h).2 j (by exact_mod_cast hj)
    have h0 : ((List.count j ([] : List ℕ) : ℕ) : ℂ) = 0 := by simp
    rw [this, h0, mul_zero, zs, sub_zero]
    exact Submodule.zero_mem _
  | cons i l ih =>
    have hs' := List.pairwise_cons.1 hs
    have ih' := ih hs'.2 fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rcases hl i (by simp) with rfl | hi
    · have hz : ∀ x ∈ (0 :: l), x = 0 := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact Nat.le_zero.1 (hs'.1 x hx)
      have h0 : (0 :: l).count j = 0 := List.count_eq_zero.2 fun hm => by
        have := hz j hm; omega
      rw [h0, Nat.cast_zero, mul_zero, zs, sub_zero]
      exact L_nonneg_zeros (c := c) (h := h) (0 :: l) hz j
    · have hi0 : i ≠ 0 := by omega
      have hc : (i :: l).count 0 = l.count 0 := List.count_cons_of_ne hi0
      rw [hc, L_word_cons, if_neg (by omega), add_zero]
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · -- `i = j`
        rw [List.erase_cons_head, List.count_cons_self]
        have h1 : ((j:ℤ) - ((j:ℤ) + 1)) = -1 := by ring
        have h2 := L_neg_one_word (c := c) (h := h) l
        have h3 : ((l.count j : ℕ) : ℂ) • word c h (j :: (l.erase j ++ [0])) =
            ((l.count j : ℕ) : ℂ) • word c h (l ++ [0]) := by
          by_cases hjl : j ∈ l
          · congr 2
            cases l with
            | nil => simp at hjl
            | cons a l =>
              have ha : a = j := by
                refine le_antisymm (hs'.1 a (by simp)) ?_
                rcases List.mem_cons.1 hjl with h | h
                · exact h.le
                · exact (List.pairwise_cons.1 hs'.2).1 j h
              subst ha
              rw [List.erase_cons_head]; rfl
          · rw [List.count_eq_zero.2 hjl, Nat.cast_zero, zs, zs]
        rw [h1]
        have e : L c (-((j:ℤ)+1)) • L c j • word c h l + (((j:ℤ):ℂ) + j + 1) • L c (-1) • word c h l -
            ((2 * (j:ℂ) + 1) * ((l.count j + 1 : ℕ):ℂ)) • word c h (l ++ [0]) =
            L c (-((j:ℤ)+1)) • (L c j • word c h l -
              ((2 * (j:ℂ) + 1) * (l.count j : ℕ)) • word c h (l.erase j ++ [0])) +
            (2 * (j:ℂ) + 1) • (L c (-1) • word c h l - word c h (l ++ [0])) := by
          rw [smul_sub, smul_comm (L c (-((j:ℤ)+1))) _ (word c h (l.erase j ++ [0])), ← word_cons,
            mul_smul _ ((l.count j : ℕ):ℂ) (word c h (j :: (l.erase j ++ [0]))), h3]
          rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
          generalize L c (-((j:ℤ)+1)) • L c j • word c h l = a1
          generalize L c (-1) • word c h l = a2
          generalize word c h (l ++ [0]) = a3
          generalize ((l.count j : ℕ) : ℂ) = n1
          exact alg_aux a1 a2 a3 j n1
        rw [e]
        exact Submodule.add_mem _ (Fil_neg hi0 ih') (Submodule.smul_mem _ _ h2)
      · rw [List.erase_cons_tail (by simpa using (by omega : i ≠ j)),
          List.count_cons_of_ne (by omega : i ≠ j)]
        obtain ⟨m, hm⟩ : ∃ m : ℕ, i = j + 1 + m := ⟨i - j - 1, by omega⟩
        have h1 : ((j:ℤ) - ((i:ℤ) + 1)) = -(((m+1:ℕ):ℤ)+1) := by rw [hm]; push_cast; ring
        have e : L c (-((i:ℤ)+1)) • L c j • word c h l + (((j:ℤ):ℂ) + i + 1) •
            L c ((j:ℤ) - ((i:ℤ) + 1)) • word c h l -
            ((2 * (j:ℂ) + 1) * (l.count j : ℕ)) • word c h (i :: l.erase j ++ [0]) =
            L c (-((i:ℤ)+1)) • (L c j • word c h l -
              ((2 * (j:ℂ) + 1) * (l.count j : ℕ)) • word c h (l.erase j ++ [0])) +
            (((j:ℤ):ℂ) + i + 1) • L c ((j:ℤ) - ((i:ℤ) + 1)) • word c h l := by
          rw [smul_sub, smul_comm (L c (-((i:ℤ)+1))) _ (word c h (l.erase j ++ [0])), ← word_cons,
            List.cons_append]
          abel
        rw [e, h1]
        exact Submodule.add_mem _ (Fil_neg hi0 ih') (Submodule.smul_mem _ _
          (Fil_neg (by omega) (word_mem_Fil le_rfl)))

theorem L0_word (l : List ℕ) :
    word c h l ∈ wt c (Verma c h) (h + ((l.map (· + 1)).sum : ℕ)) := by
  induction l with
  | nil =>
    change vac c h ∈ _
    simpa using mem_wt.2 (vac_sing c h).1
  | cons i l ih =>
    have := L_mem_wt (-((i:ℤ)+1)) ih
    rw [word_cons]
    convert this using 1
    rw [List.map_cons, List.sum_cons]
    push_cast
    ring

variable (c h) in
noncomputable def pbw : Module.Basis {l : List ℕ // l.Pairwise (· ≥ ·)} ℂ (Verma c h) :=
  Module.Basis.mk (pbw_indep c h) (pbw_span c h)

theorem pbw_apply (p : {l : List ℕ // l.Pairwise (· ≥ ·)}) : pbw c h p = word c h p.1 := by
  simp [pbw]

theorem repr_word (p : {l : List ℕ // l.Pairwise (· ≥ ·)}) :
    (pbw c h).repr (word c h p.1) = Finsupp.single p 1 := by
  rw [← pbw_apply, Module.Basis.repr_self]

/-- coordinates of a weight vector vanish outside its weight -/
theorem repr_wt {μ : ℂ} {x : Verma c h} (hx : x ∈ wt c (Verma c h) μ)
    (p : {l : List ℕ // l.Pairwise (· ≥ ·)}) (hp : (pbw c h).repr x p ≠ 0) :
    h + ((p.1.map (· + 1)).sum : ℕ) = μ := by
  have key : ∀ y : Verma c h, (pbw c h).repr (L c 0 • y) p =
      (h + ((p.1.map (· + 1)).sum : ℕ)) * (pbw c h).repr y p := by
    intro y
    have h2 : (Finsupp.lapply p ∘ₗ (pbw c h).repr.toLinearMap ∘ₗ
        (Algebra.lsmul ℂ ℂ (Verma c h) (L c 0))) =
        (h + ((p.1.map (· + 1)).sum : ℕ)) • (Finsupp.lapply p ∘ₗ (pbw c h).repr.toLinearMap) := by
      refine (pbw c h).ext fun q => ?_
      change (pbw c h).repr (L c 0 • pbw c h q) p =
        (h + ((p.1.map (· + 1)).sum : ℕ)) * (pbw c h).repr (pbw c h q) p
      rw [pbw_apply, mem_wt.1 (L0_word q.1), map_smul, repr_word, Finsupp.smul_apply, smul_eq_mul]
      by_cases hqp : q = p
      · subst hqp; rfl
      · rw [Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero, mul_zero]
    exact LinearMap.congr_fun h2 y
  have h1 := key x
  rw [mem_wt.1 hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  exact (mul_right_cancel₀ hp h1).symm

end T3

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section T3b

variable {c h : ℂ}

variable (c h) in
/-- span of sorted words with at most `a` letters `L₋₁` and length at most `n` -/
def SL (a n : ℕ) : Submodule ℂ (Verma c h) :=
  Submodule.span ℂ {x | ∃ l : List ℕ, l.Pairwise (· ≥ ·) ∧ l.count 0 ≤ a ∧ l.length ≤ n ∧
    word c h l = x}

theorem SL_mono {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) : SL c h a m ≤ SL c h b n :=
  Submodule.span_mono fun _ ⟨l, h1, h2, h3, h4⟩ => ⟨l, h1, h2.trans hab, h3.trans hmn, h4⟩

theorem word_mem_SL {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) {a n : ℕ} (ha : l.count 0 ≤ a)
    (hn : l.length ≤ n) : word c h l ∈ SL c h a n := Submodule.subset_span ⟨l, hs, ha, hn, rfl⟩

theorem ins_sorted (k : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l.orderedInsert (· ≥ ·) k).Pairwise (· ≥ ·) := List.Pairwise.orderedInsert k l hl

/-- inserting a negative mode into a sorted word -/
theorem ins_word (n : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≥ ·) → l.length = n → ∀ k : ℕ,
    L c (-((k:ℤ)+1)) • word c h l - word c h (l.orderedInsert (· ≥ ·) k) ∈
      SL c h (l.count 0) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hn k
    cases l with
    | nil =>
      rw [List.orderedInsert_nil, word_cons, sub_self]; exact Submodule.zero_mem _
    | cons i w =>
      by_cases hki : k ≥ i
      · rw [List.orderedInsert_cons_of_le _ _ hki, word_cons _ _ k, sub_self]
        exact Submodule.zero_mem _
      · have hw := (List.pairwise_cons.1 hl).2
        have hi0 : i ≠ 0 := by omega
        have hwn : w.length < n := by rw [← hn]; simp
        have hc : (i :: w).count 0 = w.count 0 := List.count_cons_of_ne hi0
        rw [List.orderedInsert_of_not_le _ _ hki, word_cons _ _ i (w.orderedInsert _ _), hc,
          L_word_cons, if_neg (by omega), add_zero]
        -- an `L₋ₘ₋₁`, `m ≥ 1`, maps `SL a w.length` to `SL a n`
        have up : ∀ m : ℕ, m ≠ 0 → ∀ x ∈ SL c h (w.count 0) w.length,
            L c (-((m:ℤ)+1)) • x ∈ SL c h (w.count 0) n := by
          intro m hm x hx
          unfold SL at hx
          induction hx using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨l', h1, h2, h3, rfl⟩ := hx
            have h4 := ih l'.length (by omega) l' h1 rfl m
            have h5 : word c h (l'.orderedInsert (· ≥ ·) m) ∈ SL c h (w.count 0) n := by
              refine word_mem_SL (ins_sorted m h1) ?_ ?_
              · rw [(List.perm_orderedInsert _ m l').count_eq, List.count_cons_of_ne hm]
                exact h2
              · rw [List.orderedInsert_length]; omega
            have h6 := Submodule.add_mem _ (SL_mono h2 (by omega) h4) h5
            rwa [sub_add_cancel] at h6
          | zero => rw [smul_zero]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
          | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx
        have h7 := up i hi0 _ (ih w.length hwn w hw rfl k)
        have h8 := up (k + i + 1) (by omega) _ (word_mem_SL (c := c) (h := h) hw le_rfl le_rfl)
        have h9 : (-((k:ℤ)+1) - ((i:ℤ)+1)) = -(((k+i+1 : ℕ):ℤ)+1) := by push_cast; ring
        rw [h9, add_sub_right_comm, ← smul_sub]
        exact Submodule.add_mem _ h7 (Submodule.smul_mem _ _ h8)

theorem straight (l : List ℕ) : word c h l ∈ SL c h (l.count 0) l.length := by
  induction l with
  | nil => exact word_mem_SL List.Pairwise.nil le_rfl le_rfl
  | cons k l ih =>
    rw [word_cons]
    have main : ∀ x ∈ SL c h (l.count 0) l.length,
        L c (-((k:ℤ)+1)) • x ∈ SL c h ((k :: l).count 0) (k :: l).length := by
      intro x hx
      unfold SL at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l', h1, h2, h3, rfl⟩ := hx
        have hle : (k :: l').count 0 ≤ (k :: l).count 0 := by
          rw [List.count_cons, List.count_cons]; omega
        have h4 := ins_word (c := c) (h := h) l'.length l' h1 rfl k
        have h5 : word c h (l'.orderedInsert (· ≥ ·) k) ∈
            SL c h ((k :: l).count 0) (k :: l).length := by
          refine word_mem_SL (ins_sorted k h1) ?_ ?_
          · rw [(List.perm_orderedInsert _ k l').count_eq]; exact hle
          · rw [List.orderedInsert_length, List.length_cons]; omega
        have h6 := Submodule.add_mem _ (SL_mono (List.count_le_count_cons.trans hle)
          (by rw [List.length_cons]; omega) h4) h5
        rwa [sub_add_cancel] at h6
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx
    exact main _ ih

theorem repr_Fil {a : ℕ} (q : {l : List ℕ // l.Pairwise (· ≥ ·)}) (hq : a < q.1.count 0)
    {x : Verma c h} (hx : x ∈ Fil c h a) : (pbw c h).repr x q = 0 := by
  have key : Fil c h a ≤ LinearMap.ker (Finsupp.lapply q ∘ₗ (pbw c h).repr.toLinearMap) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    refine (Submodule.span_le.2 ?_ : SL c h (l.count 0) l.length ≤ _) (straight l)
    rintro _ ⟨l', h1, h2, _, rfl⟩
    change (pbw c h).repr (word c h l') q = 0
    rw [repr_word ⟨l', h1⟩, Finsupp.single_eq_of_ne]
    rintro rfl
    exact absurd h2 (by simp only at hq; omega)
  exact key hx

/-- a singular vector without pure powers of `L₋₁` vanishes -/
theorem sing_eq_zero {μ : ℂ} {s : Verma c h} (hs : s ∈ sing c (Verma c h) μ)
    (h0 : ∀ p : {l : List ℕ // l.Pairwise (· ≥ ·)}, (∀ x ∈ p.1, x = 0) →
      (pbw c h).repr s p = 0) : s = 0 := by
  classical
  by_contra hne
  set f := (pbw c h).repr s with hf
  have hfne : f.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h1 => hne ((pbw c h).repr.map_eq_zero_iff.1 h1)
  obtain ⟨pm, hpm, hmax⟩ := Finset.exists_max_image f.support (fun p => p.1.count 0) hfne
  set a := pm.1.count 0 with ha
  let J : Finset ℕ := (f.support.filter fun p => p.1.count 0 = a).biUnion
    fun p => p.1.toFinset.erase 0
  have hJ : J.Nonempty := by
    have h1 : ¬ ∀ x ∈ pm.1, x = 0 := fun h1 => Finsupp.mem_support_iff.1 hpm (h0 pm h1)
    push Not at h1
    obtain ⟨x, hx, hx0⟩ := h1
    exact ⟨x, Finset.mem_biUnion.2 ⟨pm, Finset.mem_filter.2 ⟨hpm, rfl⟩,
      Finset.mem_erase.2 ⟨hx0, List.mem_toFinset.2 hx⟩⟩⟩
  obtain ⟨j, hjJ, hjmin⟩ : ∃ j ∈ J, ∀ x ∈ J, j ≤ x :=
    ⟨J.min' hJ, J.min'_mem hJ, fun x hx => J.min'_le x hx⟩
  obtain ⟨p0, hp0, hjp0⟩ := Finset.mem_biUnion.1 hjJ
  obtain ⟨hp0s, hp0a⟩ := Finset.mem_filter.1 hp0
  obtain ⟨hj0, hjp0⟩ := Finset.mem_erase.1 hjp0
  rw [List.mem_toFinset] at hjp0
  have hqs : ∀ p : {l : List ℕ // l.Pairwise (· ≥ ·)},
      (p.1.erase j ++ [0]).Pairwise (· ≥ ·) := fun p =>
    List.pairwise_append.2 ⟨p.2.sublist (List.erase_sublist), List.pairwise_singleton _ _,
      fun x _ y hy => by rw [List.mem_singleton.1 hy]; exact Nat.zero_le _⟩
  let q0 : {l : List ℕ // l.Pairwise (· ≥ ·)} := ⟨p0.1.erase j ++ [0], hqs p0⟩
  have hq0 : a < q0.1.count 0 := by
    change a < (p0.1.erase j ++ [0]).count 0
    rw [List.count_append, List.count_erase_of_ne (Ne.symm hj0), hp0a]
    simp
  let φ : Verma c h →ₗ[ℂ] ℂ := Finsupp.lapply q0 ∘ₗ (pbw c h).repr.toLinearMap
  have hφ : ∀ p ∈ f.support, φ (L c j • word c h p.1) =
      if p = p0 then (2 * (j:ℂ) + 1) * (p0.1.count j : ℕ) else 0 := by
    intro p hp
    by_cases hpa : p.1.count 0 = a
    · have h1 := L_lead (c := c) (h := h) (Nat.one_le_iff_ne_zero.2 hj0) p.1 p.2 (fun x hx => by
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr (hjmin x (Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hp, hpa⟩,
            Finset.mem_erase.2 ⟨hx0, List.mem_toFinset.2 hx⟩⟩)))
      have h2 : φ (L c j • word c h p.1) = ((2 * (j:ℂ) + 1) * (p.1.count j : ℕ)) *
          φ (word c h (p.1.erase j ++ [0])) := by
        have h3 : φ _ = 0 := repr_Fil q0 (hpa ▸ hq0) h1
        rw [map_sub, φ.map_smul, smul_eq_mul] at h3
        exact sub_eq_zero.1 h3
      have h4 : φ (word c h (p.1.erase j ++ [0])) =
          if (⟨p.1.erase j ++ [0], hqs p⟩ : {l : List ℕ // l.Pairwise (· ≥ ·)}) = q0
            then 1 else 0 := by
        change (pbw c h).repr (word c h (p.1.erase j ++ [0])) q0 = _
        rw [repr_word ⟨_, hqs p⟩, Finsupp.single_apply]
      rw [h2, h4]
      by_cases hpp : p = p0
      · subst hpp; rw [if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg hpp]
        by_cases hjp : j ∈ p.1
        · rw [if_neg, mul_zero]
          intro h5
          have h6 : p.1.erase j = p0.1.erase j := List.append_cancel_right (Subtype.ext_iff.1 h5)
          have h7 : p.1.Perm p0.1 := (List.perm_cons_erase hjp).trans
            ((h6 ▸ List.Perm.refl _ : (j :: p.1.erase j).Perm (j :: p0.1.erase j)).trans
              (List.perm_cons_erase hjp0).symm)
          exact hpp (Subtype.ext (h7.eq_of_pairwise
            (fun a b _ _ h1 h2 => le_antisymm h2 h1) p.2 p0.2))
        · rw [List.count_eq_zero.2 hjp, Nat.cast_zero, mul_zero, zero_mul]
    · have h1 : p.1.count 0 + 1 ≤ a := by
        have := hmax p hp
        omega
      rw [if_neg (fun h2 => hpa (by rw [h2]; exact hp0a))]
      exact repr_Fil q0 (by omega) (L_nonneg_word p.1 j)
  have hsum : s = ∑ p ∈ f.support, f p • word c h p.1 := by
    have h1 := (pbw c h).linearCombination_repr s
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun p _ => by rw [pbw_apply]
  have h1 : φ (L c j • s) = 0 := by
    rw [hs.2 j (by omega), map_zero]
  rw [hsum, Finset.smul_sum, map_sum] at h1
  have h2 : ∀ p ∈ f.support, φ (L c j • f p • word c h p.1) =
      if p = p0 then f p0 * ((2 * (j:ℂ) + 1) * (p0.1.count j : ℕ)) else 0 := by
    intro p hp
    rw [smul_comm, φ.map_smul, hφ p hp, smul_eq_mul]
    split_ifs with h3
    · rw [h3]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' f.support p0, if_pos hp0s] at h1
  have h3 : ((p0.1.count j : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (List.count_pos_iff.2 hjp0).ne'
  have h4 : (2 * (j:ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  exact mul_ne_zero (Finsupp.mem_support_iff.1 hp0s) (mul_ne_zero h4 h3) h1

/-- T3: singular vectors are unique in each level -/
theorem uniq (c h : ℂ) : Uniq c h := by
  intro n s t hs ht hs0
  let z : {l : List ℕ // l.Pairwise (· ≥ ·)} :=
    ⟨List.replicate n 0, List.pairwise_replicate.2 (Or.inr le_rfl)⟩
  have crit : ∀ x ∈ sing c (Verma c h) (h + n), (pbw c h).repr x z = 0 → x = 0 := by
    intro x hx hxz
    refine sing_eq_zero hx fun p hp => ?_
    by_contra hne
    have h1 := repr_wt (mem_wt.2 hx.1) p hne
    have h2 : p.1 = List.replicate p.1.length 0 := List.eq_replicate_of_mem hp
    have h3 : p.1.length = n := by
      rw [h2, List.map_replicate, List.sum_replicate] at h1
      have := add_left_cancel h1
      have h4 := Nat.cast_injective this
      simpa using h4
    apply hne
    have : p = z := Subtype.ext (by rw [h2, h3])
    rw [this]; exact hxz
  have hsz : (pbw c h).repr s z ≠ 0 := fun h1 => hs0 (crit s hs h1)
  refine ⟨(pbw c h).repr t z / (pbw c h).repr s z, ?_⟩
  rw [← sub_eq_zero]
  refine crit _ (Submodule.sub_mem _ ht (Submodule.smul_mem _ _ hs)) ?_
  rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hsz,
    sub_self]

end T3b

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section Gram

/-- polynomials in `c = X 0` and `h = X 1` -/
abbrev PR := MvPolynomial (Fin 2) ℂ

/-- formal combinations of words with coefficients polynomial in `(c, h)` -/
abbrev PW := List ℕ →₀ PR

noncomputable def pt (c h : ℂ) : PR →+* ℂ := MvPolynomial.eval ![c, h]

@[simp] theorem pt_X0 (c h : ℂ) : pt c h (MvPolynomial.X 0) = c := by simp [pt]
@[simp] theorem pt_X1 (c h : ℂ) : pt c h (MvPolynomial.X 1) = h := by simp [pt]
@[simp] theorem pt_C (c h r : ℂ) : pt c h (MvPolynomial.C r) = r := by simp [pt]

theorem v_add_smul {c h : ℂ} (r s : ℂ) (x : Verma c h) : (r + s) • x = r • x + s • x :=
  add_smul r s x
theorem v_smul_zero {c h : ℂ} (r : ℂ) : r • (0 : Verma c h) = 0 := smul_zero (A := Verma c h) r
theorem v_smul_add {c h : ℂ} (r : ℂ) (x y : Verma c h) : r • (x + y) = r • x + r • y :=
  smul_add (A := Verma c h) r x y
theorem v_mul_smul {c h : ℂ} (r s : ℂ) (x : Verma c h) : (r * s) • x = r • s • x :=
  mul_smul r s x
theorem v_one_smul {c h : ℂ} (x : Verma c h) : (1 : ℂ) • x = x := one_smul ℂ x

noncomputable def evl (c h : ℂ) (l : List ℕ) : PR →+ Verma c h where
  toFun p := pt c h p • word c h l
  map_zero' := by rw [map_zero, zs]
  map_add' p q := by rw [map_add, v_add_smul]

/-- evaluation of a formal combination in the Verma module -/
noncomputable def ev (c h : ℂ) : PW →+ Verma c h := Finsupp.liftAddHom (evl c h)

theorem ev_single (c h : ℂ) (l : List ℕ) (p : PR) :
    ev c h (Finsupp.single l p) = pt c h p • word c h l := by
  simp only [ev, Finsupp.liftAddHom_apply_single]; rfl

theorem ev_smul (c h : ℂ) (p : PR) (w : PW) : ev c h (p • w) = pt c h p • ev c h w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, v_smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, v_smul_add]
  | single l q => rw [Finsupp.smul_single, ev_single, ev_single, smul_eq_mul, map_mul, v_mul_smul]

noncomputable def consW (i : ℕ) : PW →ₗ[PR] PW := Finsupp.lmapDomain PR PR (List.cons i)

theorem ev_consW (c h : ℂ) (i : ℕ) (w : PW) :
    ev c h (consW i w) = L c (-((i:ℤ)+1)) • ev c h w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]
  | single l q =>
    rw [consW, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ev_single, ev_single,
      word_cons, smul_comm]

/-- the action of `L n` on a word, with coefficients polynomial in `(c, h)` -/
noncomputable def act : List ℕ → ℤ → PW
  | [], n => if n < 0 then Finsupp.single [(-n-1).toNat] 1
      else if n = 0 then Finsupp.single [] (MvPolynomial.X 1) else 0
  | i :: l, n => consW i (act l n) + (MvPolynomial.C ((n:ℂ) + i + 1) : PR) • act l (n - (i + 1)) +
      (if n = i + 1 then Finsupp.single l
        (MvPolynomial.X 0 * MvPolynomial.C (((n:ℂ)^3 - n) / 12)) else 0)

theorem ev_act (c h : ℂ) (l : List ℕ) : ∀ n : ℤ, ev c h (act l n) = L c n • word c h l := by
  induction l with
  | nil =>
    intro n
    unfold act
    split_ifs with h1 h2
    · rw [ev_single, map_one, v_one_smul]
      have : n = -(((-n-1).toNat : ℤ) + 1) := by omega
      conv_rhs => rw [this]
      rfl
    · rw [ev_single, pt_X1, h2]
      exact (vac_sing c h).1.symm
    · rw [map_zero]
      exact ((vac_sing c h).2 n (by omega)).symm
  | cons i l ih =>
    intro n
    rw [L_word_cons, act, map_add, map_add, ev_consW, ih, ev_smul, ih, pt_C]
    congr 1
    split_ifs
    · rw [ev_single, map_mul, pt_X0, pt_C, mul_div_assoc]
    · rw [map_zero]

noncomputable def actW (n : ℤ) : PW →ₗ[PR] PW := Finsupp.linearCombination PR fun l => act l n

theorem ev_actW (c h : ℂ) (n : ℤ) (w : PW) : ev c h (actW n w) = L c n • ev c h w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]
  | single l q =>
    rw [actW, Finsupp.linearCombination_single, ev_smul, ev_act, ev_single, smul_comm]

/-- the Gram pairing of a word with a formal combination, as a polynomial in `(c, h)` -/
noncomputable def gram : List ℕ → PW →ₗ[PR] PR
  | [] => Finsupp.lapply []
  | k :: l => gram l ∘ₗ actW ((k:ℤ) + 1)

theorem eps_word (c h : ℂ) (l : List ℕ) : eps c h (word c h l) = if l = [] then 1 else 0 := by
  cases l with
  | nil => rw [if_pos rfl]; exact eps_vac c h
  | cons k l => rw [if_neg (by simp), word_cons]; exact eps_neg (by omega) _

theorem pt_gram (c h : ℂ) (l : List ℕ) :
    ∀ w : PW, pt c h (gram l w) = shap c h (word c h l) (ev c h w) := by
  induction l with
  | nil =>
    intro w
    have h0 : shap c h (word c h []) (ev c h w) = eps c h (ev c h w) := shap_vac _
    rw [h0]
    clear h0
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single l q =>
      rw [ev_single, (eps c h).map_smul, eps_word]
      change pt c h (Finsupp.single l q []) = _
      by_cases hl : l = []
      · subst hl; rw [Finsupp.single_eq_same, if_pos rfl, smul_eq_mul, mul_one]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hl), if_neg hl, map_zero, smul_zero]
  | cons k l ih =>
    intro w
    change pt c h (gram l (actW _ w)) = _
    rw [ih, ev_actW, word_cons, shap_L, neg_neg]

/-- entries of the Gram matrix are evaluations of fixed polynomials in `(c, h)` -/
theorem pt_gram_word (c h : ℂ) (l l' : List ℕ) :
    pt c h (gram l (Finsupp.single l' 1)) = shap c h (word c h l) (word c h l') := by
  rw [pt_gram, ev_single, map_one, v_one_smul]

end Gram

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section GramDeg

/-- sorted words of total degree `n` -/
abbrev P (n : ℕ) := {l : List ℕ // l.Pairwise (· ≥ ·) ∧ (l.map (· + 1)).sum = n}

def toPart (n : ℕ) (l : P n) : n.Partition where
  parts := (l.1.map (· + 1) : List ℕ)
  parts_pos := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hi)
    exact Nat.succ_pos a
  parts_sum := by rw [Multiset.sum_coe]; exact l.2.2

theorem toPart_bij (n : ℕ) : Function.Bijective (toPart n) := by
  constructor
  · intro l l' hll
    have h1 : (l.1.map (· + 1)).Perm (l'.1.map (· + 1)) :=
      Multiset.coe_eq_coe.1 (congrArg Nat.Partition.parts hll)
    have h2 : l.1.Perm l'.1 := (List.map_perm_map_iff (fun a b h => Nat.succ_injective h)).1 h1
    exact Subtype.ext (h2.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) l.2.1 l'.2.1)
  · intro p
    let m : List ℕ := (p.parts.toList.map (· - 1)).insertionSort (· ≥ ·)
    have h0 : (p.parts.toList.map (· - 1)).map (· + 1) = p.parts.toList := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id p.parts.toList]
      refine List.map_congr_left fun x hx => ?_
      have := p.parts_pos (Multiset.mem_toList.1 hx)
      simp only [Function.comp_apply, id_eq]
      omega
    have hm : (m.map (· + 1)).Perm p.parts.toList := by
      have := (List.perm_insertionSort (· ≥ ·) (p.parts.toList.map (· - 1))).map (· + 1)
      rwa [h0] at this
    refine ⟨⟨m, List.pairwise_insertionSort _ _, ?_⟩, ?_⟩
    · rw [hm.sum_eq, Multiset.sum_toList]; exact p.parts_sum
    · refine Nat.Partition.ext ?_
      exact (Multiset.coe_eq_coe.2 hm).trans (Multiset.coe_toList _)

/-- sorted words of degree `n` are the partitions of `n` -/
noncomputable def PEquiv (n : ℕ) : P n ≃ n.Partition := Equiv.ofBijective _ (toPart_bij n)

noncomputable instance (n : ℕ) : Fintype (P n) := Fintype.ofEquiv _ (PEquiv n).symm

theorem card_P (n : ℕ) : Fintype.card (P n) = Fintype.card n.Partition :=
  Fintype.card_congr (PEquiv n)

theorem PEquiv_card (n : ℕ) (l : P n) : (PEquiv n l).parts.card = l.1.length := by
  change Multiset.card ((l.1.map (· + 1) : List ℕ) : Multiset ℕ) = _
  rw [Multiset.coe_card, List.length_map]

/-- the Gram matrix in level `n`, with entries polynomial in `(c, h)` -/
noncomputable def Gm (n : ℕ) : Matrix (P n) (P n) PR := fun l l' =>
  gram l.1 (Finsupp.single l'.1 1)

end GramDeg

section Deg

/-- combinations in which (degree in `h`) + (length of the word) is at most `d` -/
noncomputable def FW (d : ℕ) : AddSubmonoid PW where
  carrier := {w | ∀ l, w l = 0 ∨ (w l).degreeOf 1 + l.length ≤ d}
  zero_mem' := fun _ => Or.inl rfl
  add_mem' := by
    intro v w hv hw l
    rw [Finsupp.add_apply]
    rcases hv l with h1 | h1
    · rw [h1, zero_add]; exact hw l
    · rcases hw l with h2 | h2
      · rw [h2, add_zero]; exact Or.inr h1
      · have := MvPolynomial.degreeOf_add_le (1 : Fin 2) (v l) (w l)
        right; omega

theorem FW_mono {d e : ℕ} (h : d ≤ e) {w : PW} (hw : w ∈ FW d) : w ∈ FW e := fun l =>
  (hw l).imp id fun h1 => h1.trans h

theorem single_mem_FW {l : List ℕ} {p : PR} {d : ℕ} (h : p.degreeOf 1 + l.length ≤ d) :
    Finsupp.single l p ∈ FW d := by
  intro l'
  by_cases hl : l' = l
  · subst hl; rw [Finsupp.single_eq_same]; exact Or.inr h
  · exact Or.inl (Finsupp.single_eq_of_ne hl)

theorem smul_mem_FW {p : PR} {w : PW} {d e : ℕ} (hw : w ∈ FW d) (h : p.degreeOf 1 + d ≤ e) :
    p • w ∈ FW e := by
  intro l
  rw [Finsupp.smul_apply, smul_eq_mul]
  rcases hw l with h1 | h1
  · left; rw [h1, mul_zero]
  · right
    have := MvPolynomial.degreeOf_mul_le (1 : Fin 2) p (w l)
    omega

theorem consW_mem_FW (i : ℕ) {w : PW} {d : ℕ} (hw : w ∈ FW d) : consW i w ∈ FW (d + 1) := by
  intro l
  rw [consW, Finsupp.lmapDomain_apply]
  by_cases hl : l ∈ Set.range (List.cons i)
  · obtain ⟨t, rfl⟩ := hl
    rw [Finsupp.mapDomain_apply List.cons_injective]
    refine (hw t).imp id fun h1 => ?_
    rw [List.length_cons]; omega
  · exact Or.inl (Finsupp.mapDomain_of_notMem_range _ _ hl)

theorem act_mem_FW (l : List ℕ) : ∀ n : ℤ,
    act l n ∈ FW (l.length + 1) ∧ (0 < n → act l n ∈ FW l.length) := by
  induction l with
  | nil =>
    intro n
    unfold act
    refine ⟨?_, fun hn => ?_⟩
    · split_ifs
      · exact single_mem_FW (by simp [MvPolynomial.degreeOf_one])
      · exact single_mem_FW (by simp [MvPolynomial.degreeOf_X])
      · exact AddSubmonoid.zero_mem _
    · rw [if_neg (by omega), if_neg (by omega)]; exact AddSubmonoid.zero_mem _
  | cons i l ih =>
    intro n
    have h2 : (MvPolynomial.C ((n:ℂ) + i + 1) : PR) • act l (n - (i + 1)) ∈ FW (l.length + 1) :=
      smul_mem_FW (ih _).1 (by rw [MvPolynomial.degreeOf_C]; omega)
    have h3 : (if n = i + 1 then Finsupp.single l
        (MvPolynomial.X 0 * MvPolynomial.C (((n:ℂ)^3 - n) / 12) : PR) else 0) ∈
        FW (l.length + 1) := by
      split_ifs
      · refine single_mem_FW ?_
        have h4 := MvPolynomial.degreeOf_mul_le (1 : Fin 2) (MvPolynomial.X 0 : PR)
          (MvPolynomial.C (((n:ℂ)^3 - n) / 12))
        have h5 : (MvPolynomial.X 0 : PR).degreeOf 1 = 0 := by simp [MvPolynomial.degreeOf_X]
        rw [MvPolynomial.degreeOf_C, h5] at h4
        omega
      · exact AddSubmonoid.zero_mem _
    rw [act, List.length_cons]
    exact ⟨add_mem (add_mem (consW_mem_FW i (ih n).1) (FW_mono (by omega) h2))
        (FW_mono (by omega) h3),
      fun hn => add_mem (add_mem (consW_mem_FW i ((ih n).2 hn)) h2) h3⟩

theorem actW_mem_FW {n : ℤ} (hn : 0 < n) {w : PW} {d : ℕ} (hw : w ∈ FW d) :
    actW n w ∈ FW d := by
  rw [actW, Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun l _ => ?_
  rcases hw l with h1 | h1
  · rw [h1, zero_smul]; exact AddSubmonoid.zero_mem _
  · exact smul_mem_FW ((act_mem_FW l n).2 hn) h1

/-- the degree in `h` of a Gram entry is at most the length of the second word -/
theorem degreeOf_gram (l : List ℕ) : ∀ {w : PW} {d : ℕ}, w ∈ FW d →
    (gram l w).degreeOf 1 ≤ d := by
  induction l with
  | nil =>
    intro w d hw
    change (w []).degreeOf 1 ≤ d
    rcases hw [] with h1 | h1
    · rw [h1, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
    · exact le_trans (Nat.le_add_right _ _) h1
  | cons k l ih =>
    intro w d hw
    exact ih (actW_mem_FW (by omega) hw)

theorem degreeOf_gram_word (l l' : List ℕ) :
    (gram l (Finsupp.single l' 1)).degreeOf 1 ≤ l'.length :=
  degreeOf_gram l (single_mem_FW (by rw [MvPolynomial.degreeOf_one, zero_add]))

theorem gram_symm (l l' : List ℕ) :
    gram l (Finsupp.single l' 1) = gram l' (Finsupp.single l 1) := by
  refine MvPolynomial.funext fun x => ?_
  have h1 := pt_gram_word (x 0) (x 1) l l'
  have h2 := pt_gram_word (x 0) (x 1) l' l
  rw [shap_symm, ← h2] at h1
  have h3 : (![x 0, x 1] : Fin 2 → ℂ) = x := by ext i; fin_cases i <;> rfl
  simpa only [pt, h3] using h1

/-- the degree in `h` of a Gram entry is at most the length of either word -/
theorem degreeOf_gram_min (l l' : List ℕ) :
    (gram l (Finsupp.single l' 1)).degreeOf 1 ≤ min l.length l'.length :=
  le_min (gram_symm l l' ▸ degreeOf_gram_word l' l) (degreeOf_gram_word l l')

end Deg

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section Lead

/-- combinations with coefficients of degree `0` in `h`, words of length at most `d` -/
noncomputable def ZW (d : ℕ) : AddSubmonoid PW where
  carrier := {w | ∀ l, w l = 0 ∨ ((w l).degreeOf 1 = 0 ∧ l.length ≤ d)}
  zero_mem' := fun _ => Or.inl rfl
  add_mem' := by
    intro v w hv hw l
    rw [Finsupp.add_apply]
    rcases hv l with h1 | h1
    · rw [h1, zero_add]; exact hw l
    · rcases hw l with h2 | h2
      · rw [h2, add_zero]; exact Or.inr h1
      · have := MvPolynomial.degreeOf_add_le (1 : Fin 2) (v l) (w l)
        exact Or.inr ⟨by omega, h1.2⟩

/-- lower order terms: total degree below `d`, or degree `0` in `h` -/
noncomputable def EW (d : ℕ) : AddSubmonoid PW where
  carrier := {w | ∀ l, w l = 0 ∨ ((w l).degreeOf 1 + l.length + 1 ≤ d ∨
    ((w l).degreeOf 1 = 0 ∧ l.length ≤ d))}
  zero_mem' := fun _ => Or.inl rfl
  add_mem' := by
    intro v w hv hw l
    rw [Finsupp.add_apply]
    rcases hv l with h1 | h1
    · rw [h1, zero_add]; exact hw l
    · rcases hw l with h2 | h2
      · rw [h2, add_zero]; exact Or.inr h1
      · have := MvPolynomial.degreeOf_add_le (1 : Fin 2) (v l) (w l)
        right; omega

theorem ZW_le_EW (d : ℕ) : ZW d ≤ EW d := fun _ hw l => (hw l).imp id Or.inr

theorem FW_le_EW (d : ℕ) : FW d ≤ EW (d + 1) := fun _ hw l =>
  (hw l).imp id fun h => Or.inl (by omega)

theorem C_smul_apply (r : ℂ) (w : PW) (l : List ℕ) :
    w l = 0 ∧ ((MvPolynomial.C r : PR) • w) l = 0 ∨
      (((MvPolynomial.C r : PR) • w) l).degreeOf 1 ≤ (w l).degreeOf 1 := by
  right
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact MvPolynomial.degreeOf_C_mul_le _ _ _

theorem C_smul_ZW (r : ℂ) {w : PW} {d : ℕ} (hw : w ∈ ZW d) :
    (MvPolynomial.C r : PR) • w ∈ ZW d := fun l => by
  rcases hw l with h | h
  · left; rw [Finsupp.smul_apply, h, smul_zero]
  · rcases C_smul_apply r w l with h1 | h1
    · exact Or.inl h1.2
    · exact Or.inr ⟨by omega, h.2⟩

theorem C_smul_EW (r : ℂ) {w : PW} {d : ℕ} (hw : w ∈ EW d) :
    (MvPolynomial.C r : PR) • w ∈ EW d := fun l => by
  rcases hw l with h | h
  · left; rw [Finsupp.smul_apply, h, smul_zero]
  · rcases C_smul_apply r w l with h1 | h1
    · exact Or.inl h1.2
    · right; omega

theorem consW_cases (i : ℕ) (w : PW) (l : List ℕ) :
    consW i w l = 0 ∨ ∃ t, l = i :: t ∧ consW i w l = w t := by
  rw [consW, Finsupp.lmapDomain_apply]
  by_cases hl : l ∈ Set.range (List.cons i)
  · obtain ⟨t, rfl⟩ := hl
    exact Or.inr ⟨t, rfl, Finsupp.mapDomain_apply List.cons_injective _ _⟩
  · exact Or.inl (Finsupp.mapDomain_of_notMem_range _ _ hl)

theorem consW_ZW (i : ℕ) {w : PW} {d : ℕ} (hw : w ∈ ZW d) : consW i w ∈ ZW (d + 1) := fun l => by
  rcases consW_cases i w l with h | ⟨t, rfl, h⟩
  · exact Or.inl h
  · rw [h, List.length_cons]
    exact (hw t).imp id fun h => ⟨h.1, by omega⟩

theorem consW_EW (i : ℕ) {w : PW} {d : ℕ} (hw : w ∈ EW d) : consW i w ∈ EW (d + 1) := fun l => by
  rcases consW_cases i w l with h | ⟨t, rfl, h⟩
  · exact Or.inl h
  · rw [h, List.length_cons]
    exact (hw t).imp id fun h => by omega

theorem act_neg_ZW (l : List ℕ) : ∀ n : ℤ, n < 0 → act l n ∈ ZW (l.length + 1) := by
  induction l with
  | nil =>
    intro n hn l'
    unfold act
    rw [if_pos hn]
    by_cases h : l' = [(-n-1).toNat]
    · subst h; rw [Finsupp.single_eq_same]
      exact Or.inr ⟨MvPolynomial.degreeOf_one _, by simp⟩
    · exact Or.inl (Finsupp.single_eq_of_ne h)
  | cons i l ih =>
    intro n hn
    rw [act, if_neg (by omega), add_zero, List.length_cons]
    refine add_mem (consW_ZW i (ih n hn)) (C_smul_ZW _ fun l' => ?_)
    exact (ih (n - (i+1)) (by omega) l').imp id fun h => ⟨h.1, by omega⟩

theorem consW_single (i : ℕ) (l : List ℕ) (p : PR) :
    consW i (Finsupp.single l p) = Finsupp.single (i :: l) p := by
  rw [consW, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem act_zero_ZW (l : List ℕ) :
    act l 0 - Finsupp.single l (MvPolynomial.X 1) ∈ ZW (l.length + 1) := by
  induction l with
  | nil =>
    unfold act
    rw [if_neg (by omega), if_pos rfl, sub_self]; exact AddSubmonoid.zero_mem _
  | cons i l ih =>
    rw [act, if_neg (by omega), add_zero, List.length_cons, add_sub_right_comm, ← consW_single,
      ← map_sub]
    refine add_mem (consW_ZW i ih) (C_smul_ZW _ fun l' => ?_)
    exact (act_neg_ZW l (0 - (i+1)) (by omega) l').imp id fun h => ⟨h.1, by omega⟩

/-- the `h`-leading part of `L_{k+1}` on a sorted word -/
theorem act_lead (k : ℕ) (l : List ℕ) (hs : l.Pairwise (· ≥ ·)) :
    act l ((k:ℤ) + 1) - (MvPolynomial.C (2 * ((k:ℂ) + 1) * (l.count k : ℕ)) : PR) •
      Finsupp.single (l.erase k) (MvPolynomial.X 1) ∈ EW l.length := by
  induction l with
  | nil =>
    unfold act
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  | cons i l ih =>
    have hs' := List.pairwise_cons.1 hs
    have ih' := consW_EW i (ih hs'.2)
    rw [map_sub, map_smul, consW_single] at ih'
    rw [act, List.length_cons]
    by_cases hik : i = k
    · subst hik
      have h1 : ((i:ℤ) + 1 - (i + 1)) = 0 := by ring
      have h2 : (MvPolynomial.C (2 * ((i:ℂ) + 1) * (l.count i : ℕ)) : PR) •
          Finsupp.single (i :: l.erase i) (MvPolynomial.X 1 : PR) =
          (MvPolynomial.C (2 * ((i:ℂ) + 1) * (l.count i : ℕ)) : PR) •
          Finsupp.single l (MvPolynomial.X 1 : PR) := by
        by_cases hil : i ∈ l
        · congr 2
          cases l with
          | nil => simp at hil
          | cons a l =>
            have ha : a = i := by
              refine le_antisymm (hs'.1 a (by simp)) ?_
              rcases List.mem_cons.1 hil with h | h
              · exact h.le
              · exact (List.pairwise_cons.1 hs'.2).1 i h
            subst ha
            rw [List.erase_cons_head]
        · rw [List.count_eq_zero.2 hil]; simp
      rw [h2] at ih'
      rw [if_pos rfl, h1, List.erase_cons_head, List.count_cons_self]
      have h3 := C_smul_EW ((((i:ℤ)+1 : ℤ):ℂ) + i + 1) (ZW_le_EW _ (act_zero_ZW l))
      have h4 : Finsupp.single l (MvPolynomial.X 0 *
          MvPolynomial.C (((((i:ℤ)+1 : ℤ):ℂ)^3 - (((i:ℤ)+1 : ℤ):ℂ)) / 12) : PR) ∈
          EW (l.length + 1) := by
        intro l'
        by_cases hl : l' = l
        · subst hl
          rw [Finsupp.single_eq_same]
          have h4 := MvPolynomial.degreeOf_mul_le (1 : Fin 2) (MvPolynomial.X 0 : PR)
            (MvPolynomial.C (((((i:ℤ)+1 : ℤ):ℂ)^3 - (((i:ℤ)+1 : ℤ):ℂ)) / 12))
          have h5 : (MvPolynomial.X 0 : PR).degreeOf 1 = 0 := by simp [MvPolynomial.degreeOf_X]
          rw [MvPolynomial.degreeOf_C, h5] at h4
          right; right; omega
        · exact Or.inl (Finsupp.single_eq_of_ne hl)
      have h6 := add_mem (add_mem ih' h3) h4
      convert h6 using 1
      have h7 : (MvPolynomial.C (2 * ((i:ℂ) + 1) * ((l.count i + 1 : ℕ):ℂ)) : PR) =
          MvPolynomial.C (2 * ((i:ℂ) + 1) * (l.count i : ℕ)) +
          MvPolynomial.C ((((i:ℤ)+1 : ℤ):ℂ) + i + 1) := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [h7, add_smul, smul_sub]
      abel
    · rw [if_neg (by omega), add_zero, List.erase_cons_tail (by simpa using hik),
        List.count_cons_of_ne hik, add_sub_right_comm]
      refine add_mem ih' (C_smul_EW _ ?_)
      rcases lt_or_gt_of_ne hik with h | h
      · exact FW_le_EW _ ((act_mem_FW l _).2 (by omega))
      · exact ZW_le_EW _ (act_neg_ZW l _ (by omega))

end Lead

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section Top

theorem gram_expand (l : List ℕ) (w : PW) :
    gram l w = ∑ l' ∈ w.support, w l' * gram l (Finsupp.single l' 1) := by
  conv_lhs => rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem gram_EW {l : List ℕ} {w : PW} {d : ℕ} (hw : w ∈ EW (d + 1)) (hl : l.length ≤ d) :
    (gram l w).degreeOf 1 ≤ d := by
  rw [gram_expand]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun l' _ => ?_)
  have h1 := MvPolynomial.degreeOf_mul_le (1 : Fin 2) (w l') (gram l (Finsupp.single l' 1))
  have h2 := degreeOf_gram_min l l'
  rcases hw l' with h | h
  · rw [h, zero_mul, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
  · omega

/-- leading coefficient in `h` of a Gram entry between words of the same length -/
theorem gram_lead (l : List ℕ) : ∀ l' : List ℕ, l'.Pairwise (· ≥ ·) → l.length = l'.length →
    ∃ (r : ℂ) (e : PR), gram l (Finsupp.single l' 1) =
      MvPolynomial.C r * MvPolynomial.X 1 ^ l.length + e ∧
      (e = 0 ∨ e.degreeOf 1 + 1 ≤ l.length) ∧ (r ≠ 0 ↔ l.Perm l') := by
  induction l with
  | nil =>
    intro l' _ hl
    obtain rfl : l' = [] := List.length_eq_zero_iff.1 hl.symm
    refine ⟨1, 0, ?_, Or.inl rfl, by simp⟩
    change (Finsupp.single [] 1 : PW) [] = _
    rw [Finsupp.single_eq_same]; simp
  | cons k l ih =>
    intro l' hs hl
    rw [List.length_cons] at hl
    have h1 := act_lead k l' hs
    rw [← hl] at h1
    have h2 := gram_EW h1 le_rfl
    set a : ℂ := 2 * ((k:ℂ) + 1) * (l'.count k : ℕ) with ha
    set E := act l' ((k:ℤ) + 1) - (MvPolynomial.C a : PR) •
      Finsupp.single (l'.erase k) (MvPolynomial.X 1) with hE
    have h3 : gram (k :: l) (Finsupp.single l' 1) =
        MvPolynomial.C a * (MvPolynomial.X 1 * gram l (Finsupp.single (l'.erase k) 1)) +
          gram l E := by
      change gram l (actW _ _) = _
      rw [actW, Finsupp.linearCombination_single, one_smul, hE, map_sub, map_smul, smul_eq_mul]
      have : (Finsupp.single (l'.erase k) (MvPolynomial.X 1) : PW) =
          (MvPolynomial.X 1 : PR) • Finsupp.single (l'.erase k) 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
      ring
    by_cases hk : k ∈ l'
    · obtain ⟨r, e, he, hed, hr⟩ := ih (l'.erase k) (hs.sublist List.erase_sublist)
        (by rw [List.length_erase_of_mem hk]; omega)
      refine ⟨a * r, MvPolynomial.C a * (MvPolynomial.X 1 * e) + gram l E, ?_, Or.inr ?_, ?_⟩
      · have hC : (MvPolynomial.C (a * r) : PR) = MvPolynomial.C a * MvPolynomial.C r :=
          MvPolynomial.C_mul
        rw [h3, he, List.length_cons, hC]
        generalize (MvPolynomial.C a : PR) = a1
        ring
      · have h4 := MvPolynomial.degreeOf_add_le (1 : Fin 2)
          (MvPolynomial.C a * (MvPolynomial.X 1 * e)) (gram l E)
        have h5 := MvPolynomial.degreeOf_C_mul_le (MvPolynomial.X 1 * e : PR) (1 : Fin 2) a
        have h6 := MvPolynomial.degreeOf_mul_le (1 : Fin 2) (MvPolynomial.X 1 : PR) e
        have h7 : (MvPolynomial.X 1 : PR).degreeOf 1 = 1 := by simp [MvPolynomial.degreeOf_X]
        rw [List.length_cons]
        rcases hed with rfl | hed
        · rw [mul_zero, mul_zero, zero_add]; omega
        · omega
      · have ha0 : a ≠ 0 := by
          rw [ha]
          refine mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)) ?_
          exact Nat.cast_ne_zero.2 (List.count_pos_iff.2 hk).ne'
        rw [List.cons_perm_iff_perm_erase, ← hr]
        exact ⟨fun h => ⟨hk, right_ne_zero_of_mul h⟩, fun h => mul_ne_zero ha0 h.2⟩
    · refine ⟨0, gram l E, ?_, Or.inr ?_, ?_⟩
      · have : a = 0 := by rw [ha, List.count_eq_zero.2 hk]; simp
        rw [h3, this]; simp
      · rw [List.length_cons]; omega
      · rw [List.cons_perm_iff_perm_erase]
        exact ⟨fun h => absurd rfl h, fun h => absurd h.1 hk⟩

end Top

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

section RadLevel

/-- the map from a Verma module to a representation given by a highest weight vector -/
theorem exists_toRep {W : Type*} [AddCommGroup W] [Module ℂ W] (c h : ℂ)
    (T : ℤ → Module.End ℂ W) (hT : VirRel c T) (w : W) (hw0 : T 0 w = h • w)
    (hw : ∀ n : ℤ, 0 < n → T n w = 0) :
    ∃ ψ : Verma c h →ₗ[ℂ] W, ∀ u : U c, ψ (u • vac c h) = rep c T hT u w := by
  have h1 : ∀ x ∈ highestWeightRelations c h, rep c T hT x w = 0 := by
    intro x hx
    unfold highestWeightRelations at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨n, hn, rfl⟩
      · rw [map_sub, rep_L, AlgHom.commutes, LinearMap.sub_apply, hw0]
        simp
      · rw [rep_L]; exact hw n hn
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul u x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  refine ⟨liftC _ ((LinearMap.applyₗ w).comp (rep c T hT).toLinearMap) h1, fun u => ?_⟩
  rw [smul_vac]; rfl

/-- a vector of the Verma module killed in some representation is in the radical -/
theorem rad_of_ker {W : Type*} [AddCommGroup W] [Module ℂ W] {c h : ℂ}
    (T : ℤ → Module.End ℂ W) (hT : VirRel c T) (w : W) (hwne : w ≠ 0)
    (ψ : Verma c h →ₗ[ℂ] W) (hψ : ∀ u : U c, ψ (u • vac c h) = rep c T hT u w)
    {x : Verma c h} (hx : ψ x = 0) : vac c h ∉ Submodule.span (U c) {x} := by
  intro hv
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 hv
  obtain ⟨r, rfl⟩ := exists_smul_vac x
  apply hwne
  have h1 := hψ 1
  rw [one_smul, map_one, Module.End.one_apply] at h1
  rw [← h1, ← hu, ← mul_smul, hψ, map_mul, Module.End.mul_apply, ← hψ, hx, map_zero]

theorem toRep_word {W : Type*} [AddCommGroup W] [Module ℂ W] {c h : ℂ}
    (T : ℤ → Module.End ℂ W) (hT : VirRel c T) (w : W)
    (ψ : Verma c h →ₗ[ℂ] W) (hψ : ∀ u : U c, ψ (u • vac c h) = rep c T hT u w) (l : List ℕ) :
    ψ (word c h l) = l.foldr (fun (k : ℕ) x => T (-((k:ℤ)+1)) x) w := by
  induction l with
  | nil =>
    have h1 := hψ 1
    rwa [one_smul, map_one, Module.End.one_apply] at h1
  | cons k l ih =>
    obtain ⟨r, hr⟩ := exists_smul_vac (word c h l)
    rw [word_cons, hr, ← mul_smul, hψ, map_mul, Module.End.mul_apply, ← hψ, ← hr, ih, rep_L]
    rfl

theorem sum_toMultiset_succ (d : ℕ →₀ ℕ) :
    ((Finsupp.toMultiset d).map (· + 1)).sum = d.sum fun i m => m * (i + 1) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Multiset.map_add, Multiset.sum_add, hx, hy,
      Finsupp.sum_add_index' (by simp) (by intros; ring)]
  | single i m =>
    rw [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul,
      Finsupp.sum_single_index (by simp)]
    simp

/-- finitely many sorted words exhaust each level -/
theorem exists_words (n : ℕ) : ∃ S : Finset (List ℕ),
    (∀ l ∈ S, l.Pairwise (· ≥ ·) ∧ (l.map (· + 1)).sum = n) ∧
    ∀ d : ℕ →₀ ℕ, (d.sum fun i m => m * (i + 1)) = n → ∃ l ∈ S, ex l = d := by
  classical
  refine ⟨Finset.univ.image fun P : Nat.Partition n => (P.parts.map (· - 1)).sort (· ≥ ·), ?_, ?_⟩
  · intro l hl
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.1 hl
    refine ⟨Multiset.pairwise_sort _ _, ?_⟩
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
    conv_rhs => rw [← P.parts_sum]
    congr 1
    conv_rhs => rw [← Multiset.map_id P.parts]
    refine Multiset.map_congr rfl fun x hx => ?_
    have := P.parts_pos hx
    simp only [Function.comp_apply, id]; omega
  · intro d hd
    let P : Nat.Partition n := ⟨(Finsupp.toMultiset d).map (· + 1), by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hi
      exact Nat.succ_pos j, by
      rw [← hd, sum_toMultiset_succ]⟩
    refine ⟨_, Finset.mem_image.2 ⟨P, Finset.mem_univ _, rfl⟩, ?_⟩
    ext k
    rw [ex_apply, ← Multiset.coe_count, Multiset.sort_eq]
    change Multiset.count k (((Finsupp.toMultiset d).map (· + 1)).map (· - 1)) = _
    rw [Multiset.map_map]
    have : ((fun x => x - 1) ∘ fun x : ℕ => x + 1) = id := by funext x; simp
    rw [this, Multiset.map_id, Finsupp.count_toMultiset]

open MvPolynomial in
/-- the level operator is diagonal on monomials -/
theorem Dn_zero_monomial (d : ℕ →₀ ℕ) (a : ℂ) : VirFock.Dn 0 (monomial d a) =
    ((d.sum fun i m => m * (i + 1) : ℕ) : ℂ) • monomial d a := by
  induction d using Finsupp.induction_linear generalizing a with
  | zero =>
    have : (monomial (0 : ℕ →₀ ℕ) a : VirFock.V) = algebraMap ℂ _ a := rfl
    rw [this, Derivation.map_algebraMap]; simp
  | add x y hx hy =>
    have : (monomial (x + y) a : VirFock.V) = monomial x a * monomial y 1 := by
      rw [monomial_mul, mul_one]
    rw [this, Derivation.leibniz, hx, hy, Finsupp.sum_add_index' (by simp) (by intros; ring)]
    simp only [smul_eq_mul, Nat.cast_add, add_smul, mul_smul_comm]
    rw [mul_comm (monomial y 1) (monomial x a), add_comm]
  | single i m =>
    rw [Finsupp.sum_single_index (by simp)]
    have : (monomial (Finsupp.single i m) a : VirFock.V) = C a * MvPolynomial.X i ^ m := by
      rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
    rw [this, ← smul_eq_C_mul, Derivation.map_smul, Derivation.leibniz_pow, VirFock.Dn_X]
    unfold VirFock.dg
    rcases m with _ | m
    · simp
    · simp only [Nat.cast_nonneg, if_true, sub_zero, Int.toNat_natCast, Nat.add_sub_cancel,
        smul_eq_mul, mul_smul_comm, ← pow_succ]
      push_cast
      module

/-- a polynomial of level `n` is a combination of the monomials of level `n` -/
theorem level_mem {n : ℕ} {p : VirFock.V} (hp : VirFock.Dn 0 p = (n:ℂ) • p) (S : Finset (List ℕ))
    (hS : ∀ d : ℕ →₀ ℕ, (d.sum fun i m => m * (i + 1)) = n → ∃ l ∈ S, ex l = d) :
    p ∈ Submodule.span ℂ (Set.range fun l : S => (MvPolynomial.monomial (ex l.1) 1 : VirFock.V)) := by
  have key : ∀ d ∈ p.support, (d.sum fun i m => m * (i + 1)) = n := by
    intro d hd
    have h1 : VirFock.Dn 0 p = ∑ e ∈ p.support,
        ((e.sum fun i m => m * (i + 1) : ℕ) : ℂ) • MvPolynomial.monomial e (p.coeff e) := by
      conv_lhs => rw [p.as_sum, map_sum]
      exact Finset.sum_congr rfl fun e _ => Dn_zero_monomial e _
    have h2 := congrArg (MvPolynomial.coeff d) (h1.symm.trans hp)
    classical
    rw [MvPolynomial.coeff_sum] at h2
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite,
      mul_zero] at h2
    rw [Finset.sum_ite_eq', if_pos hd] at h2
    exact Nat.cast_injective (mul_right_cancel₀ (MvPolynomial.mem_support_iff.1 hd) h2)
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨l, hl, rfl⟩ := hS d (key d hd)
  have : (MvPolynomial.monomial (ex l) (p.coeff (ex l)) : VirFock.V) =
      p.coeff (ex l) • MvPolynomial.monomial (ex l) 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩)

end RadLevel

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

/-- T4': for `k ∈ ℕ` and `h = h_{s,r}(k)` the radical is nonzero in level `r s` -/
theorem rad_level (k r s : ℕ) (hk : 1 ≤ k) (hrs : 1 ≤ r * s) (c h : ℂ)
    (hc : c = 13 - 6 * k - 6 / k)
    (hh : h = (((k:ℂ) * r - s) ^ 2 - ((k:ℂ) - 1) ^ 2) / (4 * k)) :
    ∃ x ∈ wt c (Verma c h) (h + (r * s : ℕ)), x ≠ 0 ∧ vac c h ∉ Submodule.span (U c) {x} := by
  classical
  obtain ⟨ℓ, β, hc', hh', Φ, f, hΦ, hf, hΦf⟩ := VirFock.exists_screening k r s hk
  rw [← hc] at hc'
  rw [← hh] at hh'; rw [hh'] at hf
  by_contra hcon
  push Not at hcon
  have hT : VirRel c (VirFock.Lf ℓ β) := by
    intro m n
    rw [VirFock.virasoro, hc']
  have hw0 : VirFock.Lf ℓ β 0 1 = h • (1 : VirFock.V) := by rw [VirFock.Lf_zero_one, hh']
  obtain ⟨ψ, hψ⟩ := exists_toRep c h (VirFock.Lf ℓ β) hT 1 hw0
    (fun n hn => VirFock.Lf_pos_one ℓ β hn)
  obtain ⟨S, hS1, hS2⟩ := exists_words (r * s)
  have hψ0 : ∀ x, ψ (L c 0 • x) = VirFock.Lf ℓ β 0 (ψ x) := by
    intro x
    obtain ⟨u, rfl⟩ := exists_smul_vac x
    rw [← mul_smul, hψ, map_mul, Module.End.mul_apply, ← hψ, rep_L]
  have hlev : ∀ p : VirFock.V, VirFock.Lf ℓ β 0 p = (h + (r * s : ℕ)) • p →
      VirFock.Dn 0 p = ((r * s : ℕ) : ℂ) • p := by
    intro p hp
    rw [VirFock.Lf_zero_apply, hh', add_smul, add_comm] at hp
    exact add_left_cancel hp
  let ws : S → Verma c h := fun l => word c h l.1
  have hws : ∀ l : S, ws l ∈ wt c (Verma c h) (h + (r * s : ℕ)) := by
    intro l
    have := L0_word (c := c) (h := h) l.1
    rwa [(hS1 l.1 l.2).2] at this
  have hind : LinearIndependent ℂ ws :=
    (pbw_indep c h).comp (fun l : S => (⟨l.1, (hS1 l.1 l.2).1⟩ :
      {l : List ℕ // l.Pairwise (· ≥ ·)})) (fun a b hab => Subtype.ext (congrArg (fun z : {l : List ℕ // l.Pairwise (· ≥ ·)} => z.1) hab))
  have hind' : LinearIndependent ℂ (ψ ∘ ws) := by
    refine hind.map ?_
    rw [Submodule.disjoint_def]
    intro x hx hxk
    by_contra hx0
    have hxw : x ∈ wt c (Verma c h) (h + (r * s : ℕ)) :=
      (Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hws l)) hx
    exact rad_of_ker (VirFock.Lf ℓ β) hT 1 one_ne_zero ψ hψ (LinearMap.mem_ker.1 hxk)
      (hcon x hxw hx0)
  let mon : S → VirFock.V := fun l => MvPolynomial.monomial (ex l.1) 1
  have hle : Submodule.span ℂ (Set.range (ψ ∘ ws)) ≤ Submodule.span ℂ (Set.range mon) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    refine level_mem (hlev _ ?_) S hS2
    change VirFock.Lf ℓ β 0 (ψ (ws l)) = _ • ψ (ws l)
    rw [← hψ0, mem_wt.1 (hws l), ψ.map_smul]
  have heq : Submodule.span ℂ (Set.range (ψ ∘ ws)) = Submodule.span ℂ (Set.range mon) := by
    haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range mon)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range mon)
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [finrank_span_eq_card hind']
    exact finrank_range_le_card mon
  have hfm : f ∈ Submodule.span ℂ (Set.range (ψ ∘ ws)) := by
    rw [heq]
    refine level_mem (hlev f ?_) S hS2
    rw [hf]; push_cast; rfl
  apply hΦf
  refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker Φ) hfm
  rintro _ ⟨⟨l, hl⟩, rfl⟩
  change Φ (ψ (word c h l)) = 0
  rw [toRep_word (VirFock.Lf ℓ β) hT 1 ψ hψ]
  cases l with
  | nil => have := (hS1 [] hl).2; change 0 = r * s at this; omega
  | cons j l => exact hΦ _ (by omega) _

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

/-- number of partitions -/
def pp (n : ℕ) : ℕ := Fintype.card n.Partition

/-- central charge in terms of `k` -/
noncomputable def CK (k : ℂ) : ℂ := 13 - 6 * k - 6 / k

/-- Kac weights -/
noncomputable def HK (r s : ℕ) (k : ℂ) : ℂ := (((r:ℂ) - s * k) ^ 2 - (1 - k) ^ 2) / (4 * k)

/-- level `n` part of the radical -/
noncomputable def radn (c h : ℂ) (n : ℕ) : Submodule ℂ (Verma c h) :=
  wt c (Verma c h) (h + n) ⊓ LinearMap.ker (shap c h)

/-- Gram matrix at a point -/
noncomputable def Gn (c h : ℂ) (n : ℕ) : Matrix (P n) (P n) ℂ := (Gm n).map (pt c h)

/-- pairs `(r,s)`, `r,s ≥ 1`, `r s ≤ n` -/
def prs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun x => x.1 * x.2 ≤ n

/-- the word `L₋₁^m` -/
def zP (m : ℕ) : P m := ⟨List.replicate m 0, List.pairwise_replicate.2 (Or.inr le_rfl), by
  rw [List.map_replicate, List.sum_replicate]; simp⟩

/-- Gram matrix of the words with fewer than `m` letters `L₋₁` -/
noncomputable def Vm (m n : ℕ) : Matrix {μ : P n // μ.1.count 0 < m} {μ : P n // μ.1.count 0 < m} PR :=
  (Gm n).submatrix Subtype.val Subtype.val

/-- derivative in `h` of the norm of `∑ a l • word l` -/
noncomputable def eta (c h : ℂ) {m : ℕ} (a : P m → ℂ) : ℂ :=
  ∑ l, ∑ l', a l * a l' * pt c h (MvPolynomial.pderiv 1 (Gm m l l'))

open Classical in
/-- weighted number of Kac pairs with label `±N` -/
noncomputable def SS (k N : ℂ) (n : ℕ) : ℕ := ∑ x ∈ prs n,
  ((if (x.1:ℂ) - x.2 * k = N then 1 else 0) + (if (x.1:ℂ) - x.2 * k = -N then 1 else 0)) *
    pp (n - x.1 * x.2)

/-- Kac pairs with label `±N` -/
def Lk (k N : ℂ) : Set (ℕ × ℕ) := {x | 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ ((x.1:ℂ) - x.2 * k) ^ 2 = N ^ 2}

/-- upper bound for the dimension of the radical in level `n`, `(r,s)` the lowest Kac pair -/
noncomputable def ub (k : ℂ) (r s n : ℕ) : ℤ := if r * s ≤ n then
    (SS k ((r:ℂ) - s * k) n : ℤ) + pp (n - r * s) -
      SS k ((r:ℂ) - s * k) (r * s) * pp (n - r * s) - SS k ((r:ℂ) + s * k) (n - r * s)
  else 0

/-- `p(n-m)`, zero for `n < m` -/
def ppz (n m : ℕ) : ℤ := if m ≤ n then (pp (n - m) : ℤ) else 0

/-- functions of `k ≠ 0` that are polynomial up to a power of `k` -/
def RatK (g : ℂ → ℂ) : Prop :=
  ∃ (N : ℕ) (F : Polynomial ℂ), ∀ k : ℂ, k ≠ 0 → F.eval k = k ^ N * g k

theorem RatK.const (a : ℂ) : RatK fun _ => a := ⟨0, Polynomial.C a, fun k _ => by simp⟩
theorem RatK.id : RatK fun k => k := ⟨0, Polynomial.X, fun k _ => by simp⟩
theorem RatK.inv : RatK fun k => k⁻¹ := ⟨1, 1, fun k hk => by simp [hk]⟩
theorem RatK.poly (F : Polynomial ℂ) : RatK fun k => F.eval k := ⟨0, F, fun k _ => by simp⟩
theorem RatK.add {f g : ℂ → ℂ} (hf : RatK f) (hg : RatK g) : RatK fun k => f k + g k := by
  obtain ⟨M, F, hF⟩ := hf; obtain ⟨N, G, hG⟩ := hg
  exact ⟨M + N, F * Polynomial.X ^ N + G * Polynomial.X ^ M, fun k hk => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      hF k hk, hG k hk]; ring⟩
theorem RatK.mul {f g : ℂ → ℂ} (hf : RatK f) (hg : RatK g) : RatK fun k => f k * g k := by
  obtain ⟨M, F, hF⟩ := hf; obtain ⟨N, G, hG⟩ := hg
  exact ⟨M + N, F * G, fun k hk => by rw [Polynomial.eval_mul, hF k hk, hG k hk]; ring⟩
theorem RatK.congr {f g : ℂ → ℂ} (hf : RatK f) (h : ∀ k, k ≠ 0 → f k = g k) : RatK g := by
  obtain ⟨M, F, hF⟩ := hf
  exact ⟨M, F, fun k hk => by rw [hF k hk, h k hk]⟩
theorem RatK.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, RatK (f i)) :
    RatK fun k => ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RatK.const 0
  | insert a s ha ih =>
    refine ((hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))).congr fun k _ => ?_
    rw [Finset.sum_insert ha]
theorem RatK.prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, RatK (f i)) :
    RatK fun k => ∏ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RatK.const 1
  | insert a s ha ih =>
    refine ((hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))).congr fun k _ => ?_
    rw [Finset.prod_insert ha]
theorem RatK.pt {g1 g2 : ℂ → ℂ} (h1 : RatK g1) (h2 : RatK g2) (f : PR) :
    RatK fun k => pt (g1 k) (g2 k) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact (RatK.const a).congr fun k _ => by simp
  | add p q hp hq => exact (hp.add hq).congr fun k _ => by rw [map_add]
  | mul_X p i hp =>
    fin_cases i
    · exact (hp.mul h1).congr fun k _ => by rw [map_mul]; simp
    · exact (hp.mul h2).congr fun k _ => by rw [map_mul]; simp
theorem RatK.CK : RatK CK :=
  (((RatK.const 13).add ((RatK.const (-6)).mul .id)).add ((RatK.const (-6)).mul .inv)).congr
    fun k _ => by unfold OMA.Vir.CK; ring
theorem RatK.HK (r s : ℕ) : RatK (HK r s) :=
  ((((RatK.const (r:ℂ)).add ((RatK.const (-s:ℂ)).mul .id)).mul
      ((RatK.const (r:ℂ)).add ((RatK.const (-s:ℂ)).mul .id))).add
    ((RatK.const (-1)).mul (((RatK.const 1).add ((RatK.const (-1)).mul .id)).mul
      ((RatK.const 1).add ((RatK.const (-1)).mul .id)))) |>.mul
    ((RatK.const (1/4)).mul .inv)).congr fun k hk => by unfold OMA.Vir.HK; field_simp; ring

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PA

/-- families of vectors in all Verma modules -/
def Fam := ∀ c h : ℂ, Verma c h

noncomputable instance : AddCommGroup Fam := inferInstanceAs (AddCommGroup (∀ c h : ℂ, Verma c h))
noncomputable instance : Module ℂ Fam := inferInstanceAs (Module ℂ (∀ c h : ℂ, Verma c h))

noncomputable def W (l : List ℕ) : Fam := fun c h => word c h l

noncomputable def T (n : ℤ) : Fam →ₗ[ℂ] Fam where
  toFun x := fun c h => L c n • x c h
  map_add' x y := by funext c h; exact smul_add _ _ _
  map_smul' r x := by funext c h; change L c n • (r • x c h) = r • (L c n • x c h); rw [smul_comm]

def deg (l : List ℕ) : ℕ := (l.map (· + 1)).sum

theorem deg_cons (k : ℕ) (l : List ℕ) : deg (k :: l) = k + 1 + deg l := by simp [deg]

theorem deg_ins (k : ℕ) (l : List ℕ) : deg (l.orderedInsert (· ≥ ·) k) = k + 1 + deg l := by
  rw [← deg_cons]
  exact ((List.perm_orderedInsert (· ≥ ·) k l).map _).sum_eq

/-- combinations of sorted words, at most `a` letters `L₋₁`, length at most `n`, level `d` -/
noncomputable def SU (a n d : ℕ) : Submodule ℂ Fam := Submodule.span ℂ
  (W '' {l : List ℕ | l.Pairwise (· ≥ ·) ∧ l.count 0 ≤ a ∧ l.length ≤ n ∧ deg l = d})

theorem SU_mono {a b m n d : ℕ} (hab : a ≤ b) (hmn : m ≤ n) : SU a m d ≤ SU b n d :=
  Submodule.span_mono (Set.image_mono fun _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2.trans hab, h3.trans hmn, h4⟩)

theorem W_mem {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) {a n d : ℕ} (ha : l.count 0 ≤ a)
    (hn : l.length ≤ n) (hd : deg l = d) : W l ∈ SU a n d :=
  Submodule.subset_span ⟨l, ⟨hs, ha, hn, hd⟩, rfl⟩

theorem T_cons (k : ℕ) (l : List ℕ) : W (k :: l) = T (-((k:ℤ)+1)) (W l) := rfl

theorem T_word_cons (k i : ℕ) (l : List ℕ) : T (-((k:ℤ)+1)) (W (i :: l)) =
    T (-((i:ℤ)+1)) (T (-((k:ℤ)+1)) (W l)) +
      (((-((k:ℤ)+1) : ℤ):ℂ) + i + 1) • T (-(((k+i+1 : ℕ):ℤ)+1)) (W l) := by
  funext c h
  have h9 : (-((k:ℤ)+1) - ((i:ℤ)+1)) = -(((k+i+1 : ℕ):ℤ)+1) := by push_cast; ring
  have := L_word_cons (c := c) (h := h) (-((k:ℤ)+1)) i l
  rw [if_neg (by omega), add_zero, h9] at this
  exact this

theorem ins_word (n : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≥ ·) → l.length = n → ∀ k : ℕ,
    T (-((k:ℤ)+1)) (W l) - W (l.orderedInsert (· ≥ ·) k) ∈
      SU (l.count 0) n (k + 1 + deg l) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hn k
    cases l with
    | nil =>
      rw [List.orderedInsert_nil, T_cons, sub_self]; exact Submodule.zero_mem _
    | cons i w =>
      by_cases hki : k ≥ i
      · rw [List.orderedInsert_cons_of_le _ _ hki, T_cons k, sub_self]
        exact Submodule.zero_mem _
      · have hw := (List.pairwise_cons.1 hl).2
        have hi0 : i ≠ 0 := by omega
        have hwn : w.length < n := by rw [← hn]; simp
        have hc : (i :: w).count 0 = w.count 0 := List.count_cons_of_ne hi0
        rw [List.orderedInsert_of_not_le _ _ hki, T_cons i (w.orderedInsert _ _), hc,
          T_word_cons]
        have up : ∀ m d : ℕ, m ≠ 0 → ∀ x ∈ SU (w.count 0) w.length d,
            T (-((m:ℤ)+1)) x ∈ SU (w.count 0) n (m + 1 + d) := by
          intro m d hm x hx
          unfold SU at hx
          induction hx using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨l', ⟨h1, h2, h3, h3'⟩, rfl⟩ := hx
            have h4 := ih l'.length (by omega) l' h1 rfl m
            have h5 : W (l'.orderedInsert (· ≥ ·) m) ∈ SU (w.count 0) n (m + 1 + d) := by
              refine W_mem (ins_sorted m h1) ?_ ?_ (by rw [deg_ins, h3'])
              · rw [(List.perm_orderedInsert _ m l').count_eq, List.count_cons_of_ne hm]
                exact h2
              · rw [List.orderedInsert_length]; omega
            rw [h3'] at h4
            have h6 := Submodule.add_mem _ (SU_mono h2 (by omega) h4) h5
            rwa [sub_add_cancel] at h6
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
          | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
        have h7 := up i _ hi0 _ (ih w.length hwn w hw rfl k)
        have h8 := up (k + i + 1) _ (by omega) _ (W_mem hw le_rfl le_rfl rfl)
        have e1 : i + 1 + (k + 1 + deg w) = k + 1 + deg (i :: w) := by rw [deg_cons]; omega
        have e2 : k + i + 1 + 1 + deg w = k + 1 + deg (i :: w) := by rw [deg_cons]; omega
        rw [e1] at h7
        rw [e2] at h8
        rw [add_sub_right_comm, ← map_sub]
        exact Submodule.add_mem _ h7 (Submodule.smul_mem _ _ h8)

theorem straight (l : List ℕ) : W l ∈ SU (l.count 0) l.length (deg l) := by
  induction l with
  | nil => exact W_mem List.Pairwise.nil le_rfl le_rfl rfl
  | cons k l ih =>
    rw [T_cons]
    have main : ∀ x ∈ SU (l.count 0) l.length (deg l),
        T (-((k:ℤ)+1)) x ∈ SU ((k :: l).count 0) (k :: l).length (deg (k :: l)) := by
      intro x hx
      unfold SU at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l', ⟨h1, h2, h3, h3'⟩, rfl⟩ := hx
        have hle : (k :: l').count 0 ≤ (k :: l).count 0 := by
          rw [List.count_cons, List.count_cons]; omega
        have h4 := ins_word l'.length l' h1 rfl k
        have h5 : W (l'.orderedInsert (· ≥ ·) k) ∈
            SU ((k :: l).count 0) (k :: l).length (deg (k :: l)) := by
          refine W_mem (ins_sorted k h1) ?_ ?_ (by rw [deg_ins, h3', deg_cons])
          · rw [(List.perm_orderedInsert _ k l').count_eq]; exact hle
          · rw [List.orderedInsert_length, List.length_cons]; omega
        rw [h3', ← deg_cons] at h4
        have h6 := Submodule.add_mem _ (SU_mono (List.count_le_count_cons.trans hle)
          (by rw [List.length_cons]; omega) h4) h5
        rwa [sub_add_cancel] at h6
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
    exact main _ ih

end PA

theorem straightU_pf (l : List ℕ) : ∃ f : List ℕ →₀ ℂ,
    (∀ p ∈ f.support, p.Pairwise (· ≥ ·) ∧ p.count 0 ≤ l.count 0 ∧
      (p.map (· + 1)).sum = (l.map (· + 1)).sum) ∧
    ∀ c h : ℂ, word c h l = ∑ p ∈ f.support, f p • word c h p := by
  obtain ⟨f, hf, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 (PA.straight l)
  refine ⟨f, fun p hp => ?_, fun c h => ?_⟩
  · have := (Finsupp.mem_supported ℂ f).1 hf hp
    exact ⟨this.1, this.2.1, this.2.2.2⟩
  · have h1 := congrFun (congrFun he c) h
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
    refine h1.symm.trans ?_
    let ev : PA.Fam →+ Verma c h :=
      { toFun := fun x => x c h, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum ev _ _

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

/-- straightening with coefficients independent of `(c, h)` -/
theorem straightU (l : List ℕ) : ∃ f : List ℕ →₀ ℂ,
    (∀ p ∈ f.support, p.Pairwise (· ≥ ·) ∧ p.count 0 ≤ l.count 0 ∧
      (p.map (· + 1)).sum = (l.map (· + 1)).sum) ∧
    ∀ c h : ℂ, word c h l = ∑ p ∈ f.support, f p • word c h p := by
  first | exact straightU_pf | (intros; apply straightU_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PB1

theorem pt_det (c h : ℂ) (n : ℕ) : pt c h (Gm n).det = (Gn c h n).det := by
  rw [RingHom.map_det]; rfl

/-- a weight vector in coordinates -/
theorem expand {c h : ℂ} {n : ℕ} {x : Verma c h} (hx : x ∈ wt c (Verma c h) (h + n)) :
    x = ∑ l : P n, (pbw c h).repr x ⟨l.1, l.2.1⟩ • word c h l.1 := by
  classical
  apply (pbw c h).repr.injective
  ext p
  rw [map_sum, Finsupp.finsetSum_apply]
  have h1 : ∀ l : P n, (pbw c h).repr ((pbw c h).repr x ⟨l.1, l.2.1⟩ • word c h l.1) p =
      if (⟨l.1, l.2.1⟩ : {l : List ℕ // l.Pairwise (· ≥ ·)}) = p then (pbw c h).repr x p else 0 := by
    intro l
    rw [(pbw c h).repr.map_smul, repr_word ⟨l.1, l.2.1⟩, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs with h2
    · rw [h2, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun l _ => h1 l]
  by_cases h0 : (pbw c h).repr x p = 0
  · simp [h0]
  · have h2 := repr_wt hx p h0
    have h3 : (p.1.map (· + 1)).sum = n := Nat.cast_injective (add_left_cancel h2)
    rw [Finset.sum_eq_single (⟨p.1, p.2, h3⟩ : P n), if_pos rfl]
    · intro b _ hb
      rw [if_neg]
      intro h4
      exact hb (Subtype.ext
        (congrArg (fun z : {l : List ℕ // l.Pairwise (· ≥ ·)} => z.1) h4))
    · intro h4; exact absurd (Finset.mem_univ _) h4

theorem det_zero_of_rad {c h : ℂ} {n : ℕ} {x : Verma c h} (hx : x ∈ wt c (Verma c h) (h + n))
    (hx0 : x ≠ 0) (hv : vac c h ∉ Submodule.span (U c) {x}) : pt c h (Gm n).det = 0 := by
  classical
  rw [pt_det]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun l => (pbw c h).repr x ⟨l.1, l.2.1⟩, ?_, ?_⟩
  · intro h0
    apply hx0
    rw [expand hx]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : (pbw c h).repr x ⟨l.1, l.2.1⟩ = 0 := congrFun h0 l
    rw [this, zs]
  · funext l
    have h1 : shap c h (word c h l.1) x = 0 := by
      rw [shap_symm]; exact (vac_notMem_iff x).1 hv _
    rw [expand hx, map_sum] at h1
    refine (Finset.sum_congr rfl fun l' _ => ?_).trans h1
    rw [(shap c h (word c h l.1)).map_smul, smul_eq_mul, mul_comm, ← pt_gram_word]
    rfl

/-- specialisation at a fixed `c`, `h` becoming the variable -/
noncomputable def sp (c : ℂ) : PR →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C c, Polynomial.X]

theorem sp_C (c r : ℂ) : sp c (MvPolynomial.C r) = Polynomial.C r := by simp [sp]
theorem sp_X1 (c : ℂ) : sp c (MvPolynomial.X 1) = Polynomial.X := by simp [sp]

theorem eval_sp (c h : ℂ) (f : PR) : (sp c f).eval h = pt c h f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [sp]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    fin_cases i <;> simp [sp]

theorem natDegree_sp (c : ℂ) (f : PR) : (sp c f).natDegree ≤ f.degreeOf 1 := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have h1 : sp c (MvPolynomial.monomial d (f.coeff d)) =
      Polynomial.C (f.coeff d * c ^ d 0) * Polynomial.X ^ d 1 := by
    simp only [sp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [mul_assoc]
  rw [h1]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hd)

theorem coeff_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih fun i hi => h i (by simp [hi])
    have h2 := h a (by simp)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le h2 h1.1, h1.2]
    exact ⟨Polynomial.natDegree_mul_le_of_le h2 h1.1, rfl⟩

theorem det_top {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Polynomial ℂ)) (d : ι → ℕ)
    (h1 : ∀ i j, (M i j).natDegree ≤ d i) (h2 : ∀ i j, (M i j).natDegree ≤ d j)
    (h3 : ∀ i j, i ≠ j → d i = d j → (M i j).coeff (d j) = 0) :
    M.det.natDegree ≤ ∑ i, d i ∧ M.det.coeff (∑ i, d i) = ∏ i, (M i i).coeff (d i) := by
  have key : ∀ σ : Equiv.Perm ι, (∏ i, M (σ i) i).natDegree ≤ ∑ i, d i ∧
      (∏ i, M (σ i) i).coeff (∑ i, d i) = ∏ i, (M (σ i) i).coeff (d i) := fun σ =>
    coeff_prod_le Finset.univ (fun i => M (σ i) i) d fun i _ => h2 _ _
  rw [Matrix.det_apply]
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    exact (Polynomial.natDegree_smul_le _ _).trans (key σ).1
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · rw [Equiv.Perm.sign_one, one_smul, (key 1).2]; rfl
    · intro σ _ hσ
      rw [Polynomial.coeff_smul, (key σ).2]
      suffices h : ∃ i, (M (σ i) i).coeff (d i) = 0 by
        obtain ⟨i, hi⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, smul_zero]
      by_cases h4 : ∃ i, d (σ i) < d i
      · obtain ⟨i, hi⟩ := h4
        exact ⟨i, Polynomial.coeff_eq_zero_of_natDegree_lt ((h1 _ _).trans_lt hi)⟩
      · push Not at h4
        have h5 := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => h4 i).1
          (Equiv.sum_comp σ d).symm
        obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
          by_contra h6
          push Not at h6
          exact hσ (Equiv.ext h6)
        exact ⟨i, h3 _ _ hi (h5 i (Finset.mem_univ _)).symm⟩
    · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_length (n : ℕ) : ∑ l : P n, l.1.length = ∑ x ∈ prs n, pp (n - x.1 * x.2) := by
  rw [← Finset.sum_congr rfl fun l _ => PEquiv_card n l,
    Equiv.sum_comp (PEquiv n) fun q : n.Partition => q.parts.card, VirCount.sum_card_parts, prs,
    Finset.sum_filter, Finset.sum_product]
  rfl

end PB1

theorem det_zero_pf (k : ℂ) (hk : k ≠ 0) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    pt (CK k) (HK r s k) (Gm (r * s)).det = 0 := by
  obtain ⟨N, F, hF⟩ := RatK.pt RatK.CK (RatK.HK r s) (Gm (r * s)).det
  have hF0 : F = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot F ((Set.infinite_range_of_injective
      (f := fun K : ℕ => ((K + 1 : ℕ) : ℂ))
      (fun a b h => Nat.succ_injective (Nat.cast_injective h))).mono ?_)
    rintro _ ⟨K, rfl⟩
    obtain ⟨x, hx, hx0, hv⟩ := rad_level (K + 1) s r (by omega) (Nat.mul_pos hs hr)
      (CK ((K + 1 : ℕ) : ℂ)) (HK r s ((K + 1 : ℕ) : ℂ)) rfl (by unfold HK; congr 1; ring)
    rw [mul_comm s r] at hx
    change F.eval _ = 0
    rw [hF _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero K))]
    exact mul_eq_zero_of_right _ (PB1.det_zero_of_rad hx hx0 hv)
  have h1 := hF k hk
  rw [hF0, Polynomial.eval_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hk)

theorem det_lead_pf (n : ℕ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ c : ℂ, ∃ q : Polynomial ℂ,
    (∀ h, pt c h (Gm n).det = q.eval h) ∧ q.natDegree = ∑ x ∈ prs n, pp (n - x.1 * x.2) ∧
      q.leadingCoeff = C := by
  choose r e h1 h2 h3 using fun l : P n => gram_lead l.1 l.1 l.2.1 rfl
  have hr : ∏ l, r l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (h3 l).2 (List.Perm.refl _)
  refine ⟨∏ l, r l, hr, fun c => ⟨PB1.sp c (Gm n).det, fun h => (PB1.eval_sp c h _).symm, ?_⟩⟩
  have hlow : ∀ (d : ℕ) (f : PR), (f = 0 ∨ f.degreeOf 1 + 1 ≤ d) → (PB1.sp c f).coeff d = 0 := by
    rintro d f (rfl | hf)
    · rw [map_zero, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((PB1.natDegree_sp c f).trans_lt hf)
  have hco : ∀ (d : ℕ) (a : ℂ) (f : PR), (f = 0 ∨ f.degreeOf 1 + 1 ≤ d) →
      (PB1.sp c (MvPolynomial.C a * MvPolynomial.X 1 ^ d + f)).coeff d = a := by
    intro d a f hf
    rw [map_add, Polynomial.coeff_add, hlow d f hf, map_mul, map_pow, PB1.sp_C, PB1.sp_X1,
      Polynomial.coeff_C_mul_X_pow, if_pos rfl, add_zero]
  have hd : ∀ l l' : P n, ((PB1.sp c).mapMatrix (Gm n) l l').natDegree ≤
      min l.1.length l'.1.length := fun l l' =>
    (PB1.natDegree_sp c _).trans (degreeOf_gram_min l.1 l'.1)
  obtain ⟨h4, h5⟩ := PB1.det_top ((PB1.sp c).mapMatrix (Gm n)) (fun l => l.1.length)
    (fun l l' => (hd l l').trans (min_le_left _ _)) (fun l l' => (hd l l').trans (min_le_right _ _))
    (by
      intro l l' hne hl
      obtain ⟨a, f, h6, h7, h8⟩ := gram_lead l.1 l'.1 l'.2.1 hl
      have ha : a = 0 := by
        by_contra ha
        exact hne (Subtype.ext ((h8.1 ha).eq_of_pairwise
          (fun a b _ _ h1 h2 => le_antisymm h2 h1) l.2.1 l'.2.1))
      change (PB1.sp c (gram l.1 (Finsupp.single l'.1 1))).coeff l'.1.length = 0
      rw [h6, ← hl, hco _ _ _ h7, ha])
  rw [← RingHom.map_det, PB1.sum_length] at h4 h5
  have h6 : ∏ l : P n, ((PB1.sp c).mapMatrix (Gm n) l l).coeff l.1.length = ∏ l, r l := by
    refine Finset.prod_congr rfl fun l _ => ?_
    change (PB1.sp c (gram l.1 (Finsupp.single l.1 1))).coeff l.1.length = _
    rw [h1, hco _ _ _ (h2 l)]
  rw [h6] at h5
  have h7 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h4 (h5 ▸ hr)
  exact ⟨h7, by rw [Polynomial.leadingCoeff, h7, h5]⟩

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem det_zero (k : ℂ) (hk : k ≠ 0) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    pt (CK k) (HK r s k) (Gm (r * s)).det = 0 := by
  first | exact det_zero_pf | (intros; apply det_zero_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem det_lead (n : ℕ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ c : ℂ, ∃ q : Polynomial ℂ,
    (∀ h, pt c h (Gm n).det = q.eval h) ∧ q.natDegree = ∑ x ∈ prs n, pp (n - x.1 * x.2) ∧
      q.leadingCoeff = C := by
  first | exact det_lead_pf | (intros; apply det_lead_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

theorem mem_radn_pf {c h : ℂ} {n : ℕ} {x : Verma c h} : x ∈ radn c h n ↔
    x ∈ wt c (Verma c h) (h + n) ∧ vac c h ∉ Submodule.span (U c) {x} := by
  rw [vac_notMem_iff]
  unfold radn
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

namespace PB2

variable {c h : ℂ}

theorem indepP (n : ℕ) : LinearIndependent ℂ (fun l : P n => word c h l.1) :=
  (pbw_indep c h).comp (fun l : P n => (⟨l.1, l.2.1⟩ : {l : List ℕ // l.Pairwise (· ≥ ·)}))
    (fun a b hab => Subtype.ext (by simpa using hab))

theorem sum_repr (x : Verma c h) :
    x = ∑ p ∈ ((pbw c h).repr x).support, (pbw c h).repr x p • word c h p.1 := by
  have h1 := (pbw c h).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
  conv_lhs => rw [← h1]
  exact Finset.sum_congr rfl fun p _ => by rw [pbw_apply]

theorem level_of_repr {n : ℕ} {x : Verma c h} (hx : x ∈ wt c (Verma c h) (h + n))
    {p : {l : List ℕ // l.Pairwise (· ≥ ·)}} (hp : p ∈ ((pbw c h).repr x).support) :
    (p.1.map (· + 1)).sum = n :=
  Nat.cast_injective (add_left_cancel (repr_wt hx p (Finsupp.mem_support_iff.1 hp)))

theorem word_mem_wt {n : ℕ} (l : P n) : word c h l.1 ∈ wt c (Verma c h) (h + n) := by
  have := L0_word (c := c) (h := h) l.1
  rwa [l.2.2] at this

theorem span_eq (n : ℕ) : Submodule.span ℂ (Set.range fun l : P n => word c h l.1) =
    wt c (Verma c h) (h + n) := by
  refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact word_mem_wt l)) ?_
  intro x hx
  rw [sum_repr x]
  exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨p.1, p.2, level_of_repr hx hp⟩, rfl⟩)

end PB2

theorem finrank_wt_pf (c h : ℂ) (n : ℕ) : Module.Finite ℂ (wt c (Verma c h) (h + n)) ∧
    Module.finrank ℂ (wt c (Verma c h) (h + n)) = pp n := by
  rw [← PB2.span_eq]
  refine ⟨FiniteDimensional.span_of_finite ℂ (Set.finite_range _), ?_⟩
  rw [finrank_span_eq_card (PB2.indepP n), card_P]; rfl

namespace PB2

variable {c h : ℂ}

/-- combinations of the words of level `n` -/
noncomputable def TT (c h : ℂ) (n : ℕ) : (P n → ℂ) →ₗ[ℂ] Verma c h :=
  Fintype.linearCombination ℂ (fun l : P n => word c h l.1)

theorem TT_apply (n : ℕ) (a : P n → ℂ) : TT c h n a = ∑ l, a l • word c h l.1 := rfl

theorem TT_inj (n : ℕ) : Function.Injective (TT c h n) :=
  linearIndependent_iff_injective_fintypeLinearCombination.1 (indepP n)

theorem shap_TT (n : ℕ) (l : P n) (a : P n → ℂ) :
    shap c h (word c h l.1) (TT c h n a) = (Gn c h n).mulVec a l := by
  rw [TT_apply, map_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [(shap c h (word c h l.1)).map_smul, smul_eq_mul, mul_comm]
  congr 1
  exact (pt_gram_word c h l.1 l'.1).symm

theorem radn_eq (n : ℕ) : radn c h n = (LinearMap.ker (Gn c h n).mulVecLin).map (TT c h n) := by
  ext x
  rw [mem_radn_pf]
  constructor
  · rintro ⟨hx, hv⟩
    have hx' := hx
    rw [← span_eq, ← Fintype.range_linearCombination] at hx'
    obtain ⟨a, rfl⟩ := hx'
    refine ⟨a, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext l
    rw [← shap_TT, shap_symm]
    exact (vac_notMem_iff _).1 hv _
  · rintro ⟨a, ha, rfl⟩
    have hx : TT c h n a ∈ wt c (Verma c h) (h + n) := by
      rw [TT_apply]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (word_mem_wt l)
    refine ⟨hx, (vac_notMem_iff_wt hx).2 fun y hy => ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha
    rw [← span_eq] at hy
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (shap c h (TT c h n a))) hy
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, shap_symm, shap_TT, ha]; rfl

end PB2

theorem finrank_radn_pf (c h : ℂ) (n : ℕ) :
    Module.finrank ℂ (radn c h n) + (Gn c h n).rank = pp n := by
  rw [PB2.radn_eq, ← (Submodule.equivMapOfInjective _ (PB2.TT_inj n) _).finrank_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Gn c h n).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, card_P] at h1
  rw [add_comm]; exact h1

theorem radn_eq_bot_pf {c h : ℂ} {n : ℕ} (hd : pt c h (Gm n).det ≠ 0) : radn c h n = ⊥ := by
  have h0 : (Gn c h n).det ≠ 0 := by
    unfold Gn
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have h1 := finrank_radn_pf c h n
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h0.isUnit), card_P] at h1
  have h2 : Module.finrank ℂ (radn c h n) = 0 := by unfold pp at h1; omega
  haveI := (finrank_wt_pf c h n).1
  haveI : FiniteDimensional ℂ (radn c h n) :=
    Submodule.finiteDimensional_of_le (inf_le_left : radn c h n ≤ wt c (Verma c h) (h + n))
  exact Submodule.finrank_eq_zero.1 h2

namespace PB2

variable {c h : ℂ}

theorem count_lt {m : ℕ} (p : P m) (hp : p ≠ zP m) : p.1.count 0 ≤ m - 1 ∧ m ≠ 0 := by
  have h1 : p.1.length ≤ (p.1.map (· + 1)).sum := by
    generalize p.1 = l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have h2 : p.1.count 0 ≤ p.1.length := List.count_le_length
  rw [p.2.2] at h1
  by_contra hcon
  have h3 : p.1.count 0 = p.1.length ∧ p.1.length = m := by omega
  have h4 : p.1 = List.replicate p.1.length 0 :=
    List.eq_replicate_of_mem fun b hb => (List.count_eq_length.1 h3.1 b hb).symm
  exact hp (Subtype.ext (h4.trans (by rw [h3.2]; rfl)))

variable {m : ℕ} {w : Verma c h}

theorem exists_coord (hw : w ∈ wt c (Verma c h) (h + m)) : ∃ a : P m → ℂ,
    w = ∑ l, a l • word c h l.1 := by
  rw [← span_eq, ← Fintype.range_linearCombination] at hw
  obtain ⟨a, rfl⟩ := hw
  exact ⟨a, rfl⟩

theorem lead_ne (hw : w ∈ sing c (Verma c h) (h + m)) (hw0 : w ≠ 0) {a : P m → ℂ}
    (ha : w = ∑ l, a l • word c h l.1) : a (zP m) ≠ 0 := by
  intro h0
  refine hw0 (sing_eq_zero hw fun p hp => ?_)
  rw [ha, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_smul, repr_word ⟨l.1, l.2.1⟩, Finsupp.smul_apply]
  by_cases hl : l = zP m
  · rw [hl, h0, zero_smul]
  · rw [Finsupp.single_eq_of_ne, smul_zero]
    rintro rfl
    apply hl
    have h2 : l.1 = List.replicate l.1.length 0 := List.eq_replicate_of_mem hp
    have h3 := l.2.2
    rw [h2, List.map_replicate, List.sum_replicate] at h3
    have h4 : l.1.length = m := by simpa using h3
    exact Subtype.ext (h2.trans (by rw [h4]; rfl))

theorem ofSing_word (hw : w ∈ sing c (Verma c h) (h + m)) {a : P m → ℂ}
    (ha : w = ∑ l, a l • word c h l.1) (l : List ℕ) :
    ofSing w hw (word c (h + m) l) - a (zP m) • word c h (l ++ List.replicate m 0) ∈
      Fil c h (l.count 0 + (m - 1)) ∧
    (m = 0 → ofSing w hw (word c (h + m) l) =
      a (zP m) • word c h (l ++ List.replicate m 0)) := by
  classical
  induction l with
  | nil =>
    have h1 : ofSing w hw (word c (h + m) []) = w := by
      have := ofSing_smul_vac w hw 1
      rwa [one_smul, one_smul] at this
    rw [h1]
    have h2 : w - a (zP m) • word c h ([] ++ List.replicate m 0) =
        ∑ l ∈ Finset.univ.erase (zP m), a l • word c h l.1 := by
      conv_lhs => rw [ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ (zP m))]
      exact add_sub_cancel_left _ _
    constructor
    · rw [h2]
      refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (word_mem_Fil ?_)
      have := (count_lt l (Finset.ne_of_mem_erase hl)).1
      omega
    · intro hm
      rw [← sub_eq_zero, h2]
      exact Finset.sum_eq_zero fun l hl => absurd hm (count_lt l (Finset.ne_of_mem_erase hl)).2
  | cons k l ih =>
    have h1 : ofSing w hw (word c (h + m) (k :: l)) =
        L c (-((k:ℤ)+1)) • ofSing w hw (word c (h + m) l) := by
      rw [word_cons, map_smul]
    have h2 : a (zP m) • word c h (k :: l ++ List.replicate m 0) =
        L c (-((k:ℤ)+1)) • a (zP m) • word c h (l ++ List.replicate m 0) := by
      rw [List.cons_append, word_cons, smul_comm]
    rw [h1, h2]
    refine ⟨?_, fun hm => by rw [ih.2 hm]⟩
    rw [← smul_sub]
    refine Fil_step k (fun l' hl' => ?_) ih.1
    rw [List.count_cons, List.count_cons]; omega

end PB2

theorem ofSing_inj_pf {c h : ℂ} {m : ℕ} {w : Verma c h} (hw : w ∈ sing c (Verma c h) (h + m))
    (hw0 : w ≠ 0) : Function.Injective (ofSing w hw) := by
  classical
  obtain ⟨a, ha⟩ := PB2.exists_coord (mem_wt.2 hw.1)
  have haz := PB2.lead_ne hw hw0 ha
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  set f := (pbw c (h + m)).repr x with hf
  have hfne : f.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h1 => hne ((pbw c (h + m)).repr.map_eq_zero_iff.1 h1)
  obtain ⟨pm, hpm, hmax⟩ := Finset.exists_max_image f.support (fun p => p.1.count 0) hfne
  have hqs : ∀ p : {l : List ℕ // l.Pairwise (· ≥ ·)},
      (p.1 ++ List.replicate m 0).Pairwise (· ≥ ·) := fun p =>
    List.pairwise_append.2 ⟨p.2, List.pairwise_replicate.2 (Or.inr le_rfl),
      fun x _ y hy => by rw [List.eq_of_mem_replicate hy]; exact Nat.zero_le _⟩
  let q0 : {l : List ℕ // l.Pairwise (· ≥ ·)} := ⟨pm.1 ++ List.replicate m 0, hqs pm⟩
  have hq0 : q0.1.count 0 = pm.1.count 0 + m := by
    change (pm.1 ++ List.replicate m 0).count 0 = _
    rw [List.count_append, List.count_replicate_self]
  let φ : Verma c h →ₗ[ℂ] ℂ := Finsupp.lapply q0 ∘ₗ (pbw c h).repr.toLinearMap
  let ψ : Verma c (h + m) →ₗ[ℂ] Verma c h := (ofSing w hw).restrictScalars ℂ
  have hφ : ∀ p ∈ f.support, φ (ψ (word c (h + m) p.1)) = if p = pm then a (zP m) else 0 := by
    intro p hp
    have h1 : φ (ψ (word c (h + m) p.1)) =
        a (zP m) * φ (word c h (p.1 ++ List.replicate m 0)) := by
      rw [← smul_eq_mul, ← φ.map_smul]
      change φ (ofSing w hw (word c (h + m) p.1)) = _
      obtain ⟨h2, h3⟩ := PB2.ofSing_word hw ha p.1
      by_cases hm : m = 0
      · rw [h3 hm]
      · have h4 := hmax p hp
        have h5 : φ _ = 0 := repr_Fil q0 (by omega) h2
        rwa [map_sub, sub_eq_zero] at h5
    rw [h1]
    change a (zP m) * (pbw c h).repr (word c h (p.1 ++ List.replicate m 0)) q0 = _
    rw [repr_word ⟨_, hqs p⟩, Finsupp.single_apply]
    by_cases hpp : p = pm
    · subst hpp; rw [if_pos rfl, if_pos rfl, mul_one]
    · rw [if_neg hpp, if_neg, mul_zero]
      exact fun h5 => hpp (Subtype.ext (List.append_cancel_right (Subtype.ext_iff.1 h5)))
  have h1 : φ (ψ x) = 0 := by
    change φ (ofSing w hw x) = 0
    rw [hx, map_zero]
  rw [PB2.sum_repr x, map_sum, map_sum] at h1
  have h2 : ∀ p ∈ f.support, φ (ψ (f p • word c (h + m) p.1)) =
      if p = pm then f pm * a (zP m) else 0 := by
    intro p hp
    rw [ψ.map_smul, φ.map_smul, hφ p hp, smul_eq_mul]
    split_ifs with h3
    · rw [h3]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' f.support pm, if_pos hpm] at h1
  exact mul_ne_zero (Finsupp.mem_support_iff.1 hpm) haz h1

theorem finrank_Uw_pf {c h : ℂ} {m : ℕ} {w : Verma c h} (hw : w ∈ sing c (Verma c h) (h + m))
    (hw0 : w ≠ 0) (n : ℕ) (hmn : m ≤ n) :
    Module.finrank ℂ (wt c (Verma c h) (h + n) ⊓
      (Submodule.span (U c) {w}).restrictScalars ℂ : Submodule ℂ (Verma c h)) = pp (n - m) := by
  have hi := ofSing_inj_pf hw hw0
  let ψ : Verma c (h + m) →ₗ[ℂ] Verma c h := (ofSing w hw).restrictScalars ℂ
  have hn : h + (m:ℂ) + ((n - m : ℕ):ℂ) = h + n := by rw [Nat.cast_sub hmn]; ring
  have key : (wt c (Verma c h) (h + n) ⊓
      (Submodule.span (U c) {w}).restrictScalars ℂ : Submodule ℂ (Verma c h)) =
      (wt c (Verma c (h + m)) (h + m + ((n - m : ℕ):ℂ))).map ψ := by
    rw [hn]
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 h2
      rw [← ofSing_smul_vac w hw u] at h1 ⊢
      refine ⟨u • vac c (h + m), mem_wt.2 (hi ?_), rfl⟩
      have h3 : ofSing w hw ((h + (n:ℂ)) • u • vac c (h + m)) =
          (h + (n:ℂ)) • ofSing w hw (u • vac c (h + m)) := ψ.map_smul _ _
      rw [h3, map_smul]
      exact mem_wt.1 h1
    · rintro ⟨x, hx, rfl⟩
      refine ⟨map_mem_wt (ofSing w hw) hx, ?_⟩
      obtain ⟨u, rfl⟩ := exists_smul_vac x
      change ofSing w hw (u • vac c (h + m)) ∈ Submodule.span (U c) {w}
      rw [ofSing_smul_vac]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  rw [key, ← (Submodule.equivMapOfInjective ψ hi _).finrank_eq]
  exact (finrank_wt_pf c (h + m) (n - m)).2

theorem Uw_rad_pf {c h : ℂ} {m : ℕ} (hm : 1 ≤ m) {w : Verma c h}
    (hw : w ∈ sing c (Verma c h) (h + m)) (n : ℕ) :
    (wt c (Verma c h) (h + n) ⊓
      (Submodule.span (U c) {w}).restrictScalars ℂ : Submodule ℂ (Verma c h)) ≤ radn c h n := by
  rintro x ⟨hx, hxw⟩
  refine mem_radn_pf.2 ⟨hx, fun hv => ?_⟩
  have h1 : vac c h ∈ Submodule.span (U c) {w} :=
    (Submodule.span_singleton_le_iff_mem (R := U c) x (Submodule.span (U c) {w})).2 hxw hv
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 h1
  refine vac_ne_zero c h (eq_zero_of_mem_wt (mem_wt.2 (vac_sing c h).1) ?_)
  rw [← hu]
  refine SetLike.le_def.1 (sup_le ?_ ?_) (smul_sing_mem hw u)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine wt_le_iSup ?_ (mem_wt.2 hw.1)
    rw [Ne, add_eq_left, Nat.cast_eq_zero]; omega
  · refine iSup_le fun k => wt_le_iSup ?_
    have : h + (m:ℂ) + ((k:ℂ) + 1) = h + ((m + k + 1 : ℕ):ℂ) := by push_cast; ring
    rw [this, Ne, add_eq_left, Nat.cast_eq_zero]; omega

/-- a radical vector in the lowest radical level is singular -/
theorem sing_of_low_pf {c h : ℂ} {m : ℕ} (hlow : ∀ j < m, radn c h j = ⊥) {x : Verma c h}
    (hx : x ∈ radn c h m) : x ∈ sing c (Verma c h) (h + m) := by
  refine ⟨mem_wt.1 hx.1, fun j hj => ?_⟩
  have h1 := L_mem_wt j hx.1
  by_cases hjm : j ≤ m
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
    have h2 : i ≤ m := by omega
    have h3 : h + (m:ℂ) - (((i:ℕ):ℤ):ℂ) = h + ((m - i : ℕ):ℂ) := by
      rw [Nat.cast_sub h2]; push_cast; ring
    rw [h3] at h1
    have h4 : L c ((i:ℕ):ℤ) • x ∈ radn c h (m - i) := by
      refine ⟨h1, LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)⟩
      rw [shap_L, LinearMap.mem_ker.1 hx.2]; rfl
    rw [hlow _ (by omega)] at h4
    exact (Submodule.mem_bot ℂ).1 h4
  · refine wt_Verma_eq_zero (fun k hk => ?_) h1
    have h2 : ((k:ℤ):ℂ) = ((m - j : ℤ):ℂ) := by push_cast; linear_combination hk
    have := Int.cast_injective h2
    omega

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem mem_radn {c h : ℂ} {n : ℕ} {x : Verma c h} : x ∈ radn c h n ↔
    x ∈ wt c (Verma c h) (h + n) ∧ vac c h ∉ Submodule.span (U c) {x} := by
  first | exact mem_radn_pf | (intros; apply mem_radn_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem finrank_wt (c h : ℂ) (n : ℕ) : Module.Finite ℂ (wt c (Verma c h) (h + n)) ∧
    Module.finrank ℂ (wt c (Verma c h) (h + n)) = pp n := by
  first | exact finrank_wt_pf | (intros; apply finrank_wt_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem finrank_radn (c h : ℂ) (n : ℕ) :
    Module.finrank ℂ (radn c h n) + (Gn c h n).rank = pp n := by
  first | exact finrank_radn_pf | (intros; apply finrank_radn_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem radn_eq_bot {c h : ℂ} {n : ℕ} (hd : pt c h (Gm n).det ≠ 0) : radn c h n = ⊥ := by
  first | exact radn_eq_bot_pf | (intros; apply radn_eq_bot_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem ofSing_inj {c h : ℂ} {m : ℕ} {w : Verma c h} (hw : w ∈ sing c (Verma c h) (h + m))
    (hw0 : w ≠ 0) : Function.Injective (ofSing w hw) := by
  first | exact ofSing_inj_pf | (intros; apply ofSing_inj_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem finrank_Uw {c h : ℂ} {m : ℕ} {w : Verma c h} (hw : w ∈ sing c (Verma c h) (h + m))
    (hw0 : w ≠ 0) (n : ℕ) (hmn : m ≤ n) :
    Module.finrank ℂ (wt c (Verma c h) (h + n) ⊓
      (Submodule.span (U c) {w}).restrictScalars ℂ : Submodule ℂ (Verma c h)) = pp (n - m) := by
  first | exact finrank_Uw_pf | (intros; apply finrank_Uw_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem Uw_rad {c h : ℂ} {m : ℕ} (hm : 1 ≤ m) {w : Verma c h}
    (hw : w ∈ sing c (Verma c h) (h + m)) (n : ℕ) :
    (wt c (Verma c h) (h + n) ⊓
      (Submodule.span (U c) {w}).restrictScalars ℂ : Submodule ℂ (Verma c h)) ≤ radn c h n := by
  first | exact Uw_rad_pf | (intros; apply Uw_rad_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

/-- a radical vector in the lowest radical level is singular -/
theorem sing_of_low {c h : ℂ} {m : ℕ} (hlow : ∀ j < m, radn c h j = ⊥) {x : Verma c h}
    (hx : x ∈ radn c h m) : x ∈ sing c (Verma c h) (h + m) := by
  first | exact sing_of_low_pf | (intros; apply sing_of_low_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PB3

/-- specialise `c`, keep `h` as a variable -/
noncomputable def toP (c : ℂ) : PR →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C c, Polynomial.X]

theorem toP_eval (c h : ℂ) (f : PR) : (toP c f).eval h = pt c h f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [toP]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    fin_cases i <;> simp [toP]

theorem dvd_of_finrank (c h₀ : ℂ) (n j : ℕ) (q : Polynomial ℂ)
    (hq : ∀ h, pt c h (Gm n).det = q.eval h) (hj : j ≤ Module.finrank ℂ (radn c h₀ n)) :
    (Polynomial.X - Polynomial.C h₀) ^ j ∣ q := by
  have h3 : ((Gm n).map (toP c)).map (Polynomial.eval h₀) = Gn c h₀ n := by
    ext a b
    exact toP_eval c h₀ (Gm n a b)
  have h1 := VirCount.pow_dvd_det ((Gm n).map (toP c)) h₀ j (by
    rw [h3, card_P]
    have := finrank_radn c h₀ n
    unfold pp at this
    omega)
  have h2 : ((Gm n).map (toP c)).det = q := by
    refine Polynomial.funext fun h => ?_
    rw [← hq, ← toP_eval, RingHom.map_det]
    rfl
  rwa [h2] at h1

theorem HK_inj {k : ℂ} (hk : k ≠ 0) (hi : ∀ a b : ℤ, b ≠ 0 → (a:ℂ) ≠ b * k) {r s r' s' : ℕ}
    (hs : 1 ≤ s) (h : HK r s k = HK r' s' k) : r = r' ∧ s = s' := by
  unfold HK at h
  have h4 : (4 * k) ≠ 0 := mul_ne_zero (by norm_num) hk
  rw [div_left_inj' h4] at h
  have h1 : (((r:ℂ) - r') - (s - s') * k) * (((r:ℂ) + r') - (s + s') * k) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · by_cases hss : s = s'
    · subst hss
      refine ⟨?_, rfl⟩
      rw [sub_self, zero_mul, sub_zero, sub_eq_zero] at h2
      exact_mod_cast h2
    · refine absurd ?_ (hi ((r:ℤ) - r') ((s:ℤ) - s') (by omega))
      push_cast
      exact sub_eq_zero.1 h2
  · refine absurd ?_ (hi ((r:ℤ) + r') ((s:ℤ) + s') (by omega))
    push_cast
    exact sub_eq_zero.1 h2

theorem radn_finite (c h : ℂ) (n : ℕ) : Module.Finite ℂ (radn c h n) := by
  have := (finrank_wt c h n).1
  exact Submodule.finiteDimensional_of_le (inf_le_left : radn c h n ≤ wt c (Verma c h) (h + n))

theorem radn_ne_bot {c h : ℂ} {n : ℕ} (hd : pt c h (Gm n).det = 0) : radn c h n ≠ ⊥ := by
  intro h0
  have h1 := finrank_radn c h n
  rw [h0, finrank_bot, zero_add] at h1
  have h2 : (Gn c h n).det = 0 := by
    rw [← hd, RingHom.map_det]; rfl
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
  have h3 := LinearMap.finrank_range_add_finrank_ker (Gn c h n).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, card_P] at h3
  have h4 : 0 < Module.finrank ℂ (LinearMap.ker (Gn c h n).mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv0⟩,
      fun h5 => hv (congrArg Subtype.val h5)⟩
  have h5 : (Gn c h n).rank = Module.finrank ℂ (LinearMap.range (Gn c h n).mulVecLin) := rfl
  unfold pp at h1
  omega

theorem mem_prs {n : ℕ} {x : ℕ × ℕ} (h : x ∈ prs n) : 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 * x.2 ≤ n := by
  unfold prs at h
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
  exact ⟨h.1.1.1, h.1.2.1, h.2⟩

theorem kac_irr {k : ℂ} (hk : k ≠ 0) (hi : ∀ a b : ℤ, b ≠ 0 → (a:ℂ) ≠ b * k) (n : ℕ) :
    ∀ q : Polynomial ℂ, (∀ h, pt (CK k) h (Gm n).det = q.eval h) →
      q.natDegree = ∑ x ∈ prs n, pp (n - x.1 * x.2) →
      q = Polynomial.C q.leadingCoeff *
        ∏ x ∈ prs n, (Polynomial.X - Polynomial.C (HK x.1 x.2 k)) ^ pp (n - x.1 * x.2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq hdeg
    have hdvd : ∀ x ∈ prs n,
        (Polynomial.X - Polynomial.C (HK x.1 x.2 k)) ^ pp (n - x.1 * x.2) ∣ q := by
      rintro ⟨r, s⟩ hx
      obtain ⟨hr, hs, hrs⟩ := mem_prs hx
      simp only at hr hs hrs ⊢
      refine dvd_of_finrank _ _ _ _ _ hq ?_
      have hlow : ∀ j < r * s, radn (CK k) (HK r s k) j = ⊥ := by
        intro j hj
        apply radn_eq_bot
        obtain ⟨C', hC', hl⟩ := det_lead j
        obtain ⟨q', h1, h2, h3⟩ := hl (CK k)
        have h4 := ih j (by omega) q' h1 h2
        rw [h1, h4, h3, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        refine mul_ne_zero hC' (Finset.prod_ne_zero_iff.2 fun y hy => ?_)
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        refine pow_ne_zero _ (sub_ne_zero.2 fun h5 => ?_)
        obtain ⟨h6, h7⟩ := HK_inj hk hi hs h5
        have h8 := (mem_prs hy).2.2
        rw [← h6, ← h7] at h8
        omega
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (radn_ne_bot (det_zero k hk r s hr hs))
      have hws := sing_of_low hlow hw
      rw [← finrank_Uw hws hw0 n hrs]
      have := radn_finite (CK k) (HK r s k) n
      have hle := Uw_rad (Nat.mul_pos hr hs) hws n
      exact LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
    have hcop : ((prs n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).Pairwise (Function.onFun IsCoprime
        fun x => (Polynomial.X - Polynomial.C (HK x.1 x.2 k)) ^ pp (n - x.1 * x.2)) := by
      intro x hx y hy hxy
      refine IsCoprime.pow (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_)
      refine IsUnit.mk0 _ (sub_ne_zero.2 fun h => hxy ?_)
      obtain ⟨h1, h2⟩ := HK_inj hk hi (mem_prs (Finset.mem_coe.1 hx)).2.1 h
      exact Prod.ext h1 h2
    have hmon : ∀ x ∈ prs n,
        ((Polynomial.X - Polynomial.C (HK x.1 x.2 k)) ^ pp (n - x.1 * x.2)).Monic :=
      fun x _ => (Polynomial.monic_X_sub_C _).pow _
    refine Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _ hmon) (Finset.prod_dvd_of_coprime hcop hdvd) ?_
    rw [hdeg, Polynomial.natDegree_prod_of_monic _ _ hmon]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

theorem ext_inf {f g : ℂ → ℂ} (hf : RatK f) (hg : RatK g)
    (h : ∀ j : ℕ, f (((j:ℂ) + 1) * Complex.I) = g (((j:ℂ) + 1) * Complex.I)) (k : ℂ)
    (hk : k ≠ 0) : f k = g k := by
  obtain ⟨N, F, hF⟩ := hf.add ((RatK.const (-1)).mul hg)
  have hF0 : F = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot F ((Set.infinite_range_of_injective
      (f := fun j : ℕ => ((j:ℂ) + 1) * Complex.I) ?_).mono ?_)
    · intro a b hab
      have := mul_right_cancel₀ Complex.I_ne_zero hab
      exact_mod_cast add_right_cancel this
    · rintro _ ⟨j, rfl⟩
      change F.eval _ = 0
      rw [hF _ (mul_ne_zero (Nat.cast_add_one_ne_zero j) Complex.I_ne_zero)]
      beta_reduce
      rw [h j]
      ring
  have h1 := hF k hk
  rw [hF0, Polynomial.eval_zero] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hk)
  linear_combination h2

theorem ratK_pow {f : ℂ → ℂ} (hf : RatK f) (n : ℕ) : RatK fun k => f k ^ n := by
  induction n with
  | zero => exact (RatK.const 1).congr fun k _ => by rw [pow_zero]
  | succ n ih => exact (ih.mul hf).congr fun k _ => by rw [pow_succ]

end PB3

open PB3 in
/-- the Kac determinant -/
theorem kac_pf (n : ℕ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ k : ℂ, k ≠ 0 → ∀ h : ℂ,
    pt (CK k) h (Gm n).det = C * ∏ x ∈ prs n, (h - HK x.1 x.2 k) ^ pp (n - x.1 * x.2) := by
  obtain ⟨C, hC, hl⟩ := det_lead n
  refine ⟨C, hC, fun k hk h => ?_⟩
  refine ext_inf (f := fun k => pt (CK k) h (Gm n).det)
    (g := fun k => C * ∏ x ∈ prs n, (h - HK x.1 x.2 k) ^ pp (n - x.1 * x.2))
    (RatK.pt RatK.CK (RatK.const h) _) ?_ ?_ k hk
  · refine (RatK.const C).mul (RatK.prod _ fun x _ => ratK_pow ?_ _)
    exact ((RatK.const h).add ((RatK.const (-1)).mul (RatK.HK x.1 x.2))).congr
      fun k _ => by ring
  · intro j
    set k₀ : ℂ := ((j:ℂ) + 1) * Complex.I with hk₀
    have h0 : k₀ ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero j) Complex.I_ne_zero
    obtain ⟨q, h1, h2, h3⟩ := hl (CK k₀)
    have hi : ∀ a b : ℤ, b ≠ 0 → (a:ℂ) ≠ b * k₀ := by
      intro a b hb hab
      have h5 := congrArg Complex.im hab
      rw [hk₀] at h5
      simp at h5
      rcases h5 with h5 | h5
      · exact hb h5
      · have : (0:ℝ) ≤ j := Nat.cast_nonneg j
        linarith
    have h4 := kac_irr h0 hi n q h1 h2
    rw [h1, h4, h3, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

/-- the Kac determinant -/
theorem kac (n : ℕ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ k : ℂ, k ≠ 0 → ∀ h : ℂ,
    pt (CK k) h (Gm n).det = C * ∏ x ∈ prs n, (h - HK x.1 x.2 k) ^ pp (n - x.1 * x.2) := by
  first | exact kac_pf | (intros; apply kac_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PC

/-- coordinate in the PBW basis -/
noncomputable def co (c h : ℂ) (p : {l : List ℕ // l.Pairwise (· ≥ ·)}) : Verma c h →ₗ[ℂ] ℂ :=
  Finsupp.lapply p ∘ₗ (pbw c h).repr.toLinearMap

theorem co_word (c h : ℂ) (p : {l : List ℕ // l.Pairwise (· ≥ ·)}) {l : List ℕ}
    (hl : l.Pairwise (· ≥ ·)) : co c h p (word c h l) = if l = p.1 then 1 else 0 := by
  classical
  change (pbw c h).repr (word c h l) p = _
  rw [repr_word ⟨l, hl⟩, Finsupp.single_apply]
  exact if_congr Subtype.ext_iff rfl rfl

theorem eq_zero_of_co {c h : ℂ} {x : Verma c h} (hx : ∀ p, co c h p x = 0) : x = 0 :=
  (pbw c h).repr.map_eq_zero_iff.1 (Finsupp.ext hx)

/-- coordinates of a family are polynomial in `(c, h)` -/
theorem co_ev (p : {l : List ℕ // l.Pairwise (· ≥ ·)}) (w : PW) :
    ∃ f : PR, ∀ c h, co c h p (ev c h w) = pt c h f := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, fun c h => by rw [map_zero, map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨f, hf⟩ := hx; obtain ⟨g, hg⟩ := hy
    exact ⟨f + g, fun c h => by rw [map_add, map_add, hf, hg, map_add]⟩
  | single l a =>
    obtain ⟨f, hf, he⟩ := straightU l
    refine ⟨a * MvPolynomial.C (f p.1), fun c h => ?_⟩
    rw [ev_single, (co c h p).map_smul, he, map_sum, map_mul, pt_C, smul_eq_mul]
    congr 1
    have : ∀ q ∈ f.support, co c h p (f q • word c h q) = if q = p.1 then f p.1 else 0 := by
      intro q hq
      rw [(co c h p).map_smul, co_word c h p (hf q hq).1, smul_eq_mul]
      split_ifs with h1
      · rw [h1, mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' f.support p.1]
    split_ifs with h1
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h1).symm

/-- a finite family of functions is cleared by one power of `k` -/
theorem common {ι : Type*} [Fintype ι] (g : ι → ℂ → ℂ) (hg : ∀ i, RatK (g i)) :
    ∃ (N : ℕ) (F : ι → Polynomial ℂ), ∀ i, ∀ k : ℂ, k ≠ 0 → (F i).eval k = k ^ N * g i k := by
  choose N F hF using hg
  refine ⟨∑ i, N i, fun i => Polynomial.X ^ ((∑ i, N i) - N i) * F i, fun i k hk => ?_⟩
  have h1 : N i ≤ ∑ i, N i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Polynomial.eval_mul, hF i k hk, Polynomial.eval_pow, Polynomial.eval_X, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel h1]

theorem inf_im : {k : ℂ | k.im ≠ 0}.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => (n:ℂ) + Complex.I) ?_).mono ?_
  · intro a b h
    exact Nat.cast_injective (add_right_cancel h)
  · rintro _ ⟨n, rfl⟩
    simp

theorem ne_zero_of_im {k : ℂ} (h : k.im ≠ 0) : k ≠ 0 := by rintro rfl; simp at h

/-- identity principle -/
theorem ratK_zero {g : ℂ → ℂ} (hg : RatK g) (h : ∀ k : ℂ, k.im ≠ 0 → g k = 0) (k : ℂ) (hk : k ≠ 0) :
    g k = 0 := by
  obtain ⟨N, F, hF⟩ := hg
  have h1 : F = 0 := Polynomial.eq_zero_of_infinite_isRoot F (inf_im.mono fun k hk => by
    change F.eval k = 0
    rw [hF k (ne_zero_of_im hk), h k hk, mul_zero])
  have h2 := hF k hk
  rw [h1, Polynomial.eval_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hk)

/-- a kernel vector over `ℂ[X]` that does not vanish at `k₀` -/
theorem ker_vec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ))
    (hA : A.det = 0) (k₀ : ℂ) : ∃ W : ι → Polynomial ℂ, A.mulVec W = 0 ∧
      ∃ i, (W i).eval k₀ ≠ 0 := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hA
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => v i ≠ 0)
    (fun i => (v i).rootMultiplicity k₀) ⟨j, by simpa using hj⟩
  set e := (v i).rootMultiplicity k₀ with he
  have hi0 : v i ≠ 0 := (Finset.mem_filter.1 hi).2
  have hd : ∀ l, ∃ w, v l = (Polynomial.X - Polynomial.C k₀) ^ e * w := by
    intro l
    by_cases hl : v l = 0
    · exact ⟨0, by rw [hl, mul_zero]⟩
    · exact (pow_dvd_pow _ (hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩))).trans
        (Polynomial.pow_rootMultiplicity_dvd _ _)
  choose W hW using hd
  have hne : ((Polynomial.X - Polynomial.C k₀) ^ e : Polynomial ℂ) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero k₀)
  refine ⟨W, ?_, i, fun h0 => ?_⟩
  · have h1 : v = ((Polynomial.X - Polynomial.C k₀) ^ e : Polynomial ℂ) • W := funext hW
    rw [h1, Matrix.mulVec_smul] at hAv
    exact (smul_eq_zero.1 hAv).resolve_left hne
  · obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.2 h0
    have h2 : (Polynomial.X - Polynomial.C k₀) ^ (e + 1) ∣ v i := ⟨u, by
      rw [hW i, hu, pow_succ, mul_assoc]⟩
    have h3 := (Polynomial.le_rootMultiplicity_iff hi0).2 h2
    omega

theorem HK_eq {k : ℂ} (hk : k ≠ 0) {r s x y : ℕ} (h : HK r s k = HK x y k) :
    ((r:ℂ) - s * k) ^ 2 = ((x:ℂ) - y * k) ^ 2 := by
  unfold HK at h
  have h4 : (4 * k) ≠ 0 := mul_ne_zero (by norm_num) hk
  exact sub_left_injective ((div_left_inj' h4).1 h)

theorem HK_im {k : ℂ} (hk : k.im ≠ 0) {r s x y : ℕ} (hs : 1 ≤ s) (h : HK r s k = HK x y k) :
    r = x ∧ s = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (HK_eq (ne_zero_of_im hk) h) with h1 | h1
  · have h2 := congrArg Complex.im h1
    have h3 := congrArg Complex.re h1
    simp at h2 h3
    have h4 : s = y := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 hk
    subst h4
    refine ⟨?_, rfl⟩
    have : (r:ℝ) = x := by linarith
    exact_mod_cast this
  · exfalso
    have h2 := congrArg Complex.im h1
    simp at h2
    have h3 : ((s:ℝ) + y) * k.im = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · have : s + y = 0 := by exact_mod_cast h4
      omega
    · exact hk h4

/-- no radical below the level `r s` for generic `k` -/
theorem low {k : ℂ} (hk : k.im ≠ 0) (r s : ℕ) (hs : 1 ≤ s) (j : ℕ) (hj : j < r * s) :
    radn (CK k) (HK r s k) j = ⊥ := by
  obtain ⟨C, hC, h⟩ := kac j
  refine radn_eq_bot ?_
  rw [h k (ne_zero_of_im hk)]
  refine mul_ne_zero hC (Finset.prod_ne_zero_iff.2 fun x hx => pow_ne_zero _ ?_)
  intro h0
  obtain ⟨h1, h2⟩ := HK_im hk hs (sub_eq_zero.1 h0)
  have h3 := (Finset.mem_filter.1 hx).2
  rw [← h1, ← h2] at h3
  omega

/-- the vector with coordinates `a` -/
noncomputable def vec (c h : ℂ) {n : ℕ} (a : P n → ℂ) : Verma c h := ∑ l, a l • word c h l.1

theorem vec_wt (c h : ℂ) {n : ℕ} (a : P n → ℂ) : vec c h a ∈ wt c (Verma c h) (h + n) := by
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  have := L0_word (c := c) (h := h) l.1
  rwa [l.2.2] at this

theorem vec_rad {c h : ℂ} {n : ℕ} {a : P n → ℂ} (ha : (Gn c h n).mulVec a = 0) :
    vec c h a ∈ radn c h n := by
  refine ⟨vec_wt c h a, ?_⟩
  change shap c h (vec c h a) = 0
  refine (pbw c h).ext fun p => ?_
  rw [pbw_apply, LinearMap.zero_apply]
  by_cases hp : (p.1.map (· + 1)).sum = n
  · have h1 := congrFun ha ⟨p.1, p.2, hp⟩
    rw [shap_symm]
    unfold vec
    rw [map_sum]
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(shap c h (word c h p.1)).map_smul, smul_eq_mul, mul_comm, ← pt_gram_word]
    rfl
  · refine shap_orth ?_ (vec_wt c h a) (L0_word p.1)
    intro h1
    exact hp (Nat.cast_injective (add_left_cancel h1)).symm

theorem co_vec (c h : ℂ) {n : ℕ} (a : P n → ℂ) (p : P n) :
    co c h ⟨p.1, p.2.1⟩ (vec c h a) = a p := by
  classical
  unfold vec
  rw [map_sum, Finset.sum_eq_single p]
  · rw [(co c h _).map_smul, co_word c h _ p.2.1, if_pos rfl, smul_eq_mul, mul_one]
  · intro l _ hl
    rw [(co c h _).map_smul, co_word c h _ l.2.1, if_neg (fun h => hl (Subtype.ext h)), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- a nonzero singular vector has a nonzero `L₋₁^n` coordinate -/
theorem zP_ne {c h : ℂ} {n : ℕ} {a : P n → ℂ}
    (hs : vec c h a ∈ sing c (Verma c h) (h + n)) (ha : a ≠ 0) : a (zP n) ≠ 0 := by
  intro h0
  apply ha
  have h1 : vec c h a = 0 := by
    refine sing_eq_zero hs fun p hp => ?_
    by_contra hne
    have h1 := repr_wt (vec_wt c h a) p hne
    have hd : (p.1.map (· + 1)).sum = n := Nat.cast_injective (add_left_cancel h1)
    have h2 : p.1 = List.replicate p.1.length 0 := List.eq_replicate_of_mem hp
    have h3 : p.1.length = n := by
      rw [h2, List.map_replicate, List.sum_replicate] at hd
      simpa using hd
    apply hne
    have h4 : p = ⟨(zP n).1, (zP n).2.1⟩ := Subtype.ext (by rw [h2, h3]; rfl)
    rw [h4]
    exact (co_vec c h a (zP n)).trans h0
  funext p
  rw [← co_vec c h a p, h1, map_zero]; rfl

end PC

open PC in
theorem exists_family_pf (k₀ : ℂ) (hk : k₀ ≠ 0) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ W : P (r * s) → Polynomial ℂ, (W (zP (r * s))).eval k₀ ≠ 0 ∧ ∀ k : ℂ, k ≠ 0 →
      ∑ l, (W l).eval k • word (CK k) (HK r s k) l.1 ∈
        sing (CK k) (Verma (CK k) (HK r s k)) (HK r s k + (r * s : ℕ)) := by
  classical
  obtain ⟨N, F, hF⟩ := common
    (fun (x : P (r * s) × P (r * s)) k => pt (CK k) (HK r s k) (Gm (r * s) x.1 x.2))
    (fun x => RatK.pt RatK.CK (RatK.HK r s) _)
  let A : Matrix (P (r * s)) (P (r * s)) (Polynomial ℂ) := fun l l' => F (l, l')
  have hAk : ∀ k : ℂ, k ≠ 0 → A.map (Polynomial.evalRingHom k) =
      k ^ N • Gn (CK k) (HK r s k) (r * s) := by
    intro k hk
    ext l l'
    exact hF (l, l') k hk
  have hdet : A.det = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (inf_im.mono fun k hk => ?_)
    have hk0 := ne_zero_of_im hk
    change Polynomial.evalRingHom k A.det = 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hAk k hk0, Matrix.det_smul]
    have h1 : (Gn (CK k) (HK r s k) (r * s)).det = pt (CK k) (HK r s k) (Gm (r * s)).det := by
      rw [RingHom.map_det]; rfl
    rw [h1, det_zero k hk0 r s hr hs, mul_zero]
  obtain ⟨W, hW, i, hi⟩ := ker_vec A hdet k₀
  have hrad : ∀ k : ℂ, k ≠ 0 → vec (CK k) (HK r s k) (fun l => (W l).eval k) ∈
      radn (CK k) (HK r s k) (r * s) := by
    intro k hk
    refine vec_rad ?_
    have h1 : (A.map (Polynomial.evalRingHom k)).mulVec (fun l => (W l).eval k) = 0 := by
      funext l
      have h2 := congrArg (Polynomial.evalRingHom k) (congrFun hW l)
      rw [RingHom.map_mulVec] at h2
      rw [Pi.zero_apply, map_zero] at h2
      exact h2
    rw [hAk k hk, Matrix.smul_mulVec] at h1
    exact (smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hk)
  have hsing : ∀ k : ℂ, k ≠ 0 → vec (CK k) (HK r s k) (fun l => (W l).eval k) ∈
      sing (CK k) (Verma (CK k) (HK r s k)) (HK r s k + (r * s : ℕ)) := by
    intro k hk
    refine ⟨mem_wt.1 (vec_wt _ _ _), fun j hj => eq_zero_of_co fun p => ?_⟩
    choose f hf using fun l : P (r * s) => co_ev p (act l.1 j)
    have h1 : ∀ k : ℂ, co (CK k) (HK r s k) p
        (L (CK k) j • vec (CK k) (HK r s k) (fun l => (W l).eval k)) =
        ∑ l, (W l).eval k * pt (CK k) (HK r s k) (f l) := by
      intro k
      unfold vec
      rw [Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_comm, (co _ _ p).map_smul, ← ev_act, hf, smul_eq_mul]
    rw [h1]
    refine ratK_zero (g := fun k => ∑ l, (W l).eval k * pt (CK k) (HK r s k) (f l))
      (RatK.sum _ fun l _ => (RatK.poly (W l)).mul (RatK.pt RatK.CK (RatK.HK r s) (f l)))
      (fun k hk => ?_) k hk
    rw [← h1, (sing_of_low (fun i hi => low hk r s hs i hi) (hrad k (ne_zero_of_im hk))).2 j hj,
      map_zero]
  refine ⟨W, ?_, hsing⟩
  exact zP_ne (a := fun l => (W l).eval k₀) (hsing k₀ hk) fun h => hi (congrFun h i)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

/-- the singular vector of level `r s` depends polynomially on `k` -/
theorem exists_family (k₀ : ℂ) (hk : k₀ ≠ 0) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ W : P (r * s) → Polynomial ℂ, (W (zP (r * s))).eval k₀ ≠ 0 ∧ ∀ k : ℂ, k ≠ 0 →
      ∑ l, (W l).eval k • word (CK k) (HK r s k) l.1 ∈
        sing (CK k) (Verma (CK k) (HK r s k)) (HK r s k + (r * s : ℕ)) := by
  first | exact exists_family_pf | (intros; apply exists_family_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PD

/-- `L_{-(k₁+1)} ⋯ L_{-(k_r+1)}` in `U c` -/
noncomputable def mon (c : ℂ) (l : List ℕ) : U c :=
  l.foldr (fun (k : ℕ) x => L c (-((k:ℤ)+1)) * x) 1

theorem word_eq (c h : ℂ) (l : List ℕ) : word c h l = mon c l • vac c h := by
  induction l with
  | nil => change vac c h = (1 : U c) • vac c h; rw [one_smul]
  | cons k l ih => rw [word_cons, ih, ← mul_smul]; rfl

theorem word_append (c h : ℂ) (l l' : List ℕ) :
    word c h (l ++ l') = mon c l • word c h l' := by
  induction l with
  | nil => change word c h l' = (1 : U c) • _; rw [one_smul]
  | cons k l ih => rw [List.cons_append, word_cons, ih, ← mul_smul]; rfl

theorem exists_PW (c : ℂ) (u : U c) : ∀ w₀ : PW, ∃ w : PW, ∀ h, ev c h w = u • ev c h w₀ := by
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (commutation c) u
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    intro w₀
    refine ⟨(MvPolynomial.C r : PR) • w₀, fun h => ?_⟩
    rw [ev_smul, pt_C, AlgHom.commutes, algebraMap_smul]
  | grade1 n => intro w₀; exact ⟨actW n w₀, fun h => ev_actW c h n w₀⟩
  | mul a b ha hb =>
    intro w₀
    obtain ⟨w1, h1⟩ := hb w₀
    obtain ⟨w2, h2⟩ := ha w1
    exact ⟨w2, fun h => by rw [h2, h1, map_mul, mul_smul]⟩
  | add a b ha hb =>
    intro w₀
    obtain ⟨w1, h1⟩ := ha w₀
    obtain ⟨w2, h2⟩ := hb w₀
    exact ⟨w1 + w2, fun h => by rw [map_add, map_add, add_smul, h1, h2]⟩

/-- restriction of a polynomial in `(c, h)` to the line `(c, h + X)` -/
noncomputable def rho (c h : ℂ) : PR →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C c, Polynomial.C h + Polynomial.X]

theorem rho_eval (c h x : ℂ) (f : PR) : (rho c h f).eval x = pt c (h + x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [rho]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    fin_cases i <;> simp [rho]

theorem rho_deriv (c h : ℂ) (f : PR) :
    Polynomial.derivative (rho c h f) = rho c h (MvPolynomial.pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [rho]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    have h1 : Polynomial.derivative (rho c h (MvPolynomial.X i)) =
        rho c h (MvPolynomial.pderiv 1 (MvPolynomial.X i)) := by
      fin_cases i
      · simp [rho, MvPolynomial.pderiv_X]
      · simp [rho, MvPolynomial.pderiv_X]
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, h1]
    ring

theorem rho_coeff_one (c h : ℂ) (f : PR) :
    (rho c h f).coeff 1 = pt c h (MvPolynomial.pderiv 1 f) := by
  have h1 := Polynomial.coeff_derivative (rho c h f) 0
  rw [rho_deriv, Polynomial.coeff_zero_eq_eval_zero, rho_eval, add_zero] at h1
  rw [h1]; simp

theorem exists_Phi (c h : ℂ) (u : U c) : ∃ p : Polynomial ℂ, ∀ x : ℂ,
    p.eval x = eps c (h + x) (u • vac c (h + x)) := by
  obtain ⟨w, hw⟩ := exists_PW c u (Finsupp.single [] 1)
  refine ⟨rho c h (w []), fun x => ?_⟩
  have h1 := pt_gram c (h + x) [] w
  have h2 : ev c (h + x) (Finsupp.single [] 1) = vac c (h + x) := by
    rw [ev_single, map_one, v_one_smul]; rfl
  rw [hw, h2] at h1
  rw [rho_eval]
  exact h1.trans (shap_vac _)

noncomputable def Phi (c h : ℂ) (u : U c) : Polynomial ℂ := (exists_Phi c h u).choose

theorem Phi_eval (c h : ℂ) (u : U c) (x : ℂ) :
    (Phi c h u).eval x = eps c (h + x) (u • vac c (h + x)) := (exists_Phi c h u).choose_spec x

theorem Phi_eval_zero (c h : ℂ) (u : U c) :
    (Phi c h u).eval 0 = eps c h (u • vac c h) := by
  have := Phi_eval c h u 0
  rwa [add_zero] at this

theorem coeff_one_X_mul (p : Polynomial ℂ) : (Polynomial.X * p).coeff 1 = p.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; exact Polynomial.coeff_X_mul p 0

/-- first derivative of `x ↦ ⟨ω, z ω⟩` -/
noncomputable def Fl (c h : ℂ) (ω : U c) : U c →ₗ[ℂ] ℂ where
  toFun z := (Phi c h ((tau c ω).unop * z * ω)).coeff 1
  map_add' a b := by
    have : Phi c h ((tau c ω).unop * (a + b) * ω) =
        Phi c h ((tau c ω).unop * a * ω) + Phi c h ((tau c ω).unop * b * ω) := by
      refine Polynomial.funext fun x => ?_
      rw [Polynomial.eval_add, Phi_eval, Phi_eval, Phi_eval, mul_add, add_mul, add_smul, map_add]
    rw [this, Polynomial.coeff_add]
  map_smul' r a := by
    have : Phi c h ((tau c ω).unop * (r • a) * ω) =
        Polynomial.C r * Phi c h ((tau c ω).unop * a * ω) := by
      refine Polynomial.funext fun x => ?_
      rw [Polynomial.eval_mul, Phi_eval, Phi_eval, Polynomial.eval_C, mul_smul_comm, smul_mul_assoc,
        smul_assoc, map_smul, smul_eq_mul]
    rw [this, Polynomial.coeff_C_mul]; rfl

theorem rel_line (c h : ℂ) {y : U c} (hy : y • vac c h = 0) : ∃ a0 : U c, ∀ x : ℂ,
    y • vac c (h + x) = x • (a0 • vac c (h + x)) := by
  rw [smul_vac, Submodule.Quotient.mk_eq_zero] at hy
  unfold highestWeightRelations at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨n, hn, rfl⟩
    · refine ⟨1, fun x => ?_⟩
      rw [sub_smul, (vac_sing c (h + x)).1, algebraMap_smul, v_add_smul, add_sub_cancel_left,
        one_smul]
    · refine ⟨0, fun x => ?_⟩
      rw [(vac_sing c (h + x)).2 n hn, zero_smul, v_smul_zero]
  | zero => exact ⟨0, fun x => by rw [zero_smul, v_smul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨a1, h1⟩ := ha
    obtain ⟨b1, h2⟩ := hb
    exact ⟨a1 + b1, fun x => by rw [add_smul, h1, h2, add_smul, v_smul_add]⟩
  | smul u a _ ha =>
    obtain ⟨a1, h1⟩ := ha
    exact ⟨u * a1, fun x => by rw [smul_eq_mul, mul_smul, h1, mul_smul, smul_comm]⟩

section F

variable {c h : ℂ} {ω : U c} (hr : ∀ y, shap c h (ω • vac c h) y = 0)
include hr

theorem F_right {g : U c} (hg : g • ω • vac c h = 0) (z : U c) : Fl c h ω (z * g) = 0 := by
  obtain ⟨a0, h0⟩ := rel_line c h (y := g * ω) (by rw [mul_smul, hg])
  have key : Phi c h ((tau c ω).unop * (z * g) * ω) =
      Polynomial.X * Phi c h ((tau c ω).unop * (z * a0)) := by
    refine Polynomial.funext fun x => ?_
    rw [Polynomial.eval_mul, Phi_eval, Phi_eval, Polynomial.eval_X, ← mul_assoc, mul_assoc _ g ω,
      mul_smul, h0, smul_comm, (eps c (h + x)).map_smul, smul_eq_mul, ← mul_smul, mul_assoc]
  change (Phi c h ((tau c ω).unop * (z * g) * ω)).coeff 1 = 0
  rw [key, coeff_one_X_mul, Phi_eval_zero, mul_smul, ← shap_smul_vac]
  exact hr _

theorem F_left {k : ℕ} (hg : L c ((k:ℤ) + 1) • ω • vac c h = 0) (z : U c) :
    Fl c h ω (L c (-((k:ℤ) + 1)) * z) = 0 := by
  obtain ⟨a0, h0⟩ := rel_line c h (y := L c ((k:ℤ) + 1) * ω) (by rw [mul_smul, hg])
  have h1 : (tau c ω).unop * (L c (-((k:ℤ) + 1)) * z) * ω =
      (tau c (L c ((k:ℤ) + 1) * ω)).unop * (z * ω) := by
    rw [tau_mul, tau_L]; simp only [mul_assoc]
  have key : Phi c h ((tau c ω).unop * (L c (-((k:ℤ) + 1)) * z) * ω) =
      Polynomial.X * Phi c h ((tau c a0).unop * (z * ω)) := by
    refine Polynomial.funext fun x => ?_
    rw [h1, Polynomial.eval_mul, Phi_eval, Phi_eval, Polynomial.eval_X, mul_smul, ← shap_smul_vac,
      h0, (shap c (h + x)).map_smul, LinearMap.smul_apply, smul_eq_mul, shap_smul_vac, ← mul_smul]
  change (Phi c h _).coeff 1 = 0
  rw [key, coeff_one_X_mul, Phi_eval_zero, mul_smul, ← shap_smul_vac, shap_symm, mul_smul, shap_smul]
  exact hr _

theorem F_eq {μ : ℂ} (hw : ω • vac c h ∈ sing c (Verma c h) μ) (z : U c) :
    Fl c h ω z = Fl c h ω 1 * eps c μ (z • vac c μ) := by
  have h1 : ∀ u ∈ highestWeightRelations c μ, ∀ z : U c, Fl c h ω (z * u) = 0 := by
    intro u hu
    unfold highestWeightRelations at hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨n, hn, rfl⟩
      · exact F_right hr (by rw [sub_smul, hw.1, algebraMap_smul, sub_self])
      · exact F_right hr (hw.2 n hn)
    | zero => intro z; rw [mul_zero, map_zero]
    | add a b _ _ ha hb => intro z; rw [mul_add, map_add, ha, hb, add_zero]
    | smul u a _ ha => intro z; rw [smul_eq_mul, ← mul_assoc]; exact ha _
  let ψ : Verma c μ →ₗ[ℂ] ℂ := liftC _ (Fl c h ω) (fun u hu => by
    have := h1 u hu 1
    rwa [one_mul] at this)
  have hψ : ∀ u : U c, ψ (u • vac c μ) = Fl c h ω u := fun u => by rw [smul_vac]; rfl
  have h2 : ψ = Fl c h ω 1 • eps c μ := by
    refine LinearMap.ext_on (top_le_iff.1 (pbw_span c μ)) ?_
    rintro _ ⟨⟨l, hl⟩, rfl⟩
    change ψ (word c μ l) = Fl c h ω 1 * eps c μ (word c μ l)
    rw [eps_word]
    cases l with
    | nil => rw [if_pos rfl, mul_one, word_eq, hψ]; rfl
    | cons k l =>
      rw [if_neg (by simp), mul_zero, word_eq, hψ]
      exact F_left hr (hw.2 _ (by omega)) _
  rw [← hψ, h2]; rfl

end F

end PD

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PD

theorem exists_cf : ∃ f : List ℕ → List ℕ → ℂ,
    (∀ l p, f l p ≠ 0 → p.Pairwise (· ≥ ·) ∧ p.count 0 ≤ l.count 0 ∧
      (p.map (· + 1)).sum = (l.map (· + 1)).sum) ∧
    (∀ l p : List ℕ, l.Pairwise (· ≥ ·) → f l p = if p = l then 1 else 0) ∧
    ∀ (n : ℕ) (l : List ℕ), (l.map (· + 1)).sum = n → ∀ c h : ℂ,
      word c h l = ∑ p : P n, f l p.1 • word c h p.1 := by
  classical
  choose g hg1 hg2 using straightU
  have key : ∀ l : List ℕ, ∃ f : List ℕ →₀ ℂ,
      (∀ p ∈ f.support, p.Pairwise (· ≥ ·) ∧ p.count 0 ≤ l.count 0 ∧
        (p.map (· + 1)).sum = (l.map (· + 1)).sum) ∧
      (∀ c h : ℂ, word c h l = ∑ p ∈ f.support, f p • word c h p) ∧
      (l.Pairwise (· ≥ ·) → f = Finsupp.single l 1) := by
    intro l
    by_cases hl : l.Pairwise (· ≥ ·)
    · refine ⟨Finsupp.single l 1, fun p hp => ?_, fun c h => ?_, fun _ => rfl⟩
      · rw [Finsupp.support_single_ne_zero l one_ne_zero, Finset.mem_singleton] at hp
        subst hp; exact ⟨hl, le_rfl, rfl⟩
      · rw [Finsupp.support_single_ne_zero l one_ne_zero, Finset.sum_singleton,
          Finsupp.single_eq_same, v_one_smul]
    · exact ⟨g l, hg1 l, hg2 l, fun h => absurd h hl⟩
  choose f h1 h2 h3 using key
  refine ⟨fun l p => f l p, fun l p hp => h1 l p (Finsupp.mem_support_iff.2 hp), fun l p hl => ?_,
    fun n l hl c h => ?_⟩
  · change f l p = _
    rw [h3 l hl, Finsupp.single_apply]
    simp only [eq_comm]
  · rw [h2]
    have : ∑ p : P n, f l p.1 • word c h p.1 =
        ∑ p ∈ Finset.univ.image (Subtype.val : P n → List ℕ), f l p • word c h p := by
      rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
    rw [this]
    refine Finset.sum_subset (fun p hp => ?_) (fun p _ hp => ?_)
    · exact Finset.mem_image.2 ⟨⟨p, (h1 l p hp).1, (h1 l p hp).2.2.trans hl⟩, Finset.mem_univ _, rfl⟩
    · rw [Finsupp.notMem_support_iff.1 hp, zs]

abbrev SI (m n : ℕ) := P (n - m) ⊕ {μ : P n // μ.1.count 0 < m}

theorem app_sorted {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (m : ℕ) :
    (l ++ List.replicate m 0).Pairwise (· ≥ ·) :=
  List.pairwise_append.2 ⟨hl, List.pairwise_replicate.2 (Or.inr le_rfl), fun a _ b hb => by
    rw [List.eq_of_mem_replicate hb]; exact Nat.zero_le _⟩

theorem app_sum (l : List ℕ) (m : ℕ) :
    ((l ++ List.replicate m 0).map (· + 1)).sum = (l.map (· + 1)).sum + m := by
  rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]; simp

def ef {m n : ℕ} (hmn : m ≤ n) : SI m n → P n
  | .inl l => ⟨l.1 ++ List.replicate m 0, app_sorted l.2.1 m, by rw [app_sum, l.2.2]; omega⟩
  | .inr μ => μ.1

theorem ef_inl_count {m n : ℕ} (hmn : m ≤ n) (l : P (n - m)) :
    (ef hmn (.inl l)).1.count 0 = l.1.count 0 + m := by
  change (l.1 ++ List.replicate m 0).count 0 = _
  rw [List.count_append, List.count_replicate_self]

theorem ef_bij {m n : ℕ} (hmn : m ≤ n) : Function.Bijective (ef hmn) := by
  constructor
  · rintro (l | μ) (l' | μ') h
    · exact congrArg _ (Subtype.ext (List.append_cancel_right (congrArg Subtype.val h)))
    · have h1 := ef_inl_count hmn l
      rw [h] at h1
      have h2 : μ'.1.1.count 0 < m := μ'.2
      change μ'.1.1.count 0 = _ at h1
      omega
    · have h1 := ef_inl_count hmn l'
      rw [← h] at h1
      have h2 : μ.1.1.count 0 < m := μ.2
      change μ.1.1.count 0 = _ at h1
      omega
    · exact congrArg _ (Subtype.ext h)
  · intro q
    by_cases hq : q.1.count 0 < m
    · exact ⟨.inr ⟨q, hq⟩, rfl⟩
    · obtain ⟨l, hl⟩ :=
        (List.replicate_sublist_iff.2 (not_lt.1 hq)).exists_perm_append
      have hp : (l.insertionSort (· ≥ ·) ++ List.replicate m 0).Perm q.1 :=
        List.perm_append_comm.trans
          (((List.perm_insertionSort (· ≥ ·) l).append_left _).trans hl.symm)
      have hs := app_sorted (List.pairwise_insertionSort (· ≥ ·) l) m
      have h1 := ((hp.map (· + 1)).sum_eq).trans q.2.2
      rw [app_sum] at h1
      exact ⟨.inl ⟨l.insertionSort (· ≥ ·), List.pairwise_insertionSort _ _, by omega⟩,
        Subtype.ext (hp.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hs q.2.1)⟩

theorem count_lt {m : ℕ} {t : P m} (ht : t ≠ zP m) : t.1.count 0 < m := by
  by_contra h
  apply ht
  have h1 := List.replicate_sublist_iff.2 (not_lt.1 h)
  have h2 : t.1.length ≤ m := by
    have := t.2.2
    have h3 : ∀ l : List ℕ, l.length ≤ (l.map (· + 1)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => rw [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact (h3 _).trans this.le
  exact Subtype.ext (h1.eq_of_length_le (by rw [List.length_replicate]; exact h2)).symm

section Mat

variable {m n : ℕ} (hmn : m ≤ n) (f : List ℕ → List ℕ → ℂ) (a : P m → ℂ)

/-- coordinates of the adapted basis -/
noncomputable def Bm : Matrix (SI m n) (SI m n) ℂ := fun i j =>
  Sum.elim (fun l => ∑ t, a t * f (l.1 ++ t.1) (ef hmn i).1) (fun μ => f μ.1.1 (ef hmn i).1) j

variable (hf1 : ∀ l p, f l p ≠ 0 → p.Pairwise (· ≥ ·) ∧ p.count 0 ≤ l.count 0 ∧
      (p.map (· + 1)).sum = (l.map (· + 1)).sum)
  (hf2 : ∀ l p : List ℕ, l.Pairwise (· ≥ ·) → f l p = if p = l then 1 else 0)

include hf1 hf2 in
theorem Bm_val {i j : SI m n} (hc : (ef hmn j).1.count 0 ≤ (ef hmn i).1.count 0) :
    Bm hmn f a i j = if i = j then Sum.elim (fun _ => a (zP m)) (fun _ => 1) j else 0 := by
  have hij : ∀ j, (ef hmn i).1 = (ef hmn j).1 ↔ i = j := fun j =>
    ⟨fun h => (ef_bij hmn).1 (Subtype.ext h), fun h => by rw [h]⟩
  rcases j with l | μ
  · change ∑ t, a t * f (l.1 ++ t.1) (ef hmn i).1 = _
    rw [Finset.sum_eq_single (zP m)]
    · have h1 : f (l.1 ++ (zP m).1) (ef hmn i).1 = if i = .inl l then 1 else 0 := by
        change f (l.1 ++ List.replicate m 0) _ = _
        rw [hf2 _ _ (app_sorted l.2.1 m)]
        exact if_congr (hij (.inl l)) rfl rfl
      rw [h1]; split_ifs <;> simp
    · intro t _ ht
      by_contra h
      have h1 := (hf1 _ _ (right_ne_zero_of_mul h)).2.1
      rw [List.count_append] at h1
      rw [ef_inl_count] at hc
      have := count_lt ht
      omega
    · exact fun h => absurd (Finset.mem_univ _) h
  · change f μ.1.1 (ef hmn i).1 = _
    rw [hf2 _ _ μ.1.2.1]
    exact if_congr (hij (.inr μ)) rfl rfl

include hf1 hf2 in
theorem Bm_det : (Bm hmn f a).det = a (zP m) ^ pp (n - m) := by
  classical
  let b : SI m n → ℕ ×ₗ ℕ := fun i => toLex ((ef hmn i).1.count 0, (Fintype.equivFin (SI m n) i : ℕ))
  have hb : Function.Injective b := fun i j h => by
    have := congrArg (fun z => (ofLex z).2) h
    exact (Fintype.equivFin (SI m n)).injective (Fin.ext this)
  let inst : LinearOrder (SI m n) := LinearOrder.lift' b hb
  have h1 := Matrix.det_of_isUpperTriangular (m := SI m n) (M := Bm hmn f a) (by
    intro i j hij
    have h1 : b j < b i := hij
    have h2 : i ≠ j := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    have h3 : (ef hmn j).1.count 0 ≤ (ef hmn i).1.count 0 := by
      rcases Prod.Lex.lt_iff.1 h1 with h | h
      · exact h.le
      · exact h.1.le
    rw [Bm_val hmn f a hf1 hf2 h3, if_neg h2])
  have h2 : ∏ i, Bm hmn f a i i = a (zP m) ^ pp (n - m) := by
    rw [Finset.prod_congr rfl fun i _ => (Bm_val hmn f a hf1 hf2 (le_refl _)).trans (if_pos rfl),
      Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, one_pow, mul_one, Finset.card_univ]
    rw [card_P]; rfl
  rw [← h2, ← h1]

end Mat

theorem aux1 {W ι κ : Type*} [AddCommGroup W] [Module ℂ W] [Fintype ι] [Fintype κ] (a : ι → ℂ)
    (F : ι → κ → ℂ) (w : κ → W) :
    ∑ t, a t • ∑ i, F t i • w i = ∑ i, (∑ t, a t * F t i) • w i := by
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem aux2 {W ι κ : Type*} [AddCommGroup W] [Module ℂ W] [Fintype ι] [Fintype κ]
    (φ : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (a : ι → ℂ) (b : κ → ℂ) (w : ι → W) (w' : κ → W) :
    φ (∑ p, a p • w p) (∑ q, b q • w' q) = ∑ p, ∑ q, a p * b q * φ (w p) (w' q) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

end PD

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PD

/-- the element of `U c` with coordinates `a` -/
noncomputable def om (c : ℂ) {m : ℕ} (a : P m → ℂ) : U c := ∑ t, a t • mon c t.1

theorem om_vac (c h : ℂ) {m : ℕ} (a : P m → ℂ) :
    om c a • vac c h = ∑ t, a t • word c h t.1 := by
  unfold om
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun t _ => by rw [smul_assoc, word_eq]

/-- the adapted basis -/
noncomputable def vf {m n : ℕ} (a : P m → ℂ) (c h : ℂ) (j : SI m n) : Verma c h :=
  Sum.elim (fun l => (mon c l.1 * om c a) • vac c h) (fun μ => word c h μ.1.1) j

section Split

variable {m n : ℕ} (hmn : m ≤ n) (f : List ℕ → List ℕ → ℂ) (a : P m → ℂ)

variable (hf1 : ∀ l p, f l p ≠ 0 → p.Pairwise (· ≥ ·) ∧ p.count 0 ≤ l.count 0 ∧
      (p.map (· + 1)).sum = (l.map (· + 1)).sum)
  (hf2 : ∀ l p : List ℕ, l.Pairwise (· ≥ ·) → f l p = if p = l then 1 else 0)
  (hf3 : ∀ (n : ℕ) (l : List ℕ), (l.map (· + 1)).sum = n → ∀ c h : ℂ,
      word c h l = ∑ p : P n, f l p.1 • word c h p.1)

include hf3 in
theorem vf_eq (c h : ℂ) (j : SI m n) :
    vf a c h j = ∑ i, Bm hmn f a i j • word c h (ef hmn i).1 := by
  have he : ∀ g : P n → Verma c h, ∑ p, g p = ∑ i, g (ef hmn i) := fun g =>
    ((Equiv.ofBijective _ (ef_bij hmn)).sum_comp g).symm
  rcases j with l | μ
  · change (mon c l.1 * om c a) • vac c h =
      ∑ i, (∑ t, a t * f (l.1 ++ t.1) (ef hmn i).1) • word c h (ef hmn i).1
    refine Eq.trans ?_ (aux1 a (fun t i => f (l.1 ++ t.1) (ef hmn i).1)
      (fun i => word c h (ef hmn i).1))
    rw [mul_smul, om_vac, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_comm, ← word_append, hf3 n (l.1 ++ t.1) (by
      rw [List.map_append, List.sum_append, l.2.2, t.2.2]; omega), he]
  · change word c h μ.1.1 = _
    rw [hf3 n _ μ.1.2.2, he]; rfl

include hf3 in
theorem T0_eval (c h : ℂ) (i j : SI m n) :
    ((Bm hmn f a).transpose * (Gn c h n).submatrix (ef hmn) (ef hmn) * Bm hmn f a) i j =
      shap c h (vf a c h i) (vf a c h j) := by
  rw [vf_eq hmn f a hf3, vf_eq hmn f a hf3, aux2, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (Gn c h n).submatrix (ef hmn) (ef hmn) p q = _ :=
    pt_gram_word c h (ef hmn p).1 (ef hmn q).1
  rw [Matrix.transpose_apply, h1]; ring

/-- the Gram matrix of the adapted basis on the line `(c, h + X)` -/
noncomputable def Tm (c h : ℂ) : Matrix (SI m n) (SI m n) (Polynomial ℂ) :=
  ((Bm hmn f a).map Polynomial.C).transpose *
    ((rho c h).mapMatrix (Gm n)).submatrix (ef hmn) (ef hmn) * (Bm hmn f a).map Polynomial.C

include hf3 in
theorem Tm_eval (c h x : ℂ) (i j : SI m n) :
    (Tm hmn f a c h i j).eval x = shap c (h + x) (vf a c (h + x) i) (vf a c (h + x) j) := by
  rw [← T0_eval hmn f a hf3]
  unfold Tm
  rw [Matrix.mul_apply, Matrix.mul_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Polynomial.eval_mul, Matrix.mul_apply, Matrix.mul_apply, Polynomial.eval_finsetSum,
    Matrix.map_apply, Polynomial.eval_C]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Polynomial.eval_mul, Matrix.transpose_apply, Matrix.transpose_apply, Matrix.map_apply,
    Polynomial.eval_C]
  congr 1
  exact rho_eval c h x _

include hf1 hf2 in
theorem Tm_det (c h : ℂ) : (Tm hmn f a c h).det =
    Polynomial.C (a (zP m) ^ (2 * pp (n - m))) * rho c h (Gm n).det := by
  have h1 : ((Bm hmn f a).map Polynomial.C).det = Polynomial.C (a (zP m) ^ pp (n - m)) := by
    rw [← Bm_det hmn f a hf1 hf2]; exact (RingHom.map_det Polynomial.C _).symm
  have h2 : (((rho c h).mapMatrix (Gm n)).submatrix (ef hmn) (ef hmn)).det =
      rho c h (Gm n).det := by
    rw [RingHom.map_det]
    exact Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ (ef_bij hmn)) _
  unfold Tm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1, h2, two_mul, pow_add,
    Polynomial.C_mul]
  ring

theorem rad_om {c h : ℂ} (hm : 1 ≤ m) (hs : om c a • vac c h ∈ sing c (Verma c h) (h + m)) :
    ∀ y, shap c h (om c a • vac c h) y = 0 := by
  intro y
  have h1 := Uw_rad hm hs m ⟨mem_wt.2 hs.1, Submodule.mem_span_singleton_self _⟩
  have h2 := LinearMap.mem_ker.1 h1.2
  rw [h2]; rfl

theorem vf_inl_rad {c h : ℂ} (hr : ∀ y, shap c h (om c a • vac c h) y = 0) (l : P (n - m))
    (y : Verma c h) : shap c h (vf a c h (.inl l : SI m n)) y = 0 := by
  change shap c h ((mon c l.1 * om c a) • vac c h) y = 0
  rw [mul_smul, shap_smul]; exact hr _

theorem Fl_one (c h : ℂ) : Fl c h (om c a) 1 = eta c h a := by
  have key : Phi c h ((tau c (om c a)).unop * 1 * om c a) =
      ∑ l, ∑ l', Polynomial.C (a l * a l') * rho c h (Gm m l l') := by
    refine Polynomial.funext fun x => ?_
    rw [Phi_eval, mul_one, mul_smul, ← shap_smul_vac, om_vac, aux2]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, rho_eval]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [← pt_gram_word]; rfl
  change (Phi c h _).coeff 1 = _
  rw [key]; unfold eta
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, rho_coeff_one]

include hf3 in
theorem Tm_one {c h : ℂ} (hm : 1 ≤ m) (hs : om c a • vac c h ∈ sing c (Verma c h) (h + m))
    (l l' : P (n - m)) : (Tm hmn f a c h (.inl l) (.inl l')).coeff 1 =
      eta c h a * pt c (h + m) (Gm (n - m) l l') := by
  have key : Tm hmn f a c h (.inl l) (.inl l') = Phi c h ((tau c (om c a)).unop *
      ((tau c (mon c l.1)).unop * mon c l'.1) * om c a) := by
    refine Polynomial.funext fun x => ?_
    rw [Tm_eval hmn f a hf3, Phi_eval]
    change shap _ _ ((mon c l.1 * om c a) • vac _ _) ((mon c l'.1 * om c a) • vac _ _) = _
    rw [shap_smul_vac, ← mul_smul, tau_mul]; simp only [mul_assoc]
  rw [key]
  change Fl c h (om c a) ((tau c (mon c l.1)).unop * mon c l'.1) = _
  rw [F_eq (rad_om a hm hs) hs, Fl_one, mul_smul, ← shap_smul_vac, ← word_eq, ← word_eq,
    ← pt_gram_word]
  rfl

end Split

theorem rank_block {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (V : Matrix B B ℂ) : (Matrix.fromBlocks (0 : Matrix A A ℂ) 0 0 V).rank = V.rank := by
  obtain ⟨L, hL1, hL2⟩ : ∃ L : Matrix B (A ⊕ B) ℂ, (∀ i j, L i (.inl j) = 0) ∧
      ∀ i j, L i (.inr j) = if i = j then 1 else 0 :=
    ⟨fun i j => Sum.elim (fun _ => 0) (fun μ => if i = μ then 1 else 0) j, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have h1 : Matrix.fromBlocks (0 : Matrix A A ℂ) 0 0 V = L.transpose * V * L := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hL1, hL2, Matrix.mul_apply]
  have h2 : V = L * Matrix.fromBlocks (0 : Matrix A A ℂ) 0 0 V * L.transpose := by
    ext i j
    simp [hL1, hL2, Matrix.mul_apply, Fintype.sum_sum_type]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [h1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end PD

theorem det_split_pf (c h : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (a : P m → ℂ)
    (hs : ∑ l, a l • word c h l.1 ∈ sing c (Verma c h) (h + m)) :
    ∃ Q : Polynomial ℂ, (∀ x : ℂ, a (zP m) ^ (2 * pp (n - m)) * pt c (h + x) (Gm n).det =
        x ^ pp (n - m) * Q.eval x) ∧
      Q.eval 0 = eta c h a ^ pp (n - m) * pt c (h + m) (Gm (n - m)).det *
        pt c h (Vm m n).det := by
  obtain ⟨f, hf1, hf2, hf3⟩ := PD.exists_cf
  rw [← PD.om_vac] at hs
  have hr := PD.rad_om a hm hs
  have T0 : ∀ i j, (PD.Tm hmn f a c h i j).eval 0 =
      shap c h (PD.vf a c h i) (PD.vf a c h j) := by
    intro i j
    have := PD.Tm_eval hmn f a hf3 c h 0 i j
    rwa [add_zero] at this
  let T' : Matrix (PD.SI m n) (PD.SI m n) (Polynomial ℂ) := fun i j =>
    Sum.elim (fun l => (PD.Tm hmn f a c h (.inl l) j).divX)
      (fun μ => PD.Tm hmn f a c h (.inr μ) j) i
  let d : PD.SI m n → Polynomial ℂ := Sum.elim (fun _ => Polynomial.X) (fun _ => 1)
  have hT : PD.Tm hmn f a c h = Matrix.diagonal d * T' := by
    ext1 i j
    rw [Matrix.diagonal_mul]
    rcases i with l | μ
    · change _ = Polynomial.X * (PD.Tm hmn f a c h (.inl l) j).divX
      have h1 := Polynomial.divX_mul_X_add (PD.Tm hmn f a c h (.inl l) j)
      rw [Polynomial.coeff_zero_eq_eval_zero, T0, PD.vf_inl_rad a hr, map_zero, add_zero] at h1
      rw [mul_comm]; exact h1.symm
    · exact (one_mul _).symm
  refine ⟨T'.det, fun x => ?_, ?_⟩
  · have h1 := PD.Tm_det hmn f a hf1 hf2 c h
    have h2 : (PD.Tm hmn f a c h).det = Polynomial.X ^ pp (n - m) * T'.det := by
      rw [hT, Matrix.det_mul, Matrix.det_diagonal, Fintype.prod_sum_type]
      simp only [d, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, one_pow, mul_one,
        Finset.card_univ]
      rw [card_P]; rfl
    have h3 := congrArg (Polynomial.eval x) (h1.symm.trans h2)
    rwa [Polynomial.eval_mul, Polynomial.eval_C, PD.rho_eval, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X] at h3
  · have h1 : T'.det.eval 0 = (T'.map (Polynomial.eval 0)).det :=
      RingHom.map_det (Polynomial.evalRingHom 0) T'
    obtain ⟨BB, hBB⟩ : ∃ BB : Matrix (P (n - m)) {μ : P n // μ.1.count 0 < m} ℂ,
        ∀ l μ, (T' (.inl l) (.inr μ)).eval 0 = BB l μ := ⟨fun l μ => _, fun _ _ => rfl⟩
    have h2 : T'.map (Polynomial.eval 0) =
        Matrix.fromBlocks (eta c h a • Gn c (h + m) (n - m)) BB 0 ((Vm m n).map (pt c h)) := by
      ext1 i j
      rcases i with l | μ <;> rcases j with l' | μ'
      · change ((PD.Tm hmn f a c h (.inl l) (.inl l')).divX).eval 0 =
          eta c h a * pt c (h + m) (Gm (n - m) l l')
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
        exact PD.Tm_one hmn f a hf3 hm hs l l'
      · exact hBB l μ'
      · change (PD.Tm hmn f a c h (.inr μ) (.inl l')).eval 0 = 0
        rw [T0, shap_symm, PD.vf_inl_rad a hr]
      · change (PD.Tm hmn f a c h (.inr μ) (.inr μ')).eval 0 = pt c h (Gm n μ.1 μ'.1)
        rw [T0]; exact (pt_gram_word c h μ.1.1 μ'.1.1).symm
    have h3 : (Gn c (h + m) (n - m)).det = pt c (h + m) (Gm (n - m)).det :=
      (RingHom.map_det _ _).symm
    have h4 : ((Vm m n).map (pt c h)).det = pt c h (Vm m n).det := (RingHom.map_det _ _).symm
    rw [h1, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, card_P, h3, h4]
    rfl

theorem corank_split_pf (c h : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (a : P m → ℂ)
    (ha : a (zP m) ≠ 0) (hs : ∑ l, a l • word c h l.1 ∈ sing c (Verma c h) (h + m)) :
    Module.finrank ℂ (radn c h n) + ((Vm m n).map (pt c h)).rank = pp n := by
  obtain ⟨f, hf1, hf2, hf3⟩ := PD.exists_cf
  rw [← PD.om_vac] at hs
  have hr := PD.rad_om a hm hs
  have hB : IsUnit (PD.Bm hmn f a).det := by
    rw [PD.Bm_det hmn f a hf1 hf2]; exact (pow_ne_zero _ ha).isUnit
  have h1 : (PD.Bm hmn f a).transpose * (Gn c h n).submatrix (PD.ef hmn) (PD.ef hmn) *
      PD.Bm hmn f a = Matrix.fromBlocks 0 0 0 ((Vm m n).map (pt c h)) := by
    ext1 i j
    rw [PD.T0_eval hmn f a hf3]
    rcases i with l | μ
    · rw [PD.vf_inl_rad a hr]; rcases j with l' | μ' <;> rfl
    · rcases j with l' | μ'
      · rw [shap_symm, PD.vf_inl_rad a hr]; rfl
      · exact (pt_gram_word c h μ.1.1 μ'.1.1).symm
  have h2 : (Gn c h n).rank = ((Vm m n).map (pt c h)).rank := by
    rw [← PD.rank_block (A := P (n - m)) ((Vm m n).map (pt c h)), ← h1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hB,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rwa [Matrix.det_transpose])]
    exact (Matrix.rank_submatrix _ (Equiv.ofBijective _ (PD.ef_bij hmn))
      (Equiv.ofBijective _ (PD.ef_bij hmn))).symm
  rw [← h2]; exact finrank_radn c h n

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

/-- the determinant splits along the submodule generated by a singular vector -/
theorem det_split (c h : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (a : P m → ℂ)
    (hs : ∑ l, a l • word c h l.1 ∈ sing c (Verma c h) (h + m)) :
    ∃ Q : Polynomial ℂ, (∀ x : ℂ, a (zP m) ^ (2 * pp (n - m)) * pt c (h + x) (Gm n).det =
        x ^ pp (n - m) * Q.eval x) ∧
      Q.eval 0 = eta c h a ^ pp (n - m) * pt c (h + m) (Gm (n - m)).det *
        pt c h (Vm m n).det := by
  first | exact det_split_pf | (intros; apply det_split_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem corank_split (c h : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (a : P m → ℂ)
    (ha : a (zP m) ≠ 0) (hs : ∑ l, a l • word c h l.1 ∈ sing c (Verma c h) (h + m)) :
    Module.finrank ℂ (radn c h n) + ((Vm m n).map (pt c h)).rank = pp n := by
  first | exact corank_split_pf | (intros; apply corank_split_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PD2

/-- `g` is polynomial up to a power of `k`, with order of vanishing `d` at `k₀` -/
def Ord (k₀ : ℂ) (g : ℂ → ℂ) (d : ℕ) : Prop := ∃ (N : ℕ) (F : Polynomial ℂ), F ≠ 0 ∧
  (∀ k : ℂ, k ≠ 0 → F.eval k = k ^ N * g k) ∧ F.rootMultiplicity k₀ = d

variable {k₀ : ℂ}

theorem Ord.congr {f g : ℂ → ℂ} {d : ℕ} (hf : Ord k₀ f d) (h : ∀ k, k ≠ 0 → f k = g k) :
    Ord k₀ g d := by
  obtain ⟨N, F, h0, h1, h2⟩ := hf
  exact ⟨N, F, h0, fun k hk => by rw [h1 k hk, h k hk], h2⟩

theorem Ord.mul {f g : ℂ → ℂ} {d e : ℕ} (hf : Ord k₀ f d) (hg : Ord k₀ g e) :
    Ord k₀ (fun k => f k * g k) (d + e) := by
  obtain ⟨M, F, hF0, hF, rfl⟩ := hf
  obtain ⟨N, G, hG0, hG, rfl⟩ := hg
  exact ⟨M + N, F * G, mul_ne_zero hF0 hG0, fun k hk => by
    rw [Polynomial.eval_mul, hF k hk, hG k hk]; ring,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hF0 hG0)⟩

theorem Ord.const {a : ℂ} (ha : a ≠ 0) : Ord k₀ (fun _ => a) 0 :=
  ⟨0, Polynomial.C a, Polynomial.C_ne_zero.2 ha, fun k _ => by simp,
    Polynomial.rootMultiplicity_C _ _⟩

theorem Ord.pow {f : ℂ → ℂ} {d : ℕ} (hf : Ord k₀ f d) (n : ℕ) :
    Ord k₀ (fun k => f k ^ n) (n * d) := by
  induction n with
  | zero => simpa using Ord.const (k₀ := k₀) one_ne_zero
  | succ n ih =>
    have := ih.mul hf
    rw [Nat.succ_mul]
    exact this.congr fun k _ => by rw [pow_succ]

theorem Ord.prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {d : ι → ℕ}
    (hf : ∀ i ∈ s, Ord k₀ (f i) (d i)) : Ord k₀ (fun k => ∏ i ∈ s, f i k) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ord.const (k₀ := k₀) one_ne_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))).congr fun k _ => ?_
    rw [Finset.prod_insert ha]

theorem Ord.exists_ne {g : ℂ → ℂ} {d : ℕ} (hg : Ord k₀ g d) : ∃ k, k ≠ 0 ∧ g k ≠ 0 := by
  obtain ⟨N, F, h0, h1, -⟩ := hg
  by_contra hcon
  push Not at hcon
  refine mul_ne_zero h0 Polynomial.X_ne_zero (Polynomial.funext fun k => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
  by_cases hk : k = 0
  · rw [hk, mul_zero]
  · rw [h1 k hk, hcon k hk]; ring

theorem ratK_ord {g : ℂ → ℂ} (hg : RatK g) {k : ℂ} (hk : k ≠ 0) (h : g k ≠ 0) :
    ∃ d, Ord k₀ g d := by
  obtain ⟨N, F, hF⟩ := hg
  refine ⟨_, N, F, fun h0 => ?_, hF, rfl⟩
  have := hF k hk
  rw [h0, Polynomial.eval_zero] at this
  exact mul_ne_zero (pow_ne_zero _ hk) h this.symm

theorem ratK_ord_zero {g : ℂ → ℂ} (hg : RatK g) (hk : k₀ ≠ 0) (h : g k₀ ≠ 0) : Ord k₀ g 0 := by
  obtain ⟨N, F, hF⟩ := hg
  have h1 : F.eval k₀ ≠ 0 := by rw [hF k₀ hk]; exact mul_ne_zero (pow_ne_zero _ hk) h
  exact ⟨N, F, fun h0 => h1 (by rw [h0, Polynomial.eval_zero]), hF,
    Polynomial.rootMultiplicity_eq_zero h1⟩

theorem mult_X_pow (hk : k₀ ≠ 0) (N : ℕ) :
    (Polynomial.X ^ N : Polynomial ℂ).rootMultiplicity k₀ = 0 := by
  refine Polynomial.rootMultiplicity_eq_zero ?_
  rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_X]
  exact pow_ne_zero _ hk

theorem Ord.uniq (hk : k₀ ≠ 0) {g : ℂ → ℂ} {d e : ℕ} (hd : Ord k₀ g d) (he : Ord k₀ g e) :
    d = e := by
  obtain ⟨M, F, hF0, hF, rfl⟩ := hd
  obtain ⟨N, G, hG0, hG, rfl⟩ := he
  have h1 : F * Polynomial.X ^ N = G * Polynomial.X ^ M := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0:ℂ)).infinite_compl.mono fun k hk' => ?_)
    have hk' : k ≠ 0 := hk'
    change (F * Polynomial.X ^ N).eval k = (G * Polynomial.X ^ M).eval k
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      hF k hk', hG k hk']
    ring
  have h2 := congrArg (Polynomial.rootMultiplicity k₀) h1
  rwa [Polynomial.rootMultiplicity_mul (mul_ne_zero hF0 (pow_ne_zero _ Polynomial.X_ne_zero)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hG0 (pow_ne_zero _ Polynomial.X_ne_zero)),
    mult_X_pow hk, mult_X_pow hk, add_zero, add_zero] at h2

open Classical in
theorem Ord.lin (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    Ord k₀ (fun k => a - b * k) (if a = b * k₀ then 1 else 0) := by
  have h0 : (Polynomial.C a - Polynomial.C b * Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (fun p => Polynomial.eval 0 p) h
    have h2 := congrArg (fun p => Polynomial.eval 1 p) h
    simp at h1 h2
    rcases hab with h3 | h3
    · exact h3 h1
    · rw [h1, zero_sub, neg_eq_zero] at h2; exact h3 h2
  refine ⟨0, _, h0, fun k _ => by simp, ?_⟩
  split_ifs with h
  · have hb : b ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h; exact hab.elim (fun h1 => h1 h) (fun h1 => h1 rfl)
    have h1 : (Polynomial.C a - Polynomial.C b * Polynomial.X : Polynomial ℂ) =
        Polynomial.C (-b) * (Polynomial.X - Polynomial.C k₀) := by
      rw [h, Polynomial.C_mul, Polynomial.C_neg]; ring
    rw [h1] at h0 ⊢
    rw [Polynomial.rootMultiplicity_mul h0, Polynomial.rootMultiplicity_C,
      Polynomial.rootMultiplicity_X_sub_C_self]
  · refine Polynomial.rootMultiplicity_eq_zero fun h1 => h ?_
    rw [Polynomial.IsRoot] at h1
    simp at h1
    exact sub_eq_zero.1 h1

theorem Ord.quarter : Ord k₀ (fun k => (4 * k)⁻¹) 0 :=
  ⟨1, Polynomial.C (1/4), Polynomial.C_ne_zero.2 (by norm_num), fun k hk => by
    rw [Polynomial.eval_C]; field_simp, Polynomial.rootMultiplicity_C _ _⟩

open Classical in
/-- number of signs with `r - s k = ± N` -/
noncomputable def ind (k N : ℂ) (x : ℕ × ℕ) : ℕ :=
  (if (x.1:ℂ) - x.2 * k = N then 1 else 0) + (if (x.1:ℂ) - x.2 * k = -N then 1 else 0)

theorem SS_eq (k N : ℂ) (n : ℕ) : SS k N n = ∑ x ∈ prs n, ind k N x * pp (n - x.1 * x.2) := rfl

theorem mem_prs {n : ℕ} {x : ℕ × ℕ} : x ∈ prs n ↔ 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 * x.2 ≤ n := by
  rw [prs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h1, le_trans (Nat.le_mul_of_pos_right _ h2) h3⟩, h2,
      le_trans (Nat.le_mul_of_pos_left _ h1) h3⟩, h3⟩

theorem ord_one (r s : ℕ) (hr : 1 ≤ r) (x : ℕ × ℕ) (hx : x ≠ (r, s)) :
    Ord k₀ (fun k => HK r s k - HK x.1 x.2 k) (ind k₀ ((r:ℂ) - s * k₀) x) := by
  obtain ⟨r', s'⟩ := x
  have h1 := Ord.lin (k₀ := k₀) ((r:ℂ) - r') ((s:ℂ) - s') (by
    by_contra h
    push Not at h
    exact hx (Prod.ext (Nat.cast_injective (R := ℂ) (sub_eq_zero.1 h.1).symm)
      (Nat.cast_injective (R := ℂ) (sub_eq_zero.1 h.2).symm)))
  have h2 := Ord.lin (k₀ := k₀) ((r:ℂ) + r') ((s:ℂ) + s') (Or.inl (by
    exact_mod_cast (by omega : r + r' ≠ 0)))
  have h3 := ((Ord.quarter (k₀ := k₀)).mul h1).mul h2
  have hA : ((r:ℂ) - r' = ((s:ℂ) - s') * k₀) ↔ ((r':ℂ) - s' * k₀ = (r:ℂ) - s * k₀) :=
    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  have hB : ((r:ℂ) + r' = ((s:ℂ) + s') * k₀) ↔ ((r':ℂ) - s' * k₀ = -((r:ℂ) - s * k₀)) :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [zero_add, if_congr hA rfl rfl, if_congr hB rfl rfl] at h3
  refine h3.congr fun k hk => ?_
  simp only [HK]
  field_simp
  ring

theorem ord_two (r s : ℕ) (hr : 1 ≤ r) (x : ℕ × ℕ) (hx : 1 ≤ x.2) :
    Ord k₀ (fun k => HK r s k + (r * s : ℕ) - HK x.1 x.2 k) (ind k₀ ((r:ℂ) + s * k₀) x) := by
  obtain ⟨r', s'⟩ := x
  have h1 := Ord.lin (k₀ := k₀) ((r:ℂ) - r') (-((s:ℂ) + s')) (Or.inr (by
    rw [neg_ne_zero]
    exact_mod_cast (by simp only at hx; omega : s + s' ≠ 0)))
  have h2 := Ord.lin (k₀ := k₀) ((r:ℂ) + r') (-((s:ℂ) - s')) (Or.inl (by
    exact_mod_cast (by omega : r + r' ≠ 0)))
  have h3 := ((Ord.quarter (k₀ := k₀)).mul h1).mul h2
  have hA : ((r:ℂ) - r' = -((s:ℂ) + s') * k₀) ↔ ((r':ℂ) - s' * k₀ = (r:ℂ) + s * k₀) :=
    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  have hB : ((r:ℂ) + r' = -((s:ℂ) - s') * k₀) ↔ ((r':ℂ) - s' * k₀ = -((r:ℂ) + s * k₀)) :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [zero_add, if_congr hA rfl rfl, if_congr hB rfl rfl] at h3
  refine h3.congr fun k hk => ?_
  simp only [HK]
  push_cast
  field_simp
  ring

/-- the identity (*) at a fixed `k` -/
theorem key (k : ℂ) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (n : ℕ) (hmn : r * s ≤ n)
    (a : P (r * s) → ℂ) (ha : ∑ l, a l • word (CK k) (HK r s k) l.1 ∈
        sing (CK k) (Verma (CK k) (HK r s k)) (HK r s k + (r * s : ℕ))) (C : ℂ)
    (hC : ∀ h : ℂ, pt (CK k) h (Gm n).det =
      C * ∏ x ∈ prs n, (h - HK x.1 x.2 k) ^ pp (n - x.1 * x.2)) :
    eta (CK k) (HK r s k) a ^ pp (n - r * s) *
      pt (CK k) (HK r s k + (r * s : ℕ)) (Gm (n - r * s)).det *
        pt (CK k) (HK r s k) (Vm (r * s) n).det =
    a (zP (r * s)) ^ (2 * pp (n - r * s)) *
      (C * ∏ x ∈ (prs n).erase (r, s), (HK r s k - HK x.1 x.2 k) ^ pp (n - x.1 * x.2)) := by
  obtain ⟨Q, hQ, hQ0⟩ := det_split (CK k) (HK r s k) (r * s) n (Nat.mul_pos hr hs) hmn a ha
  rw [← hQ0]
  have hmem : (r, s) ∈ prs n := mem_prs.2 ⟨hr, hs, hmn⟩
  let R : Polynomial ℂ := Polynomial.C (a (zP (r * s)) ^ (2 * pp (n - r * s)) * C) *
    ∏ x ∈ (prs n).erase (r, s),
      (Polynomial.C (HK r s k - HK x.1 x.2 k) + Polynomial.X) ^ pp (n - x.1 * x.2)
  have hR : ∀ y, R.eval y = a (zP (r * s)) ^ (2 * pp (n - r * s)) * C *
      ∏ x ∈ (prs n).erase (r, s), (HK r s k - HK x.1 x.2 k + y) ^ pp (n - x.1 * x.2) := by
    intro y
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
  have hQR : Q = R := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0:ℂ)).infinite_compl.mono fun y hy => ?_)
    have hy : y ≠ 0 := hy
    refine mul_left_cancel₀ (pow_ne_zero (pp (n - r * s)) hy) ?_
    rw [← hQ y, hC, hR, ← Finset.mul_prod_erase _ _ hmem]
    have h1 : ∏ x ∈ (prs n).erase (r, s), (HK r s k + y - HK x.1 x.2 k) ^ pp (n - x.1 * x.2) =
        ∏ x ∈ (prs n).erase (r, s), (HK r s k - HK x.1 x.2 k + y) ^ pp (n - x.1 * x.2) :=
      Finset.prod_congr rfl fun x _ => by rw [add_sub_right_comm]
    rw [h1]
    simp only [add_sub_cancel_left]
    ring
  rw [hQR, hR, mul_assoc]
  simp only [add_zero]

/-- weighted count of the pairs different from `(r, s)` -/
noncomputable def ee (k : ℂ) (r s n : ℕ) : ℕ :=
  ∑ x ∈ (prs n).erase (r, s), ind k ((r:ℂ) - s * k) x * pp (n - x.1 * x.2)

theorem SS_split (k : ℂ) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (n : ℕ) (hmn : r * s ≤ n) :
    SS k ((r:ℂ) - s * k) n =
      ind k ((r:ℂ) - s * k) (r, s) * pp (n - r * s) + ee k r s n := by
  rw [SS_eq, ee, ← Finset.add_sum_erase _ _ (mem_prs.2 ⟨hr, hs, hmn⟩ : (r, s) ∈ prs n)]

theorem self_pos (k : ℂ) (r s : ℕ) : 1 ≤ ind k ((r:ℂ) - s * k) (r, s) := by
  unfold ind
  rw [if_pos rfl]; omega

theorem ratK_level (r s m : ℕ) : RatK fun k => HK r s k + (m : ℂ) := (RatK.HK r s).add (.const _)

/-- orders of the factors of (*) -/
theorem ord_id (hk : k₀ ≠ 0) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (n : ℕ) (hmn : r * s ≤ n)
    (W : P (r * s) → Polynomial ℂ) (hWz : (W (zP (r * s))).eval k₀ ≠ 0)
    (hW : ∀ k : ℂ, k ≠ 0 → ∑ l, (W l).eval k • word (CK k) (HK r s k) l.1 ∈
        sing (CK k) (Verma (CK k) (HK r s k)) (HK r s k + (r * s : ℕ))) :
    ∃ dη dV : ℕ, Ord k₀ (fun k => eta (CK k) (HK r s k) fun l => (W l).eval k) dη ∧
      Ord k₀ (fun k => pt (CK k) (HK r s k) (Vm (r * s) n).det) dV ∧
      pp (n - r * s) * dη + SS k₀ ((r:ℂ) + s * k₀) (n - r * s) + dV = ee k₀ r s n := by
  obtain ⟨C, hC0, hC⟩ := kac n
  obtain ⟨C', hC0', hC'⟩ := kac (n - r * s)
  have hη : RatK fun k => eta (CK k) (HK r s k) fun l => (W l).eval k := by
    unfold eta
    exact RatK.sum _ fun l _ => RatK.sum _ fun l' _ =>
      ((RatK.poly (W l)).mul (.poly (W l'))).mul (RatK.CK.pt (.HK r s) _)
  have hV : RatK fun k => pt (CK k) (HK r s k) (Vm (r * s) n).det := RatK.CK.pt (.HK r s) _
  have hD : Ord k₀ (fun k => pt (CK k) (HK r s k + (r * s : ℕ)) (Gm (n - r * s)).det)
      (SS k₀ ((r:ℂ) + s * k₀) (n - r * s)) := by
    have h1 := (Ord.const (k₀ := k₀) hC0').mul (Ord.prod (prs (n - r * s)) fun x hx =>
      (ord_two (k₀ := k₀) r s hr x (mem_prs.1 hx).2.1).pow (pp (n - r * s - x.1 * x.2)))
    rw [zero_add] at h1
    rw [SS_eq, Finset.sum_congr rfl fun x _ => mul_comm _ _]
    exact h1.congr fun k hk => (hC' k hk _).symm
  have hRHS : Ord k₀ (fun k => (W (zP (r * s))).eval k ^ (2 * pp (n - r * s)) *
      (C * ∏ x ∈ (prs n).erase (r, s), (HK r s k - HK x.1 x.2 k) ^ pp (n - x.1 * x.2)))
      (ee k₀ r s n) := by
    have h1 := ((ratK_ord_zero (RatK.poly (W (zP (r * s)))) hk hWz).pow (2 * pp (n - r * s))).mul
      ((Ord.const (k₀ := k₀) hC0).mul (Ord.prod ((prs n).erase (r, s)) fun x hx =>
        (ord_one (k₀ := k₀) r s hr x (Finset.ne_of_mem_erase hx)).pow (pp (n - x.1 * x.2))))
    rw [mul_zero, zero_add, zero_add] at h1
    rw [ee, Finset.sum_congr rfl fun x _ => mul_comm _ _]
    exact h1
  have hid := fun k (hk : k ≠ 0) => key k r s hr hs n hmn (fun l => (W l).eval k) (hW k hk) C
    (hC k hk)
  obtain ⟨k₁, hk₁, hne⟩ := hRHS.exists_ne
  rw [← hid k₁ hk₁] at hne
  have hne2 := right_ne_zero_of_mul hne
  have hne1 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hpp : pp (n - r * s) ≠ 0 := Fintype.card_ne_zero
  obtain ⟨dη, h1⟩ := ratK_ord (k₀ := k₀) hη hk₁ fun h => hne1 (by rw [h, zero_pow hpp])
  obtain ⟨dV, h2⟩ := ratK_ord (k₀ := k₀) hV hk₁ hne2
  refine ⟨dη, dV, h1, h2, ?_⟩
  exact Ord.uniq hk (((h1.pow (pp (n - r * s))).mul hD).mul h2)
    (hRHS.congr fun k hk => (hid k hk).symm)

/-- number of the words with fewer than `m` letters `L₋₁` -/
theorem card_Vm (m n : ℕ) (hmn : m ≤ n) :
    Fintype.card {μ : P n // μ.1.count 0 < m} + pp (n - m) = pp n := by
  classical
  have h1 : Fintype.card {μ : P n // ¬ μ.1.count 0 < m} = pp (n - m) := by
    have e1 : {μ : P n // ¬ μ.1.count 0 < m} ≃ {l : n.Partition // m ≤ l.parts.count 1} :=
      (PEquiv n).subtypeEquiv fun μ => by
        have : Multiset.count 1 (PEquiv n μ).parts = μ.1.count 0 := by
          change Multiset.count 1 ((μ.1.map (· + 1) : List ℕ) : Multiset ℕ) = _
          rw [Multiset.coe_count]
          exact List.count_map_of_injective μ.1 (· + 1) (fun a b h => Nat.succ_injective h) 0
        rw [this, not_lt]
    have e2 := VirCount.removeEquiv n 1 m one_pos (by rw [one_mul]; exact hmn)
    rw [Fintype.card_congr (e1.trans e2), one_mul]; rfl
  have h2 := Fintype.card_congr (Equiv.sumCompl fun μ : P n => μ.1.count 0 < m)
  rw [Fintype.card_sum, h1, card_P] at h2
  exact h2

/-- the corank of `Vm` is at most the order of vanishing of its determinant -/
theorem corank_le (hk : k₀ ≠ 0) (r s m n d : ℕ)
    (hd : Ord k₀ (fun k => pt (CK k) (HK r s k) (Vm m n).det) d) :
    Fintype.card {μ : P n // μ.1.count 0 < m} ≤
      ((Vm m n).map (pt (CK k₀) (HK r s k₀))).rank + d := by
  classical
  choose N F hF using fun i j => RatK.CK.pt (.HK r s) (Vm m n i j)
  let M : ℕ := ∑ i, ∑ j, N i j
  have hM : ∀ i j, N i j ≤ M := fun i j =>
    (Finset.single_le_sum (f := fun j => N i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, N i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  let A : Matrix {μ : P n // μ.1.count 0 < m} {μ : P n // μ.1.count 0 < m} (Polynomial ℂ) :=
    fun i j => F i j * Polynomial.X ^ (M - N i j)
  have hA : ∀ k : ℂ, k ≠ 0 → A.map (Polynomial.eval k) =
      (k ^ M) • (Vm m n).map (pt (CK k) (HK r s k)) := by
    intro k hk
    ext i j
    change (F i j * Polynomial.X ^ (M - N i j)).eval k =
      k ^ M * pt (CK k) (HK r s k) (Vm m n i j)
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hF i j k hk, mul_right_comm,
      ← pow_add, Nat.add_sub_cancel' (hM i j)]
  have hdet : ∀ k : ℂ, k ≠ 0 → A.det.eval k = k ^ (M * Fintype.card
      {μ : P n // μ.1.count 0 < m}) * pt (CK k) (HK r s k) (Vm m n).det := by
    intro k hk
    have h1 : A.det.eval k = (A.map (Polynomial.eval k)).det :=
      (Polynomial.evalRingHom k).map_det A
    rw [h1, hA k hk, Matrix.det_smul, ← pow_mul, RingHom.map_det]
    rfl
  have hA0 : A.det ≠ 0 := by
    obtain ⟨k₁, hk₁, hne⟩ := hd.exists_ne
    intro h0
    have := hdet k₁ hk₁
    rw [h0, Polynomial.eval_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hk₁) hne this.symm
  have hmult : A.det.rootMultiplicity k₀ = d := Ord.uniq hk ⟨_, _, hA0, hdet, rfl⟩ hd
  have hrank : (A.map (Polynomial.eval k₀)).rank ≤
      ((Vm m n).map (pt (CK k₀) (HK r s k₀))).rank := by
    rw [hA k₀ hk, Matrix.smul_eq_diagonal_mul]
    exact Matrix.rank_mul_le_right _ _
  have hle : (A.map (Polynomial.eval k₀)).rank ≤ Fintype.card {μ : P n // μ.1.count 0 < m} :=
    Matrix.rank_le_card_width _
  have := (Polynomial.le_rootMultiplicity_iff hA0).2 (VirCount.pow_dvd_det A k₀
    (Fintype.card {μ : P n // μ.1.count 0 < m} - (A.map (Polynomial.eval k₀)).rank) (by omega))
  omega

theorem det_ne_zero_of_rank {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (h : Fintype.card ι ≤ A.rank) : A.det ≠ 0 := by
  have h1 : LinearMap.range A.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [Module.finrank_fintype_fun_eq_card]; exact h
  have h2 : Function.Injective A.mulVec := by
    have := (LinearMap.injective_iff_surjective (f := A.mulVecLin)).2 (LinearMap.range_eq_top.1 h1)
    exact this
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (h2 (by rw [hv0, Matrix.mulVec_zero]))

/-- below the lowest Kac pair the radical vanishes -/
theorem low (k : ℂ) (hk : k ≠ 0) (r s : ℕ)
    (hmin : ∀ x ∈ Lk k ((r:ℂ) - s * k), r * s ≤ x.1 * x.2) (j : ℕ) (hj : j < r * s) :
    radn (CK k) (HK r s k) j = ⊥ := by
  obtain ⟨C, hC0, hC⟩ := kac j
  refine radn_eq_bot ?_
  rw [hC k hk]
  refine mul_ne_zero hC0 (Finset.prod_ne_zero_iff.2 fun x hx => pow_ne_zero _ fun h => ?_)
  obtain ⟨h1, h2, h3⟩ := mem_prs.1 hx
  have := hmin x ⟨h1, h2, by
    simp only [HK] at h
    field_simp at h
    linear_combination -h⟩
  omega

/-- in the lowest level the radical is at most one-dimensional -/
theorem rad_low_le (c h : ℂ) (m : ℕ) (hlow : ∀ j < m, radn c h j = ⊥) :
    Module.finrank ℂ (radn c h m) ≤ 1 := by
  by_cases h0 : radn c h m = ⊥
  · rw [h0, finrank_bot]; exact Nat.zero_le _
  · obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine finrank_le_one (⟨t, ht⟩ : radn c h m) fun x => ?_
    obtain ⟨a, ha⟩ := uniq c h m t x.1 (sing_of_low hlow ht) (sing_of_low hlow x.2) ht0
    exact ⟨a, Subtype.ext ha.symm⟩

end PD2

open PD2 in
theorem rad_bound_pf (k : ℂ) (hk : k ≠ 0) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hmin : ∀ x ∈ Lk k ((r:ℂ) - s * k), r * s ≤ x.1 * x.2) (n : ℕ) :
    (Module.finrank ℂ (radn (CK k) (HK r s k) n) : ℤ) ≤ ub k r s n := by
  have hlow := low k hk r s hmin
  by_cases hmn : r * s ≤ n
  swap
  · rw [ub, if_neg hmn, hlow n (by omega), finrank_bot]; simp
  have hm : 1 ≤ r * s := Nat.mul_pos hr hs
  have hp0 : pp 0 = 1 := by unfold pp; simp
  obtain ⟨W, hWz, hW⟩ := exists_family k hk r s hr hs
  -- the lowest level: order of `eta`
  obtain ⟨e, d0, he, hd0, h0⟩ := ord_id hk r s hr hs (r * s) le_rfl W hWz hW
  have hS0 : SS k ((r:ℂ) + s * k) 0 = 0 := by rw [SS_eq]; simp [prs]
  have hd00 : d0 = 0 := by
    have h1 := corank_split (CK k) (HK r s k) (r * s) (r * s) hm le_rfl _ hWz (hW k hk)
    have h2 := rad_low_le (CK k) (HK r s k) (r * s) hlow
    have h3 := card_Vm (r * s) (r * s) le_rfl
    rw [Nat.sub_self, hp0] at h3
    have h4 := det_ne_zero_of_rank ((Vm (r * s) (r * s)).map (pt (CK k) (HK r s k))) (by omega)
    refine Ord.uniq hk hd0 (ratK_ord_zero (RatK.CK.pt (.HK r s) _) hk ?_)
    rw [RingHom.map_det]; exact h4
  rw [Nat.sub_self, hp0, hS0, hd00, one_mul, add_zero, add_zero] at h0
  obtain ⟨e', d, he', hd, h1⟩ := ord_id hk r s hr hs n hmn W hWz hW
  rw [Ord.uniq hk he' he, h0] at h1
  have h2 := corank_le hk r s (r * s) n d hd
  have h3 := corank_split (CK k) (HK r s k) (r * s) n hm hmn _ hWz (hW k hk)
  have h4 := card_Vm (r * s) n hmn
  have h5 := SS_split k r s hr hs n hmn
  have h6 := SS_split k r s hr hs (r * s) le_rfl
  rw [Nat.sub_self, hp0, mul_one] at h6
  rw [ub, if_pos hmn, h5, h6]
  have h7 : Module.finrank ℂ (radn (CK k) (HK r s k) n) ≤ pp (n - r * s) + d := by omega
  zify at h7 h1
  push_cast
  linarith

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem rad_bound (k : ℂ) (hk : k ≠ 0) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hmin : ∀ x ∈ Lk k ((r:ℂ) - s * k), r * s ≤ x.1 * x.2) (n : ℕ) :
    (Module.finrank ℂ (radn (CK k) (HK r s k) n) : ℤ) ≤ ub k r s n := by
  first | exact rad_bound_pf | (intros; apply rad_bound_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PE1

open VirCount

theorem exists_least {S : Set (ℕ × ℕ)} (hS : S.Nonempty) : ∃ r s : ℕ, (r, s) ∈ S ∧
    ∀ x ∈ S, r * s ≤ x.1 * x.2 := by
  obtain ⟨⟨r, s⟩, h1, h2⟩ := (measure fun x : ℕ × ℕ => x.1 * x.2).wf.has_min S hS
  exact ⟨r, s, h1, fun x hx => not_lt.1 (h2 x hx)⟩

theorem mem_prs {n : ℕ} {x : ℕ × ℕ} : x ∈ prs n ↔ 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 * x.2 ≤ n := by
  unfold prs
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, ⟨h2, -⟩⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩⟩, h3⟩

/-- the chain alternative follows from an identity -/
theorem chain_ub {k : ℂ} {r s : ℕ} (h : ∀ n, r * s ≤ n → SS k ((r:ℂ) - s * k) n =
    SS k ((r:ℂ) - s * k) (r * s) * pp (n - r * s) + SS k ((r:ℂ) + s * k) (n - r * s)) (n : ℕ) :
    ub k r s n ≤ ppz n (r * s) := by
  unfold ub ppz
  split_ifs with h1
  · rw [h n h1]; push_cast; linarith
  · exact le_rfl

theorem comb_irr (k : ℂ) (hirr : ∀ a b : ℤ, b ≠ 0 → (b:ℂ) * k ≠ a) (r s : ℕ) (hr : 1 ≤ r)
    (hs : 1 ≤ s) : (∀ x ∈ Lk k ((r:ℂ) - s * k), x = (r, s)) ∧ ∀ n, ub k r s n ≤ ppz n (r * s) := by
  have key : ∀ a b : ℕ, 1 ≤ a → (a:ℂ) - b * k = r - s * k ∨ (a:ℂ) - b * k = -(r - s * k) →
      (a, b) = (r, s) := by
    rintro a b ha (h | h)
    · by_cases hb : b = s
      · subst hb
        have : (a:ℂ) = r := by linear_combination h
        rw [Nat.cast_injective this]
      · refine absurd ?_ (hirr (a - r) (b - s) (by omega))
        push_cast; linear_combination -h
    · refine absurd ?_ (hirr (a + r) (b + s) (by omega))
      push_cast; linear_combination -h
  have h2 : ¬ ((r:ℂ) - s * k = -(r - s * k)) := by
    intro h
    refine hirr (2 * r) (2 * s) (by omega) ?_
    push_cast; linear_combination -h
  have hS : ∀ n, r * s ≤ n → SS k ((r:ℂ) - s * k) n = pp (n - r * s) := by
    intro n hn
    unfold SS
    rw [Finset.sum_eq_single (r, s)]
    · rw [if_pos rfl, if_neg h2]; simp
    · rintro ⟨a, b⟩ hx hne
      have hx := mem_prs.1 hx
      rw [if_neg fun h => hne (key a b hx.1 (Or.inl h)),
        if_neg fun h => hne (key a b hx.1 (Or.inr h))]
      simp
    · intro h; exact absurd (mem_prs.2 ⟨hr, hs, hn⟩) h
  have hS' : ∀ n, SS k ((r:ℂ) + s * k) n = 0 := by
    intro n
    refine Finset.sum_eq_zero ?_
    rintro ⟨a, b⟩ hx
    have hx := mem_prs.1 hx
    rw [if_neg, if_neg]
    · simp
    · intro h
      dsimp only at h hx
      by_cases hb : b = s
      · subst hb
        have : ((a + r : ℕ):ℂ) = 0 := by push_cast; linear_combination h
        rw [Nat.cast_eq_zero] at this; omega
      · refine hirr (a + r) (b - s) (by omega) ?_
        push_cast; linear_combination -h
    · intro h
      dsimp only at h hx
      refine hirr (a - r) (b + s) (by omega) ?_
      push_cast; linear_combination -h
  refine ⟨?_, chain_ub fun n hn => ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb, h⟩
    exact key a b ha (sq_eq_sq_iff_eq_or_eq_neg.1 h)
  · rw [hS n hn, hS _ le_rfl, hS', Nat.sub_self]
    have : pp 0 = 1 := by simp [pp]
    rw [this]; ring

/-! ### integer labels -/

/-- `SS` with integer label -/
def SZ (p q A : ℤ) (n : ℕ) : ℕ := ∑ x ∈ prs n,
  ((if q * x.1 - p * x.2 = A then 1 else 0) + (if q * x.1 - p * x.2 = -A then 1 else 0)) *
    pp (n - x.1 * x.2)

def LZ (p q A : ℤ) : Set (ℕ × ℕ) := {x | 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ (q * x.1 - p * x.2) ^ 2 = A ^ 2}

theorem SZ_neg (p q A : ℤ) (n : ℕ) : SZ p q (-A) n = SZ p q A n := by
  unfold SZ
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [neg_neg, add_comm (if q * (x.1:ℤ) - p * x.2 = -A then 1 else 0)]

theorem LZ_abs (p q A : ℤ) : LZ p q |A| = LZ p q A := by
  ext x
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [sq_abs]

theorem SZ_abs (p q A : ℤ) (n : ℕ) : SZ p q |A| n = SZ p q A n := by
  rcases abs_choice A with h | h <;> rw [h]
  exact SZ_neg _ _ _ _

section cast
variable {k : ℂ} {p q : ℤ} (hq : q ≠ 0) (hk : k = p / q)
include hq hk

theorem cast_iff {N : ℂ} {A : ℤ} (hN : (q:ℂ) * N = A) (r s : ℕ) :
    (r:ℂ) - s * k = N ↔ q * r - p * s = A := by
  have hq' : (q:ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h1 : (q:ℂ) * ((r:ℂ) - s * k) = ((q * r - p * s : ℤ):ℂ) := by
    rw [hk]; push_cast; field_simp
  constructor
  · intro h; rw [h, hN] at h1; exact (Int.cast_injective h1).symm
  · intro h; rw [h, ← hN] at h1; exact mul_left_cancel₀ hq' h1

theorem SS_eq_SZ {N : ℂ} {A : ℤ} (hN : (q:ℂ) * N = A) (n : ℕ) : SS k N n = SZ p q A n := by
  unfold SS SZ
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_congr (cast_iff hq hk hN x.1 x.2) rfl rfl, if_congr (cast_iff hq hk
    (N := -N) (A := -A) (by push_cast; rw [← hN]; ring) x.1 x.2) rfl rfl]

theorem Lk_eq {N : ℂ} {A : ℤ} (hN : (q:ℂ) * N = A) : Lk k N = LZ p q A := by
  ext x
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg, cast_iff hq hk hN x.1 x.2,
    cast_iff hq hk (N := -N) (A := -A) (by push_cast; rw [← hN]; ring) x.1 x.2]

theorem lab_sub (r s : ℕ) : (q:ℂ) * ((r:ℂ) - s * k) = ((q * r - p * s : ℤ):ℂ) := by
  have hq' : (q:ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [hk]; push_cast; field_simp

theorem lab_add (r s : ℕ) : (q:ℂ) * ((r:ℂ) + s * k) = ((q * r + p * s : ℤ):ℂ) := by
  have hq' : (q:ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [hk]; push_cast; field_simp

end cast

/-! ### chain case: sums over the lattice -/

/-- lattice points of level between `1` and `n` -/
noncomputable def LF (p q A : ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-n:ℤ) n) ×ˢ (Finset.Icc (-n:ℤ) n)).filter fun x =>
    1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ n ∧ q * x.1 - p * x.2 = A

theorem bd {a b n : ℤ} (h1 : 1 ≤ a * b) (h2 : a * b ≤ n) : -n ≤ a ∧ a ≤ n := by
  rcases lt_trichotomy a 0 with h | h | h
  · have hb : b < 0 := by by_contra hb; push Not at hb; nlinarith
    constructor <;> nlinarith
  · subst h; omega
  · have hb : 0 < b := by by_contra hb; push Not at hb; nlinarith
    constructor <;> nlinarith

theorem mem_LF {p q A : ℤ} {n : ℕ} {x : ℤ × ℤ} : x ∈ LF p q A n ↔
    1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ n ∧ q * x.1 - p * x.2 = A := by
  unfold LF
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨⟨bd h.1 h.2.1, ?_⟩, h⟩⟩
  rw [mul_comm] at h
  exact bd h.1 h.2.1

theorem SZ_eq_LF (p q A : ℤ) (n : ℕ) :
    SZ p q A n = ∑ x ∈ LF p q A n, pp (n - (x.1 * x.2).toNat) := by
  classical
  unfold SZ
  simp_rw [add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not (LF p q A n) (fun x => 0 < x.1)]
  congr 1
  · refine Finset.sum_bij (fun x _ => ((x.1:ℤ), (x.2:ℤ))) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hA⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2, h3⟩ := mem_prs.1 hx
      refine Finset.mem_filter.2 ⟨mem_LF.2 ⟨?_, ?_, hA⟩, ?_⟩
      · dsimp only; exact_mod_cast Nat.mul_pos h1 h2
      · dsimp only; exact_mod_cast h3
      · dsimp only; exact_mod_cast h1
    · intro x _ y _ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨a, b⟩ hx
      obtain ⟨hx, ha⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2, h3⟩ := mem_LF.1 hx
      dsimp only at ha h1 h2 h3
      have hb : 0 < b := by by_contra hb; push Not at hb; nlinarith
      lift a to ℕ using ha.le
      lift b to ℕ using hb.le
      exact ⟨(a, b), Finset.mem_filter.2 ⟨mem_prs.2 ⟨by exact_mod_cast ha, by exact_mod_cast hb,
        by exact_mod_cast h2⟩, h3⟩, rfl⟩
    · intro x _
      congr 2
  · refine Finset.sum_bij (fun x _ => (-(x.1:ℤ), -(x.2:ℤ))) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hA⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2, h3⟩ := mem_prs.1 hx
      refine Finset.mem_filter.2 ⟨mem_LF.2 ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [neg_mul_neg]; exact_mod_cast Nat.mul_pos h1 h2
      · rw [neg_mul_neg]; exact_mod_cast h3
      · dsimp only; linarith
      · dsimp only; omega
    · intro x _ y _ h
      simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨a, b⟩ hx
      obtain ⟨hx, ha⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2, h3⟩ := mem_LF.1 hx
      dsimp only at ha h1 h2 h3
      have ha : 0 < -a := by
        rcases lt_trichotomy a 0 with h | h | h
        · omega
        · subst h; omega
        · exact absurd h ha
      have hb : 0 < -b := by by_contra hb; push Not at hb; nlinarith
      obtain ⟨a', rfl⟩ : ∃ a', a = -a' := ⟨-a, by ring⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = -b' := ⟨-b, by ring⟩
      rw [neg_neg] at ha hb
      lift a' to ℕ using ha.le
      lift b' to ℕ using hb.le
      rw [neg_mul_neg] at h2
      exact ⟨(a', b'), Finset.mem_filter.2 ⟨mem_prs.2 ⟨by exact_mod_cast ha, by exact_mod_cast hb,
        by exact_mod_cast h2⟩, by dsimp only; linarith⟩, rfl⟩
    · intro x _
      rw [neg_mul_neg]
      congr 2

theorem LF_low {p q A : ℤ} {m : ℕ} (hmin : ∀ x ∈ LZ p q A, m ≤ x.1 * x.2) {n : ℕ} {x : ℤ × ℤ}
    (hx : x ∈ LF p q A n) : (m:ℤ) ≤ x.1 * x.2 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨h1, h2, h3⟩ := mem_LF.1 hx
  dsimp only at h1 h2 h3 ⊢
  have h0 : a.natAbs * b.natAbs = (a * b).natAbs := (Int.natAbs_mul a b).symm
  have ha : a ≠ 0 := by rintro rfl; omega
  have hb : b ≠ 0 := by rintro rfl; omega
  have := hmin (a.natAbs, b.natAbs) ⟨Int.natAbs_pos.2 ha, Int.natAbs_pos.2 hb, by
    rcases lt_or_gt_of_ne ha with h | h
    · have hb : b < 0 := by by_contra hb; push Not at hb; nlinarith
      dsimp only
      rw [Int.ofNat_natAbs_of_nonpos h.le, Int.ofNat_natAbs_of_nonpos hb.le, ← h3]; ring
    · have hb : 0 < b := by by_contra hb; push Not at hb; nlinarith
      dsimp only
      rw [Int.natAbs_of_nonneg h.le, Int.natAbs_of_nonneg hb.le, ← h3]⟩
  dsimp only at this
  rw [h0] at this
  omega

theorem chain_id {p q : ℤ} (hc : IsCoprime p q) (hp : p ≠ 0) (hq : q ≠ 0) (r s : ℕ)
    (hA : p ∣ q * r - p * s ∨ q ∣ q * r - p * s)
    (hmin : ∀ x ∈ LZ p q (q * r - p * s), r * s ≤ x.1 * x.2) (n : ℕ) (hn : r * s ≤ n) :
    SZ p q (q * r - p * s) n = SZ p q (q * r - p * s) (r * s) * pp (n - r * s) +
      SZ p q (q * r + p * s) (n - r * s) := by
  classical
  set A := q * r - p * s with hAdef
  have hpp0 : pp 0 = 1 := by simp [pp]
  obtain ⟨u, v, e, he, huv, h2, h3⟩ : ∃ u v e : ℤ, (e = 1 ∨ e = -1) ∧
      (∀ a b : ℤ, q * a - p * b = A → (a + u) * (b + v) = a * b - r * s) ∧
      (∀ a b : ℤ, q * a - p * b = A ↔ q * (a + u) - p * (b + v) = e * (q * r + p * s)) ∧ True := by
    rcases hA with h | h
    · have h1 : p ∣ q * r := by
        have := dvd_add h (dvd_mul_right p s); rwa [hAdef, sub_add_cancel] at this
      obtain ⟨ρ, hρ⟩ := hc.dvd_of_dvd_mul_left h1
      refine ⟨-r, q * ρ, -1, Or.inr rfl, fun a b hab => ?_, fun a b => ?_, trivial⟩
      · refine mul_left_cancel₀ hp ?_
        rw [hAdef] at hab
        linear_combination (q * r - q * a) * hρ + (r:ℤ) * hab
      · rw [hAdef]
        constructor <;> intro hab
        · linear_combination hab + q * hρ
        · linear_combination hab - q * hρ
    · have h1 : q ∣ p * s := by
        have := dvd_sub (dvd_mul_right q r) h; rwa [hAdef, sub_sub_cancel] at this
      obtain ⟨σ, hσ⟩ := hc.symm.dvd_of_dvd_mul_left h1
      refine ⟨p * σ, -s, 1, Or.inl rfl, fun a b hab => ?_, fun a b => ?_, trivial⟩
      · refine mul_left_cancel₀ hq ?_
        rw [hAdef] at hab
        linear_combination (p * s - p * b) * hσ - (s:ℤ) * hab
      · rw [hAdef]
        constructor <;> intro hab
        · linear_combination hab - p * hσ
        · linear_combination hab + p * hσ
  have hx : SZ p q (q * r + p * s) (n - r * s) = SZ p q (e * (q * r + p * s)) (n - r * s) := by
    rcases he with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, SZ_neg]
  rw [hx, SZ_eq_LF, SZ_eq_LF, SZ_eq_LF,
    ← Finset.sum_filter_add_sum_filter_not (LF p q A n) (fun x => x.1 * x.2 = (r * s : ℕ)),
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr ?_ ?_
    · ext x
      rw [Finset.mem_filter, mem_LF, mem_LF]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h4.le, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have := LF_low hmin (mem_LF.2 ⟨h1, h2, h3⟩)
        exact ⟨⟨h1, h2.trans (by exact_mod_cast hn), h3⟩, le_antisymm h2 this⟩
    · intro x hx
      have h4 := le_antisymm (mem_LF.1 hx).2.1 (LF_low hmin hx)
      rw [h4, Int.toNat_natCast, Nat.sub_self, hpp0, one_mul]
  · refine Finset.sum_bij (fun x _ => (x.1 + u, x.2 + v)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hx
      obtain ⟨hx, h4⟩ := Finset.mem_filter.1 hx
      have h5 := LF_low hmin hx
      obtain ⟨h1, h6, h7⟩ := mem_LF.1 hx
      dsimp only at h1 h4 h5 h6 h7
      refine mem_LF.2 ⟨?_, ?_, (h2 a b).1 h7⟩
      · dsimp only; rw [huv a b h7]; push_cast at h4 h5; omega
      · dsimp only; rw [huv a b h7]; push_cast [hn]; omega
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨a, b⟩ hx
      obtain ⟨h1, h6, h7⟩ := mem_LF.1 hx
      dsimp only at h1 h6 h7
      have h8 : q * (a - u) - p * (b - v) = A := (h2 _ _).2 (by simpa using h7)
      have h9 := huv _ _ h8
      rw [sub_add_cancel, sub_add_cancel] at h9
      push_cast [hn] at h6
      refine ⟨(a - u, b - v), Finset.mem_filter.2 ⟨mem_LF.2 ⟨?_, ?_, h8⟩, ?_⟩, by simp⟩
      · dsimp only; nlinarith [Nat.zero_le (r * s), (Int.natCast_nonneg r), (Int.natCast_nonneg s),
          mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg s)]
      · dsimp only; linarith
      · dsimp only; push_cast; intro h; rw [h] at h9; omega
    · rintro ⟨a, b⟩ hx
      obtain ⟨hx, h4⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h6, h7⟩ := mem_LF.1 hx
      have h5 := LF_low hmin hx
      dsimp only at h1 h4 h5 h6 h7 ⊢
      rw [huv a b h7]
      congr 1
      push_cast at h4 h5
      have : ((r * s : ℕ) : ℤ) = r * s := by push_cast; rfl
      omega

/-! ### braid case -/

/-- weight of the label `M` at energy `K = 4 p q n + N²` -/
def gg (p q ε K M : ℤ) : ℤ := if ε * M ^ 2 ≤ ε * K then (pp ((K - M ^ 2) / (4 * p * q)).toNat : ℤ) else 0

open Classical in
/-- sum of the weights over the labels in `S` -/
noncomputable def II (p q ε K B : ℤ) (S : Set ℤ) : ℤ :=
  ∑ M ∈ Finset.Icc 0 B, if M ∈ S then gg p q ε K M else 0

section braid
variable {p q ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q) (hp : 0 < ε * p)
include hε hq hp

theorem eps_pq : 0 < ε * (p * q) := by rw [← mul_assoc]; exact mul_pos hp hq

theorem gg_val {A M : ℤ} {n j : ℕ} (h : M ^ 2 = A ^ 2 + 4 * p * q * j) :
    gg p q ε (4 * p * q * n + A ^ 2) M = ppz n j := by
  have hT := eps_pq hε hq hp
  have h0 : 4 * p * q ≠ 0 := by
    intro h0
    have : 4 * (ε * (p * q)) = 0 := by linear_combination ε * h0
    omega
  have h1 : ε * (4 * p * q * n + A ^ 2) - ε * M ^ 2 = 4 * (ε * (p * q)) * ((n:ℤ) - j) := by
    rw [h]; ring
  unfold gg ppz
  by_cases hj : j ≤ n
  · have : (j:ℤ) ≤ n := by exact_mod_cast hj
    rw [if_pos (by nlinarith), if_pos hj, h, show 4 * p * q * n + A ^ 2 - (A ^ 2 + 4 * p * q * j) =
      4 * p * q * ((n:ℤ) - j) by ring, Int.mul_ediv_cancel_left _ h0]
    congr 2; omega
  · have : (n:ℤ) < j := by exact_mod_cast not_le.1 hj
    rw [if_neg (by nlinarith), if_neg hj]

theorem mem_R_of {A : ℤ} (hA : 0 ≤ A) {x : ℕ × ℕ} (hx : x ∈ LZ p q A) :
    |q * x.1 + p * x.2| ∈ R p q ε A ∧
      |q * x.1 + p * x.2| ^ 2 = A ^ 2 + 4 * p * q * (x.1 * x.2 : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨(mem_R_iff hε hq hp hA (abs_nonneg _)).2 ⟨x.1, x.2, by exact_mod_cast h1,
    by exact_mod_cast h2, h3, (sq_abs _).symm⟩, ?_⟩
  rw [sq_abs, ← h3]; push_cast; ring

theorem of_mem_R {A M : ℤ} (hA : 0 ≤ A) (hM : M ∈ R p q ε A) :
    ∃ x ∈ LZ p q A, |q * (x.1:ℤ) + p * x.2| = M := by
  obtain ⟨r, s, hr, hs, h1, h2⟩ := (mem_R_iff hε hq hp hA hM.1).1 hM
  lift r to ℕ using hr.le
  lift s to ℕ using hs.le
  refine ⟨(r, s), ⟨by exact_mod_cast hr, by exact_mod_cast hs, h1⟩, ?_⟩
  rw [← abs_of_nonneg hM.1]
  exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h2

/-- the order of the labels is the order of the levels -/
theorem lev_lt {A x y : ℤ} {i j : ℕ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ^ 2 = A ^ 2 + 4 * p * q * i) (hy : y ^ 2 = A ^ 2 + 4 * p * q * j) :
    ε * x < ε * y ↔ i < j := by
  have hT := eps_pq hε hq hp
  have h1 : ε * y ^ 2 - ε * x ^ 2 = 4 * (ε * (p * q)) * ((j:ℤ) - i) := by rw [hx, hy]; ring
  have h2 : ε * x < ε * y ↔ ε * x ^ 2 < ε * y ^ 2 := by
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul, one_mul, one_mul]
      exact (pow_lt_pow_iff_left₀ hx0 hy0 two_ne_zero).symm
    · rw [neg_one_mul, neg_one_mul, neg_one_mul, neg_one_mul, neg_lt_neg_iff, neg_lt_neg_iff]
      exact (pow_lt_pow_iff_left₀ hy0 hx0 two_ne_zero).symm
  rw [h2, ← sub_pos, h1, ← Nat.cast_lt (α := ℤ), ← sub_pos (b := (i:ℤ))]
  constructor
  · intro h; by_contra h3; push Not at h3; nlinarith
  · intro h; exact mul_pos (by omega) h

theorem SZ_filter {A : ℤ} (hA : A ≠ 0) (n : ℕ) :
    SZ p q A n = ∑ x ∈ (prs n).filter (fun x => (q * (x.1:ℤ) - p * x.2) ^ 2 = A ^ 2),
      pp (n - x.1 * x.2) := by
  unfold SZ
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : q * (x.1:ℤ) - p * x.2 = A
  · have h2 : ¬ (q * (x.1:ℤ) - p * x.2 = -A) := by omega
    rw [if_pos h1, if_neg h2, if_pos (by rw [h1])]; ring
  · by_cases h2 : q * (x.1:ℤ) - p * x.2 = -A
    · rw [if_neg h1, if_pos h2, if_pos (by rw [h2]; ring)]; ring
    · rw [if_neg h1, if_neg h2, if_neg fun h => (sq_eq_sq_iff_eq_or_eq_neg.1 h).elim h1 h2]; ring

theorem SZ_eq_II (hc : IsCoprime p q) {A : ℤ} (hA : 0 ≤ A) (hpA : ¬ p ∣ A) (n : ℕ) {B : ℤ}
    (hB : A + |4 * p * q * n| ≤ B) :
    (SZ p q A n : ℤ) = II p q ε (4 * p * q * n + A ^ 2) B (R p q ε A) := by
  classical
  have hA0 : A ≠ 0 := by rintro rfl; exact hpA (dvd_zero _)
  have hT := eps_pq hε hq hp
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  unfold II
  rw [SZ_filter hε hq hp hA0, ← Finset.sum_filter, Nat.cast_sum]
  have hlow : ∀ M ∈ (Finset.Icc 0 B).filter (· ∈ R p q ε A),
      gg p q ε (4 * p * q * n + A ^ 2) M ≠ 0 → ε * M ^ 2 ≤ ε * (4 * p * q * n + A ^ 2) := by
    intro M _ h; by_contra h1; exact h (if_neg h1)
  refine Finset.sum_bij_ne_zero (fun x _ _ => |q * (x.1:ℤ) + p * x.2|) ?_ ?_ ?_ ?_
  · intro x hx _
    obtain ⟨hx, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨h1, h2, h4⟩ := mem_prs.1 hx
    obtain ⟨h5, h6⟩ := mem_R_of hε hq hp hA (x := x) ⟨h1, h2, h3⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨abs_nonneg _, ?_⟩, h5⟩
    refine le_trans ?_ hB
    have h7 : 4 * p * q * (x.1 * x.2 : ℕ) ≤ |4 * p * q * n| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul (4 * p * q) (n:ℤ), Nat.abs_cast, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h4) (abs_nonneg _)
    have h8 := abs_nonneg (4 * p * q * (n:ℤ))
    set L := |4 * p * q * (n:ℤ)|
    by_contra h9
    push Not at h9
    nlinarith
  · intro x hx _ y hy _ h
    obtain ⟨hx, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨h1, h2, -⟩ := mem_prs.1 hx
    obtain ⟨hy, h3'⟩ := Finset.mem_filter.1 hy
    obtain ⟨h1', h2', -⟩ := mem_prs.1 hy
    have h6 := (mem_R_of hε hq hp hA (x := x) ⟨h1, h2, h3⟩).2
    have h6' := (mem_R_of hε hq hp hA (x := y) ⟨h1', h2', h3'⟩).2
    rw [h, h6'] at h6
    have h7 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero four_ne_zero hp0) hq.ne')
      (add_left_cancel h6)
    have h8 := pair_unique hc hp0 hq.ne' (fun h => hpA h.1) (by exact_mod_cast h1)
      (by exact_mod_cast h1') h3 h3' (by push_cast at h7; exact h7.symm)
    exact Prod.ext (by exact_mod_cast h8.1) (by exact_mod_cast h8.2)
  · intro M hM hg
    have h1 := hlow M hM hg
    obtain ⟨-, hM⟩ := Finset.mem_filter.1 hM
    obtain ⟨x, hx, hxM⟩ := of_mem_R hε hq hp hA hM
    have h2 := (mem_R_of hε hq hp hA hx).2
    rw [hxM] at h2
    have h3 : x.1 * x.2 ≤ n := by
      by_contra h3
      rw [gg_val hε hq hp h2] at hg
      exact hg (if_neg h3)
    refine ⟨x, Finset.mem_filter.2 ⟨mem_prs.2 ⟨hx.1, hx.2.1, h3⟩, hx.2.2⟩, ?_, hxM⟩
    rw [gg_val hε hq hp h2, ppz, if_pos h3] at hg
    exact hg
  · intro x hx _
    obtain ⟨hx, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨h1, h2, h4⟩ := mem_prs.1 hx
    rw [gg_val hε hq hp (mem_R_of hε hq hp hA (x := x) ⟨h1, h2, h3⟩).2, ppz, if_pos h4]

theorem II_zero {K B : ℤ} {S : Set ℤ} (h : ∀ M ∈ S, ε * K < ε * M ^ 2) :
    II p q ε K B S = 0 := by
  refine Finset.sum_eq_zero fun M _ => ?_
  split_ifs with h1
  · exact if_neg (not_le.2 (h M h1))
  · rfl

/-- `ub` with integer labels -/
def ubZ (p q : ℤ) (r s n : ℕ) : ℤ := if r * s ≤ n then
    (SZ p q (q * r - p * s) n : ℤ) + pp (n - r * s) -
      SZ p q (q * r - p * s) (r * s) * pp (n - r * s) - SZ p q (q * r + p * s) (n - r * s)
  else 0

theorem not_dvd_of_R {A M : ℤ} (hpA : ¬ p ∣ A) (hqA : ¬ q ∣ A) (hM : M ∈ R p q ε A) :
    ¬ p ∣ M ∧ ¬ q ∣ M := by
  obtain ⟨-, -, h | h⟩ := hM <;>
    have h1 := (dvd_mul_left p 2).trans h.1 <;> have h2 := (dvd_mul_left q 2).trans h.2 <;>
    refine ⟨fun h3 => hpA ?_, fun h3 => hqA ?_⟩
  · simpa using dvd_sub h3 h1
  · simpa using dvd_sub h2 h3
  · simpa using dvd_sub h1 h3
  · simpa using dvd_sub h3 h2

/-- in the braid case `ub` is a difference of two sums over reflections -/
theorem ubZ_eq (hc : IsCoprime p q) {A : ℤ} (hA : 0 ≤ A) (hpA : ¬ p ∣ A) (hqA : ¬ q ∣ A) {r s : ℕ}
    (hrs : (r, s) ∈ LZ p q A) (hmin : ∀ x ∈ LZ p q A, r * s ≤ x.1 * x.2) (n : ℕ) {K B : ℤ}
    (hK : K = 4 * p * q * n + A ^ 2)
    (hB : A + |q * r + p * s| + |4 * p * q * n| ≤ B) :
    ubZ p q r s n = II p q ε K B (R p q ε A) - II p q ε K B (R p q ε |q * r + p * s|) := by
  subst hK
  have hT := eps_pq hε hq hp
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hA0 : A ≠ 0 := by rintro rfl; exact hpA (dvd_zero _)
  obtain ⟨hx, hx2⟩ := mem_R_of hε hq hp hA hrs
  dsimp only at hx hx2
  have hlab : ∀ j, SZ p q (q * r - p * s) j = SZ p q A j := by
    intro j
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hrs.2.2 with h | h <;> dsimp only at h <;> rw [h]
    rw [SZ_neg]
  have hxd := not_dvd_of_R hε hq hp hpA hqA hx
  unfold ubZ
  rw [hlab, hlab, ← SZ_abs p q (q * r + p * s)]
  set x := |q * (r:ℤ) + p * s| with hxdef
  have hx0 : 0 ≤ x := abs_nonneg _
  split_ifs with hn
  · have h1 : SZ p q A (r * s) = 1 := by
      rw [SZ_filter hε hq hp hA0, Finset.sum_eq_single (r, s)]
      · simp [pp]
      · intro y hy hne
        obtain ⟨hy, h3⟩ := Finset.mem_filter.1 hy
        obtain ⟨h1, h2, h4⟩ := mem_prs.1 hy
        have h5 := le_antisymm h4 (hmin y ⟨h1, h2, h3⟩)
        have h6 := pair_unique hc hp0 hq.ne' (fun h => hpA h.1) (by exact_mod_cast h1)
          (by exact_mod_cast hrs.1) h3 hrs.2.2 (by exact_mod_cast h5)
        exact absurd (Prod.ext (by exact_mod_cast h6.1) (by exact_mod_cast h6.2)) hne
      · intro h
        exact absurd (Finset.mem_filter.2 ⟨mem_prs.2 ⟨hrs.1, hrs.2.1, le_rfl⟩, hrs.2.2⟩) h
    have hK : 4 * p * q * (n:ℤ) + A ^ 2 = 4 * p * q * (n - r * s : ℕ) + x ^ 2 := by
      rw [hx2, Nat.cast_sub hn]; ring
    have hle : |4 * p * q * ((n - r * s : ℕ):ℤ)| ≤ |4 * p * q * (n:ℤ)| := by
      rw [abs_mul, abs_mul (4 * p * q) (n:ℤ), Nat.abs_cast, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ _) (abs_nonneg _)
    rw [h1, ← SZ_eq_II hε hq hp hc hA hpA n (by omega), hK,
      ← SZ_eq_II hε hq hp hc hx0 hxd.1 (n - r * s) (by omega)]
    push_cast; ring
  · push Not at hn
    have h1 : ε * (4 * p * q * n + A ^ 2) < ε * x ^ 2 := by
      have : (n:ℤ) < (r * s : ℕ) := by exact_mod_cast hn
      rw [hx2]; nlinarith
    rw [II_zero hε hq hp, II_zero hε hq hp, sub_zero]
    · intro M hM
      have h2 := hM.2.1
      have h3 := hM.1
      refine h1.trans ?_
      rcases hε with rfl | rfl <;> nlinarith
    · intro M hM
      obtain ⟨y, hy, rfl⟩ := of_mem_R hε hq hp hA hM
      have h2 := hmin y hy
      have h3 : (n:ℤ) < (y.1 * y.2 : ℕ) := by exact_mod_cast hn.trans_le h2
      rw [(mem_R_of hε hq hp hA hy).2]; nlinarith

open Classical in
theorem II_add {K B x y : ℤ} (hx : x ∈ Finset.Icc 0 B) (hy : y ∈ Finset.Icc 0 B) (hxy : x ≠ y)
    {S : Set ℤ} (h1 : x ∉ S) (h2 : y ∉ S) :
    II p q ε K B ({x, y} ∪ S) = gg p q ε K x + gg p q ε K y + II p q ε K B S := by
  unfold II
  rw [← Finset.sum_ite_eq' (Finset.Icc 0 B) x (fun M => gg p q ε K M) |>.trans (if_pos hx),
    ← Finset.sum_ite_eq' (Finset.Icc 0 B) y (fun M => gg p q ε K M) |>.trans (if_pos hy),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases hMx : M = x
  · subst hMx; simp [h1, hxy]
  · by_cases hMy : M = y
    · subst hMy; simp [h2, hMx]
    · simp [hMx, hMy]

open Classical in
theorem II_single {K B x : ℤ} (hx : x ∈ Finset.Icc 0 B) :
    II p q ε K B {x} = gg p q ε K x := by
  unfold II
  simp only [Set.mem_singleton_iff]
  rw [Finset.sum_ite_eq', if_pos hx]

/-- the braid case with integer labels -/
theorem braid (hc : IsCoprime p q) {A : ℤ} (hA : 0 ≤ A) (hpA : ¬ p ∣ A) (hqA : ¬ q ∣ A) {r s : ℕ}
    (hrs : (r, s) ∈ LZ p q A) (hmin : ∀ x ∈ LZ p q A, r * s ≤ x.1 * x.2) :
    (∀ n, ubZ p q r s n ≤ ppz n (r * s)) ∨
      ∃ r' s' : ℕ, (r', s') ∈ LZ p q A ∧ r * s < r' * s' ∧
        (∀ x ∈ LZ p q (q * r + p * s), r' * s' < r * s + x.1 * x.2) ∧
        ∃ B : ℕ → ℤ, (∀ n, ubZ p q r s n + (if r' * s' ≤ n then B (n - r' * s') else 0) ≤
            ppz n (r * s) + ppz n (r' * s')) ∧
          ((LZ p q (q * r' + p * s') = ∅ ∧ ∀ n, B n = 0) ∨
            ∃ u v : ℕ, (u, v) ∈ LZ p q (q * r' + p * s') ∧
              (∀ x ∈ LZ p q (q * r' + p * s'), u * v ≤ x.1 * x.2) ∧ ∀ n, B n = ubZ p q u v n) := by
  have hT : 0 < ε * (p * q) := eps_pq hε hq hp
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨hx, hx2⟩ := mem_R_of hε hq hp hA hrs
  dsimp only at hx hx2
  have hxI : LZ p q (q * r + p * s) = LZ p q |q * r + p * s| := (LZ_abs _ _ _).symm
  have hU := fun n K B hK hB => ubZ_eq hε hq hp hc hA hpA hqA hrs hmin n (K := K) (B := B) hK hB
  rw [hxI]
  set x := |q * (r:ℤ) + p * s| with hxdef
  by_cases hS : (LZ p q A \ {(r, s)}).Nonempty
  · obtain ⟨r', s', ⟨hrs', hne⟩, hmin'⟩ := exists_least hS
    have hlt : r * s < r' * s' := by
      refine lt_of_le_of_ne (hmin _ hrs') fun h => hne ?_
      have h6 := pair_unique hc hp0 hq.ne' (fun h => hpA h.1) (by exact_mod_cast hrs'.1)
        (by exact_mod_cast hrs.1) hrs'.2.2 hrs.2.2 (by exact_mod_cast h.symm)
      exact Prod.ext (by exact_mod_cast h6.1) (by exact_mod_cast h6.2)
    obtain ⟨hy, hy2⟩ := mem_R_of hε hq hp hA hrs'
    dsimp only at hy hy2
    have hyI : LZ p q (q * r' + p * s') = LZ p q |q * r' + p * s'| := (LZ_abs _ _ _).symm
    set y := |q * (r':ℤ) + p * s'| with hydef
    have hxy : ε * x < ε * y := (lev_lt hε hq hp hx.1 hy.1 hx2 hy2).2 hlt
    have hf : ∀ d ∈ R p q ε A, d = x ∨ ε * y ≤ ε * d := by
      intro d hd
      obtain ⟨w, hw, rfl⟩ := of_mem_R hε hq hp hA hd
      by_cases hwe : w = (r, s)
      · left; rw [hwe]
      · right
        by_contra h1
        have := (lev_lt hε hq hp (abs_nonneg _) hy.1 (mem_R_of hε hq hp hA hw).2 hy2).1
          (not_le.1 h1)
        exact absurd (hmin' w ⟨hw, hwe⟩) (not_le.2 this)
    have hR := R_first_two hε hT hc hpA hqA hA hx hy hxy hf
    have hyd := not_dvd_of_R hε hq hp hpA hqA hy
    refine Or.inr ⟨r', s', hrs', hlt, ?_, ?_⟩
    · intro w hw
      obtain ⟨h1, h2⟩ := mem_R_of hε hq hp hx.1 hw
      rw [hR] at h1
      refine (lev_lt hε hq hp hy.1 h1.1 hy2 ?_).1 h1.2.1
      rw [h2, hx2]; push_cast; ring
    · rw [hyI]
      have hxne : x ≠ y := by rintro h; rw [h] at hxy; exact lt_irrefl _ hxy
      by_cases hy' : (LZ p q y).Nonempty
      · obtain ⟨u, v, huv, hmin''⟩ := exists_least hy'
        refine ⟨fun n => ubZ p q u v n, fun n => ?_, Or.inr ⟨u, v, huv, hmin'', fun n => rfl⟩⟩
        obtain ⟨hz, hz2⟩ := mem_R_of hε hq hp hy.1 huv
        dsimp only at hz hz2
        have hV := fun n K B hK hB =>
          ubZ_eq hε hq hp hc hy.1 hyd.1 hyd.2 huv hmin'' n (K := K) (B := B) hK hB
        set z := |q * (u:ℤ) + p * v| with hzdef
        have hzf : ∀ d ∈ R p q ε y, ε * z ≤ ε * d := by
          intro d hd
          obtain ⟨w, hw, rfl⟩ := of_mem_R hε hq hp hy.1 hd
          by_contra h1
          have := (lev_lt hε hq hp (abs_nonneg _) hz.1 (mem_R_of hε hq hp hy.1 hw).2 hz2).1
            (not_le.1 h1)
          exact absurd (hmin'' w hw) (not_le.2 this)
        have hstep := R_step hε hT hc hpA hqA hA hx hy hxy hf hz hzf
        have hx0 := hx.1
        have hy0 := hy.1
        have hz0 := hz.1
        have ha := abs_nonneg (4 * p * q * (n:ℤ))
        set L := |4 * p * q * (n:ℤ)| with hL
        have h1 := hU n _ (A + x + y + z + L) rfl (by omega)
        have h2 : (if r' * s' ≤ n then ubZ p q u v (n - r' * s') else 0) =
            II p q ε (4 * p * q * n + A ^ 2) (A + x + y + z + L) (R p q ε y) -
            II p q ε (4 * p * q * n + A ^ 2) (A + x + y + z + L) (R p q ε z) := by
          split_ifs with hn
          · refine hV _ _ _ ?_ ?_
            · rw [hy2, Nat.cast_sub hn]; ring
            · have hle : |4 * p * q * ((n - r' * s' : ℕ):ℤ)| ≤ L := by
                rw [hL, abs_mul, abs_mul (4 * p * q) (n:ℤ), Nat.abs_cast, Nat.abs_cast]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ _) (abs_nonneg _)
              omega
          · have h1 : ε * (4 * p * q * n + A ^ 2) < ε * y ^ 2 := by
              have : (n:ℤ) < (r' * s' : ℕ) := by exact_mod_cast not_le.1 hn
              rw [hy2]; nlinarith
            have h3 : ∀ M, 0 ≤ M → ε * y < ε * M → ε * (4 * p * q * n + A ^ 2) < ε * M ^ 2 := by
              intro M hM h4
              refine h1.trans ?_
              rcases hε with rfl | rfl <;> nlinarith
            rw [II_zero hε hq hp fun M hM => h3 M hM.1 hM.2.1,
              II_zero hε hq hp fun M hM => h3 M hM.1 (hz.2.1.trans hM.2.1), sub_zero]
        rw [h1, h2, hR, hstep, II_add hε hq hp (Finset.mem_Icc.2 ⟨hx0, by omega⟩)
          (Finset.mem_Icc.2 ⟨hy0, by omega⟩) hxne
          (fun h => absurd (hz.2.1.trans h.2.1) (not_lt.2 hxy.le))
          (fun h => absurd (hz.2.1.trans h.2.1) (lt_irrefl _)),
          gg_val hε hq hp hx2, gg_val hε hq hp hy2]
        linarith
      · have hLe : LZ p q y = ∅ := Set.not_nonempty_iff_eq_empty.1 hy'
        have hRy : R p q ε y = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro M hM
          obtain ⟨w, hw, -⟩ := of_mem_R hε hq hp hy.1 hM
          exact hy' ⟨w, hw⟩
        refine ⟨fun _ => 0, fun n => ?_, Or.inl ⟨hLe, fun _ => rfl⟩⟩
        have hx0 := hx.1
        have hy0 := hy.1
        have ha := abs_nonneg (4 * p * q * (n:ℤ))
        rw [ite_self, hU n _ (A + x + y + |4 * p * q * (n:ℤ)|) rfl (by omega), hR, hRy,
          R_end_two hε hT hc hpA hqA hA hx hy hxy hf hRy, ← Set.union_empty ({x, y} : Set ℤ),
          II_add hε hq hp (Finset.mem_Icc.2 ⟨hx0, by omega⟩)
          (Finset.mem_Icc.2 ⟨hy0, by omega⟩) hxne (Set.notMem_empty _) (Set.notMem_empty _),
          gg_val hε hq hp hx2, gg_val hε hq hp hy2]
        linarith
  · left
    intro n
    have hall : ∀ w ∈ LZ p q A, w = (r, s) := fun w hw => by
      by_contra h; exact hS ⟨w, hw, h⟩
    have hRA : R p q ε A = {x} := by
      ext d
      constructor
      · intro hd
        obtain ⟨w, hw, rfl⟩ := of_mem_R hε hq hp hA hd
        rw [hall w hw]; rfl
      · rintro rfl; exact hx
    have hx0 := hx.1
    have ha := abs_nonneg (4 * p * q * (n:ℤ))
    rw [hU n _ (A + x + |4 * p * q * (n:ℤ)|) rfl (by omega),
      R_end_one hε hT hc hpA hqA hA hRA, hRA,
      II_single hε hq hp (Finset.mem_Icc.2 ⟨hx0, by omega⟩),
      II_zero hε hq hp (S := ∅) (fun M hM => absurd hM (Set.notMem_empty _)),
      gg_val hε hq hp hx2, sub_zero]

end braid

theorem ub_eq_ubZ {k : ℂ} {p q : ℤ} (hq : q ≠ 0) (hk : k = p / q) (r s n : ℕ) :
    ub k r s n = ubZ p q r s n := by
  unfold ub ubZ
  rw [SS_eq_SZ hq hk (lab_sub hq hk r s), SS_eq_SZ hq hk (lab_sub hq hk r s),
    SS_eq_SZ hq hk (lab_add hq hk r s)]

end PE1

open PE1 in
/-- the combinatorics of the Kac pairs: chain case and braid case -/
theorem comb_pf (k : ℂ) (hk : k ≠ 0) (N : ℂ) (hN : (Lk k N).Nonempty) : ∃ r s : ℕ,
    (r, s) ∈ Lk k N ∧ (∀ x ∈ Lk k N, r * s ≤ x.1 * x.2) ∧
    ((∀ n, ub k r s n ≤ ppz n (r * s)) ∨
      ∃ r' s' : ℕ, (r', s') ∈ Lk k N ∧ r * s < r' * s' ∧
        (∀ x ∈ Lk k ((r:ℂ) + s * k), r' * s' < r * s + x.1 * x.2) ∧
        ∃ B : ℕ → ℤ, (∀ n, ub k r s n + (if r' * s' ≤ n then B (n - r' * s') else 0) ≤
            ppz n (r * s) + ppz n (r' * s')) ∧
          ((Lk k ((r':ℂ) + s' * k) = ∅ ∧ ∀ n, B n = 0) ∨
            ∃ u v : ℕ, (u, v) ∈ Lk k ((r':ℂ) + s' * k) ∧
              (∀ x ∈ Lk k ((r':ℂ) + s' * k), u * v ≤ x.1 * x.2) ∧ ∀ n, B n = ub k u v n)) := by
  obtain ⟨⟨r₀, s₀⟩, h0⟩ := hN
  have hLk : Lk k N = Lk k ((r₀:ℂ) - s₀ * k) := by
    ext x
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [show ((r₀:ℂ) - s₀ * k) ^ 2 = N ^ 2 from h0.2.2]
  rw [hLk]
  by_cases hrat : ∃ t : ℚ, k = t
  · obtain ⟨t, ht⟩ := hrat
    have hq : (0:ℤ) < t.den := by exact_mod_cast t.den_pos
    have hk' : k = (t.num : ℂ) / ((t.den : ℤ) : ℂ) := by
      rw [ht, Rat.cast_def]; push_cast; rfl
    have hc : IsCoprime t.num (t.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 t.reduced
    have hp0 : t.num ≠ 0 := by
      intro h; apply hk; rw [hk', h]; simp
    generalize t.num = p at *
    generalize (t.den : ℤ) = q at *
    obtain ⟨ε, hε, hp⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * p := by
      rcases lt_or_gt_of_ne hp0 with h | h
      · exact ⟨-1, Or.inr rfl, by omega⟩
      · exact ⟨1, Or.inl rfl, by omega⟩
    simp only [Lk_eq hq.ne' hk' (lab_sub hq.ne' hk' _ _), Lk_eq hq.ne' hk' (lab_add hq.ne' hk' _ _),
      ub_eq_ubZ hq.ne' hk']
    rw [← LZ_abs]
    have hne : (LZ p q |q * r₀ - p * s₀|).Nonempty := ⟨(r₀, s₀), h0.1, h0.2.1, (sq_abs _).symm⟩
    have hA : 0 ≤ |q * (r₀:ℤ) - p * s₀| := abs_nonneg _
    generalize |q * (r₀:ℤ) - p * s₀| = A at *
    obtain ⟨r, s, hrs, hmin⟩ := exists_least hne
    refine ⟨r, s, hrs, hmin, ?_⟩
    by_cases hch : p ∣ A ∨ q ∣ A
    · left
      intro n
      have hl : LZ p q (q * r - p * s) = LZ p q A := by
        ext x
        change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
        rw [show (q * (r:ℤ) - p * s) ^ 2 = A ^ 2 from hrs.2.2]
      have hch' : p ∣ q * r - p * s ∨ q ∣ q * r - p * s := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hrs.2.2 with h | h <;> dsimp only at h <;> rw [h]
        · exact hch
        · rwa [dvd_neg, dvd_neg]
      rw [← ub_eq_ubZ hq.ne' hk']
      refine chain_ub (fun n hn => ?_) n
      rw [SS_eq_SZ hq.ne' hk' (lab_sub hq.ne' hk' r s), SS_eq_SZ hq.ne' hk' (lab_sub hq.ne' hk' r s),
        SS_eq_SZ hq.ne' hk' (lab_add hq.ne' hk' r s)]
      exact chain_id hc hp0 hq.ne' r s hch' (by rw [hl]; exact hmin) n hn
    · push Not at hch
      exact braid hε hq hp hc hA hch.1 hch.2 hrs hmin
  · have hirr : ∀ a b : ℤ, b ≠ 0 → (b:ℂ) * k ≠ a := by
      intro a b hb h
      refine hrat ⟨a / b, ?_⟩
      have hb' : (b:ℂ) ≠ 0 := Int.cast_ne_zero.2 hb
      push_cast
      rw [← h]; field_simp
    obtain ⟨h1, h2⟩ := comb_irr k hirr r₀ s₀ h0.1 h0.2.1
    exact ⟨r₀, s₀, ⟨h0.1, h0.2.1, rfl⟩, fun x hx => by rw [h1 x hx], Or.inl h2⟩


end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

/-- the combinatorics of the Kac pairs: chain case and braid case -/
theorem comb (k : ℂ) (hk : k ≠ 0) (N : ℂ) (hN : (Lk k N).Nonempty) : ∃ r s : ℕ,
    (r, s) ∈ Lk k N ∧ (∀ x ∈ Lk k N, r * s ≤ x.1 * x.2) ∧
    ((∀ n, ub k r s n ≤ ppz n (r * s)) ∨
      ∃ r' s' : ℕ, (r', s') ∈ Lk k N ∧ r * s < r' * s' ∧
        (∀ x ∈ Lk k ((r:ℂ) + s * k), r' * s' < r * s + x.1 * x.2) ∧
        ∃ B : ℕ → ℤ, (∀ n, ub k r s n + (if r' * s' ≤ n then B (n - r' * s') else 0) ≤
            ppz n (r * s) + ppz n (r' * s')) ∧
          ((Lk k ((r':ℂ) + s' * k) = ∅ ∧ ∀ n, B n = 0) ∨
            ∃ u v : ℕ, (u, v) ∈ Lk k ((r':ℂ) + s' * k) ∧
              (∀ x ∈ Lk k ((r':ℂ) + s' * k), u * v ≤ x.1 * x.2) ∧ ∀ n, B n = ub k u v n)) := by
  first | exact comb_pf | (intros; apply comb_pf <;> assumption)

end OMA.Vir

namespace OMA.Vir

open OMA.S_mo_413064

namespace PE2

theorem HK_eq {k : ℂ} (hk : k ≠ 0) {h N : ℂ} (hN : N ^ 2 = 4 * k * h + (1 - k) ^ 2) {r s : ℕ}
    (hrs : ((r:ℂ) - s * k) ^ 2 = N ^ 2) : h = HK r s k := by
  unfold HK; rw [hrs, hN]; field_simp; ring

theorem eq_of_HK {k : ℂ} (hk : k ≠ 0) {h N : ℂ} (hN : N ^ 2 = 4 * k * h + (1 - k) ^ 2) {r s : ℕ}
    (h0 : h = HK r s k) : ((r:ℂ) - s * k) ^ 2 = N ^ 2 := by
  rw [hN, h0]; unfold HK; field_simp; ring

theorem no_rad {k : ℂ} (hk : k ≠ 0) {h N : ℂ} (hN : N ^ 2 = 4 * k * h + (1 - k) ^ 2) {n : ℕ}
    (hn : ∀ x ∈ Lk k N, n < x.1 * x.2) : radn (CK k) h n = ⊥ := by
  apply radn_eq_bot
  obtain ⟨C, hC, H⟩ := kac n
  rw [H k hk h]
  refine mul_ne_zero hC (Finset.prod_ne_zero_iff.2 fun x hx =>
    pow_ne_zero _ (sub_ne_zero.2 fun h0 => ?_))
  unfold prs at hx
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
  have := hn x ⟨hx.1.1.1, hx.1.2.1, eq_of_HK hk hN h0⟩
  omega

theorem bd {k : ℂ} (hk : k ≠ 0) {h N : ℂ} (hN : N ^ 2 = 4 * k * h + (1 - k) ^ 2) {r s : ℕ}
    (hrs : (r, s) ∈ Lk k N) (hmin : ∀ x ∈ Lk k N, r * s ≤ x.1 * x.2) (n : ℕ) :
    (Module.finrank ℂ (radn (CK k) h n) : ℤ) ≤ ub k r s n := by
  have h1 := HK_eq hk hN hrs.2.2
  subst h1
  exact rad_bound k hk r s hrs.1 hrs.2.1
    (fun x hx => hmin x ⟨hx.1, hx.2.1, hx.2.2.trans hrs.2.2⟩) n

theorem exists_sing {k : ℂ} (hk : k ≠ 0) {h N : ℂ} (hN : N ^ 2 = 4 * k * h + (1 - k) ^ 2)
    {r s : ℕ} (hrs : (r, s) ∈ Lk k N) :
    ∃ w ∈ sing (CK k) (Verma (CK k) h) (h + (r * s : ℕ)), w ≠ 0 := by
  have h1 := HK_eq hk hN hrs.2.2
  subst h1
  obtain ⟨W, h0, hW⟩ := exists_family k hk r s hrs.1 hrs.2.1
  refine ⟨_, hW k hk, fun hz => h0 ?_⟩
  have hind : LinearIndependent ℂ (fun l : P (r * s) => word (CK k) (HK r s k) l.1) :=
    (pbw_indep (CK k) (HK r s k)).comp (fun l : P (r * s) => (⟨l.1, l.2.1⟩ :
      {l : List ℕ // l.Pairwise (· ≥ ·)})) (fun a b hab => Subtype.ext
        (congrArg (fun z : {l : List ℕ // l.Pairwise (· ≥ ·)} => z.1) hab))
  exact Fintype.linearIndependent_iff.1 hind _ hz _

variable {c h : ℂ}

noncomputable def Uw (w : Verma c h) (n : ℕ) : Submodule ℂ (Verma c h) :=
  wt c (Verma c h) (h + n) ⊓ (Submodule.span (U c) {w}).restrictScalars ℂ

theorem ppz_le {m : ℕ} {w : Verma c h} (hw : w ∈ sing c (Verma c h) (h + m)) (hw0 : w ≠ 0)
    (n : ℕ) : ppz n m ≤ (Module.finrank ℂ (Uw w n) : ℤ) := by
  unfold ppz; split_ifs with h1
  · unfold Uw; rw [finrank_Uw hw hw0 n h1]
  · exact Int.natCast_nonneg _

theorem ofSing_vac {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (U c) M]
    [IsScalarTower ℂ (U c) M] {ν : ℂ} (w : M) (hw : w ∈ sing c M ν) :
    ofSing w hw (vac c ν) = w := by
  have := ofSing_smul_vac w hw 1
  rwa [one_smul, one_smul] at this

theorem notMem_span {m m' : ℕ} {w w' : Verma c h} (hw : w ∈ sing c (Verma c h) (h + m))
    (hw0 : w ≠ 0) (hw' : w' ∈ sing c (Verma c h) (h + m')) (hw0' : w' ≠ 0) (hmm : m < m')
    (hr : radn c (h + m) (m' - m) = ⊥) : w' ∉ Submodule.span (U c) {w} := by
  intro hmem
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 hmem
  have hinj := ofSing_inj hw hw0
  have hφ := ofSing_smul_vac w hw u
  rw [hu] at hφ
  have hy : u • vac c (h + m) ∈ sing c (Verma c (h + m)) (h + m + ((m' - m : ℕ) : ℂ)) := by
    have e : h + m + ((m' - m : ℕ) : ℂ) = h + m' := by push_cast [hmm.le]; ring
    rw [e]
    refine ⟨hinj ?_, fun n hn => hinj ?_⟩
    · rw [map_smul, hφ, hw'.1, ← algebraMap_smul (U c) (h + m' : ℂ) (u • vac c (h + m)),
        map_smul, hφ, algebraMap_smul]
    · rw [map_smul, hφ, hw'.2 n hn, map_zero]
  have h1 := Uw_rad (by omega) hy (m' - m) ⟨mem_wt.2 hy.1, Submodule.mem_span_singleton_self _⟩
  rw [hr, Submodule.mem_bot] at h1
  rw [h1, map_zero] at hφ
  exact hw0' hφ.symm

theorem finrank_inf {m' : ℕ} {w w' : Verma c h} (hw' : w' ∈ sing c (Verma c h) (h + m'))
    (hw0' : w' ≠ 0) (hni : w' ∉ Submodule.span (U c) {w}) (n : ℕ) :
    Module.finrank ℂ (Uw w n ⊓ Uw w' n : Submodule ℂ (Verma c h)) ≤
      if m' ≤ n then Module.finrank ℂ (radn c (h + m') (n - m')) else 0 := by
  have hinj := ofSing_inj hw' hw0'
  have key : ∀ x ∈ Uw w n ⊓ Uw w' n, ∃ y : Verma c (h + m'), ofSing w' hw' y = x ∧
      y ∈ wt c (Verma c (h + m')) (h + n) ∧ vac c (h + m') ∉ Submodule.span (U c) {y} := by
    rintro x ⟨⟨hx, hx1⟩, ⟨_, hx2⟩⟩
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hx2
    refine ⟨u • vac c (h + m'), ofSing_smul_vac w' hw' u, mem_wt.2 (hinj ?_), fun hv => hni ?_⟩
    · rw [map_smul, ofSing_smul_vac, mem_wt.1 hx,
        ← algebraMap_smul (U c) (h + n : ℂ) (u • vac c (h + m')), map_smul, ofSing_smul_vac,
        algebraMap_smul]
    · obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 hv
      have h2 := congrArg (ofSing w' hw') hv
      rw [map_smul, ofSing_smul_vac, ofSing_vac] at h2
      rw [← h2]
      exact Submodule.smul_mem _ v hx1
  split_ifs with hn
  · have hle : Uw w n ⊓ Uw w' n ≤
        (radn c (h + m') (n - m')).map ((ofSing w' hw').restrictScalars ℂ) := by
      intro x hx
      obtain ⟨y, rfl, hy, hyv⟩ := key x hx
      refine ⟨y, mem_radn.2 ⟨?_, hyv⟩, rfl⟩
      have e : h + m' + ((n - m' : ℕ) : ℂ) = h + n := by push_cast [hn]; ring
      rw [e]; exact hy
    haveI := (finrank_wt c (h + m') (n - m')).1
    haveI : Module.Finite ℂ (radn c (h + m') (n - m')) :=
      Submodule.finiteDimensional_of_le inf_le_left
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  · have : (Uw w n ⊓ Uw w' n : Submodule ℂ (Verma c h)) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨y, rfl, hy, -⟩ := key x hx
      rw [wt_Verma_eq_zero (fun j hj => ?_) hy, map_zero]
      · exact Submodule.zero_mem _
      · have h1 : ((m' + j : ℕ) : ℂ) = (n : ℕ) := by push_cast; linear_combination hj
        have := Nat.cast_injective h1
        omega
    rw [this, finrank_bot]

theorem Uw_le (w : Verma c h) (n : ℕ) {x : Verma c h} (hx : x ∈ Uw w n) :
    x ∈ Submodule.span (U c) {w} := hx.2

instance fin_radn (n : ℕ) : Module.Finite ℂ (radn c h n) :=
  haveI := (finrank_wt c h n).1
  Submodule.finiteDimensional_of_le inf_le_left

instance fin_Uw (w : Verma c h) (n : ℕ) : Module.Finite ℂ (Uw w n) :=
  haveI := (finrank_wt c h n).1
  Submodule.finiteDimensional_of_le inf_le_left

theorem exists_k (c : ℂ) : ∃ k : ℂ, k ≠ 0 ∧ c = CK k := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((13 - c) ^ 2 - 144) (n := 2) (by norm_num)
  have h1 : 6 * ((13 - c + t) / 12) ^ 2 - (13 - c) * ((13 - c + t) / 12) + 6 = 0 := by
    linear_combination ht / 24
  set k := (13 - c + t) / 12
  have hk : k ≠ 0 := by
    intro h0; rw [h0] at h1; norm_num at h1
  refine ⟨k, hk, ?_⟩
  unfold CK; field_simp; linear_combination h1

end PE2

open PE2 in
theorem radGen_pf (c h : ℂ) : RadGen c h := by
  obtain ⟨k, hk, rfl⟩ := exists_k c
  obtain ⟨N, hN⟩ := IsAlgClosed.exists_pow_nat_eq (4 * k * h + (1 - k) ^ 2) (n := 2) (by norm_num)
  rcases (Lk k N).eq_empty_or_nonempty with hE | hne
  · refine ⟨1, 1, 0, 0, le_rfl, le_rfl, Submodule.zero_mem _, Submodule.zero_mem _,
      fun n u hu huv => ?_⟩
    have h1 : u ∈ radn (CK k) h n := mem_radn.2 ⟨hu, huv⟩
    rw [no_rad hk hN (by rw [hE]; simp), Submodule.mem_bot] at h1
    rw [h1]; exact Submodule.zero_mem _
  obtain ⟨r, s, hrs, hmin, H⟩ := comb k hk N hne
  have hm : 1 ≤ r * s := Nat.mul_pos hrs.1 hrs.2.1
  obtain ⟨w, hw, hw0⟩ := exists_sing hk hN hrs
  have hb := bd hk hN hrs hmin
  have shift : ∀ a b : ℕ, (a, b) ∈ Lk k N →
      ((a:ℂ) + b * k) ^ 2 = 4 * k * (h + (a * b : ℕ)) + (1 - k) ^ 2 := by
    intro a b hab
    have := hab.2.2
    push_cast
    linear_combination this + hN
  rcases H with H | ⟨r', s', hrs', hlt, hx, B, hB, hBB⟩
  · refine ⟨r * s, 1, w, 0, hm, le_rfl, hw, Submodule.zero_mem _, fun n u hu huv => ?_⟩
    have h1 : u ∈ radn (CK k) h n := mem_radn.2 ⟨hu, huv⟩
    have h2 : Uw w n = radn (CK k) h n := Submodule.eq_of_le_of_finrank_le (Uw_rad hm hw n)
      (by exact_mod_cast (hb n).trans ((H n).trans (ppz_le hw hw0 n)))
    rw [← h2] at h1
    exact Submodule.mem_sup_left (Uw_le w n h1)
  · obtain ⟨w', hw', hw0'⟩ := exists_sing hk hN hrs'
    have hm' : 1 ≤ r' * s' := by omega
    have hni : w' ∉ Submodule.span (U (CK k)) {w} := by
      refine notMem_span hw hw0 hw' hw0' hlt (no_rad hk (shift r s hrs) fun x hxx => ?_)
      have := hx x hxx
      omega
    have hBr : ∀ n, (Module.finrank ℂ (radn (CK k) (h + (r' * s' : ℕ)) n) : ℤ) ≤ B n := by
      intro n
      rcases hBB with ⟨hE, hB0⟩ | ⟨a, b, hab, habm, hBu⟩
      · rw [no_rad hk (shift r' s' hrs') (by rw [hE]; simp), finrank_bot, hB0]; rfl
      · rw [hBu]; exact bd hk (shift r' s' hrs') hab habm n
    refine ⟨r * s, r' * s', w, w', hm, hm', hw, hw', fun n u hu huv => ?_⟩
    have h1 : u ∈ radn (CK k) h n := mem_radn.2 ⟨hu, huv⟩
    have h2 : Uw w n ⊔ Uw w' n = radn (CK k) h n := by
      refine Submodule.eq_of_le_of_finrank_le (sup_le (Uw_rad hm hw n) (Uw_rad hm' hw' n)) ?_
      have e1 := Submodule.finrank_sup_add_finrank_inf_eq (Uw w n) (Uw w' n)
      have e2 := finrank_inf hw' hw0' hni n
      have e3 := ppz_le hw hw0 n
      have e4 := ppz_le hw' hw0' n
      have e5 := hB n
      have e6 := hb n
      split_ifs at e2 e5 with hn
      · have e7 := hBr (n - r' * s')
        omega
      · omega
    rw [← h2] at h1
    obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 h1
    exact Submodule.add_mem_sup (Uw_le w n ha) (Uw_le w' n hb')

end OMA.Vir

namespace OMA.Vir
open OMA.S_mo_413064

theorem radGen (c h : ℂ) : RadGen c h := by
  first | exact radGen_pf | (intros; apply radGen_pf <;> assumption)

end OMA.Vir

theorem OMA.solution : type_of% @OMA.S_mo_413064.main :=
  OMA.Vir.main_of_RadGen OMA.Vir.uniq OMA.Vir.radGen

import OMAStatements.S_mo_190646

namespace HLbranch

open OMA.S_mo_190646

namespace Branch

variable {R : Type*} [CommRing R]

/-- The product over pairs `i < j` of `w i + t * w j`. -/
def W (t : R) {n : ℕ} (w : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (w i + t * w j)

/-- The Vandermonde product over pairs `i < j` of `w i - w j`. -/
def D {n : ℕ} (w : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (w i - w j)

/-- Signed sum over all permutations of `H * W`. -/
def L (t : R) {n : ℕ} (H : (Fin n → R) → R) (x : Fin n → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * (H (x ∘ σ) * W t (x ∘ σ))

/-- The Hall-Littlewood numerator at `-t`. -/
def N (t : R) {n : ℕ} (a : Fin n → ℕ) (x : Fin n → R) : R :=
  L t (fun w => ∏ i, w i ^ a i) x

lemma W_succ (t : R) {n : ℕ} (w : Fin (n + 1) → R) :
    W t w = (∏ j : Fin n, (w 0 + t * w j.succ)) * W t (fun i => w i.succ) := by
  unfold W
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_lt_succ_iff]

lemma D_succ {n : ℕ} (w : Fin (n + 1) → R) :
    D w = (∏ j : Fin n, (w 0 - w j.succ)) * D (fun i => w i.succ) := by
  unfold D
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_lt_succ_iff]

lemma W_swap (t : R) {n : ℕ} (i j : Fin n) (hij : j.val = i.val + 1) (w : Fin n → R) :
    ((w ∘ Equiv.swap i j) j + t * (w ∘ Equiv.swap i j) i) * W t (w ∘ Equiv.swap i j) =
      (w j + t * w i) * W t w := by
  have key : ∀ u : Fin n → R, (u j + t * u i) * W t u =
      ∏ p : Fin n × Fin n,
        if (p.1 < p.2 ∨ (p.1 = j ∧ p.2 = i)) then (u p.1 + t * u p.2) else 1 := by
    intro u
    have h1 : W t u = ∏ p : Fin n × Fin n, if p.1 < p.2 then (u p.1 + t * u p.2) else 1 := by
      unfold W
      simp only [Finset.prod_filter]
      rw [Fintype.prod_prod_type]
    have h2 : (u j + t * u i) =
        ∏ p : Fin n × Fin n, if p = (j, i) then (u p.1 + t * u p.2) else 1 := by
      rw [Finset.prod_ite_eq' Finset.univ (j, i) (fun p => u p.1 + t * u p.2)]
      simp
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    obtain ⟨a, b⟩ := p
    by_cases hab : a < b
    · have hne : ¬ (a = j ∧ b = i) := by
        rintro ⟨rfl, rfl⟩
        rw [Fin.lt_def] at hab
        omega
      simp [hab, Prod.ext_iff, hne]
    · by_cases hc : a = j ∧ b = i
      · have hji : ¬ j < i := by
          rw [Fin.lt_def]
          omega
        simp [hc, hji]
      · simp [hab, Prod.ext_iff, hc]
  rw [key, key]
  refine Fintype.prod_equiv ((Equiv.swap i j).prodCongr (Equiv.swap i j)) _ _ fun p => ?_
  obtain ⟨a, b⟩ := p
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Function.comp_apply]
  refine if_congr ?_ rfl rfl
  have e1 : ∀ c : Fin n, ((Equiv.swap i j c : Fin n) : ℕ) =
      if (c : ℕ) = i then (j : ℕ) else if (c : ℕ) = j then (i : ℕ) else c := by
    intro c
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl
  simp only [Fin.lt_def, Fin.ext_iff, e1]
  split_ifs <;> omega

/-- Functions killed by the signed sum for an elementary reason. -/
inductive Kz (t : R) : (n : ℕ) → ((Fin n → R) → R) → Prop
  | zero (n : ℕ) : Kz t n (fun _ => 0)
  | add {n : ℕ} {f g : (Fin n → R) → R} : Kz t n f → Kz t n g → Kz t n (fun w => f w + g w)
  | gen {n : ℕ} (i j : Fin n) (hij : j.val = i.val + 1) (h : (Fin n → R) → R)
      (hs : ∀ w, h (w ∘ Equiv.swap i j) = h w) : Kz t n (fun w => (w j + t * w i) * h w)

lemma Kz.shift {t : R} {n : ℕ} {f : (Fin n → R) → R} (hf : Kz t n f) (c : R → R) :
    Kz t (n + 1) (fun w => c (w 0) * f (fun i => w i.succ)) := by
  induction hf with
  | zero =>
    have h := Kz.zero (t := t) (n + 1)
    simpa using h
  | add _ _ h1 h2 =>
    have h := h1.add h2
    simpa [mul_add] using h
  | gen i j hij h hs =>
    have h3 := Kz.gen (t := t) i.succ j.succ (by simp [hij])
      (fun w => c (w 0) * h (fun k => w k.succ)) (by
        intro w
        have h0 : (w ∘ Equiv.swap i.succ j.succ) 0 = w 0 := by
          rw [Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
        have h1 : (fun k : Fin n => (w ∘ Equiv.swap i.succ j.succ) k.succ) =
            (fun k => w k.succ) ∘ Equiv.swap i j := by
          funext k
          simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_inj]
          split_ifs <;> rfl
        show c ((w ∘ Equiv.swap i.succ j.succ) 0) *
          h (fun k : Fin n => (w ∘ Equiv.swap i.succ j.succ) k.succ) = _
        rw [h0, h1, hs])
    have h4 : (fun w : Fin (n + 1) → R => c (w 0) * ((w j.succ + t * w i.succ) *
        h (fun k => w k.succ))) = fun w => (w j.succ + t * w i.succ) *
        (c (w 0) * h (fun k => w k.succ)) := by
      funext w; ring
    rw [h4]
    exact h3

lemma Kz.L_eq_zero {t : R} {n : ℕ} {f : (Fin n → R) → R} (hf : Kz t n f) (x : Fin n → R) :
    L t f x = 0 := by
  induction hf with
  | zero => simp [L]
  | add _ _ h1 h2 =>
    have h := congrArg₂ (· + ·) h1 h2
    simp only [L, add_zero] at h ⊢
    rw [← h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  | gen i j hij h hs =>
    have hne : i ≠ j := by
      intro e
      rw [e] at hij
      omega
    unfold L
    refine Finset.sum_involution (fun σ _ => σ * Equiv.swap i j) (fun σ _ => ?_)
      (fun σ _ _ => (not_congr Equiv.mul_swap_eq_iff).mpr hne) (fun σ _ => Finset.mem_univ _)
      (fun σ _ => Equiv.mul_swap_involutive i j σ)
    have h1 : x ∘ (σ * Equiv.swap i j : Equiv.Perm (Fin n)) = (x ∘ σ) ∘ Equiv.swap i j := rfl
    have h2 := W_swap t i j hij (x ∘ σ)
    have h3 := hs (x ∘ σ)
    rw [h1, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    simp only [h3]
    push_cast
    linear_combination (-((Equiv.Perm.sign σ : ℤ) : R)) * h ((x ∘ σ)) * h2

/-- Split a signed sum by the position of the variable `x 0`. -/
lemma perm_split {n : ℕ} (F : (Fin (n + 1) → R) → R) (x : Fin (n + 1) → R) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : R) * F (x ∘ σ) =
      ∑ p : Fin (n + 1), (-1 : R) ^ (p : ℕ) * ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign τ : ℤ) : R) *
          F (Fin.insertNth (α := fun _ => R) p (x 0) ((fun i => x i.succ) ∘ τ)) := by
  let e : Fin (n + 1) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) :=
    fun q => Equiv.Perm.decomposeFin.symm (0, q.2) * Fin.cycleRange q.1
  have hp : ∀ p τ, e (p, τ) p = 0 := by
    intro p τ
    simp [e, Fin.cycleRange_self]
  have hs : ∀ p τ i, e (p, τ) (p.succAbove i) = (τ i).succ := by
    intro p τ i
    simp [e, Fin.cycleRange_succAbove]
  have inj : Function.Injective e := by
    rintro ⟨p, τ⟩ ⟨q, ρ⟩ h
    have h1 := hp p τ
    rw [h] at h1
    have hpq : p = q := (e (q, ρ)).injective (h1.trans (hp q ρ).symm)
    subst hpq
    have h2 : τ = ρ := by
      ext i
      have h3 := hs p τ i
      rw [h, hs] at h3
      rw [Fin.succ_injective _ h3]
    rw [h2]
  have bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨inj, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rw [← Function.Bijective.sum_comp bij
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : R) * F (x ∘ σ)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsg : ((Equiv.Perm.sign (e (p, τ)) : ℤ) : R) =
      (-1 : R) ^ (p : ℕ) * ((Equiv.Perm.sign τ : ℤ) : R) := by
    simp only [e, Equiv.Perm.sign_mul, Equiv.Perm.decomposeFin.symm_sign, Fin.sign_cycleRange]
    simp [mul_comm]
  have hx : x ∘ (e (p, τ)) =
      Fin.insertNth (α := fun _ => R) p (x 0) ((fun i => x i.succ) ∘ τ) := by
    funext k
    refine Fin.succAboveCases p ?_ (fun i => ?_) k
    · rw [Function.comp_apply, hp, Fin.insertNth_apply_same]
    · rw [Function.comp_apply, hs, Fin.insertNth_apply_succAbove]
      rfl
  rw [hsg, hx, mul_assoc]

/-- The numerator after summing over the position of the special variable. -/
def Q (t z : R) : (n : ℕ) → (Fin (n + 1) → ℕ) → (Fin n → R) → R
  | 0, a, _ => z ^ a 0
  | n + 1, a, w =>
      z ^ a 0 * ∏ i : Fin (n + 1), ((z + t * w i) * w i ^ a i.succ) -
        (w 0 + t * z) * w 0 ^ a 0 * Q t z n (fun i => a i.succ) (fun i => w i.succ)

omit [CommRing R] in
lemma insertNth_succ' {n : ℕ} (q : Fin (n + 1)) (z : R) (w : Fin (n + 1) → R) :
    Fin.insertNth (α := fun _ => R) q.succ z w =
      Fin.cons (α := fun _ => R) (w 0)
        (Fin.insertNth (α := fun _ => R) q z (fun i => w i.succ)) := by
  funext k
  refine Fin.succAboveCases q.succ ?_ (fun i => ?_) k
  · rw [Fin.insertNth_apply_same, Fin.cons_succ, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.succ_succAbove_zero, Fin.cons_zero]
    · rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.insertNth_apply_succAbove]

lemma position_sum (t z : R) : ∀ (n : ℕ) (a : Fin (n + 1) → ℕ) (w : Fin n → R),
    ∑ p : Fin (n + 1), (-1 : R) ^ (p : ℕ) *
      ((∏ i, (Fin.insertNth (α := fun _ => R) p z w) i ^ a i) *
        W t (Fin.insertNth (α := fun _ => R) p z w)) = Q t z n a w * W t w := by
  intro n
  induction n with
  | zero =>
    intro a w
    have h1 : ∀ u : Fin (0 + 1) → R, W t u = 1 := by
      intro u
      rw [W_succ]
      simp [W]
    have h2 : W t w = 1 := by simp [W]
    simp [Q, h1, h2]
  | succ n ih =>
    intro a w
    rw [Fin.sum_univ_succ]
    have h1 : ∀ q : Fin (n + 1), (-1 : R) ^ ((q.succ : Fin (n + 2)) : ℕ) *
        ((∏ i, (Fin.insertNth (α := fun _ => R) q.succ z w) i ^ a i) *
          W t (Fin.insertNth (α := fun _ => R) q.succ z w)) =
        (-(w 0 ^ a 0 * (w 0 + t * z) * ∏ j : Fin n, (w 0 + t * w j.succ))) *
        ((-1 : R) ^ (q : ℕ) *
          ((∏ i, (Fin.insertNth (α := fun _ => R) q z (fun i => w i.succ)) i ^ a i.succ) *
            W t (Fin.insertNth (α := fun _ => R) q z (fun i => w i.succ)))) := by
      intro q
      rw [insertNth_succ', Fin.prod_univ_succ, W_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.prod_univ_succAbove
        (fun j => w 0 + t * (Fin.insertNth (α := fun _ => R) q z (fun i => w i.succ)) j) q]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.val_succ, pow_succ]
      ring
    rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.mul_sum,
      ih (fun i => a i.succ) (fun i => w i.succ)]
    rw [Fin.insertNth_zero', Fin.prod_univ_succ, W_succ t (Fin.cons z w),
      show W t (fun i => (Fin.cons z w : Fin (n + 1 + 1) → R) i.succ) = W t w from rfl,
      W_succ t w]
    simp only [Fin.cons_zero, Fin.cons_succ, Q, Finset.prod_mul_distrib, Fin.val_zero, pow_zero]
    ring

lemma N_eq_L_Q (t : R) {n : ℕ} (a : Fin (n + 1) → ℕ) (x : Fin (n + 1) → R) :
    N t a x = L t (Q t (x 0) n a) (fun i => x i.succ) := by
  unfold N L
  rw [perm_split (fun w => (∏ i, w i ^ a i) * W t w) x]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← position_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Weight of one exponent `k` between `b` and `a`. -/
def sw (t : R) (a b k : ℕ) : R := if a = b then 1 - t else if k = a ∨ k = b then 1 else 1 + t

def S (t z : R) (a b : ℕ) (y : R) : R :=
  ∑ k ∈ Finset.Icc b a, sw t a b k * (z ^ (a - k) * y ^ k)

lemma S_mul (t z : R) (a b : ℕ) (hab : b ≤ a) (y : R) :
    (z - y) * S t z a b y = z ^ (a - b) * (z + t * y) * y ^ b - (y + t * z) * y ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  cases d with
  | zero =>
    simp [S, sw]
    ring
  | succ m =>
    have h1 : S t z (b + (m + 1)) b y = y ^ b * (z ^ (m + 1) + y ^ (m + 1) +
        (1 + t) * (z * y * ∑ k ∈ Finset.range m, z ^ k * y ^ (m - 1 - k))) := by
      unfold S
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        show b + (m + 1) + 1 - b = m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ']
      have h2 : ∑ k ∈ Finset.range m, sw t (b + (m + 1)) b (b + (k + 1)) *
          (z ^ (b + (m + 1) - (b + (k + 1))) * y ^ (b + (k + 1))) =
          y ^ b * ((1 + t) * (z * y * ∑ k ∈ Finset.range m, z ^ k * y ^ (m - 1 - k))) := by
        rw [← Finset.sum_range_reflect (fun k => z ^ k * y ^ (m - 1 - k)) m]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have h3 : sw t (b + (m + 1)) b (b + (k + 1)) = 1 + t := by
          unfold sw
          rw [if_neg (by omega), if_neg (by omega)]
        rw [h3, show b + (m + 1) - (b + (k + 1)) = (m - 1 - k) + 1 by omega,
          show m - 1 - (m - 1 - k) = k by omega]
        ring
      rw [h2]
      have h4 : sw t (b + (m + 1)) b (b + 0) = 1 := by
        unfold sw
        rw [if_neg (by omega), if_pos (by omega)]
      have h5 : sw t (b + (m + 1)) b (b + (m + 1)) = 1 := by
        unfold sw
        rw [if_neg (by omega), if_pos (by omega)]
      rw [h4, h5, show b + (m + 1) - (b + 0) = m + 1 by omega, Nat.sub_self]
      ring
    have h6 := geom_sum₂_mul z y m
    rw [h1, show b + (m + 1) - b = m + 1 by omega]
    linear_combination (y ^ b * (1 + t) * z * y) * h6

/-- The interlacing sum, as a recursion on the number of variables. -/
def T (t z : R) : (n : ℕ) → (Fin (n + 1) → ℕ) → (Fin n → R) → R
  | 0, a, _ => z ^ a 0
  | 1, a, w => S t z (a 0) (a (Fin.succ 0)) (w 0) * z ^ a (Fin.succ 0)
  | n + 2, a, w =>
      S t z (a 0) (a (Fin.succ 0)) (w 0) *
          T t z (n + 1) (fun i => a i.succ) (fun i => w i.succ) +
        t * z ^ (a 0 - a (Fin.succ 0)) * (w 0 * w (Fin.succ 0)) ^ a (Fin.succ 0) *
          T t z n (fun i => a i.succ.succ) (fun i => w i.succ.succ)

theorem Kz_main (t z : R) : ∀ (n : ℕ) (a : Fin (n + 1) → ℕ)
    (_ : ∀ i : Fin n, a i.succ ≤ a i.castSucc),
    Kz t n (fun w => Q t z n a w - (∏ i, (z - w i)) * T t z n a w)
  | 0, a, _ => by
    have h := Kz.zero (t := t) 0
    simpa [Q, T] using h
  | 1, a, ha => by
    have h := Kz.zero (t := t) 1
    have h0 : a (Fin.succ 0) ≤ a 0 := ha 0
    have h2 : (fun w : Fin 1 → R => Q t z 1 a w - (∏ i, (z - w i)) * T t z 1 a w) =
        fun _ => 0 := by
      funext w
      have h3 := S_mul t z (a 0) (a (Fin.succ 0)) h0 (w 0)
      have h4 : z ^ a 0 = z ^ (a 0 - a (Fin.succ 0)) * z ^ a (Fin.succ 0) := by
        rw [← pow_add, Nat.sub_add_cancel h0]
      have hQ : Q t z 1 a w = z ^ a 0 * ((z + t * w 0) * w 0 ^ a (Fin.succ 0)) -
          (w 0 + t * z) * w 0 ^ a 0 * z ^ a (Fin.succ 0) := by
        rw [Q, Q, Fin.prod_univ_succ]
        simp
      have hP : ∏ i : Fin 1, (z - w i) = z - w 0 := by simp
      rw [hQ, hP, T]
      linear_combination (-(z ^ a (Fin.succ 0))) * h3 +
        (z + t * w 0) * w 0 ^ a (Fin.succ 0) * h4
    rw [h2]
    exact h
  | n + 2, a, ha => by
    have h0 : a (Fin.succ 0) ≤ a 0 := ha 0
    have ih1 := Kz_main t z (n + 1) (fun i => a i.succ) (fun i => ha i.succ)
    have ih2 := Kz_main t z n (fun i => a i.succ.succ) (fun i => ha i.succ.succ)
    have k1 := ih1.shift (fun u => (z - u) * S t z (a 0) (a (Fin.succ 0)) u)
    have k2 := (ih2.shift (fun u => u ^ a (Fin.succ 0) * (z - u))).shift
      (fun u => t * z ^ (a 0 - a (Fin.succ 0)) * (u ^ a (Fin.succ 0) * (z - u)))
    have k3 := Kz.gen (t := t) (n := n + 2) 0 (Fin.succ 0) (by simp)
      (fun w => z ^ (a 0 - a (Fin.succ 0)) * (w 0 * w (Fin.succ 0)) ^ a (Fin.succ 0) *
        (z * (1 + t)) * Q t z n (fun i => a i.succ.succ) (fun i => w i.succ.succ)) (by
        intro w
        have e0 : (w ∘ Equiv.swap (0 : Fin (n + 2)) (Fin.succ 0)) 0 = w (Fin.succ 0) := by
          rw [Function.comp_apply, Equiv.swap_apply_left]
        have e1 : (w ∘ Equiv.swap (0 : Fin (n + 2)) (Fin.succ 0)) (Fin.succ 0) = w 0 := by
          rw [Function.comp_apply, Equiv.swap_apply_right]
        have e2 : (fun i : Fin n => (w ∘ Equiv.swap (0 : Fin (n + 2)) (Fin.succ 0)) i.succ.succ) =
            fun i => w i.succ.succ := by
          funext i
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))]
        simp only [e0, e1, e2]
        ring)
    have k := (k1.add k2).add k3
    refine Eq.mp (congrArg (Kz t (n + 2)) ?_) k
    funext w
    have h3 := S_mul t z (a 0) (a (Fin.succ 0)) h0 (w 0)
    have h4 : z ^ a 0 = z ^ (a 0 - a (Fin.succ 0)) * z ^ a (Fin.succ 0) := by
      rw [← pow_add, Nat.sub_add_cancel h0]
    have hQ2 : Q t z (n + 2) a w = z ^ a 0 * (((z + t * w 0) * w 0 ^ a (Fin.succ 0)) *
        ∏ i : Fin (n + 1), ((z + t * w i.succ) * w i.succ ^ a i.succ.succ)) -
        (w 0 + t * z) * w 0 ^ a 0 *
          Q t z (n + 1) (fun i => a i.succ) (fun i => w i.succ) := by
      rw [Q, Fin.prod_univ_succ]
    have hQ1 : Q t z (n + 1) (fun i => a i.succ) (fun i => w i.succ) =
        z ^ a (Fin.succ 0) *
          ∏ i : Fin (n + 1), ((z + t * w i.succ) * w i.succ ^ a i.succ.succ) -
        (w (Fin.succ 0) + t * z) * w (Fin.succ 0) ^ a (Fin.succ 0) *
          Q t z n (fun i => a i.succ.succ) (fun i => w i.succ.succ) := by
      rw [Q]
    have hT : T t z (n + 2) a w = S t z (a 0) (a (Fin.succ 0)) (w 0) *
          T t z (n + 1) (fun i => a i.succ) (fun i => w i.succ) +
        t * z ^ (a 0 - a (Fin.succ 0)) * (w 0 * w (Fin.succ 0)) ^ a (Fin.succ 0) *
          T t z n (fun i => a i.succ.succ) (fun i => w i.succ.succ) := by
      rw [T]
    have hP2 : ∏ i : Fin (n + 2), (z - w i) = (z - w 0) * ∏ i : Fin (n + 1), (z - w i.succ) :=
      Fin.prod_univ_succ _
    have hP1 : ∏ i : Fin (n + 1), (z - w i.succ) =
        (z - w (Fin.succ 0)) * ∏ i : Fin n, (z - w i.succ.succ) :=
      Fin.prod_univ_succ _
    dsimp only
    rw [hQ2, hT, hP2, h4]
    generalize ∏ i : Fin (n + 1), ((z + t * w i.succ) * w i.succ ^ a i.succ.succ) = V at *
    generalize T t z (n + 1) (fun i => a i.succ) (fun i => w i.succ) = T1 at *
    generalize T t z n (fun i => a i.succ.succ) (fun i => w i.succ.succ) = T2 at *
    generalize Q t z n (fun i => a i.succ.succ) (fun i => w i.succ.succ) = q2 at *
    generalize Q t z (n + 1) (fun i => a i.succ) (fun i => w i.succ) = q1 at *
    rw [hP1]
    generalize ∏ i : Fin n, (z - w i.succ.succ) = P2 at *
    generalize S t z (a 0) (a (Fin.succ 0)) (w 0) = S0 at *
    generalize z ^ (a 0 - a (Fin.succ 0)) = zd at *
    rw [mul_pow]
    linear_combination q1 * h3 +
      zd * (z + t * w 0) * w 0 ^ a (Fin.succ 0) * hQ1

theorem N_succ (t : R) {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i : Fin n, a i.succ ≤ a i.castSucc) (x : Fin (n + 1) → R) :
    N t a x = (∏ i : Fin n, (x 0 - x i.succ)) * L t (T t (x 0) n a) (fun i => x i.succ) := by
  rw [N_eq_L_Q, ← sub_eq_zero, ← (Kz_main t (x 0) n a ha).L_eq_zero (fun i => x i.succ)]
  unfold L
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : ∏ i : Fin n, (x 0 - ((fun i : Fin n => x i.succ) ∘ σ) i) =
      ∏ i : Fin n, (x 0 - x i.succ) :=
    Equiv.prod_comp σ (fun i : Fin n => x 0 - x i.succ)
  beta_reduce
  rw [h]
  ring

/-- The exponent vectors interlacing `a`. -/
def il {n : ℕ} (a : Fin (n + 1) → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i : Fin n => Finset.Icc (a i.succ) (a i.castSucc))

lemma mem_il {n : ℕ} {a : Fin (n + 1) → ℕ} {m : Fin n → ℕ} :
    m ∈ il a ↔ ∀ i : Fin n, a i.succ ≤ m i ∧ m i ≤ a i.castSucc := by
  simp [il, Fintype.mem_piFinset]

lemma il_sum {n : ℕ} (a : Fin (n + 2) → ℕ) (G : (Fin (n + 1) → ℕ) → R) :
    ∑ m ∈ il a, G m = ∑ k ∈ Finset.Icc (a (Fin.succ 0)) (a 0),
      ∑ m ∈ il (fun i => a i.succ), G (Fin.cons (α := fun _ => ℕ) k m) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun m => (m 0, fun i => m i.succ))
    (fun q => Fin.cons (α := fun _ => ℕ) q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_il] at hm
    rw [Finset.mem_product, Finset.mem_Icc, mem_il]
    exact ⟨hm 0, fun i => hm i.succ⟩
  · intro q hq
    rw [Finset.mem_product, Finset.mem_Icc, mem_il] at hq
    rw [mem_il]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hq.1
    · exact hq.2 i
  · intro m _
    exact Fin.cons_self_tail m
  · intro q _
    rfl
  · intro m _
    exact congrArg G (Fin.cons_self_tail m).symm

/-- The branching coefficient of the numerators, as a recursion. -/
def cc (t : R) : (n : ℕ) → (Fin (n + 1) → ℕ) → (Fin n → ℕ) → R
  | 0, _, _ => 1
  | 1, a, m => sw t (a 0) (a (Fin.succ 0)) (m 0)
  | n + 2, a, m =>
      sw t (a 0) (a (Fin.succ 0)) (m 0) *
          cc t (n + 1) (fun i => a i.succ) (fun i => m i.succ) +
        if m 0 = a (Fin.succ 0) then
          (if m (Fin.succ 0) = a (Fin.succ 0) then
            t * cc t n (fun i => a i.succ.succ) (fun i => m i.succ.succ) else 0) else 0

/-- The power of `z` in the branching formula. -/
def Ex (z : R) {n : ℕ} (a : Fin (n + 1) → ℕ) (m : Fin n → ℕ) : R :=
  z ^ a (Fin.last n) * ∏ i : Fin n, z ^ (a i.castSucc - m i)

lemma Ex_succ (z : R) {n : ℕ} (a : Fin (n + 2) → ℕ) (k : ℕ) (m : Fin n → ℕ) :
    Ex z a (Fin.cons (α := fun _ => ℕ) k m) =
      z ^ (a 0 - k) * Ex z (fun i => a i.succ) m := by
  unfold Ex
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
  ring

theorem T_sum (t z : R) : ∀ (n : ℕ) (a : Fin (n + 1) → ℕ)
    (_ : ∀ i : Fin n, a i.succ ≤ a i.castSucc) (w : Fin n → R),
    T t z n a w = ∑ m ∈ il a, cc t n a m * (Ex z a m * ∏ i, w i ^ m i)
  | 0, a, _, w => by
    have h : il a = {fun i => i.elim0} := by
      ext m
      rw [mem_il, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [h, Finset.sum_singleton]
    simp [T, cc, Ex]
  | 1, a, ha, w => by
    have h : il (fun i : Fin (0 + 1) => a i.succ) = {fun i => i.elim0} := by
      ext m
      rw [mem_il, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [il_sum, T, S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h, Finset.sum_singleton, Ex_succ, cc, Fin.prod_univ_succ]
    simp [Ex]
    ring
  | n + 2, a, ha, w => by
    have h0 : a (Fin.succ 0) ≤ a 0 := ha 0
    have h1 : a (Fin.succ (Fin.succ 0)) ≤ a (Fin.succ 0) := ha (Fin.succ 0)
    have ih1 := T_sum t z (n + 1) (fun i => a i.succ) (fun i => ha i.succ) (fun i => w i.succ)
    have ih2 := T_sum t z n (fun i => a i.succ.succ) (fun i => ha i.succ.succ)
      (fun i => w i.succ.succ)
    rw [il_sum a, T, ih1, ih2]
    have hterm : ∀ k : ℕ, ∀ m : Fin (n + 1) → ℕ,
        cc t (n + 2) a (Fin.cons (α := fun _ => ℕ) k m) *
          (Ex z a (Fin.cons (α := fun _ => ℕ) k m) *
            ∏ i, w i ^ (Fin.cons (α := fun _ => ℕ) k m : Fin (n + 2) → ℕ) i) =
        (sw t (a 0) (a (Fin.succ 0)) k * (z ^ (a 0 - k) * w 0 ^ k)) *
          (cc t (n + 1) (fun i => a i.succ) m *
            (Ex z (fun i => a i.succ) m * ∏ i, w i.succ ^ m i)) +
        if k = a (Fin.succ 0) then (z ^ (a 0 - k) * w 0 ^ k) *
          (if m 0 = a (Fin.succ 0) then t * cc t n (fun i => a i.succ.succ) (fun i => m i.succ) *
            (Ex z (fun i => a i.succ) m * ∏ i, w i.succ ^ m i) else 0) else 0 := by
      intro k m
      rw [Ex_succ, Fin.prod_univ_succ, cc]
      simp only [Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> ring
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => (hterm k m).symm)
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [S, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    · rw [Finset.sum_eq_single_of_mem (a (Fin.succ 0)) (Finset.mem_Icc.mpr ⟨le_rfl, h0⟩)
        (fun k _ hk => Finset.sum_eq_zero fun m _ => if_neg hk)]
      rw [il_sum (fun i => a i.succ), Finset.sum_eq_single_of_mem (a (Fin.succ 0)) (Finset.mem_Icc.mpr ⟨h1, le_rfl⟩)
        (fun k _ hk => Finset.sum_eq_zero fun m _ => by
          rw [Fin.cons_zero, if_neg hk, mul_zero, if_pos rfl])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Ex_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Nat.sub_self, pow_zero, mul_pow]
      ring

theorem N_branch (t : R) {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i : Fin n, a i.succ ≤ a i.castSucc) (x : Fin (n + 1) → R) :
    N t a x = (∏ i : Fin n, (x 0 - x i.succ)) *
      ∑ m ∈ il a, cc t n a m * Ex (x 0) a m * N t m (fun i => x i.succ) := by
  rw [N_succ t a ha x]
  congr 1
  unfold N L
  simp only [T_sum t (x 0) n a ha, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- Multiplicity of the value `x` in `a`. -/
def cnt (x : ℕ) {n : ℕ} (a : Fin n → ℕ) : ℕ := (Finset.univ.filter (fun i => a i = x)).card

lemma cnt_zero (x : ℕ) (a : Fin 0 → ℕ) : cnt x a = 0 := by simp [cnt]

lemma cnt_succ (x : ℕ) {n : ℕ} (a : Fin (n + 1) → ℕ) :
    cnt x a = (if a 0 = x then 1 else 0) + cnt x (fun i => a i.succ) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_succ]

lemma cnt_top : ∀ (n : ℕ) (a : Fin (n + 1) → ℕ) (m : Fin n → ℕ)
    (_ : ∀ i : Fin n, a i.succ ≤ m i ∧ m i ≤ a i.castSucc),
    (∀ x, a 0 < x → cnt x a = 0 ∧ cnt x m = 0) ∧
      (cnt (a 0) m = cnt (a 0) a ∨ cnt (a 0) m + 1 = cnt (a 0) a)
  | 0, a, m, _ => by
    refine ⟨fun x hx => ⟨?_, cnt_zero x m⟩, Or.inr ?_⟩
    · rw [cnt_succ, cnt_zero, if_neg (by omega)]
    · rw [cnt_zero, cnt_succ, cnt_zero, if_pos rfl]
  | n + 1, a, m, h => by
    have ih := cnt_top n (fun i => a i.succ) (fun i => m i.succ) (fun i => h i.succ)
    have h1 : a (Fin.succ 0) ≤ m 0 := (h 0).1
    have h2 : m 0 ≤ a 0 := (h 0).2
    refine ⟨fun x hx => ?_, ?_⟩
    · have h3 := ih.1 x (by omega)
      rw [cnt_succ x a, cnt_succ x m, h3.1, h3.2, if_neg (by omega), if_neg (by omega)]
      exact ⟨rfl, rfl⟩
    · rw [cnt_succ (a 0) a, cnt_succ (a 0) m, if_pos rfl]
      by_cases h3 : a (Fin.succ 0) = a 0
      · have h4 := ih.2
        rw [h3] at h4
        rw [if_pos (by omega)]
        omega
      · have h4 := ih.1 (a 0) (by omega)
        rw [h4.1, h4.2]
        split_ifs <;> simp

lemma cnt_near : ∀ (n : ℕ) (a : Fin (n + 1) → ℕ) (m : Fin n → ℕ)
    (_ : ∀ i : Fin n, a i.succ ≤ m i ∧ m i ≤ a i.castSucc) (x : ℕ),
    cnt x m ≤ cnt x a + 1 ∧ cnt x a ≤ cnt x m + 1
  | 0, a, m, _, x => by
    rw [cnt_zero, cnt_succ, cnt_zero]
    split_ifs <;> simp
  | n + 1, a, m, h, x => by
    have ih := cnt_near n (fun i => a i.succ) (fun i => m i.succ) (fun i => h i.succ) x
    have ht := cnt_top n (fun i => a i.succ) (fun i => m i.succ) (fun i => h i.succ)
    have h1 : a (Fin.succ 0) ≤ m 0 := (h 0).1
    have h2 : m 0 ≤ a 0 := (h 0).2
    have h3 := ht.1 x
    have h4 := ht.2
    rw [cnt_succ x a, cnt_succ x m]
    by_cases hx : x = a (Fin.succ 0)
    · rw [← hx] at h4
      split_ifs <;> omega
    · split_ifs <;> omega

/-- The contribution of one value with multiplicity `p` above and `m` below. -/
def gam (t : R) (p m : ℕ) : R :=
  if m = p then 1 else if m + 1 = p then ∑ i ∈ Finset.range p, (-t) ^ i else 1 + t

lemma gam_self (t : R) (p : ℕ) : gam t p p = 1 := by simp [gam]

lemma gam_pred (t : R) (p : ℕ) : gam t (p + 1) p = ∑ i ∈ Finset.range (p + 1), (-t) ^ i := by
  simp [gam]

lemma gam_succ (t : R) (p : ℕ) : gam t p (p + 1) = 1 + t := by
  unfold gam
  rw [if_neg (by omega), if_neg (by omega)]

lemma gam_one_zero (t : R) : gam t 1 0 = 1 := by simp [gam]

lemma gam_stepA (t : R) (p q : ℕ) (hp : 1 ≤ p) (h : q = p ∨ q + 1 = p) :
    gam t (p + 1) (q + 1) =
      (1 - t) * gam t p q + if q = 0 then 0 else t * gam t (p - 1) (q - 1) := by
  rcases h with rfl | rfl
  · rw [gam_self, gam_self, gam_self, if_neg (by omega)]
    ring
  · rw [gam_pred, gam_pred]
    cases q with
    | zero => simp [Finset.sum_range_succ]; ring
    | succ k =>
      rw [if_neg (by omega), show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
        gam_pred, Finset.sum_range_succ _ (k + 1 + 1), Finset.sum_range_succ _ (k + 1)]
      ring

lemma gam_stepB (t : R) (p q : ℕ) (hp : 1 ≤ p) (h : q = p ∨ q + 1 = p) :
    gam t p (q + 1) =
      gam t p q + if q = 0 then 0 else t * gam t (p - 1) (q - 1) := by
  rcases h with rfl | rfl
  · rw [gam_self, gam_self, gam_succ, if_neg (by omega)]
    ring
  · rw [gam_pred, gam_self]
    cases q with
    | zero => simp
    | succ k =>
      rw [if_neg (by omega), show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
        gam_pred, Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
      have h1 : ∑ i ∈ Finset.range (k + 1), (-t) ^ (i + 1) =
          - ∑ i ∈ Finset.range (k + 1), t * (-t) ^ i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      ring

lemma prod_step (t : R) {n : ℕ} (a : Fin (n + 2) → ℕ) (m : Fin (n + 1) → ℕ)
    (h : ∀ i : Fin (n + 1), a i.succ ≤ m i ∧ m i ≤ a i.castSucc) (M : ℕ) (hM : a 0 < M) :
    ∏ j ∈ Finset.range M, gam t (cnt j a) (cnt j m) =
      sw t (a 0) (a (Fin.succ 0)) (m 0) *
        (∏ j ∈ Finset.range M, gam t (cnt j (fun i => a i.succ)) (cnt j (fun i => m i.succ))) +
      if m 0 = a (Fin.succ 0) then
        (if cnt (a (Fin.succ 0)) (fun i => m i.succ) = 0 then 0 else
          t * gam t (cnt (a (Fin.succ 0)) (fun i => a i.succ) - 1)
            (cnt (a (Fin.succ 0)) (fun i => m i.succ) - 1) *
          ∏ j ∈ (Finset.range M).erase (a (Fin.succ 0)),
            gam t (cnt j (fun i => a i.succ)) (cnt j (fun i => m i.succ))) else 0 := by
  have h1 : a (Fin.succ 0) ≤ m 0 := (h 0).1
  have h2 : m 0 ≤ a 0 := (h 0).2
  have ht := cnt_top n (fun i => a i.succ) (fun i => m i.succ) (fun i => h i.succ)
  have hp : 1 ≤ cnt (a (Fin.succ 0)) (fun i => a i.succ) := by
    rw [cnt_succ, if_pos rfl]
    omega
  have hxM : a (Fin.succ 0) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  by_cases hm : m 0 = a (Fin.succ 0)
  · rw [← Finset.mul_prod_erase _ _ hxM, ← Finset.mul_prod_erase _ _ hxM, if_pos hm]
    have hrest : ∏ j ∈ (Finset.range M).erase (a (Fin.succ 0)), gam t (cnt j a) (cnt j m) =
        ∏ j ∈ (Finset.range M).erase (a (Fin.succ 0)),
          gam t (cnt j (fun i => a i.succ)) (cnt j (fun i => m i.succ)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj1 := Finset.ne_of_mem_erase hj
      rw [cnt_succ j a, cnt_succ j m, if_neg (show ¬ m 0 = j by omega), zero_add]
      by_cases hj2 : a 0 = j
      · have h3 := ht.1 j (by omega)
        rw [h3.1, h3.2, if_pos hj2, gam_self, gam_one_zero]
      · rw [if_neg hj2, zero_add]
    rw [hrest, cnt_succ _ a, cnt_succ _ m, if_pos hm]
    by_cases h0 : a 0 = a (Fin.succ 0)
    · have h3 := gam_stepA t _ _ hp ht.2
      rw [if_pos h0, add_comm 1, add_comm 1, h3, sw, if_pos h0]
      split_ifs <;> ring
    · have h3 := gam_stepB t _ _ hp ht.2
      rw [if_neg h0, zero_add, add_comm 1, h3, sw, if_neg h0, if_pos (Or.inr hm)]
      split_ifs <;> ring
  · rw [if_neg hm, add_zero]
    have h0 : a 0 ≠ a (Fin.succ 0) := by omega
    have hpt : ∀ j ∈ Finset.range M, gam t (cnt j a) (cnt j m) =
        gam t (cnt j (fun i => a i.succ)) (cnt j (fun i => m i.succ)) *
          if j = m 0 then sw t (a 0) (a (Fin.succ 0)) (m 0) else 1 := by
      intro j _
      rw [cnt_succ j a, cnt_succ j m]
      by_cases hj : j = m 0
      · have h3 := ht.1 j (by omega)
        rw [h3.1, h3.2, if_pos hj, if_pos hj.symm, gam_self, sw, if_neg h0]
        by_cases hj2 : a 0 = j
        · rw [if_pos hj2, if_pos (Or.inl (by omega)), gam_self, one_mul]
        · rw [if_neg hj2, if_neg (by omega), one_mul]
          exact gam_succ t 0
      · rw [if_neg hj, if_neg (Ne.symm hj), mul_one, zero_add]
        by_cases hj2 : a 0 = j
        · have h3 := ht.1 j (by omega)
          rw [h3.1, h3.2, if_pos hj2, gam_self, gam_one_zero]
        · rw [if_neg hj2, zero_add]
    rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      if_pos (Finset.mem_range.mpr (by omega)), mul_comm]

theorem cc_eq_prod (t : R) : ∀ (n : ℕ) (a : Fin (n + 1) → ℕ) (m : Fin n → ℕ)
    (_ : ∀ i : Fin n, a i.succ ≤ m i ∧ m i ≤ a i.castSucc) (M : ℕ) (_ : a 0 < M),
    cc t n a m = ∏ j ∈ Finset.range M, gam t (cnt j a) (cnt j m)
  | 0, a, m, _, M, _ => by
    symm
    rw [cc]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [cnt_zero, cnt_succ, cnt_zero]
    split_ifs
    · exact gam_one_zero t
    · exact gam_self t 0
  | 1, a, m, h, M, hM => by
    have h1 : a (Fin.succ 0) ≤ m 0 := (h 0).1
    have h2 : m 0 ≤ a 0 := (h 0).2
    have ih := cc_eq_prod t 0 (fun i => a i.succ) (fun i => m i.succ) (fun i => h i.succ) M
      (show a (Fin.succ 0) < M by omega)
    rw [cc] at ih
    rw [prod_step t a m h M hM, ← ih, cc]
    simp [cnt_zero]
  | n + 2, a, m, h, M, hM => by
    have h1 : a (Fin.succ 0) ≤ m 0 := (h 0).1
    have h2 : m 0 ≤ a 0 := (h 0).2
    have h3 : a (Fin.succ (Fin.succ 0)) ≤ m (Fin.succ 0) := (h (Fin.succ 0)).1
    have h4 : m (Fin.succ 0) ≤ a (Fin.succ 0) := (h (Fin.succ 0)).2
    have ih1 := cc_eq_prod t (n + 1) (fun i => a i.succ) (fun i => m i.succ)
      (fun i => h i.succ) M (show a (Fin.succ 0) < M by omega)
    have ih2 := cc_eq_prod t n (fun i => a i.succ.succ) (fun i => m i.succ.succ)
      (fun i => h i.succ.succ) M (show a (Fin.succ (Fin.succ 0)) < M by omega)
    have hxM : a (Fin.succ 0) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    rw [prod_step t a m h M hM, ← ih1, cc]
    congr 1
    by_cases hm : m 0 = a (Fin.succ 0)
    · rw [if_pos hm, if_pos hm]
      by_cases hm1 : m (Fin.succ 0) = a (Fin.succ 0)
      · have e1 : cnt (a (Fin.succ 0)) (fun i => a i.succ) =
            1 + cnt (a (Fin.succ 0)) (fun i => a i.succ.succ) := by
          rw [cnt_succ, if_pos rfl]
        have e2 : cnt (a (Fin.succ 0)) (fun i => m i.succ) =
            1 + cnt (a (Fin.succ 0)) (fun i => m i.succ.succ) := by
          rw [cnt_succ, if_pos hm1]
        rw [if_pos hm1, e1, e2, if_neg (by omega), Nat.add_sub_cancel_left,
          Nat.add_sub_cancel_left, ih2, ← Finset.mul_prod_erase _ _ hxM, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj1 := Finset.ne_of_mem_erase hj
        rw [cnt_succ j (fun i => a i.succ), cnt_succ j (fun i => m i.succ),
          if_neg (Ne.symm hj1), if_neg (fun h5 => hj1 (h5.symm.trans hm1)), zero_add, zero_add]
      · have ht := cnt_top n (fun i => a i.succ.succ) (fun i => m i.succ.succ)
          (fun i => h i.succ.succ)
        have h5 := ht.1 (a (Fin.succ 0)) (show a (Fin.succ (Fin.succ 0)) < _ by omega)
        have e2 : cnt (a (Fin.succ 0)) (fun i => m i.succ) = 0 := by
          rw [cnt_succ, if_neg hm1, h5.2]
        rw [if_neg hm1, if_pos e2]
    · rw [if_neg hm, if_neg hm]

/-- The `s`-factorial at `s = -t`. -/
def qf (t : R) (p : ℕ) : R := ∏ k ∈ Finset.range p, ∑ i ∈ Finset.range (k + 1), (-t) ^ i

/-- The normalising factor of `a`; it is `1` when the entries of `a` are distinct. -/
def v (t : R) {n : ℕ} (a : Fin n → ℕ) : R := ∏ j ∈ Finset.univ.image a, qf t (cnt j a)

/-- The branching coefficient of the Hall-Littlewood polynomials at `-t`. -/
def psi (t : R) {n : ℕ} (a : Fin (n + 1) → ℕ) (m : Fin n → ℕ) : R :=
  ∏ j ∈ Finset.univ.image m, if cnt j m = cnt j a + 1 then 1 - (-t) ^ cnt j m else 1

/-- The Hall-Littlewood polynomial at `-t`, by interlacing. The variable `x 0` is split off. -/
def Pc (t : R) : (n : ℕ) → (Fin n → ℕ) → (Fin n → R) → R
  | 0, _, _ => 1
  | n + 1, a, x => ∑ m ∈ il a,
      psi t a m * x 0 ^ (∑ i, a i - ∑ i, m i) * Pc t n m (fun i => x i.succ)

lemma cnt_eq_zero {n : ℕ} {a : Fin n → ℕ} {j : ℕ} (h : j ∉ Finset.univ.image a) :
    cnt j a = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)

lemma v_eq (t : R) {n : ℕ} (a : Fin n → ℕ) (M : ℕ) (hM : ∀ i, a i < M) :
    v t a = ∏ j ∈ Finset.range M, qf t (cnt j a) := by
  unfold v
  refine Finset.prod_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hM i)
  · rw [cnt_eq_zero hj]
    simp [qf]

lemma psi_eq (t : R) {n : ℕ} (a : Fin (n + 1) → ℕ) (m : Fin n → ℕ) (M : ℕ) (hM : ∀ i, m i < M) :
    psi t a m =
      ∏ j ∈ Finset.range M, if cnt j m = cnt j a + 1 then 1 - (-t) ^ cnt j m else 1 := by
  unfold psi
  refine Finset.prod_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hM i)
  · rw [cnt_eq_zero hj, if_neg (by omega)]

lemma qf_gam (t : R) (p m : ℕ) (h1 : m ≤ p + 1) (h2 : p ≤ m + 1) :
    qf t m * gam t p m = qf t p * if m = p + 1 then 1 - (-t) ^ m else 1 := by
  have h : m = p ∨ m + 1 = p ∨ m = p + 1 := by omega
  rcases h with rfl | rfl | rfl
  · rw [gam_self, if_neg (by omega)]
  · rw [gam_pred, if_neg (by omega), qf, qf, Finset.prod_range_succ, mul_one]
  · rw [gam_succ, if_pos rfl, ← mul_neg_geom_sum, qf, qf, Finset.prod_range_succ]
    ring

theorem v_cc (t : R) {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : Antitone a) (m : Fin n → ℕ)
    (h : ∀ i : Fin n, a i.succ ≤ m i ∧ m i ≤ a i.castSucc) :
    v t m * cc t n a m = v t a * psi t a m := by
  have h0 : ∀ i, a i < a 0 + 1 := fun i => Nat.lt_succ_of_le (ha (Fin.zero_le i))
  have h1 : ∀ i, m i < a 0 + 1 := fun i => lt_of_le_of_lt (h i).2 (h0 _)
  rw [v_eq t m _ h1, v_eq t a _ h0, psi_eq t a m _ h1, cc_eq_prod t n a m h _ (h0 0),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h2 := cnt_near n a m h j
  exact qf_gam t _ _ h2.1 h2.2

lemma il_antitone {n : ℕ} {a : Fin (n + 1) → ℕ} (ha : Antitone a) {m : Fin n → ℕ}
    (h : ∀ i : Fin n, a i.succ ≤ m i ∧ m i ≤ a i.castSucc) : Antitone m := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · refine ((h j).2.trans (ha ?_)).trans (h i).1
    rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    exact hlt

lemma Ex_eq (z : R) {n : ℕ} (a : Fin (n + 1) → ℕ) (m : Fin n → ℕ)
    (h : ∀ i : Fin n, a i.succ ≤ m i ∧ m i ≤ a i.castSucc) :
    Ex z a m = z ^ (∑ i, a i - ∑ i, m i) := by
  unfold Ex
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  congr 1
  have h1 : ∑ i : Fin n, (a i.castSucc - m i) + ∑ i, m i = ∑ i : Fin n, a i.castSucc := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (h i).2
  rw [Fin.sum_univ_castSucc]
  omega

/-- Branching formula: the numerator is `v * Pc * Vandermonde`. -/
theorem N_eq (t : R) : ∀ (n : ℕ) (a : Fin n → ℕ) (_ : Antitone a) (x : Fin n → R),
    N t a x = v t a * Pc t n a x * D x
  | 0, a, _, x => by
    simp [N, L, W, v, Pc, D]
  | n + 1, a, ha, x => by
    have hs : ∀ i : Fin n, a i.succ ≤ a i.castSucc := fun i => ha (by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega)
    rw [N_branch t a hs x, D_succ, Pc]
    have h1 : ∑ m ∈ il a, cc t n a m * Ex (x 0) a m * N t m (fun i => x i.succ) =
        v t a * (∑ m ∈ il a, psi t a m * x 0 ^ (∑ i, a i - ∑ i, m i) *
          Pc t n m (fun i => x i.succ)) * D (fun i => x i.succ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [mem_il] at hm
      rw [N_eq t n m (il_antitone ha hm), Ex_eq (x 0) a m hm]
      linear_combination (x 0 ^ (∑ i, a i - ∑ i, m i) * Pc t n m (fun i => x i.succ) *
        D (fun i => x i.succ)) * v_cc t a ha m hm
    rw [h1]
    ring

lemma v_of_injective (t : R) {n : ℕ} (a : Fin n → ℕ) (ha : Function.Injective a) :
    v t a = 1 := by
  unfold v
  refine Finset.prod_eq_one fun j hj => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  have h : cnt (a i) a = 1 := by
    unfold cnt
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext k
    simp [ha.eq_iff]
  rw [h]
  simp [qf]

end Branch

open MvPolynomial in
theorem antisym_eq_N (n : ℕ) (lam : Fin n → ℕ) :
    antisym n lam = Branch.N (X none : MvPolynomial (Option (Fin n)) ℤ) lam
      (fun i => X (some i)) := by
  unfold antisym Branch.N Branch.L num Branch.W
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [zsmul_eq_mul]
  simp [map_prod, rename_X]

open MvPolynomial in
/-- For strictly decreasing `lam` the polynomial of the statement is `Pc`. -/
theorem antisym_eq_Pc (n : ℕ) (lam : Fin n → ℕ) (h : StrictAnti lam) :
    antisym n lam = Branch.Pc (X none : MvPolynomial (Option (Fin n)) ℤ) n lam
      (fun i => X (some i)) * vandermonde n := by
  rw [antisym_eq_N, Branch.N_eq _ n lam h.antitone, Branch.v_of_injective _ _ h.injective, one_mul]
  rfl

lemma strictAnti_of_gaps {n : ℕ} {lam : Fin n → ℕ}
    (h : ∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i) : StrictAnti lam := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
    have h1 := h i.castSucc i.succ (by simp)
    omega

open MvPolynomial in
lemma vandermonde_ne_zero' (n : ℕ) : vandermonde n ≠ 0 := by
  unfold vandermonde
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [Finset.mem_filter] at hj
  intro h
  have h1 := X_injective (sub_eq_zero.mp h)
  exact absurd (Option.some_injective _ h1) (ne_of_lt hj.2)

open MvPolynomial in
/-- The polynomial `P` of the statement is `Pc`. -/
theorem P_eq_Pc (n : ℕ) (lam : Fin n → ℕ)
    (h : ∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i)
    (P : MvPolynomial (Option (Fin n)) ℤ) (hP : P * vandermonde n = antisym n lam) :
    P = Branch.Pc (X none : MvPolynomial (Option (Fin n)) ℤ) n lam (fun i => X (some i)) :=
  mul_right_cancel₀ (vandermonde_ne_zero' n)
    (hP.trans (antisym_eq_Pc n lam (strictAnti_of_gaps h)))

end HLbranch

namespace HLneg


/-- Signed expansion over which variable takes the first exponent; `pre` holds the variables already passed. -/
def E (t : ℤ) (a : ℕ) (F : List ℤ → ℤ) : List ℤ → List ℤ → ℤ
  | _, [] => 0
  | pre, x :: suf =>
      x ^ a * ((pre ++ suf).map (fun y => x + t * y)).prod * F (pre ++ suf) - E t a F (pre ++ [x]) suf

/-- The numerator as a recursion on the list of exponents. -/
def G (t : ℤ) : List ℕ → List ℤ → ℤ
  | [], _ => 1
  | a :: as, xs => E t a (G t as) [] xs

/-- The Hall-Littlewood numerator at `-t`, at integer points. -/
def Num (t : ℤ) (n : ℕ) (a : Fin n → ℕ) (x : Fin n → ℤ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ((∏ i, x (σ i) ^ a i) *
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (x (σ i) + t * x (σ j)))

lemma pairs_succ (t : ℤ) {n : ℕ} (w : Fin (n + 1) → ℤ) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j),
      (w i + t * w j)) =
    (∏ j : Fin n, (w 0 + t * w j.succ)) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (w i.succ + t * w j.succ) := by
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_lt_succ_iff]

/-- Laplace expansion of the permutation sum by the value at `0`. -/
lemma Num_succ (t : ℤ) (n : ℕ) (a : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℤ) :
    Num t (n + 1) a x = ∑ p : Fin (n + 1), (-1) ^ (p : ℕ) *
      (x p ^ a 0 * (∏ j : Fin n, (x p + t * x (p.succAbove j))) *
        Num t n (fun i => a i.succ) (fun j => x (p.succAbove j))) := by
  let e : Fin (n + 1) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) :=
    fun q => (Fin.cycleRange q.1).symm * Equiv.Perm.decomposeFin.symm (0, q.2)
  have hp : ∀ p τ, e (p, τ) 0 = p := by
    intro p τ
    simp [e, Fin.cycleRange_symm_zero]
  have hs : ∀ p τ i, e (p, τ) i.succ = p.succAbove (τ i) := by
    intro p τ i
    simp [e, Fin.cycleRange_symm_succ]
  have inj : Function.Injective e := by
    rintro ⟨p, τ⟩ ⟨q, ρ⟩ h
    have h1 := hp p τ
    rw [h, hp] at h1
    have hpq : p = q := h1.symm
    subst hpq
    have h2 : τ = ρ := by
      ext i
      have h3 := hs p τ i
      rw [h, hs] at h3
      rw [Fin.succAbove_right_injective h3]
    rw [h2]
  have bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨inj, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  simp only [Num]
  rw [← Function.Bijective.sum_comp bij
    (fun σ => (Equiv.Perm.sign σ : ℤ) * ((∏ i, x (σ i) ^ a i) *
      ∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j),
        (x (σ i) + t * x (σ j)))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsg : (Equiv.Perm.sign (e (p, τ)) : ℤ) =
      (-1) ^ (p : ℕ) * (Equiv.Perm.sign τ : ℤ) := by
    simp only [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_symm,
      Equiv.Perm.decomposeFin.symm_sign, Fin.sign_cycleRange]
    simp
  have hW := pairs_succ t (fun i => x (e (p, τ) i))
  have hprod := Fin.prod_univ_succ (fun i => x (e (p, τ) i) ^ a i)
  have hre : ∏ i, (x p + t * x (p.succAbove (τ i))) =
      ∏ j, (x p + t * x (p.succAbove j)) :=
    Equiv.prod_comp τ (fun j => x p + t * x (p.succAbove j))
  simp only [hp, hs] at hW hprod
  rw [hre] at hW
  rw [hsg, hprod, hW]
  ring

/-- The list recursion as a sum over positions. -/
lemma E_eq (t : ℤ) (a : ℕ) (F : List ℤ → ℤ) : ∀ (suf pre : List ℤ),
    E t a F pre suf = ∑ i ∈ Finset.range suf.length, (-1) ^ i *
      (suf.getD i 0 ^ a * ((pre ++ suf.eraseIdx i).map (fun y => suf.getD i 0 + t * y)).prod *
        F (pre ++ suf.eraseIdx i)) := by
  intro suf
  induction suf with
  | nil =>
    intro pre
    simp [E]
  | cons x suf ih =>
    intro pre
    rw [E, ih, List.length_cons, Finset.sum_range_succ', sub_eq_add_neg, add_comm,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h : pre ++ (x :: suf).eraseIdx (i + 1) = pre ++ [x] ++ suf.eraseIdx i := by simp
      have h' : (x :: suf).getD (i + 1) 0 = suf.getD i 0 := rfl
      rw [h, h', pow_succ]
      ring
    · show _ = (-1 : ℤ) ^ 0 * (x ^ a * ((pre ++ suf).map (fun y => x + t * y)).prod *
        F (pre ++ suf))
      rw [pow_zero, one_mul]

lemma eraseIdx_ofFn : ∀ (n : ℕ) (x : Fin (n + 1) → ℤ) (p : Fin (n + 1)),
    (List.ofFn x).eraseIdx (p : ℕ) = List.ofFn (fun j => x (p.succAbove j)) := by
  intro n
  induction n with
  | zero =>
    intro x p
    obtain rfl : p = 0 := Fin.fin_one_eq_zero p
    simp
  | succ n ih =>
    intro x p
    refine Fin.cases ?_ (fun q => ?_) p
    · rw [List.ofFn_succ (f := x)]
      simp
    · rw [List.ofFn_succ (f := x), Fin.val_succ, List.eraseIdx_cons_succ, ih,
        List.ofFn_succ (f := fun j => x (q.succ.succAbove j))]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

lemma E_ofFn (t : ℤ) (a : ℕ) (F : List ℤ → ℤ) (n : ℕ) (x : Fin (n + 1) → ℤ) :
    E t a F [] (List.ofFn x) = ∑ p : Fin (n + 1), (-1) ^ (p : ℕ) *
      (x p ^ a * (∏ j : Fin n, (x p + t * x (p.succAbove j))) *
        F (List.ofFn (fun j => x (p.succAbove j)))) := by
  rw [E_eq, List.length_ofFn, Finset.sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlt : (p : ℕ) < (List.ofFn x).length := by
    rw [List.length_ofFn]
    exact p.isLt
  have h : (List.ofFn x).getD (p : ℕ) 0 = x p := by
    rw [List.getD_eq_getElem (List.ofFn x) 0 hlt]
    simp only [List.getElem_ofFn]
  simp only [h, List.nil_append, eraseIdx_ofFn, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply]

theorem Num_eq_G (t : ℤ) : ∀ (n : ℕ) (a : Fin n → ℕ) (x : Fin n → ℤ),
    Num t n a x = G t (List.ofFn a) (List.ofFn x) := by
  intro n
  induction n with
  | zero =>
    intro a x
    rw [Num, Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0))]
    simp [G]
  | succ n ih =>
    intro a x
    rw [Num_succ, List.ofFn_succ (f := a), G, E_ofFn]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ih]

section
open MvPolynomial

theorem antisym_eval (t : ℤ) (n : ℕ) (lam : Fin n → ℕ) (x : Fin n → ℤ) :
    MvPolynomial.eval (fun o : Option (Fin n) => o.elim t x) (OMA.S_mo_190646.antisym n lam)
      = Num t n lam x := by
  unfold OMA.S_mo_190646.antisym OMA.S_mo_190646.num Num
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MvPolynomial.smul_eval, MvPolynomial.eval_rename]
  congr 1
  simp only [map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_X, Function.comp_apply,
    Option.map_some, Option.map_none, Option.elim_some, Option.elim_none]

theorem vandermonde_eval (t : ℤ) (n : ℕ) (x : Fin n → ℤ) :
    MvPolynomial.eval (fun o : Option (Fin n) => o.elim t x) (OMA.S_mo_190646.vandermonde n)
      = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (x i - x j) := by
  unfold OMA.S_mo_190646.vandermonde
  simp only [map_prod, map_sub, MvPolynomial.eval_X, Option.elim_some]

theorem sum_mod_bound {ι : Type*} (s : Finset ι) (c : ι → ℤ) (e : ι → ℕ) (hc : ∀ m, 0 ≤ c m)
    (T : ℤ) (hT : 1 ≤ T) (K : ℕ) :
    (∑ m ∈ s, c m * T ^ e m) % T ^ (K + 1) ≤ (∑ m ∈ s, c m) * T ^ K := by
  have hT0 : (0 : ℤ) ≤ T := by linarith
  have hdvd : T ^ (K + 1) ∣
      (∑ m ∈ s, c m * (if e m ≤ K then T ^ e m else 0)) - ∑ m ∈ s, c m * T ^ e m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun m _ => ?_
    by_cases h : e m ≤ K
    · rw [if_pos h, sub_self]
      exact dvd_zero _
    · rw [if_neg h, mul_zero, zero_sub]
      exact (dvd_neg.2 (Dvd.dvd.mul_left (pow_dvd_pow T (by omega)) (c m)))
  have hmod : (∑ m ∈ s, c m * T ^ e m) % T ^ (K + 1)
      = (∑ m ∈ s, c m * (if e m ≤ K then T ^ e m else 0)) % T ^ (K + 1) :=
    Int.modEq_iff_dvd.2 hdvd
  have hL0 : 0 ≤ ∑ m ∈ s, c m * (if e m ≤ K then T ^ e m else 0) := by
    refine Finset.sum_nonneg fun m _ => mul_nonneg (hc m) ?_
    split_ifs
    · exact pow_nonneg hT0 _
    · exact le_refl _
  have hLle : ∑ m ∈ s, c m * (if e m ≤ K then T ^ e m else 0) ≤ (∑ m ∈ s, c m) * T ^ K := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hc m)
    split_ifs with h
    · exact pow_le_pow_right₀ hT h
    · exact pow_nonneg hT0 _
  have hq := mul_nonneg (pow_nonneg hT0 (K + 1)) (Int.ediv_nonneg hL0 (pow_nonneg hT0 (K + 1)))
  rw [hmod, Int.emod_def]
  linarith

theorem mod_bound (n : ℕ) (lam : Fin n → ℕ) (x : Fin n → ℤ) (hpos : ∀ i, 0 < x i)
    (hdec : ∀ i j, i < j → x j < x i) (T : ℤ) (hT : 1 ≤ T) (K : ℕ)
    (P : MvPolynomial (Option (Fin n)) ℤ)
    (hP : P * OMA.S_mo_190646.vandermonde n = OMA.S_mo_190646.antisym n lam)
    (hnn : ∀ m, 0 ≤ P.coeff m) :
    Num T n lam x % T ^ (K + 1) ≤ Num 1 n lam x * T ^ K := by
  have hd : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (x i - x j) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      sub_nonneg.2 (hdec i j (Finset.mem_filter.1 hj).2).le
  have key : ∀ t : ℤ, Num t n lam x = ∑ m ∈ P.support,
      ((P.coeff m * ∏ i, x i ^ m (some i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (x i - x j)) *
        t ^ m none := by
    intro t
    rw [← antisym_eval, ← hP, map_mul, vandermonde_eval, MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.prod_option]
    simp only [Option.elim_some, Option.elim_none]
    ring
  have hb := sum_mod_bound P.support
    (fun m => (P.coeff m * ∏ i, x i ^ m (some i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (x i - x j))
    (fun m => m none)
    (fun m => mul_nonneg (mul_nonneg (hnn m)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hpos i).le _)) hd) T hT K
  rw [key T, key 1]
  simpa only [one_pow, mul_one] using hb

end

/-- Binary memo tree; a leaf holds a pair (p, q) standing for p - q. -/
inductive Tr
  | leaf (p q : ℕ)
  | node (l r : Tr)

def lc : Tr → Tr
  | Tr.leaf p q => Tr.leaf p q
  | Tr.node l _ => l

def rc : Tr → Tr
  | Tr.leaf p q => Tr.leaf p q
  | Tr.node _ r => r

def get : Tr → List Bool → ℕ × ℕ
  | Tr.leaf p q, _ => (p, q)
  | Tr.node _ _, [] => (0, 0)
  | Tr.node l _, false :: b => get l b
  | Tr.node _ r, true :: b => get r b

theorem get_false (T : Tr) (b : List Bool) : get T (false :: b) = get (lc T) b := by
  cases T <;> rfl

theorem get_true (T : Tr) (b : List Bool) : get T (true :: b) = get (rc T) b := by
  cases T <;> rfl

def tab : ℕ → (List Bool → ℕ × ℕ) → Tr
  | 0, f => Tr.leaf (f []).1 (f []).2
  | n + 1, f => Tr.node (tab n (fun b => f (false :: b))) (tab n (fun b => f (true :: b)))

theorem get_tab : ∀ (n : ℕ) (f : List Bool → ℕ × ℕ) (b : List Bool), b.length = n →
    get (tab n f) b = f b
  | 0, f, [], _ => rfl
  | 0, f, _ :: _, h => by simp at h
  | n + 1, f, [], h => by simp at h
  | n + 1, f, false :: b, h => by
      simp only [tab, get]
      exact get_tab n _ b (by simpa using h)
  | n + 1, f, true :: b, h => by
      simp only [tab, get]
      exact get_tab n _ b (by simpa using h)

def sel : List ℕ → List Bool → List ℕ
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, true :: b => x :: sel xs b
  | _ :: xs, false :: b => sel xs b

def prodf (t x : ℕ) : List ℕ → ℕ
  | [] => 1
  | y :: L => Nat.mul (Nat.add x (Nat.mul t y)) (prodf t x L)

/-- One elimination step of `E` along a path, reading the previous table. -/
def go (t a : ℕ) : List ℕ → List ℕ → List Bool → Tr → ℕ × ℕ
  | _, [], _, _ => (0, 0)
  | _, _ :: _, [], _ => (0, 0)
  | pre, _ :: xs, false :: b, T => go t a pre xs b (lc T)
  | pre, x :: xs, true :: b, T =>
      (Nat.add (Nat.mul (Nat.mul (Nat.pow x a) (prodf t x (pre ++ sel xs b))) (get (lc T) b).1)
          (go t a (pre ++ [x]) xs b (rc T)).2,
       Nat.add (Nat.mul (Nat.mul (Nat.pow x a) (prodf t x (pre ++ sel xs b))) (get (lc T) b).2)
          (go t a (pre ++ [x]) xs b (rc T)).1)

def lvl (t : ℕ) (xs : List ℕ) : List ℕ → Tr
  | [] => tab xs.length (fun _ => (1, 0))
  | a :: as => tab xs.length (fun b => go t a [] xs b (lvl t xs as))

def xs0 : List ℕ := [22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11]

def as0 : List ℕ := [22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2, 0]

def res (t : ℕ) : ℕ × ℕ := get (lvl t xs0 as0) (List.replicate 12 true)

def TT : ℕ := 2 ^ 800

theorem chk_true :
    Nat.ble (Nat.add (Nat.mul (res 1).1 (Nat.pow TT 31)) 1)
      (Nat.add (Nat.mod (Nat.add (res TT).1 (Nat.sub (Nat.pow TT 32) (Nat.mod (res TT).2 (Nat.pow TT 32))))
        (Nat.pow TT 32)) (Nat.mul (res 1).2 (Nat.pow TT 31))) = true := by
  decide +kernel

def rep (v : ℕ × ℕ) : ℤ := (v.1 : ℤ) - (v.2 : ℤ)

theorem prodf_cast (t x : ℕ) : ∀ L : List ℕ, ((prodf t x L : ℕ) : ℤ) =
    ((L.map (fun n : ℕ => (n : ℤ))).map (fun y => (x : ℤ) + (t : ℤ) * y)).prod
  | [] => by simp [prodf]
  | y :: L => by
      simp only [prodf, Nat.add_eq, Nat.mul_eq, List.map_cons, List.prod_cons]
      push_cast
      rw [prodf_cast t x L]

theorem go_rep (t a : ℕ) (F : List ℤ → ℤ) : ∀ (xs : List ℕ) (b : List Bool) (pre : List ℕ) (T : Tr),
    b.length = xs.length →
    (∀ b' : List Bool, b'.length = xs.length →
      rep (get T b') = F ((pre ++ sel xs b').map (fun n : ℕ => (n : ℤ)))) →
    rep (go t a pre xs b T) =
      E (t : ℤ) a F (pre.map (fun n : ℕ => (n : ℤ))) ((sel xs b).map (fun n : ℕ => (n : ℤ)))
  | [], b, pre, T, _, _ => by simp [go, sel, E, rep]
  | x :: xs, [], pre, T, hb, _ => by simp at hb
  | x :: xs, false :: b, pre, T, hb, hT => by
      simp only [go, sel]
      exact go_rep t a F xs b pre (lc T) (by simpa using hb) (fun b' hb' => by
        rw [← get_false]
        simpa [sel] using hT (false :: b') (by simp [hb']))
  | x :: xs, true :: b, pre, T, hb, hT => by
      have hb1 : b.length = xs.length := by simpa using hb
      have hv : rep (get (lc T) b) = F ((pre ++ sel xs b).map (fun n : ℕ => (n : ℤ))) := by
        rw [← get_false]
        simpa [sel] using hT (false :: b) (by simp [hb1])
      have hg := go_rep t a F xs b (pre ++ [x]) (rc T) hb1 (fun b' hb' => by
        rw [← get_true]
        simpa [sel] using hT (true :: b') (by simp [hb']))
      have hgo : rep (go t a pre (x :: xs) (true :: b) T) =
          (x : ℤ) ^ a * ((prodf t x (pre ++ sel xs b) : ℕ) : ℤ) * rep (get (lc T) b) -
            rep (go t a (pre ++ [x]) xs b (rc T)) := by
        simp only [go, rep, Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
        push_cast
        ring
      have hE : E (t : ℤ) a F (pre.map (fun n : ℕ => (n : ℤ)))
            ((sel (x :: xs) (true :: b)).map (fun n : ℕ => (n : ℤ))) =
          (x : ℤ) ^ a * (((pre ++ sel xs b).map (fun n : ℕ => (n : ℤ))).map
              (fun y => (x : ℤ) + (t : ℤ) * y)).prod * F ((pre ++ sel xs b).map (fun n : ℕ => (n : ℤ))) -
            E (t : ℤ) a F ((pre ++ [x]).map (fun n : ℕ => (n : ℤ))) ((sel xs b).map (fun n : ℕ => (n : ℤ))) := by
        simp only [sel, List.map_cons, List.map_append, List.map_nil, E]
      rw [hgo, hE, hv, hg, prodf_cast]

theorem lvl_rep (t : ℕ) (xs : List ℕ) : ∀ (as : List ℕ) (b : List Bool), b.length = xs.length →
    rep (get (lvl t xs as) b) = G (t : ℤ) as ((sel xs b).map (fun n : ℕ => (n : ℤ)))
  | [], b, hb => by
      simp only [lvl]
      rw [get_tab _ _ b hb]
      simp [rep, G]
  | a :: as, b, hb => by
      simp only [lvl]
      rw [get_tab _ _ b hb]
      simp only [G]
      exact go_rep t a (G (t : ℤ) as) xs b [] (lvl t xs as) hb (fun b' hb' => lvl_rep t xs as b' hb')

theorem res_rep (t : ℕ) : rep (res t) = G (t : ℤ) as0 (xs0.map (fun n : ℕ => (n : ℤ))) := by
  have h := lvl_rep t xs0 as0 (List.replicate 12 true) rfl
  have hs : sel xs0 (List.replicate 12 true) = xs0 := rfl
  rw [hs] at h
  exact h

theorem fin_step (p1 q1 pT qT K M : ℕ) (hM : 0 < M)
    (h : Nat.ble (Nat.add (Nat.mul p1 K) 1)
      (Nat.add (Nat.mod (Nat.add pT (Nat.sub M (Nat.mod qT M))) M) (Nat.mul q1 K)) = true) :
    ((p1 : ℤ) - q1) * (K : ℤ) < ((pT : ℤ) - qT) % (M : ℤ) := by
  have h' : p1 * K + 1 ≤ (pT + (M - qT % M)) % M + q1 * K := Nat.le_of_ble_eq_true h
  have hq : qT % M < M := Nat.mod_lt _ hM
  have hdm : M * (qT / M) + qT % M = qT := Nat.div_add_mod qT M
  have key : ((pT : ℤ) - qT) % (M : ℤ) = (((pT + (M - qT % M)) % M : ℕ) : ℤ) := by
    have e1 : ((pT : ℤ) - qT) =
        (((pT + (M - qT % M)) : ℕ) : ℤ) + (M : ℤ) * (-(1 + ((qT / M : ℕ) : ℤ))) := by
      have e2 : (((M * (qT / M) + qT % M : ℕ)) : ℤ) = (qT : ℤ) := by rw [hdm]
      rw [Nat.cast_add, Nat.cast_sub hq.le]
      rw [Nat.cast_add, Nat.cast_mul] at e2
      linear_combination e2
    rw [e1, Int.add_mul_emod_self_left]
    exact (Int.natCast_mod _ _).symm
  rw [key]
  generalize (pT + (M - qT % M)) % M = r at h' ⊢
  have h2 : ((p1 * K + 1 : ℕ) : ℤ) ≤ ((r + q1 * K : ℕ) : ℤ) := by exact_mod_cast h'
  push_cast at h2
  nlinarith

theorem cert : G 1 [22,20,18,16,14,12,10,8,6,4,2,0] [22,21,20,19,18,17,16,15,14,13,12,11] * (2^800)^31 <
    G (2^800) [22,20,18,16,14,12,10,8,6,4,2,0] [22,21,20,19,18,17,16,15,14,13,12,11] % (2^800)^32 := by
  have hM : 0 < Nat.pow TT 32 := by
    rw [Nat.pow_eq]
    unfold TT
    positivity
  have hfin := fin_step (res 1).1 (res 1).2 (res TT).1 (res TT).2 (Nat.pow TT 31) (Nat.pow TT 32) hM chk_true
  have e1 : ((res 1).1 : ℤ) - ((res 1).2 : ℤ) =
      G 1 [22,20,18,16,14,12,10,8,6,4,2,0] [22,21,20,19,18,17,16,15,14,13,12,11] := by
    have h := res_rep 1
    simp only [rep] at h
    rw [h]
    simp [as0, xs0]
  have hTT : ((TT : ℕ) : ℤ) = (2 : ℤ) ^ 800 := by
    unfold TT
    rw [Nat.cast_pow]
    rw [Nat.cast_ofNat]
  have hl : xs0.map (fun n : ℕ => (n : ℤ)) = [22,21,20,19,18,17,16,15,14,13,12,11] := by
    simp [xs0]
  have eT : ((res TT).1 : ℤ) - ((res TT).2 : ℤ) =
      G (2^800) [22,20,18,16,14,12,10,8,6,4,2,0] [22,21,20,19,18,17,16,15,14,13,12,11] := by
    have h := res_rep TT
    simp only [rep] at h
    rw [h, hTT, hl, show as0 = [22,20,18,16,14,12,10,8,6,4,2,0] from rfl]
  have hK : ((Nat.pow TT 31 : ℕ) : ℤ) = (2^800 : ℤ)^31 := by
    rw [Nat.pow_eq, Nat.cast_pow, hTT]
  have hK' : ((Nat.pow TT 32 : ℕ) : ℤ) = (2^800 : ℤ)^32 := by
    rw [Nat.pow_eq, Nat.cast_pow, hTT]
  rw [e1, eT, hK, hK'] at hfin
  exact hfin

theorem refute (T : ℤ) (hT : 1 ≤ T)
    (hc : G 1 [22,20,18,16,14,12,10,8,6,4,2,0] [22,21,20,19,18,17,16,15,14,13,12,11] * T ^ 31 <
      G T [22,20,18,16,14,12,10,8,6,4,2,0] [22,21,20,19,18,17,16,15,14,13,12,11] % T ^ 32) :
    ¬ (type_of% @OMA.S_mo_190646.main) := by
  intro h
  have hgap : ∀ i j : Fin 12, j.val = i.val + 1 →
      (fun i : Fin 12 => 22 - 2 * i.val) j + 2 ≤ (fun i : Fin 12 => 22 - 2 * i.val) i := by
    intro i j hij
    have hj := j.2
    dsimp only
    omega
  have hP := (HLbranch.antisym_eq_Pc 12 _ (HLbranch.strictAnti_of_gaps hgap)).symm
  have hnn := h 12 _ hgap _ hP
  have hb := mod_bound 12 _ (fun i : Fin 12 => 22 - (i.val : ℤ))
    (fun i => by have hi := i.2; omega)
    (fun i j hij => by rw [Fin.lt_def] at hij; omega) T hT 31 _ hP hnn
  rw [Num_eq_G, Num_eq_G] at hb
  have e1 : List.ofFn (fun i : Fin 12 => 22 - 2 * i.val) = [22,20,18,16,14,12,10,8,6,4,2,0] := by
    decide
  have e2 : List.ofFn (fun i : Fin 12 => 22 - (i.val : ℤ)) =
      [22,21,20,19,18,17,16,15,14,13,12,11] := by
    decide
  rw [e1, e2] at hb
  exact absurd hb (not_le.mpr hc)

end HLneg

open OMA.S_mo_190646 in
/-- The claim fails for n = 12 and lam = (22, 20, ..., 2, 0). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190646.main) :=
  HLneg.refute (2 ^ 800) (one_le_pow₀ (by norm_num)) HLneg.cert

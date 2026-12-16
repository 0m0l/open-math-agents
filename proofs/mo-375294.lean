import OMAStatements.S_mo_375294
import Mathlib
-- Credit: @pankajarm

namespace OMA.X375294

open MvPolynomial OMA.S_mo_375294

section Gen

variable {k : Type*} [Field k] {r : ℕ}

theorem euler_eval (f : MvPolynomial (Fin (r + 1)) k) (e : ℕ) (hf : f.IsHomogeneous e)
    (p : Fin (r + 1) → k) :
    ∑ i, p i * eval p (pderiv i f) = (e : k) * eval p f := by
  have := congrArg (eval p) hf.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

theorem pd_lin (a : Fin (r + 1) → k) (i : Fin (r + 1)) :
    pderiv i (∑ j, C (a j) * X j : MvPolynomial (Fin (r + 1)) k) = C (a i) := by
  classical
  simp [map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply]

theorem ev_lin (a x : Fin (r + 1) → k) :
    eval x (∑ j, C (a j) * X j : MvPolynomial (Fin (r + 1)) k) = ∑ j, a j * x j := by
  simp [map_sum]

theorem hom_lin (a : Fin (r + 1) → k) :
    (∑ j, C (a j) * X j : MvPolynomial (Fin (r + 1)) k).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_C_mul_X (a j) j)

/-- jet lemma -/
theorem jet (p : Fin (r + 1) → k) (m : Fin (r + 1)) (hm : p m ≠ 0) (e : ℕ) (he : 1 ≤ e)
    (s : k) (w : Fin (r + 1) → k) (hw : ∑ i, p i * w i = (e : k) * s) :
    ∃ F : MvPolynomial (Fin (r + 1)) k, F.IsHomogeneous e ∧ eval p F = s ∧
      ∀ i, eval p (pderiv i F) = w i := by
  classical
  have hc0 : p m ^ (e - 1) ≠ 0 := pow_ne_zero _ hm
  obtain ⟨a, ha_m, ha_ne⟩ : ∃ a : Fin (r + 1) → k,
      a m = (s / p m ^ (e - 1) - ∑ l ∈ Finset.univ.erase m, (w l / p m ^ (e - 1)) * p l) / p m ∧
      ∀ j, j ≠ m → a j = w j / p m ^ (e - 1) :=
    ⟨fun j => if j = m then
      (s / p m ^ (e - 1) - ∑ l ∈ Finset.univ.erase m, (w l / p m ^ (e - 1)) * p l) / p m
      else w j / p m ^ (e - 1), by simp, fun j hj => by simp [hj]⟩
  have hL : eval p (∑ j, C (a j) * X j) = s / p m ^ (e - 1) := by
    rw [ev_lin, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    have : ∑ x ∈ Finset.univ.erase m, a x * p x =
        ∑ l ∈ Finset.univ.erase m, (w l / p m ^ (e - 1)) * p l := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ha_ne x (Finset.ne_of_mem_erase hx)]
    rw [this, ha_m]
    field_simp
    ring
  have hhom : (X m ^ (e - 1) * ∑ j, C (a j) * X j : MvPolynomial (Fin (r + 1)) k).IsHomogeneous e := by
    have := (isHomogeneous_X_pow (R := k) m (e - 1)).mul (hom_lin a)
    rwa [Nat.sub_add_cancel he] at this
  have hF : eval p (X m ^ (e - 1) * ∑ j, C (a j) * X j) = s := by
    rw [map_mul, hL, map_pow, eval_X]
    field_simp
  have hFi : ∀ i, i ≠ m → eval p (pderiv i (X m ^ (e - 1) * ∑ j, C (a j) * X j)) = w i := by
    intro i hi
    rw [pderiv_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hi), mul_zero, zero_mul, zero_add,
      pd_lin, map_mul, map_pow, eval_X, eval_C, ha_ne i hi]
    field_simp
  refine ⟨X m ^ (e - 1) * ∑ j, C (a j) * X j, hhom, hF, ?_⟩
  have heul := euler_eval _ e hhom p
  rw [hF, ← hw] at heul
  intro i
  by_cases hi : i = m
  · subst hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => p j * w j) (Finset.mem_univ i)] at heul
    have : ∑ x ∈ Finset.univ.erase i,
        p x * eval p (pderiv x (X i ^ (e - 1) * ∑ j, C (a j) * X j)) =
        ∑ x ∈ Finset.univ.erase i, p x * w x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hFi x (Finset.ne_of_mem_erase hx)]
    rw [this, add_left_inj] at heul
    exact mul_left_cancel₀ hm heul
  · exact hFi i hi

theorem part1 (r d : ℕ) (p : Fin (r + 1) → k) (hd : 1 ≤ d) (hdk : (d : k) ≠ 0) (hp : p ≠ 0) :
    (∀ v : Fin (r + 1) → k,
        ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
          ∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = v i) ∧
      (∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
        (∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0) →
          MvPolynomial.eval p f = 0) := by
  obtain ⟨m, hm⟩ : ∃ m, p m ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (funext h)
  refine ⟨fun v => ?_, fun f hf h0 => ?_⟩
  · obtain ⟨F, hF, -, hFv⟩ := jet p m hm d hd ((∑ i, p i * v i) / d) v (by field_simp)
    exact ⟨F, (mem_homogeneousSubmodule _ _).mpr hF, hFv⟩
  · have := euler_eval f d ((mem_homogeneousSubmodule _ _).mp hf) p
    simp only [h0, mul_zero, Finset.sum_const_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdk

theorem chain (σ : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (i : Fin (r + 1))
    (f : MvPolynomial (Fin (r + 1)) k) :
    pderiv i (aeval σ f) = ∑ j, pderiv i (σ j) * aeval σ (pderiv j f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f n ih =>
    rw [map_mul, aeval_X, pderiv_mul, ih]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; ring
    · rw [Finset.sum_eq_single n]
      · simp [mul_comm]
      · intro b _ hb; simp [Pi.single_apply, hb, Ne.symm hb]
      · simp

theorem eval_aev (σ : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (x : Fin (r + 1) → k)
    (g : MvPolynomial (Fin (r + 1)) k) :
    eval x (aeval σ g) = eval (fun j => eval x (σ j)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f n ih => rw [map_mul, map_mul, ih, aeval_X, map_mul, eval_X]

theorem lin_eq (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (f : MvPolynomial (Fin (r + 1)) k) :
    linAct M f = aeval (fun i => ∑ j : Fin (r + 1), C (M i j) * X j) f := rfl

theorem jet_lin (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (f : MvPolynomial (Fin (r + 1)) k)
    (x : Fin (r + 1) → k) (i : Fin (r + 1)) :
    eval x (pderiv i (linAct M f)) = ∑ j, M j i * eval (M.mulVec x) (pderiv j f) := by
  rw [lin_eq, chain, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pd_lin, map_mul, eval_C]
  congr 1
  rw [eval_aev]
  refine congrArg (fun y => eval y (pderiv j f)) ?_
  funext l
  rw [ev_lin]
  simp [Matrix.mulVec, dotProduct]

theorem lin_hom (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (f : MvPolynomial (Fin (r + 1)) k)
    (d : ℕ) (hf : f.IsHomogeneous d) : (linAct M f).IsHomogeneous d := by
  have := hf.aeval (fun i => ∑ j : Fin (r + 1), C (M i j) * X j) (fun i => hom_lin _)
  rwa [one_mul] at this

theorem lin_comp (M N : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (f : MvPolynomial (Fin (r + 1)) k) :
    linAct M (linAct N f) = linAct (N * M) f := by
  rw [lin_eq N, lin_eq M, comp_aeval_apply, lin_eq]
  refine congrArg (fun σ => aeval σ f) ?_
  funext i
  simp only [map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, algebraMap_eq,
    Finset.mul_sum, Finset.sum_mul, C_mul, mul_assoc]
  exact Finset.sum_comm

theorem lin_one (f : MvPolynomial (Fin (r + 1)) k) : linAct 1 f = f := by
  classical
  rw [lin_eq]
  have : (fun i => ∑ j : Fin (r + 1), C ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) i j) * X j) =
      X := by
    funext i
    simp [Matrix.one_apply]
  rw [this, aeval_X_left_apply]

theorem part4 (h2 : (2 : k) ≠ 0) (f : MvPolynomial (Fin 3) k)
    (hf : linAct (Matrix.of ![![(1 : k), 0, 0], ![0, -1, 0], ![0, 0, -1]]) f = f) :
    MvPolynomial.eval (![(1 : k), 0, 0]) (MvPolynomial.pderiv 1 f) = 0 ∧
      MvPolynomial.eval (![(1 : k), 0, 0]) (MvPolynomial.pderiv 2 f) = 0 := by
  have hv : (Matrix.of ![![(1 : k), 0, 0], ![0, -1, 0], ![0, 0, -1]]).mulVec ![(1 : k), 0, 0] =
      ![(1 : k), 0, 0] := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have key := fun i => jet_lin (r := 2) (Matrix.of ![![(1 : k), 0, 0], ![0, -1, 0], ![0, 0, -1]]) f
    ![(1 : k), 0, 0] i
  rw [hf, hv] at key
  have k1 := key 1
  have k2 := key 2
  simp [Fin.sum_univ_succ] at k1 k2
  constructor
  · have : (2 : k) * eval ![(1 : k), 0, 0] (pderiv 1 f) = 0 := by linear_combination k1
    exact (mul_eq_zero.mp this).resolve_left h2
  · have : (2 : k) * eval ![(1 : k), 0, 0] (pderiv 2 f) = 0 := by linear_combination k2
    exact (mul_eq_zero.mp this).resolve_left h2

theorem cnt1 (M n : ℕ) : ∑ a ∈ Finset.range M, (if n ≤ a then 1 else 0 : ℕ) = M - n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

theorem ch2_succ (m : ℕ) : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

theorem cnt2 (R n : ℕ) :
    ∑ a ∈ Finset.range R, ∑ b ∈ Finset.range R, (if n ≤ a ∧ a ≤ b then 1 else 0 : ℕ) =
      Nat.choose (R + 1 - n) 2 := by
  induction R with
  | zero => simp; exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ R ih =>
    have e1 : ∀ a, ∑ b ∈ Finset.range (R + 1), (if n ≤ a ∧ a ≤ b then 1 else 0 : ℕ) =
        ∑ b ∈ Finset.range R, (if n ≤ a ∧ a ≤ b then 1 else 0 : ℕ) +
          (if n ≤ a ∧ a ≤ R then 1 else 0) := fun a => Finset.sum_range_succ _ _
    simp only [e1, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun a => ∑ b ∈ Finset.range R, (if n ≤ a ∧ a ≤ b then 1 else 0 : ℕ)),
      ih]
    have e2 : ∑ b ∈ Finset.range R, (if n ≤ R ∧ R ≤ b then 1 else 0 : ℕ) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
    have e3 : ∑ a ∈ Finset.range (R + 1), (if n ≤ a ∧ a ≤ R then 1 else 0 : ℕ) = R + 1 - n := by
      rw [← cnt1 (R + 1) n]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_range] at ha
      congr 1
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by omega⟩
    rw [e2, e3, add_zero]
    by_cases hn : n ≤ R + 1
    · rw [show R + 1 + 1 - n = (R + 1 - n) + 1 by omega, ch2_succ]
    · rw [show R + 1 + 1 - n = 0 by omega, show R + 1 - n = 0 by omega]
      simp

theorem card_S (r n : ℕ) :
    Fintype.card {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} =
      Nat.choose (r + 2 - n) 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have := cnt2 (r + 1) n
  rw [show r + 1 + 1 - n = r + 2 - n by omega] at this
  rw [← this, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fin.sum_univ_eq_sum_range (fun b => (if n ≤ (a : ℕ) ∧ (a : ℕ) ≤ b then 1 else 0 : ℕ))]
  apply Finset.sum_congr rfl
  intro b _
  exact if_congr (by rw [Fin.le_def]) rfl rfl

theorem ch2_add (m n : ℕ) : Nat.choose (m + n) 2 = Nat.choose m 2 + Nat.choose n 2 + m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ch2_succ, ih, ch2_succ]
    ring

theorem two_ch2 (n : ℕ) : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ch2_succ, mul_add, ih]
    ring

theorem arith (r n : ℕ) (h2 : 2 ≤ n) (hnr : n ≤ r) :
    Nat.choose (r + 2 - n) 2 + n * (r + 1) = Nat.choose (r + 2) 2 + Nat.choose n 2 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, r + 2 = m + (n' + 1) := ⟨r + 2 - (n' + 1), by omega⟩
  have hr1 : r + 1 = m + n' := by omega
  rw [hm, show m + (n' + 1) - (n' + 1) = m by omega, ch2_add, hr1]
  have := two_ch2 n'
  nlinarith [this]

theorem key_inj {r : ℕ} (a b a' b' : Fin (r + 1)) (h1 : a ≤ b) (h2 : a' ≤ b')
    (h : (Finsupp.single a 1 + Finsupp.single b 1 : Fin (r + 1) →₀ ℕ) =
      Finsupp.single a' 1 + Finsupp.single b' 1) : a = a' ∧ b = b' := by
  have := congrArg Finsupp.toMultiset h
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul] at this
  rw [Multiset.singleton_add, Multiset.singleton_add, Multiset.cons_eq_cons] at this
  rcases this with ⟨rfl, hb⟩ | ⟨hne, cs, hc1, hc2⟩
  · exact ⟨rfl, Multiset.singleton_inj.mp hb⟩
  · rw [Multiset.singleton_eq_cons_iff] at hc1 hc2
    obtain ⟨rfl, -⟩ := hc1
    obtain ⟨rfl, -⟩ := hc2
    exact absurd (le_antisymm h1 h2) hne

theorem XX_mono (a b : Fin (r + 1)) :
    (X a * X b : MvPolynomial (Fin (r + 1)) k) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul, one_mul]

theorem indep (n : ℕ)
    (c : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} → k)
    (h : (∑ ab, C (c ab) * (X ab.1.1 * X ab.1.2) : MvPolynomial (Fin (r + 1)) k) = 0) :
    ∀ ab, c ab = 0 := by
  classical
  intro ab
  have := congrArg (coeff (Finsupp.single ab.1.1 1 + Finsupp.single ab.1.2 1)) h
  rw [coeff_sum, coeff_zero] at this
  rw [Finset.sum_eq_single ab] at this
  · rwa [coeff_C_mul, XX_mono, coeff_monomial, if_pos rfl, mul_one] at this
  · intro b _ hb
    rw [coeff_C_mul, XX_mono, coeff_monomial, if_neg, mul_zero]
    intro heq
    obtain ⟨h1, h2⟩ := key_inj _ _ _ _ b.2.2 ab.2.2 heq
    exact hb (Subtype.ext (Prod.ext h1 h2))
  · simp

theorem part2a (r n : ℕ) (h2 : 2 ≤ n) (hnr : n ≤ r) :
    ∃ φ : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} →
          MvPolynomial (Fin (r + 1)) k,
        (∀ ab, φ ab ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 2) ∧
        (∀ ab (j : Fin n),
          MvPolynomial.eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k)) (φ ab) = 0 ∧
          ∀ i : Fin (r + 1),
            MvPolynomial.eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k))
              (MvPolynomial.pderiv i (φ ab)) = 0) ∧
        (∀ c : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} → k,
          (∑ ab, MvPolynomial.C (c ab) * φ ab) = 0 → ∀ ab, c ab = 0) ∧
        Fintype.card {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} =
          Nat.choose (r + 2 - n) 2 ∧
        Nat.choose (r + 2 - n) 2 + n * (r + 1) = Nat.choose (r + 2) 2 + Nat.choose n 2 ∧
        0 < Nat.choose n 2 := by
  refine ⟨fun ab => X ab.1.1 * X ab.1.2, fun ab => ?_, fun ab j => ?_, indep n, card_S r n,
    arith r n h2 hnr, Nat.choose_pos h2⟩
  · rw [mem_homogeneousSubmodule]
    exact (isHomogeneous_X k _).mul (isHomogeneous_X k _)
  · have ha : ab.1.1 ≠ (⟨j.1, by omega⟩ : Fin (r + 1)) := by
      intro h; have := congrArg Fin.val h; simp at this; have := ab.2.1; omega
    have hb : ab.1.2 ≠ (⟨j.1, by omega⟩ : Fin (r + 1)) := by
      intro h; have := congrArg Fin.val h; simp at this
      have := ab.2.1; have := ab.2.2; rw [Fin.le_def] at this; omega
    have ea : eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k)) (X ab.1.1) = 0 := by
      rw [eval_X, Pi.single_eq_of_ne ha]
    have eb : eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k)) (X ab.1.2) = 0 := by
      rw [eval_X, Pi.single_eq_of_ne hb]
    refine ⟨by rw [map_mul, ea, zero_mul], fun i => ?_⟩
    rw [pderiv_mul, map_add, map_mul, map_mul, ea, eb, mul_zero, zero_mul, add_zero]

theorem part2b (r n : ℕ) (hn : n < Nat.choose (r + 2) 2) (p : Fin n → Fin (r + 1) → k) :
    ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 4,
      f ≠ 0 ∧
      ∀ j : Fin n,
        MvPolynomial.eval (p j) f = 0 ∧
        ∀ i : Fin (r + 1), MvPolynomial.eval (p j) (MvPolynomial.pderiv i f) = 0 := by
  classical
  let B : Matrix (Fin n) {ab : Fin (r + 1) × Fin (r + 1) // 0 ≤ ab.1.1 ∧ ab.1 ≤ ab.2} k :=
    fun j ab => p j ab.1.1 * p j ab.1.2
  have hker : LinearMap.ker B.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, card_S r 0,
      Fintype.card_fin]
    simpa using hn
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  set Q : MvPolynomial (Fin (r + 1)) k := ∑ ab, C (c ab) * (X ab.1.1 * X ab.1.2) with hQ
  have hQ0 : Q ≠ 0 := by
    intro h
    exact hc0 (funext (indep 0 c h))
  have hQe : ∀ j, eval (p j) Q = 0 := by
    intro j
    have := congrFun (LinearMap.mem_ker.mp hc) j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, B] at this
    rw [hQ, map_sum, ← this]
    apply Finset.sum_congr rfl
    intro ab _
    simp only [map_mul, eval_C, eval_X]
    ring
  have hQh : Q.IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ (fun ab _ =>
      by simpa using ((isHomogeneous_X k ab.1.1).mul (isHomogeneous_X k ab.1.2)).C_mul (c ab))
  refine ⟨Q ^ 2, (mem_homogeneousSubmodule _ _).mpr (by simpa using hQh.pow 2),
    pow_ne_zero _ hQ0, fun j => ⟨by rw [map_pow, hQe, zero_pow two_ne_zero], fun i => ?_⟩⟩
  rw [pderiv_pow, map_mul, map_mul, map_pow, hQe]
  simp

theorem lin_sep (p q : Fin (r + 1) → k) (m : Fin (r + 1)) (hm : p m ≠ 0)
    (h : ∀ c : k, q ≠ c • p) :
    ∃ a : Fin (r + 1) → k, ∑ i, a i * q i = 0 ∧ ∑ i, a i * p i ≠ 0 := by
  classical
  have : ∃ l, q l - (q m / p m) * p l ≠ 0 := by
    by_contra H
    push Not at H
    apply h (q m / p m)
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination H l
  obtain ⟨l, hl⟩ := this
  have hs : ∀ x : Fin (r + 1) → k, ∑ i, ((if i = m then q l else 0) - (if i = l then q m else 0)) * x i
      = q l * x m - q m * x l := by
    intro x
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
  refine ⟨fun i => (if i = m then q l else 0) - (if i = l then q m else 0), ?_, ?_⟩
  · rw [hs]; ring
  · rw [hs]
    intro h0
    apply hl
    field_simp
    linear_combination h0

theorem lin_sum {G : Type*} [Fintype G] (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (f : G → MvPolynomial (Fin (r + 1)) k) :
    linAct M (∑ g, f g) = ∑ g, linAct M (f g) := by
  simp only [lin_eq, map_sum]

set_option maxHeartbeats 1000000 in
theorem part3 {G : Type*} [Group G] [Fintype G]
    (r d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin (r + 1)) k)
    (p : Fin (r + 1) → k) (hp : p ≠ 0)
    (hfree : ∀ g : G, g ≠ 1 → ∀ c : k, (ρ g).1.mulVec p ≠ c • p)
    (hd : 2 * Fintype.card G - 1 ≤ d) (hdk : (d : k) ≠ 0) :
    (∀ v : Fin (r + 1) → k,
        ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
          (∀ g : G, linAct (ρ g).1 f = f) ∧
          ∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = v i) ∧
      (∀ f : MvPolynomial (Fin (r + 1)) k,
        (∀ g : G, linAct (ρ g).1 f = f) →
        (∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0) →
        ∀ g : G, ∀ i : Fin (r + 1),
          MvPolynomial.eval ((ρ g).1.mulVec p) (MvPolynomial.pderiv i f) = 0) := by
  classical
  refine ⟨fun v => ?_, fun f hf h0 g i => ?_⟩
  swap
  · have := jet_lin (ρ g⁻¹).1 f ((ρ g).1.mulVec p) i
    rw [hf g⁻¹] at this
    rw [this]
    apply Finset.sum_eq_zero
    intro j _
    have hx : (ρ g⁻¹).1.mulVec ((ρ g).1.mulVec p) = p := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, Matrix.one_mulVec]
    rw [hx, h0, mul_zero]
  obtain ⟨m, hm⟩ : ∃ m, p m ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (funext h)
  have hsep : ∀ g : G, ∃ a : Fin (r + 1) → k, g ≠ 1 →
      (∑ i, a i * ((ρ g).1.mulVec p) i = 0 ∧ ∑ i, a i * p i ≠ 0) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨0, fun h => absurd hg h⟩
    · obtain ⟨a, ha⟩ := lin_sep p _ m hm (fun c => hfree g hg c)
      exact ⟨a, fun _ => ha⟩
  choose a ha using hsep
  set D := 2 * (Fintype.card G - 1) with hD
  have hcard : 1 ≤ Fintype.card G := Fintype.card_pos
  set e := d - D with he_def
  have he : 1 ≤ e := by omega
  have hde : d = e + D := by omega
  set h : MvPolynomial (Fin (r + 1)) k :=
    ∏ g ∈ Finset.univ.erase 1, (∑ j, C (a g j) * X j) ^ 2 with hh
  have hh_hom : h.IsHomogeneous D := by
    have := IsHomogeneous.prod (Finset.univ.erase (1 : G))
      (fun g => (∑ j, C (a g j) * X j : MvPolynomial (Fin (r + 1)) k) ^ 2) (fun _ => 2)
      (fun g _ => by simpa using (hom_lin (a g)).pow 2)
    rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      smul_eq_mul, mul_comm] at this
  have hP : eval p h ≠ 0 := by
    rw [hh, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro g hg
    rw [map_pow, ev_lin]
    exact pow_ne_zero _ ((ha g (Finset.ne_of_mem_erase hg)).2)
  set s : k := (∑ i, p i * v i) / (d * eval p h) with hs
  set w : Fin (r + 1) → k := fun i => (v i - s * eval p (pderiv i h)) / eval p h with hw_def
  have hE := euler_eval h D hh_hom p
  have hdk' : (d : k) = (e : k) + (D : k) := by rw [hde]; push_cast; ring
  have hw : ∑ i, p i * w i = (e : k) * s := by
    have : ∑ i, p i * w i = (∑ i, p i * v i - s * ∑ i, p i * eval p (pderiv i h)) / eval p h := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hw_def]
      ring
    rw [this, hE, hs]
    rw [hdk'] at hdk ⊢
    field_simp
    ring
  obtain ⟨F, hF_hom, hFp, hFd⟩ := jet p m hm e he s w hw
  have hq_hom : (h * F).IsHomogeneous d := by
    have := hh_hom.mul hF_hom
    rwa [show D + e = d by omega] at this
  have hq_jet : ∀ i, eval p (pderiv i (h * F)) = v i := by
    intro i
    rw [pderiv_mul, map_add, map_mul, map_mul, hFp, hFd i]
    simp only [hw_def]
    field_simp
    ring
  have hvan : ∀ g : G, g ≠ 1 → ∀ j,
      eval ((ρ g).1.mulVec p) (pderiv j (h * F)) = 0 := by
    intro g hg j
    have h0 : eval ((ρ g).1.mulVec p) (∑ j, C (a g j) * X j) = 0 := by
      rw [ev_lin]; exact (ha g hg).1
    rw [hh, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)]
    simp [pderiv_mul, pderiv_pow, h0]
  refine ⟨∑ g, linAct (ρ g).1 (h * F), ?_, fun g' => ?_, fun i => ?_⟩
  · exact Submodule.sum_mem _ (fun g _ => (mem_homogeneousSubmodule _ _).mpr
      (lin_hom _ _ d hq_hom))
  · rw [lin_sum]
    simp only [lin_comp]
    exact Fintype.sum_equiv (Equiv.mulRight g') _ _ (fun g => by
      simp only [Equiv.coe_mulRight, map_mul, Units.val_mul])
  · rw [map_sum, map_sum, Finset.sum_eq_single 1]
    · rw [map_one, Units.val_one, lin_one, hq_jet]
    · intro g _ hg
      rw [jet_lin]
      apply Finset.sum_eq_zero
      intro j _
      rw [hvan g hg j, mul_zero]
    · simp

end Gen

end OMA.X375294

theorem OMA.solution : type_of% @OMA.S_mo_375294.main := by
  refine ⟨fun r d p hd hdk hp => OMA.X375294.part1 r d p hd hdk hp, ⟨fun r n h2 hnr =>
    OMA.X375294.part2a r n h2 hnr, fun r n hn p => OMA.X375294.part2b r n hn p, by decide,
    by decide, by decide⟩, fun r d ρ p hp hfree hd hdk => OMA.X375294.part3 r d ρ p hp hfree hd hdk,
    fun h2 f hf => OMA.X375294.part4 h2 f hf⟩

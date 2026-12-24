import OMAStatements.S_mo_373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

abbrev Vec (p n : ℕ) := Fin n → ZMod p
abbrev Poly (p n : ℕ) := MvPolynomial (Fin n) (ZMod p)

variable {p n : ℕ}

lemma mulX_bound (P : Poly p n) (i : Fin n) (h : P ≠ 0) :
    P.totalDegree + 1 ≤ (P * X i).totalDegree := by
  have hs : P.support.Nonempty := by
    by_contra! h'
    exact h (by rw [P.as_sum, h', sum_empty])
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup P.support hs
    (fun s : Fin n →₀ ℕ => s.sum fun _ e => e)
  have ha : m + Finsupp.single i 1 ∈ (P * X i).support := by
    rw [mem_support_iff, coeff_mul_X]
    exact mem_support_iff.mp hm
  have hb := le_totalDegree ha
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hb
  unfold MvPolynomial.totalDegree
  rw [he]
  exact hb

lemma difference [Nontrivial (ZMod p)] (P : Poly p n) (y : Vec p n) :
    ∃ Q : Poly p n, Q.totalDegree ≤ P.totalDegree - 1 ∧
      ∀ x, eval x Q = eval (x + y) P - eval x P := by
  induction P using MvPolynomial.induction_on'' with
  | C a => exact ⟨0, by simp, by simp⟩
  | monomial_add a b f ha hb ihf ihm =>
    classical
    obtain ⟨Q, hQ, eQ⟩ := ihf
    obtain ⟨T, hT, eT⟩ := ihm
    have ha' : a ∉ f.support := ha
    have hf : f.support ⊆ (monomial a b + f).support := by
      intro m hm
      have hne : a ≠ m := by rintro rfl; contradiction
      simpa [mem_support_iff, coeff_monomial, hne, Ne.symm hne] using hm
    have hm : (monomial a b).support ⊆ (monomial a b + f).support := by
      rw [support_monomial, if_neg hb, singleton_subset_iff, mem_support_iff,
        coeff_add, coeff_monomial, if_pos rfl, not_not.mp (mt mem_support_iff.mpr ha'), add_zero]
      exact hb
    exact ⟨T + Q, (totalDegree_add _ _).trans (max_le
      (hT.trans (Nat.sub_le_sub_right (totalDegree_le_of_support_subset hm) _))
      (hQ.trans (Nat.sub_le_sub_right (totalDegree_le_of_support_subset hf) _))),
      fun x => by simp only [map_add, eQ, eT]; ring⟩
  | mul_X P i ih =>
    by_cases h : P = 0
    · exact ⟨0, by simp, by simp [h]⟩
    obtain ⟨Q, hQ, eQ⟩ := ih
    by_cases hz : P.totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C.mp hz]
      exact ⟨C (coeff 0 P * y i), by rw [totalDegree_C]; omega, fun x => by simp; ring⟩
    refine ⟨Q * (X i + C (y i)) + P * C (y i), ?_, fun x => ?_⟩
    · have hi := totalDegree_add (X i : Poly p n) (C (y i))
      rw [totalDegree_X, totalDegree_C] at hi
      have hb := mulX_bound P i h
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
        ((totalDegree_mul _ _).trans ?_))
      · omega
      · rw [totalDegree_C]; omega
    · simp only [map_add, map_mul, eval_X, eval_C, eQ, Pi.add_apply]
      ring

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n : ℕ} [NeZero p]

noncomputable def mass (f : Vec p n → ZMod p) (c : ZMod p) : ℝ :=
  ∑ x, if f x = c then 1 else 0

lemma mass_card (f : Vec p n → ZMod p) (c : ZMod p) :
    mass f c = ((univ.filter fun x => f x = c).card : ℝ) := by
  exact sum_boole _ _

lemma mass_sum (f : Vec p n → ZMod p) :
    ∑ c, mass f c = (p : ℝ) ^ n := by
  unfold mass
  rw [sum_comm]
  simp [ZMod.card]

lemma mass_le (f : Vec p n → ZMod p) (c : ZMod p) :
    mass f c ≤ (p : ℝ) ^ n := by
  rw [← mass_sum f]
  exact single_le_sum (f := mass f) (fun i _ => by rw [mass_card]; positivity) (mem_univ c)

lemma balanced (hp : p.Prime) (hn : 0 < n) (f : Vec p n → ZMod p)
    (y : Vec p n) (a : ZMod p) (ha : a ≠ 0)
    (hy : ∀ x, f (x + y) - f x = a) (c : ZMod p) :
    mass f c = (p : ℝ) ^ (n - 1) := by
  have step (b : ZMod p) : mass f b = mass f (b + a) := by
    apply Fintype.sum_equiv (Equiv.addRight y)
    intro x
    simp [show f (x + y) = f x + a by rw [← hy x]; ring]
  have iter (k : ℕ) : mass f (c + k * a) = mass f c := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← step, ih]
  have hu : IsUnit a := by
    have hc : a.val.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hz := Nat.eq_zero_of_dvd_of_lt hd a.val_lt
      exact ha (by simpa [hz] using (ZMod.natCast_zmod_val a).symm)
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc
  have eq (b : ZMod p) : mass f b = mass f c := by
    have h := iter ((b - c) * a⁻¹).val
    rwa [ZMod.natCast_zmod_val, mul_assoc, mul_comm a⁻¹, ZMod.mul_inv_of_unit _ hu,
      mul_one, add_sub_cancel] at h
  have ht := mass_sum f
  simp_rw [eq] at ht
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at ht
  apply mul_left_cancel₀ (show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [ht, ← pow_succ', Nat.sub_add_cancel hn]

lemma collision (f : Vec p n → ZMod p) :
    ∑ y, mass (fun x => f (x + y) - f x) 0 = ∑ c, mass f c ^ 2 := by
  calc
    _ = ∑ x, mass f (f x) := by
      unfold mass
      rw [sum_comm]
      refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft x) _ _ ?_
      intro y
      by_cases h : f (x + y) = f x <;> simp [sub_eq_zero, h]
    _ = ∑ c, ∑ x, (if f x = c then (1 : ℝ) else 0) * mass f c := by
      rw [sum_comm]
      simp [ite_mul]
    _ = _ := by simp only [← sum_mul, sq]; rfl

lemma excess (hn : 0 < n) (f : Vec p n → ZMod p) :
    ∑ y, (mass (fun x => f (x + y) - f x) 0 - (p : ℝ) ^ (n - 1)) =
      ∑ c, (mass f c - (p : ℝ) ^ (n - 1)) ^ 2 := by
  have ht : (p : ℝ) * (p : ℝ) ^ (n - 1) = (p : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [sum_sub_distrib, collision, sub_sq, sum_add_distrib, ← sum_mul, ← mul_sum,
    mass_sum, sum_const, card_univ, ZMod.card, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  rw [← ht]
  ring

lemma excess_gt (hn : 0 < n) (P : Poly p n) (δ : ℝ) (hd : 0 < δ)
    (h : ¬IsEquidistributed P δ) :
    (δ * (p : ℝ) ^ (n - 1)) ^ 2 <
      ∑ y, (mass (fun x => eval (x + y) P - eval x P) 0 - (p : ℝ) ^ (n - 1)) := by
  rw [excess hn (fun x => eval x P)]
  unfold IsEquidistributed at h
  push Not at h
  obtain ⟨c, hc⟩ := h
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ c))
  rw [mass_card, ← sq_abs (_ - _)]
  exact pow_lt_pow_left₀ hc (by positivity) (by decide)

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n : ℕ}

lemma compress {ι : Type} (L : ι → Vec p n → ZMod p)
    (hL : ∀ i x y, L i (x + y) = L i x + L i y)
    (K : Finset (Vec p n)) (hK : ∀ x ∈ K, ∀ i, L i x = 0)
    (r : ℕ) (S : Finset (Vec p n)) (sub : K ⊆ S)
    (closed : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (small : S.card < 2 ^ r * K.card) :
    ∃ m ≤ r, ∃ j : Fin m → ι, ∀ x ∈ S, (∀ k, L (j k) x = 0) → ∀ i, L i x = 0 := by
  classical
  induction r generalizing S with
  | zero => simp only [pow_zero, one_mul] at small; exact False.elim (small.not_ge (card_le_card sub))
  | succ r ih =>
    by_cases h : ∀ x ∈ S, ∀ i, L i x = 0
    · exact ⟨0, Nat.zero_le _, Fin.elim0, fun x hx _ => h x hx⟩
    push Not at h
    obtain ⟨y, hy, i, hi⟩ := h
    let T := S.filter fun x => L i x = 0
    have hT : K ⊆ T := fun x hx => mem_filter.mpr ⟨sub hx, hK x hx i⟩
    have ct : ∀ x ∈ T, ∀ z ∈ T, x + z ∈ T := by
      intro x hx z hz
      obtain ⟨hx, ex⟩ := mem_filter.mp hx
      obtain ⟨hz, ez⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨closed x hx z hz, by rw [hL, ex, ez, zero_add]⟩
    have ht : T.card ≤ (S \ T).card := by
      apply card_le_card_of_injOn (fun x => x + y) _ (fun _ _ _ _ he => add_right_cancel he)
      intro x hx
      obtain ⟨hx, ex⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨closed x hx y hy, ?_⟩
      intro hb
      exact hi (by simpa only [hL, ex, zero_add] using (mem_filter.mp hb).2)
    rw [card_sdiff_of_subset (filter_subset _ _)] at ht
    change T.card ≤ S.card - T.card at ht
    have ht' : T.card ≤ S.card := card_le_card (filter_subset _ _)
    rw [pow_succ', mul_assoc] at small
    obtain ⟨m, hm, j, hj⟩ := ih T hT ct (by omega)
    refine ⟨m + 1, Nat.succ_le_succ hm, Fin.cons i j, fun x hx he => hj x ?_ ?_⟩
    · exact mem_filter.mpr ⟨hx, by simpa only [Fin.cons_zero] using he 0⟩
    · intro k
      simpa only [Fin.cons_succ] using he k.succ

lemma rank_of_separates {d r m : ℕ} {P : Poly p n} (hm : m ≤ r)
    (Q : Fin m → Poly p n) (hQ : ∀ i, (Q i).totalDegree < d)
    (sep : ∀ x y : Vec p n, (∀ i, eval x (Q i) = eval y (Q i)) → eval x P = eval y P) :
    HasRankAtMost P d r := by
  classical
  let A := fun x : Vec p n => fun i => eval x (Q i)
  have h (v : Fin m → ZMod p) : ∃ b : ZMod p, ∀ x, A x = v → eval x P = b := by
    by_cases hv : ∃ x, A x = v
    · obtain ⟨y, rfl⟩ := hv
      exact ⟨eval y P, fun x hx => sep x y (congrFun hx)⟩
    exact ⟨0, fun x hx => False.elim (hv ⟨x, hx⟩)⟩
  choose B hB using h
  exact ⟨m, hm, Q, B, hQ, fun x => hB (A x) x rfl⟩

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n : ℕ}

def Affine (f : Vec p n → ZMod p) : Prop :=
  ∀ x y, f (x + y) - f x = f y - f 0

lemma affine_eval [Nontrivial (ZMod p)] (Q : Poly p n) (hq : Q.totalDegree ≤ 1) :
    Affine (fun x => eval x Q) := by
  intro x y
  obtain ⟨T, ht, et⟩ := difference Q y
  have hz := totalDegree_eq_zero_iff_eq_C.mp (show T.totalDegree = 0 by omega)
  have he := et 0
  rw [zero_add] at he
  rw [← et, ← he, hz, eval_C, eval_C]

lemma radical [Nontrivial (ZMod p)] (P : Poly p n) (hP : P.totalDegree ≤ 2) (y : Vec p n) :
    Affine (fun x => eval (x + y) P - eval x P) := by
  obtain ⟨T, ht, et⟩ := difference P y
  have h := affine_eval T (by omega)
  unfold Affine at *
  simp_rw [et] at h
  exact h

variable [NeZero p]

lemma const_shift (hp : p.Prime) (hn : 0 < n) {P : Poly p n} {δ : ℝ} (hd : 0 < δ)
    (h : ¬IsEquidistributed P δ) (y : Vec p n) (a : ZMod p)
    (he : ∀ x, eval (x + y) P - eval x P = a) (x : Vec p n) :
    eval (x + y) P = eval x P := by
  by_cases ha : a = 0
  · exact sub_eq_zero.mp ((he x).trans ha)
  apply False.elim
  apply h
  intro c
  rw [← mass_card (fun z => eval z P), balanced hp hn _ y a ha he, sub_self, abs_zero]
  positivity

lemma period_count (hp : p.Prime) (hn : 0 < n) (P : Poly p n) (hP : P.totalDegree ≤ 2)
    {δ : ℝ} (hd : 0 < δ) (h : ¬IsEquidistributed P δ)
    (K : Finset (Vec p n)) (hk : ∀ y, y ∈ K ↔ ∀ x, eval (x + y) P = eval x P) :
    (δ * (p : ℝ) ^ (n - 1)) ^ 2 < K.card * (p : ℝ) ^ n := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  apply (excess_gt hn P δ hd h).trans_le
  calc
    _ ≤ ∑ y, if y ∈ K then (p : ℝ) ^ n else 0 := by
      apply sum_le_sum
      intro y _
      let g := fun x : Vec p n => eval (x + y) P - eval x P
      by_cases hy : y ∈ K
      · rw [if_pos hy]
        exact (sub_le_self _ (by positivity)).trans (mass_le g 0)
      rw [if_neg hy]
      have hex : ∃ z, g z ≠ g 0 := by
        by_contra! he
        exact hy ((hk y).mpr (const_shift hp hn hd h y (g 0) he))
      obtain ⟨z, hz⟩ := hex
      have hb := balanced hp hn g z (g z - g 0) (sub_ne_zero.mpr hz)
        (fun x => radical P hP y x z) 0
      exact sub_nonpos.mpr hb.le
    _ = _ := by rw [← sum_filter]; simp

lemma small_rank (hp : p.Prime) (hn : 0 < n) (P : Poly p n) (d : ℕ)
    (hP : P.totalDegree = d) (hd : 0 < d) (hd' : d ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (h : ¬IsEquidistributed P δ) (r : ℕ)
    (hr : (p : ℝ) ^ 2 ≤ 2 ^ r * δ ^ 2) : HasRankAtMost P d r := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let f := fun x : Vec p n => eval x P
  let g := fun y x : Vec p n => f (x + y) - f x
  let L := fun y x => g y x - g y 0
  have ha (y x z : Vec p n) : g y (x + z) - g y x = g y z - g y 0 :=
    radical P (hP.le.trans hd') y x z
  have hl (y x z : Vec p n) : L y (x + z) = L y x + L y z := by
    unfold L
    rw [sub_eq_iff_eq_add.mp (ha y x z)]
    ring
  let K := univ.filter fun y => ∀ x, f (x + y) = f x
  have hk (y) : y ∈ K ↔ ∀ x, f (x + y) = f x := by simp [K]
  have hK : ∀ x ∈ K, ∀ i, L i x = 0 := by
    intro x hx i
    have hx' := (hk x).mp hx
    simp only [L, g, add_comm x i, hx' i, zero_add, show f x = f 0 by simpa using hx' 0]
    ring
  have hs : (univ : Finset (Vec p n)).card < 2 ^ r * K.card := by
    have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have ht := period_count hp hn P (hP.le.trans hd') hδ h K hk
    have he : (p : ℝ) * p ^ (n - 1) = (p : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hs' : (p : ℝ) ^ n * p ^ n < 2 ^ r * K.card * (p : ℝ) ^ n := calc
      _ = (p : ℝ) ^ 2 * (p ^ (n - 1)) ^ 2 := by rw [← mul_pow _ _ 2, he, sq]
      _ ≤ 2 ^ r * δ ^ 2 * ((p : ℝ) ^ (n - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ < _ := by rw [mul_assoc, ← mul_pow, mul_assoc]; exact mul_lt_mul_of_pos_left ht (by positivity)
    have hh := lt_of_mul_lt_mul_right hs' (by positivity)
    simp only [card_univ, Vec, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast hh
  obtain ⟨m, hm, j, hj⟩ := compress L hl K hK r univ (subset_univ _) (by simp) hs
  choose Q hQ eQ using fun i => difference P (j i)
  refine rank_of_separates hm Q (fun i => by have := hQ i; omega) ?_
  intro x y he
  have hh : ∀ i, L i (x - y) = 0 := by
    apply hj _ (mem_univ _)
    intro k
    have eq : g (j k) x = g (j k) y := by unfold g f; rw [← eQ, ← eQ, he]
    have hh := ha (j k) y (x - y)
    rw [add_sub_cancel, eq, sub_self] at hh
    exact hh.symm
  have ec : ∀ z, f (z + (x - y)) - f z = f (x - y) - f 0 := by
    intro z
    have hz : f (x - y + z) - f (x - y) = f (0 + z) - f 0 := sub_eq_zero.mp (hh z)
    rw [zero_add, add_comm _ z] at hz
    rw [sub_eq_iff_eq_add.mp hz]
    ring
  simpa only [add_sub_cancel] using const_shift hp hn hδ h (x - y) _ ec y

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

noncomputable def budget (p : ℕ) (δ : ℝ) :=
  ⌈(2 * (Real.log p + Real.log (max 1 δ⁻¹))) / Real.log 2⌉₊

lemma budget_spec {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) :
    (p : ℝ) ^ 2 ≤ 2 ^ budget p δ * δ ^ 2 := by
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi := Real.log_le_log (inv_pos.mpr hδ) (le_max_right 1 δ⁻¹)
  rw [Real.log_inv] at hi
  have hh : 2 * (Real.log p + Real.log (max 1 δ⁻¹)) ≤ budget p δ * Real.log 2 :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num
  linarith

lemma budget_growth {p : ℕ} (hp : p.Prime) :
    ∃ (C : ℝ) (e : ℕ), 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      (budget p δ : ℝ) ≤ C * (1 + Real.log (max 1 δ⁻¹)) ^ e := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  refine ⟨2 * (Real.log p + 1) / Real.log 2 + 1, 1, by positivity, ?_⟩
  intro δ _
  have ht := Real.log_nonneg (le_max_left 1 δ⁻¹)
  unfold budget
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  rw [pow_one, add_mul, one_mul, div_mul_eq_mul_div]
  apply add_le_add _ (le_add_of_nonneg_right ht)
  apply div_le_div_of_nonneg_right _ hl.le
  nlinarith [mul_nonneg pp.le ht]

def Target (p d : ℕ) [NeZero p] : Prop :=
  ∃ R : ℝ → ℕ,
    (∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
      ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree = d →
        ¬HasRankAtMost P d (R δ) → IsEquidistributed P δ) ∧
    (d < p → ∃ (C : ℝ) (e : ℕ), 0 < C ∧
      ∀ δ : ℝ, 0 < δ →
        (R δ : ℝ) ≤ C * (1 + Real.log (max 1 δ⁻¹)) ^ e)

theorem degree_le_two (p d : ℕ) (hp : p.Prime) (hd : 0 < d) (h2 : d ≤ 2) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    Target p d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨budget p, ?_, fun _ => budget_growth hp⟩
  intro δ hδ n hn P hP hr
  by_contra h
  exact hr (small_rank hp hn P d hP hd h2 hδ h _ (budget_spec hp hδ))

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

lemma sample {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (W : Y → X → ℝ)
    (M : ℝ) (hz : ∀ x, ∑ y, W y x = 0) (hb : ∀ y x, (W y x) ^ 2 ≤ M ^ 2)
    (m : ℕ) : ∃ j : Fin m → Y, ∑ x, (∑ i, W (j i) x) ^ 2 ≤ m * Fintype.card X * M ^ 2 := by
  induction m with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ih
    let S := fun x => ∑ i, W (j i) x
    have h : ∑ y, ∑ x, W y x * S x ≤ ∑ _ : Y, (0 : ℝ) := by
      rw [sum_comm]
      simp only [← sum_mul, hz, zero_mul, sum_const_zero, le_refl]
    obtain ⟨y, _, hy⟩ := exists_le_of_sum_le univ_nonempty h
    refine ⟨Fin.cons y j, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq,
      sum_add_distrib, Nat.cast_succ]
    have he : ∑ x, 2 * W y x * S x ≤ 0 := by
      simp only [mul_assoc, ← mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy
    have hw := sum_le_card_nsmul univ (W y · ^ 2) (M ^ 2) (fun x _ => hb y x)
    rw [card_univ, nsmul_eq_mul] at hw
    unfold S at he
    linarith

variable {p n : ℕ} [NeZero p]

noncomputable def residual (f : Vec p n → ZMod p) (y : Vec p n)
    (z : Vec p n × ZMod p) : ℝ :=
  (if f (z.1 + y) - f z.1 = z.2 then (p : ℝ) ^ n else 0) - mass f (z.2 + f z.1)

lemma residual_zero (f : Vec p n → ZMod p) (z : Vec p n × ZMod p) :
    ∑ y, residual f y z = 0 := by
  unfold residual
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp only [Vec, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  apply sub_eq_zero.mpr
  unfold mass
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft z.1)
  intro y
  by_cases h : f (z.1 + y) = z.2 + f z.1 <;> simp [sub_eq_iff_eq_add, h]

lemma sample_shifts (f : Vec p n → ZMod p) (m : ℕ) :
    ∃ j : Fin m → Vec p n,
      ∑ x, ∑ c, (∑ i, residual f (j i) (x,c)) ^ 2 ≤
        m * ((p : ℝ) ^ n * p) * ((p : ℝ) ^ n) ^ 2 := by
  have hb (y : Vec p n) (z : Vec p n × ZMod p) :
      (residual f y z) ^ 2 ≤ ((p : ℝ) ^ n) ^ 2 := by
    have ht := mass_le f (z.2 + f z.1)
    have hm : 0 ≤ mass f (z.2 + f z.1) := by rw [mass_card]; positivity
    unfold residual
    split <;> apply sq_le_sq' <;> linarith
  obtain ⟨j, hj⟩ := sample _ _ (residual_zero f) hb m
  use j
  rw [Fintype.sum_prod_type, Fintype.card_prod] at hj
  simpa only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_pow]
    using hj

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n : ℕ} [NeZero p]

lemma nearly_uniform (hp : p.Prime) (hn : 0 < n) (f : Vec p n → ZMod p)
    (a : ZMod p) (ha : a ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (step : ∀ b, |mass f b - mass f (b + a)| ≤ t) (c : ZMod p) :
    |mass f c - (p : ℝ) ^ (n - 1)| ≤ p * t := by
  have iter (k : ℕ) : |mass f c - mass f (c + k * a)| ≤ k * t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add ih (step _))
  have hu : IsUnit a := by
    have hc : a.val.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hz := Nat.eq_zero_of_dvd_of_lt hd a.val_lt
      exact ha (by simpa [hz] using (ZMod.natCast_zmod_val a).symm)
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc
  have bound (b : ZMod p) : |mass f c - mass f b| ≤ p * t := by
    have h := (iter ((b - c) * a⁻¹).val).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((b - c) * a⁻¹).val_lt.le) ht)
    rwa [ZMod.natCast_zmod_val, mul_assoc, mul_comm a⁻¹, ZMod.mul_inv_of_unit _ hu,
      mul_one, add_sub_cancel] at h
  have hh := (abs_sum_le_sum_abs (fun b => mass f c - mass f b) univ).trans
    (sum_le_card_nsmul _ _ _ (fun b _ => bound b))
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have he : (p : ℝ) * p ^ (n - 1) = (p : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [sum_sub_distrib, mass_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    nsmul_eq_mul, ← he, ← mul_sub, abs_mul, abs_of_pos pp] at hh
  exact le_of_mul_le_mul_left hh pp

lemma distinguish (hp : p.Prime) (hn : 0 < n) (P : Poly p n) {δ : ℝ} (hδ : 0 < δ)
    (h : ¬IsEquidistributed P δ) {m : ℕ} (hm : 0 < m) (j : Fin m → Vec p n)
    (x y : Vec p n)
    (he : ∀ i, eval (x + j i) P - eval x P = eval (y + j i) P - eval y P)
    (hx : ∀ c, |∑ i, residual (fun z => eval z P) (j i) (x,c)| ≤
      m * (δ * (p : ℝ) ^ (n - 1) / p) / 2)
    (hy : ∀ c, |∑ i, residual (fun z => eval z P) (j i) (y,c)| ≤
      m * (δ * (p : ℝ) ^ (n - 1) / p) / 2) : eval x P = eval y P := by
  by_contra hne
  let f := fun z => eval z P
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let t := δ * (p : ℝ) ^ (n - 1) / p
  have step (b : ZMod p) : |mass f b - mass f (b + (f x - f y))| ≤ t := by
    let c := b - f y
    have hx' := hx c
    have hy' := hy c
    change |∑ i, residual f (j i) (x,c)| ≤ ↑m * t / 2 at hx'
    change |∑ i, residual f (j i) (y,c)| ≤ ↑m * t / 2 at hy'
    have hc : c + f x = b + (f x - f y) := by unfold c; ring
    have hc' : c + f y = b := sub_add_cancel _ _
    have he' (i) : f (x + j i) - f x = f (y + j i) - f y := he i
    simp only [residual, he', hc, hc', sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, abs_le] at hx' hy'
    have mm : (0 : ℝ) < m := by positivity
    apply le_of_mul_le_mul_left _ mm
    rw [← abs_of_pos mm, ← abs_mul, abs_of_pos mm, mul_sub, abs_le]
    constructor <;> linarith
  apply h
  intro c
  rw [← mass_card f]
  apply (nearly_uniform hp hn f _ (sub_ne_zero.mpr hne) t (by unfold t; positivity) step c).trans
  unfold t
  rw [mul_div_cancel₀ _ pp.ne']

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

lemma tail_bound {X I : Type} [Fintype X] [Fintype I] (f : X → I → ℝ)
    (s : Finset X) (t : ℝ) (ht : 0 ≤ t) (hs : ∀ x ∈ s, ∃ i, t < |f x i|) :
    s.card * t ^ 2 ≤ ∑ x, ∑ i, f x i ^ 2 := by
  calc
    _ = ∑ _ ∈ s, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ s, ∑ i, f x i ^ 2 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨i, hi⟩ := hs x hx
      apply le_trans _ (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i))
      rw [sq_le_sq, abs_of_nonneg ht]
      exact hi.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)

noncomputable def sampleSize (p : ℕ) (δ ε : ℝ) :=
  ⌈4 * (p : ℝ) ^ 5 / (δ ^ 2 * ε)⌉₊

variable {p n : ℕ}

lemma sample_bound (hp : p.Prime) (hn : 0 < n) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε)
    (b : ℝ) (hb : b * (sampleSize p δ ε * (δ * (p : ℝ) ^ (n - 1) / p) / 2) ^ 2 ≤
      sampleSize p δ ε * ((p : ℝ) ^ n * p) * ((p : ℝ) ^ n) ^ 2) :
    b ≤ ε * (p : ℝ) ^ n := by
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let m := (sampleSize p δ ε : ℝ)
  have hm : 0 < m := by
    have ht : 0 < sampleSize p δ ε := Nat.ceil_pos.mpr (by positivity)
    exact Nat.cast_pos.mpr ht
  have hl : 4 * (p : ℝ) ^ 5 ≤ m * (δ ^ 2 * ε) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  apply le_of_mul_le_mul_right _ (show 0 < (m * (δ * (p : ℝ) ^ (n - 1) / p) / 2) ^ 2 by positivity)
  apply hb.trans
  have hi : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  change m * _ * _ ≤ _
  rw [hi]
  calc
    _ = 4 * (p : ℝ) ^ 5 * (m * ((p : ℝ) ^ (n - 1)) ^ 3 / (4 * p)) := by
      field_simp
    _ ≤ m * (δ ^ 2 * ε) * (m * ((p : ℝ) ^ (n - 1)) ^ 3 / (4 * p)) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by field_simp; ring

theorem approximate [NeZero p] (hp : p.Prime) (hn : 0 < n) (P : Poly p n) (hP : 0 < P.totalDegree)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (h : ¬IsEquidistributed P δ) :
    ∃ (Q : Fin (sampleSize p δ ε) → Poly p n)
      (B : (Fin (sampleSize p δ ε) → ZMod p) → ZMod p),
      (∀ i, (Q i).totalDegree < P.totalDegree) ∧
      ((univ.filter fun x : Vec p n => eval x P ≠ B (fun i => eval x (Q i))).card : ℝ)
        ≤ ε * (p : ℝ) ^ n := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let m := sampleSize p δ ε
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  let f := fun x => eval x P
  obtain ⟨j, hj⟩ := sample_shifts f m
  choose Q hQ eQ using fun i => difference P (j i)
  let A := fun x : Vec p n => fun i => eval x (Q i)
  let t := m * (δ * (p : ℝ) ^ (n - 1) / p) / 2
  let R := fun x c => ∑ i, residual f (j i) (x,c)
  let good := fun x => ∀ c, |R x c| ≤ t
  have sep (x y : Vec p n) (hx : good x) (hy : good y) (hxy : A x = A y) : f x = f y := by
    refine distinguish hp hn P hd h hm j x y ?_ hx hy
    intro i
    rw [← eQ, ← eQ]
    exact congrFun hxy i
  have dec (v : Fin m → ZMod p) : ∃ b, ∀ x, good x → A x = v → f x = b := by
    by_cases hv : ∃ x, good x ∧ A x = v
    · obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨f y, fun x hx hxy => sep x y hx hy hxy⟩
    exact ⟨0, fun x hx hxy => False.elim (hv ⟨x, hx, hxy⟩)⟩
  choose B hB using dec
  refine ⟨Q, B, fun i => by have := hQ i; omega, ?_⟩
  apply sample_bound hp hn hd he
  refine le_trans (tail_bound R _ t (by unfold t; positivity) ?_) hj
  intro x hx
  have ng : ¬good x := fun hg => (mem_filter.mp hx).2 (hB (A x) x hg rfl)
  unfold good at ng
  push Not at ng
  exact ng

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n : ℕ}

def diff (f : Vec p n → ZMod p) (y x : Vec p n) := f (x + y) - f x

variable [NeZero p]

noncomputable def avg (u : Vec p n → ℝ) := (∑ y, u y) / (p : ℝ) ^ n

lemma avg_mono {u v : Vec p n → ℝ} (h : ∀ x, u x ≤ v x) : avg u ≤ avg v :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

lemma avg_square (u : Vec p n → ℝ) : avg u ^ 2 ≤ avg (fun x => u x ^ 2) := by
  have pp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) u
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, Vec,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] at h
  unfold avg
  rw [div_pow, sq ((p : ℝ) ^ n), div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ (p : ℝ) ^ n by positivity) using 1
  ring

lemma avg_power (u : Vec p n → ℝ) (hu : ∀ x, 0 ≤ u x) (k : ℕ) :
    avg u ^ (2 ^ k) ≤ avg (fun x => u x ^ (2 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ (2 : ℕ) k, pow_mul]
    have h : 0 ≤ avg u := div_nonneg (sum_nonneg fun x _ => hu x) (by positivity)
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (avg_square _)

noncomputable def energy (f : Vec p n → ZMod p) :=
  (∑ c, (mass f c - (p : ℝ) ^ (n - 1)) ^ 2) / ((p : ℝ) ^ n) ^ 2

lemma energy_pos (f : Vec p n → ZMod p) : 0 ≤ energy f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma energy_le_one (hn : 0 < n) (f : Vec p n → ZMod p) : energy f ≤ 1 := by
  have pp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold energy
  rw [← excess hn f, div_le_iff₀ (by positivity), one_mul]
  have h (y) : mass (diff f y) 0 - (p : ℝ) ^ (n - 1) ≤ (p : ℝ) ^ n :=
    (sub_le_self _ (by positivity)).trans (mass_le _ _)
  apply le_trans (sum_le_card_nsmul _ _ _ (fun y _ => h y))
  simp [nsmul_eq_mul, ZMod.card, sq]

lemma energy_step (hn : 0 < n) (f : Vec p n → ZMod p) :
    energy f ^ 2 ≤ avg (fun y => energy (diff f y)) := by
  let u := fun y => (mass (diff f y) 0 - (p : ℝ) ^ (n - 1)) / (p : ℝ) ^ n
  have he : energy f = avg u := by
    unfold energy avg u diff
    rw [← excess hn f, sq, div_mul_eq_div_div]
    simp only [div_eq_mul_inv, ← sum_mul]
  rw [he]
  refine (avg_square u).trans (avg_mono fun y => ?_)
  unfold u energy
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact single_le_sum (f := fun c => (mass (diff f y) c - (p : ℝ) ^ (n - 1)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (0 : ZMod p))

lemma energy_large (hn : 0 < n) (P : Poly p n) {δ : ℝ} (hd : 0 < δ)
    (h : ¬IsEquidistributed P δ) : (δ / p) ^ 2 < energy (fun x => eval x P) := by
  have pp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have ht := excess_gt hn P δ hd h
  rw [excess hn (fun x => eval x P)] at ht
  unfold energy
  rw [lt_div_iff₀ (by positivity), ← mul_pow]
  have hi : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hi, ← mul_assoc, div_mul_cancel₀ _ pp.ne']
  exact ht

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n : ℕ} [NeZero p]

open scoped Classical in
noncomputable def flatProb : ℕ → (Vec p n → ZMod p) → ℝ
  | 0, f => if ∀ x, f x = f 0 then 1 else 0
  | k + 1, f => avg fun y => flatProb k (diff f y)

lemma energy_affine (hp : p.Prime) (hn : 0 < n) (f : Vec p n → ZMod p)
    (ha : Affine f) : energy f ≤ flatProb 0 f := by
  rw [flatProb]
  split
  · exact energy_le_one hn f
  · rename_i h
    push Not at h
    obtain ⟨y, hy⟩ := h
    have hb := balanced hp hn f y (f y - f 0) (sub_ne_zero.mpr hy) (fun x => ha x y)
    simp [energy, hb]

lemma iterated_energy (hp : p.Prime) (hn : 0 < n) (k : ℕ) (P : Poly p n)
    (hP : P.totalDegree ≤ k + 1) :
    energy (fun x => eval x P) ^ (2 ^ k) ≤ flatProb k (fun x => eval x P) := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  induction k generalizing P with
  | zero =>
    rw [pow_zero, pow_one]
    exact energy_affine hp hn _ (affine_eval P hP)
  | succ k ih =>
    let f := fun x => eval x P
    rw [pow_succ', pow_mul, flatProb]
    refine (pow_le_pow_left₀ (sq_nonneg _) (energy_step hn f) (2 ^ k)).trans ?_
    refine (avg_power _ (fun y => energy_pos (diff f y)) k).trans (avg_mono fun y => ?_)
    obtain ⟨Q, hq, eq⟩ := difference P y
    have he : diff f y = fun x => eval x Q := funext (fun x => (eq x).symm)
    change energy (diff f y) ^ (2 ^ k) ≤ flatProb k (diff f y)
    rw [he]
    exact ih Q (by omega)

theorem many_flat (hp : p.Prime) (hn : 0 < n) (k : ℕ) (P : Poly p n)
    (hP : P.totalDegree ≤ k + 1) {δ : ℝ} (hd : 0 < δ) (h : ¬IsEquidistributed P δ) :
    (δ / p) ^ (2 ^ (k + 1)) < flatProb k (fun x => eval x P) := by
  rw [pow_succ', pow_mul]
  exact (pow_lt_pow_left₀ (energy_large hn P hd h) (sq_nonneg _) (by positivity)).trans_le
    (iterated_energy hp hn k P hP)

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n : ℕ}

def diagonal : ℕ → (Vec p n → ZMod p) → Vec p n → Vec p n → ZMod p
  | 0, f, _, z => f z
  | k + 1, f, x, z => diagonal k f x (z + x) - diagonal k f x z

lemma diagonal_add (k : ℕ) (f g : Vec p n → ZMod p) (x z : Vec p n) :
    diagonal k (fun t => f t + g t) x z = diagonal k f x z + diagonal k g x z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp only [diagonal, ih]; ring

lemma diagonal_diff (k : ℕ) (f : Vec p n → ZMod p) (x z : Vec p n) :
    diagonal (k + 1) f x z = diagonal k (diff f x) x z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [diagonal, ih, ih]
    rfl

lemma diagonal_mul (k : ℕ) (f : Vec p n → ZMod p) (i : Fin n) (x z : Vec p n) :
    diagonal (k + 1) (fun t => f t * t i) x z =
      diagonal (k + 1) f x z * z i + ((k : ZMod p) + 1) * x i * diagonal k f x (z + x) := by
  induction k generalizing z with
  | zero => simp only [diagonal, Pi.add_apply, Nat.cast_zero]; ring
  | succ k ih =>
    rw [diagonal, ih, ih]
    simp only [diagonal, Nat.cast_succ, Pi.add_apply]
    ring

variable [Nontrivial (ZMod p)]

lemma diagonal_const (k : ℕ) (P : Poly p n) (hk : P.totalDegree ≤ k) (x y z : Vec p n) :
    diagonal k (fun t => eval t P) x y = diagonal k (fun t => eval t P) x z := by
  induction k generalizing P with
  | zero => rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hk)]; simp [diagonal]
  | succ k ih =>
    obtain ⟨Q, hq, eq⟩ := difference P x
    have he : diff (fun t => eval t P) x = fun t => eval t Q := funext fun t => (eq t).symm
    rw [diagonal_diff, diagonal_diff, he]
    exact ih Q (by omega)

lemma polarization (k : ℕ) (P : Poly p n) (hk : P.totalDegree ≤ k) :
    ∃ Q : Poly p n, (Q = 0 ∨ Q.totalDegree < k) ∧
      ∀ x : Vec p n, (k.factorial : ZMod p) * eval x P =
        diagonal k (fun t => eval t P) x 0 + eval x Q := by
  induction P using MvPolynomial.induction_on'' generalizing k with
  | C a =>
    cases k with
    | zero => exact ⟨0, Or.inl rfl, by simp [diagonal]⟩
    | succ k =>
      refine ⟨C (((k + 1).factorial : ZMod p) * a), Or.inr (by rw [totalDegree_C]; omega), ?_⟩
      intro x
      rw [diagonal, diagonal_const k (C a) (by simp) x _ 0, sub_self, zero_add, eval_C, eval_C]
  | monomial_add a b f ha hb ihf ihm =>
    classical
    have ha' : a ∉ f.support := ha
    have hf : f.support ⊆ (monomial a b + f).support := by
      intro m hm
      have hne : a ≠ m := by rintro rfl; contradiction
      simpa [mem_support_iff, coeff_monomial, hne, Ne.symm hne] using hm
    have hm : (monomial a b).support ⊆ (monomial a b + f).support := by
      rw [support_monomial, if_neg hb, singleton_subset_iff, mem_support_iff,
        coeff_add, coeff_monomial, if_pos rfl, not_not.mp (mt mem_support_iff.mpr ha'), add_zero]
      exact hb
    obtain ⟨Q, hQ, eQ⟩ := ihf k ((totalDegree_le_of_support_subset hf).trans hk)
    obtain ⟨T, hT, eT⟩ := ihm k ((totalDegree_le_of_support_subset hm).trans hk)
    refine ⟨T + Q, ?_, fun x => ?_⟩
    · rcases hQ with rfl | hQ
      · simpa using hT
      rcases hT with rfl | hT
      · simpa using Or.inr (a := Q = 0) hQ
      exact Or.inr (lt_of_le_of_lt (totalDegree_add _ _) (max_lt hT hQ))
    · simp only [map_add, mul_add, eQ, eT, diagonal_add]
      ring
  | mul_X P i ih =>
    by_cases h : P = 0
    · subst P
      refine ⟨0, Or.inl rfl, fun x => ?_⟩
      simp only [zero_mul, map_zero, mul_zero, add_zero]
      cases k with
      | zero => rfl
      | succ k =>
        have ht := diagonal_const k (0 : Poly p n) (by simp) x (0 + x) 0
        simp only [map_zero] at ht
        rw [diagonal, ht, sub_self]
    have hb := mulX_bound P i h
    cases k with
    | zero => omega
    | succ k =>
      have hle : P.totalDegree ≤ k := by omega
      obtain ⟨Q, hQ, eQ⟩ := ih k hle
      refine ⟨C ((k : ZMod p) + 1) * (Q * X i), Or.inr ?_, fun x => ?_⟩
      · rcases hQ with rfl | hQ
        · simp
        refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
        rw [totalDegree_C, zero_add]
        exact lt_of_le_of_lt (totalDegree_mul _ _) (by rw [totalDegree_X]; omega)
      · simp only [map_mul, eval_X, eval_C, diagonal_mul, Pi.zero_apply, mul_zero, zero_add,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        rw [diagonal_const k P hle x _ 0, mul_assoc, ← mul_assoc _ (eval x P), eQ]
        ring

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n d : ℕ}

def SplitTop (P : Poly p n) (d r : ℕ) : Prop :=
  ∃ m ≤ r, ∃ A B : Fin m → Poly p n,
    (∀ i, (A i).totalDegree < d) ∧ (∀ i, (B i).totalDegree < d) ∧
    ∀ x : Vec p n, diagonal d (fun z => eval z P) x 0 =
      ∑ i, eval x (A i) * eval x (B i)

lemma factorial_unit (hp : p.Prime) (h : d < p) : IsUnit (d.factorial : ZMod p) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply IsUnit.mul _ (ih (by omega))
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) h

lemma rank_of_split (hp : p.Prime) (hd : 0 < d) (hlt : d < p)
    (P : Poly p n) (hP : P.totalDegree ≤ d) {r : ℕ} (h : SplitTop P d r) :
    HasRankAtMost P d (2 * r + 1) := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨m, hm, A, B, ha, hb, he⟩ := h
  obtain ⟨Q, hq, eq⟩ := polarization d P hP
  have hq' : Q.totalDegree < d := hq.elim (fun e => by rw [e, totalDegree_zero]; exact hd) id
  let T : Fin (m + m + 1) → Poly p n := Fin.cons Q (Fin.append A B)
  apply rank_of_separates (show m + m + 1 ≤ 2 * r + 1 by omega) T
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [T, Fin.cons_zero] using hq'
    refine Fin.addCases (m := m) (n := m) (fun k => ?_) (fun k => ?_) j
    · simpa only [T, Fin.cons_succ, Fin.append_left] using ha k
    · simpa only [T, Fin.cons_succ, Fin.append_right] using hb k
  intro x y hxy
  have h0 : eval x Q = eval y Q := by simpa only [T, Fin.cons_zero] using hxy 0
  have hl (i : Fin m) : eval x (A i) = eval y (A i) := by
    simpa only [T, Fin.cons_succ, Fin.append_left] using hxy (Fin.castAdd m i).succ
  have hr (i : Fin m) : eval x (B i) = eval y (B i) := by
    simpa only [T, Fin.cons_succ, Fin.append_right] using hxy (Fin.natAdd m i).succ
  apply (factorial_unit hp hlt).mul_left_cancel
  rw [eq, eq, he, he, h0]
  simp only [hl, hr]

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p d k : ℕ} [NeZero p]

def ExactUpgrade (p d : ℕ) [NeZero p] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ r : ℕ, ∀ n : ℕ, 0 < n → ∀ P : Poly p n,
    P.totalDegree = d → ∀ (Q : Fin m → Poly p n) (B : (Fin m → ZMod p) → ZMod p),
    (∀ i, (Q i).totalDegree < d) →
    ((univ.filter fun x : Vec p n => eval x P ≠ B (fun i => eval x (Q i))).card : ℝ)
      ≤ ε * (p : ℝ) ^ n → HasRankAtMost P d r

def PolynomialSplit (p k : ℕ) [NeZero p] : Prop :=
  ∃ A e : ℕ, ∀ r n : ℕ, 0 < n → ∀ P : Poly p n, P.totalDegree = k + 1 →
    1 / (2 : ℝ) ^ r ≤ flatProb k (fun x => eval x P) →
    SplitTop P (k + 1) (A * (1 + r) ^ e)

theorem qualitative (hp : p.Prime) (hd : 0 < d) (hle : p ≤ d)
    (h : ExactUpgrade p d) : Target p d := by
  obtain ⟨ε, he, h⟩ := h
  choose r hr using h
  refine ⟨fun δ => r (sampleSize p δ ε), ?_, fun hlt => False.elim (hlt.not_ge hle)⟩
  intro δ hδ n hn P hP hrank
  by_contra bad
  obtain ⟨Q, B, hQ, hB⟩ := approximate hp hn P (hP.symm ▸ hd) hδ he bad
  exact hrank (hr _ n hn P hP Q B (by rwa [← hP]) hB)

omit [NeZero p] in
lemma power_budget (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    1 / (2 : ℝ) ^ (budget p δ * 2 ^ k) ≤ (δ / p) ^ (2 ^ (k + 1)) := by
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [pow_succ' (2 : ℕ) k, pow_mul, pow_mul, ← one_pow (2 ^ k) (M := ℝ), ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (δ ^ 2)]
  exact budget_spec hp hδ

omit [NeZero p] in
lemma growth (hp : p.Prime) (A e k : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ((2 * (A * (1 + budget p δ * 2 ^ k) ^ e) + 1 : ℕ) : ℝ) ≤
        C * (1 + Real.log (max 1 δ⁻¹)) ^ b := by
  obtain ⟨D, j, hD, hj⟩ := budget_growth hp
  refine ⟨2 * A * (1 + D * 2 ^ k) ^ e + 1, j * e, by positivity, ?_⟩
  intro δ hδ
  let t := 1 + Real.log (max 1 δ⁻¹)
  have ht : 1 ≤ t := le_add_of_nonneg_right (Real.log_nonneg (le_max_left _ _))
  have he : 1 + (budget p δ : ℝ) * 2 ^ k ≤ (1 + D * 2 ^ k) * t ^ j := by
    rw [add_mul, one_mul, mul_right_comm D]
    exact add_le_add (one_le_pow₀ ht)
      (mul_le_mul_of_nonneg_right (hj δ hδ) (by positivity))
  push_cast
  change 2 * ((A : ℝ) * (1 + ↑(budget p δ) * 2 ^ k) ^ e) + 1 ≤ _ * t ^ (j * e)
  rw [add_mul, one_mul]
  apply add_le_add _ (one_le_pow₀ ht)
  rw [pow_mul, mul_assoc, ← mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he _) (by positivity)) (by positivity)

theorem quantitative (hp : p.Prime) (hlt : k + 1 < p)
    (h : PolynomialSplit p k) : Target p (k + 1) := by
  obtain ⟨A, e, hs⟩ := h
  refine ⟨fun δ => 2 * (A * (1 + budget p δ * 2 ^ k) ^ e) + 1, ?_, fun _ => growth hp A e k⟩
  intro δ hδ n hn P hP hrank
  by_contra bad
  have ht := many_flat hp hn k P hP.le hδ bad
  exact hrank (rank_of_split hp (by omega) hlt P hP.le
    (hs _ n hn P hP ((power_budget hp hδ k).trans ht.le)))

theorem reduction
    (low : ∀ p d : ℕ, ∀ hp : p.Prime, 3 ≤ d → p ≤ d →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ExactUpgrade p d)
    (high : ∀ p k : ℕ, ∀ hp : p.Prime, 2 ≤ k → k + 1 < p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      PolynomialSplit p k) :
    type_of% @OMA.S_mo_373935.main := by
  intro p d hp hd
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h2 : d ≤ 2
  · exact degree_le_two p d hp hd h2
  by_cases hle : p ≤ d
  · exact qualitative hp hd hle (low p d hp (by omega) hle)
  cases d with
  | zero => omega
  | succ k => exact quantitative hp (by omega) (high p k hp (by omega) (by omega))

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

abbrev Form (p n k : ℕ) := (Fin k → Vec p n) → ZMod p

variable {p n k : ℕ}

def Multi : (k : ℕ) → Form p n k → Prop
  | 0, _ => True
  | k + 1, T =>
    (∀ x y v, T (Fin.cons (x + y) v) = T (Fin.cons x v) + T (Fin.cons y v)) ∧
    ∀ x, Multi k (fun v => T (Fin.cons x v))

def mixed : (k : ℕ) → (Vec p n → ZMod p) → (Fin k → Vec p n) → Vec p n → ZMod p
  | 0, f, _, z => f z
  | k + 1, f, u, z => mixed k (diff f (u 0)) (fun i => u i.succ) z

def tensor (k : ℕ) (f : Vec p n → ZMod p) : Form p n k := fun u => mixed k f u 0

lemma mixed_diag (k : ℕ) (f : Vec p n → ZMod p) (x z : Vec p n) :
    mixed k f (fun _ => x) z = diagonal k f x z := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [mixed, diagonal_diff, ih]

lemma mixed_shift_add (k : ℕ) (f g : Vec p n → ZMod p) (y : Vec p n)
    (u : Fin k → Vec p n) (z : Vec p n) :
    mixed k (fun x => f (x + y) + g x) u z = mixed k f u (z + y) + mixed k g u z := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have hh : diff (fun x => f (x + y) + g x) (u 0) =
        fun x => diff f (u 0) (x + y) + diff g (u 0) x := by
      funext x
      unfold diff
      rw [add_right_comm x]
      ring
    rw [mixed, hh, ih]
    rfl

lemma tensor_cons (k : ℕ) (f : Vec p n → ZMod p) (x : Vec p n) (u : Fin k → Vec p n) :
    tensor (k + 1) f (Fin.cons x u) = tensor k (diff f x) u := by
  simp only [tensor, mixed, Fin.cons_zero, Fin.cons_succ]

variable [Nontrivial (ZMod p)]

lemma mixed_const (k : ℕ) (P : Poly p n) (h : P.totalDegree ≤ k) (u : Fin k → Vec p n)
    (x : Vec p n) : mixed k (fun z => eval z P) u x = mixed k (fun z => eval z P) u 0 := by
  induction k generalizing P with
  | zero => rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)]; simp [mixed]
  | succ k ih =>
    obtain ⟨Q, hq, eq⟩ := difference P (u 0)
    have he : diff (fun t => eval t P) (u 0) = fun t => eval t Q := funext fun t => (eq t).symm
    rw [mixed, mixed, he]
    exact ih Q (by omega) _

lemma multi_tensor (k : ℕ) (P : Poly p n) (h : P.totalDegree ≤ k) :
    Multi k (tensor k (fun z => eval z P)) := by
  induction k generalizing P with
  | zero => exact True.intro
  | succ k ih =>
    let f := fun z => eval z P
    have hd (x : Vec p n) : ∃ Q : Poly p n, Q.totalDegree ≤ k ∧ diff f x = fun z => eval z Q := by
      obtain ⟨Q, hq, eq⟩ := difference P x
      exact ⟨Q, by omega, funext fun z => (eq z).symm⟩
    change Multi (k + 1) (tensor (k + 1) f)
    rw [Multi]
    constructor
    · intro x y v
      have hs : diff f (x + y) = fun z => diff f y (z + x) + diff f x z := by
        funext z
        unfold diff
        rw [add_assoc]
        ring
      obtain ⟨Q, hq, eq⟩ := hd y
      rw [tensor_cons, tensor_cons, tensor_cons, hs, eq]
      unfold tensor
      rw [mixed_shift_add k (fun z => eval z Q) (diff f x) x v 0, mixed_const k Q hq v (0 + x), add_comm]
    · intro x
      obtain ⟨Q, hq, eq⟩ := hd x
      simp only [tensor_cons, eq]
      exact ih Q hq

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n k : ℕ} [NeZero p]

lemma expand (f : Vec p n → ZMod p) (hf : ∀ x y, f (x + y) = f x + f y)
    (x : Vec p n) : f x = ∑ i, x i * f (Pi.single i 1) := by
  let g : Vec p n →+ ZMod p := {
    toFun := f
    map_zero' := by simpa using (hf 0 0).symm
    map_add' := hf }
  have he : ∑ i, (x i).val • (Pi.single i 1 : Vec p n) = x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp [Pi.single_apply, nsmul_eq_mul]
  calc
    f x = g (∑ i, (x i).val • (Pi.single i 1 : Vec p n)) := by rw [he]; rfl
    _ = _ := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      rfl

lemma form_poly [Nontrivial (ZMod p)] (T : Form p n k) (h : Multi k T) :
    ∃ P : Poly p n, P.totalDegree ≤ k ∧ ∀ x : Vec p n, eval x P = T (fun _ => x) := by
  induction k with
  | zero =>
    refine ⟨C (T Fin.elim0), by simp, fun x => ?_⟩
    rw [eval_C]
    exact congrArg T (funext fun i => Fin.elim0 i)
  | succ k ih =>
    rw [Multi] at h
    choose Q hQ eQ using fun i : Fin n => ih _ (h.2 (Pi.single i 1))
    refine ⟨∑ i, X i * Q i, ?_, fun x => ?_⟩
    · apply (totalDegree_finsetSum _ _).trans
      apply Finset.sup_le
      intro i _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_X, add_comm]
      exact Nat.succ_le_succ (hQ i)
    · have he := expand (fun y => T (Fin.cons y (fun _ => x))) (fun y z => h.1 y z _) x
      have hc : (Fin.cons x (fun _ : Fin k => x) : Fin (k + 1) → Vec p n) = fun _ => x :=
        Fin.cons_self_tail (fun _ => x)
      simp only [map_sum, map_mul, eval_X, eQ]
      rw [hc] at he
      exact he.symm

open scoped Classical in
noncomputable def nullProb : (k : ℕ) → Form p n (k + 1) → ℝ
  | 0, T => if ∀ x, T (Fin.cons x Fin.elim0) = 0 then 1 else 0
  | k + 1, T => avg fun x => nullProb k (fun u => T (Fin.cons x u))

lemma null_eq_flat (k : ℕ) (f : Vec p n → ZMod p) :
    nullProb k (tensor (k + 1) f) = flatProb k f := by
  induction k generalizing f with
  | zero => simp [nullProb, flatProb, tensor, mixed, diff, sub_eq_zero]
  | succ k ih =>
    rw [nullProb, flatProb]
    simp only [tensor_cons, ih]

end MO373935

open Finset MvPolynomial OMA.S_mo_373935

namespace MO373935

variable {p n k d r : ℕ}

def PartitionBound (T : Form p n d) (r : ℕ) : Prop :=
  ∃ m ≤ r, ∃ a b : Fin m → ℕ,
    (∀ i, a i < d) ∧ (∀ i, b i < d) ∧
    ∃ (e : ∀ i, (Fin (a i) ⊕ Fin (b i)) ≃ Fin d)
      (A : ∀ i, Form p n (a i)) (B : ∀ i, Form p n (b i)),
      (∀ i, Multi (a i) (A i)) ∧ (∀ i, Multi (b i) (B i)) ∧
      ∀ u, T u = ∑ i, A i (fun j => u (e i (.inl j))) * B i (fun j => u (e i (.inr j)))

def InverseBound (p k : ℕ) [NeZero p] : Prop :=
  ∃ C e : ℕ, ∀ r n : ℕ, 0 < n → ∀ T : Form p n (k + 1), Multi (k + 1) T →
    1 / (2 : ℝ) ^ r ≤ nullProb k T → PartitionBound T (C * (1 + r) ^ e)

variable [NeZero p]

lemma split_of_partition [Nontrivial (ZMod p)] (P : Poly p n)
    (h : PartitionBound (tensor d (fun x => eval x P)) r) : SplitTop P d r := by
  obtain ⟨m, hm, a, b, ha, hb, e, A, B, hA, hB, ht⟩ := h
  choose Q hQ eQ using fun i => form_poly (A i) (hA i)
  choose R hR eR using fun i => form_poly (B i) (hB i)
  refine ⟨m, hm, Q, R, fun i => (hQ i).trans_lt (ha i), fun i => (hR i).trans_lt (hb i), ?_⟩
  intro x
  simpa only [tensor, mixed_diag, eQ, eR] using ht (fun _ => x)

lemma polynomial_split_of_inverse (hp : p.Prime) (h : InverseBound p k) : PolynomialSplit p k := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨C, e, hi⟩ := h
  refine ⟨C, e, fun r n hn P hP ht => split_of_partition P ?_⟩
  apply hi r n hn _ (multi_tensor _ P hP.le)
  rwa [null_eq_flat]

theorem main_of_bounds
    (low : ∀ p d : ℕ, ∀ hp : p.Prime, 3 ≤ d → p ≤ d →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ExactUpgrade p d)
    (high : ∀ p k : ℕ, ∀ hp : p.Prime, 2 ≤ k → k + 1 < p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      InverseBound p k) :
    type_of% @OMA.S_mo_373935.main := by
  refine reduction low ?_
  intro p k hp hk hlt
  have : NeZero p := ⟨hp.ne_zero⟩
  exact polynomial_split_of_inverse hp (high p k hp hk hlt)

end MO373935

open Finset
namespace MO373935

noncomputable def av {X : Type} [Fintype X] (f : X → ℝ) := (∑ x, f x) / Fintype.card X
noncomputable def eqv {X : Type} [DecidableEq X] (x y : X) : ℝ := if x = y then 1 else 0

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma av_const [Nonempty X] (a : ℝ) : av (fun _ : X => a) = a := by
  have h : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  simp only [av, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma av_swap (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun y => av fun x => f x y) := by
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

lemma av_prod (f : X × Y → ℝ) : av f = av (fun x => av fun y => f (x,y)) := by
  simp only [av, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, div_eq_mul_inv,
    ← sum_mul, mul_inv_rev, mul_assoc]

omit [Fintype Y] in
lemma av_sum (s : Finset Y) (f : X → Y → ℝ) :
    av (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, av (fun x => f x y) := by
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

lemma av_sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  rw [av, sum_sub_distrib, sub_div]; rfl

lemma av_mul (a : ℝ) (f : X → ℝ) : av (fun x => a * f x) = a * av f := by
  rw [av, ← mul_sum, mul_div_assoc]; rfl

lemma av_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

lemma av_sq [Nonempty X] (f : X → ℝ) : av f ^ 2 ≤ av (fun x => f x ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold av
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  convert mul_le_mul_of_nonneg_right h hc.le using 1
  ring

lemma av_shift [AddCommGroup X] (f : X → ℝ) (z : X) :
    av (fun x => f (x + z)) = av f := by
  unfold av
  rw [Fintype.sum_equiv (Equiv.addRight z) (fun x => f (x + z)) f (fun _ => rfl)]

variable {p : ℕ} [NeZero p]

noncomputable def freq (f : X → ZMod p) (a : ZMod p) := av fun x => eqv (f x) a

def Skew (t : ℝ) (f : X → ZMod p) := ∃ a, t ≤ |freq f a - 1 / p|

lemma freq_sum [Nonempty X] (f : X → ZMod p) : ∑ a, freq f a = 1 := by
  unfold freq
  rw [← av_sum]
  simp only [eqv, sum_ite_eq, mem_univ, if_true, av_const]

lemma skew_sq [Nonempty X] (f : X → ZMod p) {t : ℝ} (ht : 0 < t) (h : Skew t f) :
    t ^ 2 ≤ (∑ a, freq f a ^ 2) - 1 / p := by
  have pp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨a, ha⟩ := h
  have hb := pow_le_pow_left₀ ht.le ha 2
  rw [sq_abs] at hb
  refine hb.trans ((single_le_sum (f := fun b => (freq f b - 1 / p) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ a)).trans_eq ?_)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    freq_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

lemma freq_collision [Nonempty X] (f : X → ZMod p) :
    av (fun x => av fun y => eqv (f y - f x) 0) = ∑ a, freq f a ^ 2 := by
  have he (x y : X) : eqv (f y - f x) 0 = ∑ a, eqv (f x) a * eqv (f y) a := by
    simp [eqv, sub_eq_zero, eq_comm (a := f y) (b := f x)]
  simp_rw [he, av_sum, av_mul, sq]
  unfold freq
  exact sum_congr rfl fun a _ => by
    simp_rw [mul_comm (eqv (f _) a), av_mul]

lemma skew_step [AddCommGroup X] [AddCommGroup Y] (f : X → ZMod p)
    (L : Y → X) (hl : ∀ a b, L (a + b) = L a + L b) {t : ℝ} (ht : 0 < t) (h : Skew t f) :
    t ^ 2 ≤ av (fun x => av fun y => eqv (f (x + L y) - f x) 0) - 1 / p := by
  let g := fun x y => f (x + L y)
  have hf (a) : freq f a = av (fun x => freq (g x) a) := by
    unfold freq g
    rw [av_swap (fun x y => eqv (f (x + L y)) a)]
    simp_rw [av_shift (fun x => eqv (f x) a), av_const]
  refine (skew_sq f ht h).trans (sub_le_sub ?_ le_rfl)
  calc
    _ ≤ ∑ a, av (fun x => freq (g x) a ^ 2) :=
      sum_le_sum fun a _ => by rw [hf]; exact av_sq _
    _ = _ := by
      rw [← av_sum]
      simp_rw [← freq_collision]
      have e (x y) : av (fun z => eqv (g x z - g x y) 0) =
          av (fun z => eqv (f (x + L y + L z) - f (x + L y)) 0) := by
        rw [← av_shift (fun z => eqv (g x z - g x y) 0) y]
        simp only [g, hl, add_comm (L _) (L y), add_assoc]
      simp_rw [e]
      rw [av_swap]
      simp_rw [av_shift (fun x => av fun z => eqv (f (x + L z) - f x) 0), av_const]

end MO373935

open Finset
namespace MO373935

variable {p k d : ℕ} {V W : Type} [AddCommGroup V] [AddCommGroup W]

def inc (f : V → ZMod p) (a x : V) := f (x + a) - f x

def Deg : ℕ → (V → ZMod p) → Prop
  | 0, f => ∀ x y, f x = f y
  | r+1, f => ∀ a, Deg r (inc f a)

lemma deg_sum {I : Type} (s : Finset I) (c : I → ZMod p) (f : I → V → ZMod p)
    (h : ∀ i ∈ s, Deg d (f i)) : Deg d (fun x => ∑ i ∈ s, c i * f i x) := by
  induction d generalizing f with
  | zero => exact fun x y => sum_congr rfl fun i hi => by rw [show f i x = f i y from h i hi x y]
  | succ d ih =>
    rw [Deg]
    intro a
    change Deg d (fun x => (∑ i ∈ s, c i * f i (x+a)) - ∑ i ∈ s, c i * f i x)
    simp only [← sum_sub_distrib, ← mul_sub]
    exact ih (fun i => inc (f i) a) fun i hi => h i hi a

lemma deg_comp (L : W → V) (hL : ∀ a b, L (a+b) = L a + L b)
    {f : V → ZMod p} (hf : Deg d f) : Deg d (fun w => f (L w)) := by
  induction d generalizing f with
  | zero => exact fun _ _ => hf _ _
  | succ d ih =>
    rw [Deg]
    intro a
    change Deg d (fun x => f (L (x+a)) - f (L x))
    simp only [hL]
    exact ih (hf (L a))

abbrev Hops (k : ℕ) (V : Type) := Fin k → V
abbrev Face (k : ℕ) := Finset (Fin k)
def corner (t : Face k) (z : V × Hops k V) := z.1 + ∑ i ∈ t, z.2 i

lemma corner_add (t : Face k) (z w : V × Hops k V) :
    corner t (z+w) = corner t z + corner t w := by
  simp only [corner, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
  abel

def alt (s : Face k) (u : Face k → ZMod p) :=
  ∑ t ∈ s.powerset, (-1 : ZMod p) ^ (s.card - t.card) * u t

lemma alt_ins (i : Fin k) (s : Face k) (hi : i ∉ s) (u : Face k → ZMod p) :
    alt (insert i s) u = alt s (fun t => u (insert i t)) - alt s u := by
  have hn (t : Face k) (ht : t ∈ s.powerset) : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  have hd : Disjoint s.powerset (s.powerset.image (insert i)) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht'
    exact hn _ ht (mem_insert_self _ _)
  have inj : Set.InjOn (insert i) (↑s.powerset : Set (Face k)) := by
    intro a ha b hb e
    simpa [hn _ ha, hn _ hb] using congrArg (fun t : Face k => t.erase i) e
  unfold alt
  rw [powerset_insert, sum_union hd, sum_image inj, card_insert_of_notMem hi, add_comm,
    sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun t ht => by rw [card_insert_of_notMem (hn t ht), Nat.succ_sub_succ_eq_sub]
  · refine sum_congr rfl fun t ht => ?_
    have he := card_le_card (mem_powerset.mp ht)
    rw [show s.card + 1 - t.card = s.card - t.card + 1 by omega, pow_succ]
    ring

def box (s : Face k) (f : V → ZMod p) (z : V × Hops k V) :=
  alt s fun t => f (corner t z)

lemma box_deg (s : Face k) {f : V → ZMod p} (h : Deg d f) : Deg d (box s f) :=
  deg_sum s.powerset (fun t => (-1) ^ (s.card - t.card)) (fun t z => f (corner t z))
    fun t _ => deg_comp _ (corner_add t) h

lemma box_ins (i : Fin k) (s : Face k) (hi : i ∉ s) (f : V → ZMod p) (z : V × Hops k V) :
    box (insert i s) f z = box s (inc f (z.2 i)) z := by
  unfold box
  rw [alt_ins i s hi]
  unfold alt
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hn : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  simp only [← mul_sub, inc, corner, sum_insert hn, add_assoc, add_comm (z.2 i)]

lemma box_zero (s : Face k) {f : V → ZMod p} (hf : Deg d f)
    (hs : d < s.card) (z : V × Hops k V) : box s f z = 0 := by
  induction s using Finset.induction_on generalizing d f with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [box_ins i s hi]
    rw [card_insert_of_notMem hi] at hs
    cases d with
    | zero =>
      exact sum_eq_zero fun t _ => by simp only [inc, hf _ (corner t z), sub_self, mul_zero]
    | succ d => exact ih (hf _) (by omega)

lemma alt_det (s : Face k) (u v : Face k → ZMod p) (a : Face k) (ha : a ⊆ s)
    (he : alt s u = alt s v) (h : ∀ t ⊆ s, t ≠ a → u t = v t) : u a = v a := by
  unfold alt at he
  rw [← sum_erase_add _ _ (mem_powerset.mpr ha), ← sum_erase_add _ (fun t =>
    (-1 : ZMod p) ^ (s.card - t.card) * v t) (mem_powerset.mpr ha)] at he
  have e := sum_congr (s₁ := s.powerset.erase a) rfl fun t ht =>
    congrArg (fun b => (-1 : ZMod p) ^ (s.card - t.card) * b)
      (h t (mem_powerset.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1)
  rw [e] at he
  exact (isUnit_one.neg.pow _).mul_left_cancel (add_left_cancel he)

end MO373935

open Finset
namespace MO373935

variable {p k : ℕ} {V : Type} [AddCommGroup V]

def spike (i : Fin k) (a : V) : Hops k V := fun j => if j = i then a else 0

lemma spike_add (i : Fin k) (a b : V) : spike i (a+b) = spike i a + spike i b := by
  ext j
  by_cases h : j = i <;> simp [spike, h]

def sqBox (s : Face k) (f : Hops k V → ZMod p) (w : Hops k V × Hops k V) :=
  box s f (w.1, fun i => spike i (w.2 i))

lemma sqBox_step (i : Fin k) (s : Face k) (hi : i ∉ s) (f : Hops k V → ZMod p)
    (w : Hops k V × Hops k V) (a : V) :
    sqBox (insert i s) f (w + (0, spike i a)) =
      sqBox s f (w + (spike i (a + w.2 i), 0)) - sqBox s f w := by
  unfold sqBox
  rw [box_ins i s hi]
  unfold box alt
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have h (j) (hj : j ∈ t) : (w.2 + spike i a) j = w.2 j := by
    have hn : j ≠ i := by rintro rfl; exact hi (mem_powerset.mp ht hj)
    simp [spike, hn]
  have he := sum_congr (s₁ := t) rfl fun j hj => congrArg (spike j) (h j hj)
  simp only [inc, corner, Prod.fst_add, Prod.snd_add, add_zero, he, ← mul_sub]
  simp only [Pi.add_apply, spike, if_true, add_comm a (w.2 i), add_right_comm w.1]

variable [Fintype V] [NeZero p]

lemma av_fiber (s : Face k) (hs : s.Nonempty) (x : V) (u : V → ℝ) :
    av (fun y : Hops k V => u (corner s (x,y))) = av u := by
  obtain ⟨i, hi⟩ := hs
  have he (a : V) : av (fun y : Hops k V => u (corner s (x,y))) =
      av (fun y : Hops k V => u (a + corner s (x,y))) := by
    rw [← av_shift _ (spike i a)]
    simp only [corner, Pi.add_apply, sum_add_distrib, spike, sum_ite_eq', if_pos hi]
    simp only [add_comm a, add_assoc]
  calc
    _ = av (fun a => av (fun y : Hops k V => u (a + corner s (x,y)))) := by
      simp_rw [← he, av_const]
    _ = _ := by
      rw [av_swap]
      simp_rw [av_shift, av_const]

lemma skew_box (s : Face k) (f : Hops k V → ZMod p)
    {t : ℝ} (ht : 0 < t) (h : Skew t f) :
    Skew (t ^ (2 ^ s.card)) (sqBox s f) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := h
    use a
    simpa [freq, av_prod, sqBox, box, alt, corner, av_const] using ha
  | @insert i s hi ih =>
    let L := fun a : V => (spike i a, (0 : Hops k V))
    have hh := skew_step (sqBox s f) L (fun a b => by simp [L, spike_add]) (by positivity) ih
    refine ⟨0, ?_⟩
    rw [card_insert_of_notMem hi, pow_succ, pow_mul]
    apply hh.trans
    apply le_trans _ (le_abs_self _)
    apply le_of_eq
    congr 1
    let u := fun w => eqv (sqBox (insert i s) f w) 0
    have he (w : Hops k V × Hops k V) :
        av (fun a => eqv (sqBox s f (w + L a) - sqBox s f w) 0) =
          av (fun a => u (w + (0, spike i a))) := by
      rw [← av_shift _ (w.2 i)]
      simp only [u, sqBox_step i s hi, L]
    simp_rw [he]
    rw [av_swap]
    simp_rw [av_shift, av_const]
    rfl

end MO373935

open Finset
namespace MO373935

variable {p k : ℕ} {V I : Type} [AddCommGroup V]

lemma box_linear (s : Face k) (r : Finset I) (c : I → ZMod p) (f : I → V → ZMod p)
    (z : V × Hops k V) :
    box s (fun v => ∑ i ∈ r, c i * f i v) z = ∑ i ∈ r, c i * box s (f i) z := by
  unfold box alt
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def atFace (x : V) (s : Face k) (g : V → ZMod p) (y : Hops k V) := g (corner s (x,y))

lemma sq_miss (s t : Face k) (hn : ¬s ⊆ t) (x : V) (g : V → ZMod p)
    (w : Hops k V × Hops k V) : sqBox s (atFace x t g) w = 0 := by
  obtain ⟨i, hi, ht⟩ := not_subset.mp hn
  unfold sqBox
  rw [← insert_erase hi, box_ins i _ (notMem_erase _ _)]
  have h (y : Hops k V) : inc (atFace x t g) (spike i (w.2 i)) y = 0 := by
    simp [inc, atFace, corner, sum_add_distrib, spike, ht]
  exact sum_eq_zero fun a _ => by simp only [h, mul_zero]

lemma sq_hit (s : Face k) (x : V) (g : V → ZMod p)
    (w : Hops k V × Hops k V) :
    sqBox s (atFace x s g) w = box s g (corner s (x,w.1), w.2) := by
  refine sum_congr rfl fun t ht => ?_
  have he : (∑ j ∈ s, ∑ i ∈ t, spike i (w.2 i) j) = ∑ i ∈ t, w.2 i := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by simp [spike, mem_powerset.mp ht hi]
  simp only [atFace, corner, Pi.add_apply, sum_add_distrib, Finset.sum_apply, he, add_assoc]

variable [Fintype I] [Fintype V] [NeZero p]

def blend (c : I → ZMod p) (g : I → V → ZMod p) (S : I → Face k) (s : Face k) :=
  fun x => ∑ i, (if S i = s then c i else 0) * g i x

lemma isolate (c : I → ZMod p) (g : I → V → ZMod p) (S : I → Face k)
    (s : Face k) (hs : s.Nonempty) (hm : ∀ i, c i ≠ 0 → s ⊆ S i → S i = s)
    (x : V) {t : ℝ} (ht : 0 < t)
    (h : Skew t (fun y => ∑ i, c i * atFace x (S i) (g i) y)) :
    Skew (t ^ (2 ^ s.card)) (box s (blend c g S s)) := by
  obtain ⟨a, ha⟩ := skew_box s _ ht h
  let F := box s (blend c g S s)
  have he (w : Hops k V × Hops k V) :
      sqBox s (fun y => ∑ i, c i * atFace x (S i) (g i) y) w =
        F (corner s (x,w.1),w.2) := by
    unfold sqBox F blend
    rw [box_linear s univ c (fun i => atFace x (S i) (g i)), box_linear]
    refine sum_congr rfl fun i _ => ?_
    change c i * sqBox s (atFace x (S i) (g i)) w = _
    by_cases e : S i = s
    · rw [if_pos e, e, sq_hit]
    rw [if_neg e, zero_mul]
    by_cases hc : c i = 0
    · rw [hc, zero_mul]
    rw [sq_miss s _ (fun h' => e (hm i hc h')), mul_zero]
  use a
  change _ ≤ |freq F a - _|
  unfold freq at *
  simp_rw [he] at ha
  rw [av_prod, av_fiber s hs x (fun v => av fun y => eqv (F (v,y)) a)] at ha
  rwa [av_prod]

end MO373935

open Finset
namespace MO373935

variable {p : ℕ} [NeZero p] {I X : Type} [Fintype I] [Fintype X] [Nonempty X]

lemma prime_unit (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) : IsUnit a := by
  have hc : a.val.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hz := Nat.eq_zero_of_dvd_of_lt hd a.val_lt
    exact ha (by simpa [hz] using (ZMod.natCast_zmod_val a).symm)
  simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc

def proj (c v : I → ZMod p) := ∑ i, c i * v i

variable [DecidableEq I]

lemma proj_av (hp : p.Prime) (v w : I → ZMod p) :
    av (fun c => eqv (proj c v) (proj c w)) =
    1 / p + (1 - 1 / (p : ℝ)) * eqv v w := by
  by_cases e : v = w
  · subst w
    simp [eqv, av_const]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp e
  let a := v i - w i
  have hu := prime_unit hp (sub_ne_zero.mpr hi)
  let L := fun b : ZMod p => fun j : I => if j = i then b else 0
  have h (c : I → ZMod p) (b : ZMod p) (u : I → ZMod p) :
      proj (c + L b) u = proj c u + b * u i := by
    simp [proj, L, add_mul, sum_add_distrib, ite_mul]
  let f := fun c => eqv (proj c v) (proj c w)
  have hb (c : I → ZMod p) : av (fun b => f (c + L b)) = 1 / p := by
    let b₀ := (proj c w - proj c v) * a⁻¹
    have he (b : ZMod p) : proj (c + L b) v = proj (c + L b) w ↔ b = b₀ := by
      rw [h, h, show b = b₀ ↔ b * a = b₀ * a from ⟨fun e' => by rw [e'], hu.mul_right_cancel⟩]
      have ht : b₀ * a = proj c w - proj c v := by
        unfold b₀
        rw [mul_assoc, mul_comm a⁻¹, ZMod.mul_inv_of_unit a hu, mul_one]
      change _ ↔ b * a = b₀ * a
      rw [ht]
      unfold a
      constructor <;> intro hh <;> linear_combination hh
    simp [av, f, eqv, he, ZMod.card]
  have hh := av_swap (fun b c => f (c + L b))
  simp_rw [av_shift, av_const, hb, av_const] at hh
  rw [show eqv v w = 0 by simp [eqv, e], mul_zero, add_zero]
  exact hh

noncomputable def tol (p m : ℕ) := 1 / (8 * (p : ℝ) ^ m)

def Evenly (F : X → I → ZMod p) :=
  ∀ c : I → ZMod p, c ≠ 0 → ¬Skew (tol p (Fintype.card I)) (fun x => proj c (F x))

lemma atom_cap (hp : p.Prime) (F : X → I → ZMod p) (h : Evenly F) (w : I → ZMod p) :
    av (fun x => eqv (F x) w) ≤ 5 / (4 * (p : ℝ) ^ Fintype.card I) := by
  have pp : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have pt : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let q := (p : ℝ) ^ Fintype.card I
  let b := 1 - 1 / (p : ℝ)
  have hb : 1/2 ≤ b := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) pt
    unfold b
    linarith
  have hq : 0 < q := by unfold q; positivity
  have he (c : I → ZMod p) :
      av (fun x => eqv (proj c (F x)) (proj c w)) - 1 / p ≤
        b * eqv c 0 + tol p (Fintype.card I) := by
    by_cases hz : c = 0
    · subst c
      simp only [proj, Pi.zero_apply, zero_mul, sum_const_zero, eqv, if_true, av_const, mul_one]
      exact le_add_of_nonneg_right (by unfold tol; positivity)
    rw [show eqv c 0 = 0 by simp [eqv, hz], mul_zero, zero_add]
    exact (le_abs_self _).trans (le_of_not_ge (fun hh => h c hz ⟨proj c w, hh⟩))
  have hh := av_le he
  rw [av_sub, av_const, av_swap (fun c x => eqv (proj c (F x)) (proj c w))] at hh
  simp_rw [proj_av hp] at hh
  have add {Y : Type} [Fintype Y] (f g : Y → ℝ) :
      av (fun y => f y + g y) = av f + av g := by simp [av, sum_add_distrib, add_div]
  have ha : av (fun c : I → ZMod p => eqv c 0) = 1 / q := by
    simp [av, eqv, q, ZMod.card]
  rw [add, av_const, av_mul, add, av_mul, ha, av_const] at hh
  change _ ≤ 5 / (4 * q)
  apply le_of_mul_le_mul_left _ (show 0 < b by linarith)
  have ht : 1 / (8 * q) ≤ b / (4 * q) := by
    field_simp
    linarith
  change 1 / (p : ℝ) + b * _ - 1 / p ≤ b * (1 / q) + 1 / (8 * q) at hh
  rw [show b * (5 / (4 * q)) = b * (1/q) + b / (4*q) by ring]
  linarith

end MO373935

open Finset
namespace MO373935

variable {p k d : ℕ} [NeZero p] {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]

lemma big_image (hp : p.Prime) (F : X → I → ZMod p) (h : Evenly F)
    (U : Finset X) (hu : 3 * Fintype.card X ≤ 4 * U.card) :
    Fintype.card (I → ZMod p) < 2 * (U.image F).card := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have he (x : X) : (if x ∈ U then (1 : ℝ) else 0) ≤ ∑ w ∈ U.image F, eqv (F x) w := by
    simp only [eqv, sum_ite_eq]
    by_cases hx : x ∈ U
    · simp [hx, mem_image_of_mem F hx]
    simp only [if_neg hx]
    split <;> norm_num
  have hh := av_le he
  rw [av_sum] at hh
  have hh' := hh.trans (sum_le_card_nsmul _ _ _ (fun w _ => atom_cap hp F h w))
  rw [av, sum_boole, filter_mem_eq_inter, univ_inter, nsmul_eq_mul] at hh'
  have hq : (3:ℝ)/4 ≤ U.card / (Fintype.card X : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hc, mul_comm (U.card : ℝ)]
    exact_mod_cast hu
  have hr := hq.trans hh'
  rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)] at hr
  rw [Fintype.card_fun, ZMod.card]
  have hp' : 0 < (p : ℝ) ^ Fintype.card I := by positivity
  exact_mod_cast (show (p : ℝ) ^ Fintype.card I < 2 * (U.image F).card by linarith)

lemma overlap (hp : p.Prime) (F G : X → I → ZMod p) (hf : Evenly F) (hg : Evenly G)
    (U W : Finset X) (hu : 3 * Fintype.card X ≤ 4 * U.card)
    (hw : 3 * Fintype.card X ≤ 4 * W.card) :
    ∃ a ∈ U, ∃ b ∈ W, F a = G b := by
  classical
  have h₁ := big_image hp F hf U hu
  have h₂ := big_image hp G hg W hw
  have hi : ¬Disjoint (U.image F) (W.image G) := by
    intro he
    have hh := card_le_univ (U.image F ∪ W.image G)
    rw [card_union_of_disjoint he] at hh
    omega
  obtain ⟨_, ha, hb⟩ := not_disjoint_iff.mp hi
  obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb', he⟩ := mem_image.mp hb
  exact ⟨a, ha', b, hb', he.symm⟩

noncomputable def eps (k : ℕ) : ℝ := 1 / (4 * 2 ^ k)

variable {V : Type} [AddCommGroup V] [Fintype V]

lemma good_cubes (k : ℕ) (x : V) (E : V → ℝ) (hn : ∀ v, 0 ≤ E v)
    (he : av E ≤ eps k) :
    ∃ U : Finset (Hops k V), 3 * Fintype.card (Hops k V) ≤ 4 * U.card ∧
      ∀ y ∈ U, ∀ s : Face k, s.Nonempty → E (corner s (x,y)) < 1 := by
  classical
  let S := (univ : Finset (Face k)).erase ∅
  let f := fun y : Hops k V => ∑ s ∈ S, E (corner s (x,y))
  have hf : av f ≤ 1/4 := by
    unfold f
    rw [av_sum]
    have hs : (S.card : ℝ) ≤ 2 ^ k := by
      have := card_le_univ S
      rw [Fintype.card_finset, Fintype.card_fin] at this
      exact_mod_cast this
    apply le_trans (sum_le_card_nsmul _ _ (eps k) (fun s h => by
      rw [av_fiber s (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)]
      exact he))
    rw [nsmul_eq_mul, eps, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let U := univ.filter fun y => f y < 1
  refine ⟨U, ?_, fun y hy s hs => lt_of_le_of_lt ?_ (mem_filter.mp hy).2⟩
  · have hc : (0:ℝ) < Fintype.card (Hops k V) := by exact_mod_cast Fintype.card_pos
    rw [av, div_le_iff₀ hc] at hf
    have hh : ∑ y : Hops k V, (1 - (if f y < 1 then 1 else 0) : ℝ) ≤ ∑ y, f y := by
      refine sum_le_sum fun y _ => ?_
      split
      · rw [sub_self]; exact sum_nonneg fun _ _ => hn _
      · rw [sub_zero]; exact le_of_not_gt (by assumption)
    rw [sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
    change _ - (U.card : ℝ) ≤ _ at hh
    exact_mod_cast (show 3 * (Fintype.card (Hops k V) : ℝ) ≤ 4 * U.card by linarith)
  · exact single_le_sum (f := fun t => E (corner t (x,y))) (fun _ _ => hn _)
      (mem_erase.mpr ⟨hs.ne_empty, mem_univ s⟩)

end MO373935

open Finset
namespace MO373935

section
open scoped Classical
variable {A : Type}

def countUp (l : A → ℕ) (s : Finset A) (j : ℕ) := (s.filter (fun a => j ≤ l a)).card

lemma count_drop (l : A → ℕ) (s : Finset A) (a : A) (ha : a ∈ s)
    (u : Finset A) (hu : ∀ b ∈ u, l b < l a) :
    countUp l (s.erase a ∪ u) (l a) < countUp l s (l a) ∧
    ∀ j, l a < j → countUp l (s.erase a ∪ u) j ≤ countUp l s j := by
  have he (j) (hj : l a ≤ j) : countUp l (s.erase a ∪ u) j =
      ((s.filter fun b => j ≤ l b).erase a).card := by
    have h : u.filter (fun b => j ≤ l b) = ∅ :=
      filter_eq_empty_iff.mpr fun b hb => not_le_of_gt ((hu b hb).trans_le hj)
    rw [countUp, filter_union, filter_erase, h, union_empty]
  constructor
  · rw [he _ le_rfl]
    exact card_erase_lt_of_mem (mem_filter.mpr ⟨ha, le_rfl⟩)
  · intro j hj
    rw [he _ hj.le]
    exact card_le_card (erase_subset _ _)
end

def Descends (B : ℕ → ℕ) (A : Type) (l : A → ℕ) (P : Finset A → Prop)
    (R : Finset A → Finset A → Prop) (D : ℕ) :=
  ∀ m (s : Finset A), s.card ≤ m → ¬P s → ∃ j < D, ∃ t : Finset A, t.card ≤ B m ∧ R s t ∧
    countUp l t j < countUp l s j ∧ ∀ i, j < i → countUp l t i ≤ countUp l s i

lemma descent (B : ℕ → ℕ) (D m : ℕ) :
    ∃ b : ℕ, ∀ (A : Type) (l : A → ℕ) (P : Finset A → Prop) (R : Finset A → Finset A → Prop)
      (_ : ∀ s, R s s) (_ : ∀ s t u, R s t → R t u → R s u)
      (_ : Descends B A l P R D) (s : Finset A), s.card ≤ m →
        ∃ t : Finset A, t.card ≤ b ∧ R s t ∧ P t := by
  classical
  let Goal := fun (d n : ℕ) => ∃ b : ℕ,
    ∀ (A : Type) (l : A → ℕ) (P : Finset A → Prop) (R : Finset A → Finset A → Prop)
    (_ : ∀ s, R s s) (_ : ∀ s t u, R s t → R t u → R s u)
    (_ : Descends B A l P R D) (s : Finset A), s.card ≤ n →
    ∃ t : Finset A, t.card ≤ b ∧ R s t ∧ (∀ i, d ≤ i → countUp l t i ≤ countUp l s i) ∧
      (P t ∨ ∃ j < D, d ≤ j ∧ ∃ u : Finset A, u.card ≤ b ∧ R t u ∧
        countUp l u j < countUp l t j ∧ ∀ i, j < i → countUp l u i ≤ countUp l t i)
  have go (d n : ℕ) : Goal d n := by
    induction d generalizing n with
    | zero =>
      refine ⟨max n (B n), fun A l P R hr _ h s hs =>
        ⟨s, hs.trans (le_max_left _ _), hr s, fun _ _ => le_rfl, ?_⟩⟩
      by_cases hp : P s
      · exact .inl hp
      obtain ⟨j,hj,u,hu,r,e,g⟩ := h n s hs hp
      exact .inr ⟨j,hj,Nat.zero_le _,u,hu.trans (le_max_right _ _),r,e,g⟩
    | succ d ih =>
      suffices h : ∀ a n : ℕ, ∃ b : ℕ,
          ∀ (A : Type) (l : A → ℕ) (P : Finset A → Prop) (R : Finset A → Finset A → Prop)
          (_ : ∀ s, R s s) (_ : ∀ s t u, R s t → R t u → R s u)
          (_ : Descends B A l P R D) (s : Finset A), s.card ≤ n → countUp l s d ≤ a →
          ∃ t : Finset A, t.card ≤ b ∧ R s t ∧ (∀ i, d < i → countUp l t i ≤ countUp l s i) ∧
            (P t ∨ ∃ j < D, d < j ∧ ∃ u : Finset A, u.card ≤ b ∧ R t u ∧
              countUp l u j < countUp l t j ∧ ∀ i, j < i → countUp l u i ≤ countUp l t i) by
        obtain ⟨b,hb⟩ := h n n
        exact ⟨b, fun A l P R hr ht hh s hs =>
          hb A l P R hr ht hh s hs ((card_filter_le _ _).trans hs)⟩
      intro a
      induction a using Nat.strong_induction_on with
      | h a rec =>
        intro n
        obtain ⟨b,hb⟩ := ih n
        by_cases ha : a = 0
        · refine ⟨b, fun A l P R hr ht hh s hs h0 => ?_⟩
          obtain ⟨t,he,r,hc,hp⟩ := hb A l P R hr ht hh s hs
          refine ⟨t,he,r,fun i hi => hc i hi.le, hp.imp_right ?_⟩
          rintro ⟨j,hj,hj',u,hu,ru,e,g⟩
          have hx := hc d le_rfl
          refine ⟨j,hj,?_,u,hu,ru,e,g⟩
          by_contra! h'
          have : j = d := by omega
          subst j
          omega
        obtain ⟨c,hc⟩ := rec (a-1) (by omega) b
        refine ⟨max b c, fun A l P R hr ht hh s hs h0 => ?_⟩
        obtain ⟨t,he,r,hg,hp⟩ := hb A l P R hr ht hh s hs
        rcases hp with hp | ⟨j,hj,hj',u,hu,ru,e,g⟩
        · exact ⟨t,he.trans (le_max_left _ _),r,fun i hi => hg i hi.le,.inl hp⟩
        rcases hj'.eq_or_lt with rfl | hl
        · have hx := hg d le_rfl
          obtain ⟨v,hv,rv,gv,pv⟩ := hc A l P R hr ht hh u hu (by omega)
          refine ⟨v,hv.trans (le_max_right _ _),ht _ _ _ r (ht _ _ _ ru rv),
            fun i hi => (gv i hi).trans ((g i hi).trans (hg i hi.le)), pv.imp_right ?_⟩
          rintro ⟨l,hl,hl',w,hw,hw'⟩
          exact ⟨l,hl,hl',w,hw.trans (le_max_right _ _),hw'⟩
        exact ⟨t,he.trans (le_max_left _ _),r,fun i hi => hg i hi.le,
          .inr ⟨j,hj,hl,u,hu.trans (le_max_left _ _),ru,e,g⟩⟩
  obtain ⟨b,hb⟩ := go D m
  refine ⟨b, fun A l P R hr ht h s hs => ?_⟩
  obtain ⟨t,he,r,_,hp⟩ := hb A l P R hr ht h s hs
  exact ⟨t,he,r,hp.resolve_right (by rintro ⟨j,hj,hj',_⟩; omega)⟩

end MO373935

open Finset
namespace MO373935

variable {p k d : ℕ} {V : Type} [AddCommGroup V]
    {A : ℕ → (V → ZMod p) → Prop}

def ClosedUnderInc (A : ℕ → (V → ZMod p) → Prop) :=
  (∀ r g, A r g → Deg r g) ∧ ∀ r g, A (r+1) g → ∀ a, A r (inc g a)

structure Entry (k d : ℕ) (A : ℕ → (V → ZMod p) → Prop) where
  s : Face k
  r : ℕ
  hr : r ≤ d
  g : V → ZMod p
  hg : A r g

def level (e : Entry k d A) := e.r * (k+1) + e.s.card
def observe (e : Entry k d A) (z : V × Hops k V) := e.g (corner e.s z)
def agree (u : Finset (Entry k d A)) (z w : V × Hops k V) :=
  ∀ e ∈ u, observe e z = observe e w

omit [AddCommGroup V] in
lemma level_lt (e : Entry k d A) : level e < (e.r+1) * (k+1) := by
  have h := card_le_univ e.s
  rw [Fintype.card_fin] at h
  unfold level
  rw [Nat.add_mul, one_mul]
  omega

lemma deg_mono {g : V → ZMod p} {r : ℕ} (h : Deg r g) (hr : r ≤ d) : Deg d g := by
  induction d generalizing g r with
  | zero => rwa [Nat.eq_zero_of_le_zero hr] at h
  | succ d ih =>
    rw [Deg]
    intro a
    cases r with
    | zero =>
      have he : Deg 0 (inc g a) := fun x y => by
        unfold inc
        rw [show g (x+a) = g x from h _ _, show g (y+a) = g y from h _ _, sub_self, sub_self]
      exact ih he (Nat.zero_le _)
    | succ r => exact ih (h a) (by omega)

lemma expand_entry (hA : ClosedUnderInc A) (e : Entry k d A)
    (U : Finset (V × Hops k V)) :
    ∃ u : Finset (Entry k d A), u.card ≤ 2^k + U.card * 2^k ∧
      (∀ a ∈ u, level a < level e) ∧
      ∀ z w, agree u z w →
        (∀ t ⊆ e.s, t ≠ e.s → e.g (corner t z) = e.g (corner t w)) ∧
        ∀ b ∈ U, inc (box e.s e.g) b z = inc (box e.s e.g) b w := by
  classical
  let F := fun t => (⟨t,e.r,e.hr,e.g,e.hg⟩ : Entry k d A)
  let T := e.s.powerset.erase e.s
  have ht : T.card ≤ 2^k := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using card_le_univ T
  have aux : ∃ v : Finset (Entry k d A), v.card ≤ U.card * 2^k ∧
      (∀ a ∈ v, level a < level e) ∧
      ∀ z w, agree v z w → ∀ b ∈ U, ∀ t : Face k,
        inc e.g (corner t b) (corner t z) = inc e.g (corner t b) (corner t w) := by
    cases h : e.r with
    | zero =>
      refine ⟨∅,by simp,by simp,fun z w _ b _ t => ?_⟩
      have h0 := hA.1 _ _ e.hg
      rw [h, Deg] at h0
      unfold inc
      rw [h0 _ (corner t z), h0 (corner t w + _) (corner t w), sub_self, sub_self]
    | succ r =>
      let G := fun b : (V × Hops k V) × Face k =>
        (⟨b.2,r,by have := e.hr; omega,inc e.g (corner b.2 b.1),
          hA.2 r _ (h ▸ e.hg) _⟩ : Entry k d A)
      refine ⟨(U ×ˢ univ).image G,card_image_le.trans ?_,?_,?_⟩
      · simp only [card_product, card_univ, Fintype.card_finset, Fintype.card_fin, le_refl]
      · intro a ha
        obtain ⟨b,_,rfl⟩ := mem_image.mp ha
        apply (level_lt _).trans_le
        change (r+1) * _ ≤ e.r * _ + _
        rw [h]
        exact Nat.le_add_right _ _
      · intro z w hz b hb t
        exact hz (G (b,t)) (mem_image_of_mem _ (mem_product.mpr ⟨hb,mem_univ _⟩))
  obtain ⟨v,hv,hl,he⟩ := aux
  refine ⟨T.image F ∪ v, (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans ht) hv), ?_, ?_⟩
  · intro a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨t,ht',rfl⟩ := mem_image.mp h
      obtain ⟨hn,hs⟩ := mem_erase.mp ht'
      exact Nat.add_lt_add_left (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hn⟩)) _
    exact hl _ h
  intro z w hw
  constructor
  · intro t ht' hn
    exact hw (F t) (mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr
      ⟨hn,mem_powerset.mpr ht'⟩)))
  intro b hb
  unfold inc box alt
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [← mul_sub, corner_add]
  exact congrArg (_ * ·) (he z w (fun a ha => hw a (mem_union_right _ ha)) b hb t)

end MO373935

open Finset
namespace MO373935

variable {p k d : ℕ} {V : Type} [AddCommGroup V]
    {A : ℕ → (V → ZMod p) → Prop}

def live (S : Finset (Entry k d A)) := S.filter fun e => e.s.Nonempty

def refines (S T : Finset (Entry k d A)) :=
  ∀ z w, agree T z w → agree S z w

def resolves (f : V → ZMod p) (U : Finset V) :=
  ∀ x y, (∀ a ∈ U, inc f a x = inc f a y) → f x = f y

open scoped Classical in
set_option maxHeartbeats 1000000 in
lemma prune [NeZero p] (hp : p.Prime) (hA : ClosedUnderInc A) (S : Finset (Entry k d A))
    (s : Face k) (c : ↥(live S) → ZMod p)
    (hs : ∀ i, c i ≠ 0 → i.val.s = s) (hc : ∃ i, c i ≠ 0)
    (U : Finset (V × Hops k V))
    (hu : resolves (box s (fun x => ∑ i, c i * i.val.g x)) U) :
    ∃ a ∈ S, ∃ u : Finset (Entry k d A), u.card ≤ S.card * (2^k + U.card * 2^k) ∧
      (∀ b ∈ u, level b < level a) ∧ refines S (S.erase a ∪ u) := by
  classical
  let J := univ.filter fun i => c i ≠ 0
  have hn : J.Nonempty := by
    obtain ⟨i,hi⟩ := hc
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_max_image J (fun i => level i.val) hn
  have ha' := (mem_filter.mp ha).2
  have has := hs a ha'
  choose v hv hl he using fun i : ↥(live S) => expand_entry hA i.val U
  let u := J.biUnion v
  refine ⟨a.val,(mem_filter.mp a.property).1,u,?_,?_,?_⟩
  · have hj : J.card ≤ S.card := (card_le_univ J).trans (by
      rw [Fintype.card_coe]; exact card_filter_le _ _)
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun i _ => hv i)).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj
  · intro b hb
    obtain ⟨i,hi,hb'⟩ := mem_biUnion.mp hb
    exact (hl i _ hb').trans_le (hm i hi)
  intro z w hw e hE
  by_cases hne : e = a.val
  case neg => exact hw e (mem_union_left _ (mem_erase.mpr ⟨hne,hE⟩))
  subst e
  have hsub (i) (hi : c i ≠ 0) : agree (v i) z w :=
    fun b hb => hw b (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hb⟩))
  let f := fun x => ∑ i, c i * i.val.g x
  have hb : box s f z = box s f w := by
    apply hu
    intro b hbu
    unfold inc
    simp only [box_linear s univ c (fun i => i.val.g), ← sum_sub_distrib, ← mul_sub]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : c i = 0
    · rw [hi,zero_mul,zero_mul]
    rw [← hs i hi]
    exact congrArg (c i * ·) ((he i z w (hsub i hi)).2 b hbu)
  have hf : f (corner s z) = f (corner s w) := by
    refine alt_det s (fun t => f (corner t z)) (fun t => f (corner t w)) s
      (Subset.refl _) hb ?_
    intro t ht ht'
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : c i = 0
    · rw [hi,zero_mul,zero_mul]
    exact congrArg (c i * ·) ((he i z w (hsub i hi)).1 t (by rwa [hs i hi]) (by rwa [hs i hi]))
  let F := fun z' i => c i * i.val.g (corner s z')
  change ∑ i, F z i = ∑ i, F w i at hf
  rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ (F w) (mem_univ a)] at hf
  have ho : ∑ i ∈ univ.erase a, F z i = ∑ i ∈ univ.erase a, F w i := by
    refine sum_congr rfl fun i hi => ?_
    unfold F
    by_cases hi' : c i = 0
    · rw [hi',zero_mul,zero_mul]
    rw [← hs i hi']
    exact congrArg (c i * ·) (hw i.val (mem_union_left _ (mem_erase.mpr
      ⟨fun e' => (mem_erase.mp hi).1 (Subtype.ext e'), (mem_filter.mp i.property).1⟩)))
  rw [ho] at hf
  unfold observe
  rw [has]
  exact (prime_unit hp ha').mul_left_cancel (add_left_cancel hf)

end MO373935

open Finset
namespace MO373935

variable {p k d : ℕ} [NeZero p] {V : Type} [AddCommGroup V] [Fintype V]
    {A : ℕ → (V → ZMod p) → Prop}

def WeakInverse (p d : ℕ) [NeZero p] :=
  ∀ t : ℝ, 0 < t → ∃ m : ℕ, ∀ (V : Type) [AddCommGroup V] [Fintype V]
    (f : V → ZMod p), Deg d f → Skew t f → ∃ U : Finset V, U.card ≤ m ∧ resolves f U

def labels (S : Finset (Entry k d A)) (x : V) (y : Hops k V) (i : ↥(live S)) :=
  observe i.val (x,y)

def regular (S : Finset (Entry k d A)) := ∀ x, Evenly (labels S x)

noncomputable def scale (p k m : ℕ) := (min 1 (tol p m)) ^ (2 ^ k)

lemma scale_pos (p k m : ℕ) [NeZero p] : 0 < scale p k m := by
  have : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold scale tol
  positivity

set_option maxHeartbeats 800000 in
lemma bad_face (hp : p.Prime) (S : Finset (Entry k d A)) {m : ℕ} (hm : S.card ≤ m)
    (h : ¬regular S) :
    ∃ (s : Face k) (c : ↥(live S) → ZMod p), (∀ i, c i ≠ 0 → i.val.s = s) ∧
      (∃ i, c i ≠ 0) ∧ Skew (scale p k m) (box s (fun x => ∑ i, c i * i.val.g x)) := by
  classical
  unfold regular Evenly at h
  push Not at h
  obtain ⟨x,c,hc,hb⟩ := h
  let J := univ.filter fun i => c i ≠ 0
  have hn : J.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image J (fun i => i.val.s.card) hn
  let s := a.val.s
  have hs : s.Nonempty := (mem_filter.mp a.property).2
  have he (i) (hi : c i ≠ 0) (hsub : s ⊆ i.val.s) : i.val.s = s :=
    (eq_of_subset_of_card_le hsub (hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩))).symm
  let t := min 1 (tol p m)
  have pp : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : 0 < t := by unfold t tol; positivity
  have hle : t ≤ tol p (Fintype.card ↥(live S)) := by
    refine (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pp.le
      (by rw [Fintype.card_coe]; exact (card_filter_le _ _).trans hm)) (by norm_num)
  obtain ⟨b,hb'⟩ := hb
  have hi := isolate c (fun i => i.val.g) (fun i => i.val.s) s hs he x ht ⟨b,hle.trans hb'⟩
  refine ⟨s,fun i => if i.val.s = s then c i else 0,fun i h' => by
    by_contra hne; simp [hne] at h', ⟨a,by simpa only [s, if_true] using (show c a ≠ 0 from (mem_filter.mp ha).2)⟩,?_⟩
  obtain ⟨b',hh⟩ := hi
  have hsk : s.card ≤ k := by simpa using card_le_univ s
  exact ⟨b',(pow_le_pow_of_le_one ht.le (min_le_left _ _) (Nat.pow_le_pow_right
    (by decide : 0 < 2) hsk)).trans hh⟩

lemma regularize (hp : p.Prime) (hi : WeakInverse p d) (k m : ℕ) :
    ∃ b : ℕ, ∀ (V : Type) [AddCommGroup V] [Fintype V]
      (A : ℕ → (V → ZMod p) → Prop), ClosedUnderInc A →
      ∀ S : Finset (Entry k d A), S.card ≤ m →
        ∃ T : Finset (Entry k d A), T.card ≤ b ∧ refines S T ∧ regular T := by
  classical
  choose M hM using fun n => hi _ (scale_pos p k n)
  let B := fun n => n + n * (2^k + M n * 2^k)
  obtain ⟨b,hb⟩ := descent B ((d+1)*(k+1)) m
  refine ⟨b,fun V _ _ A hA S hs => hb _ level regular refines (fun _ _ _ h => h)
    (fun _ _ _ f g z w h => f z w (g z w h)) ?_ S hs⟩
  intro n W hn h
  obtain ⟨s,c,hc,ha,hb'⟩ := bad_face hp W hn h
  have hd : Deg d (fun x => ∑ i, c i * i.val.g x) :=
    deg_sum univ c (fun i => i.val.g) fun i _ => deg_mono (hA.1 _ _ i.val.hg) i.val.hr
  obtain ⟨U,hu,hr⟩ := hM n _ _ (box_deg s hd) hb'
  obtain ⟨a,ha',u,hu',hl,href⟩ := prune hp hA W s c hc ha U hr
  refine ⟨level a,(level_lt a).trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ a.hr)),
    W.erase a ∪ u, (card_union_le _ _).trans ?_,href,count_drop level W a ha' u hl⟩
  exact Nat.add_le_add ((card_le_card (erase_subset _ _)).trans hn)
    (hu'.trans (Nat.mul_le_mul hn (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)))

end MO373935

open Finset
namespace MO373935

variable {p k d : ℕ} [NeZero p] {V : Type} [AddCommGroup V] [Fintype V]
    {A : ℕ → (V → ZMod p) → Prop}

lemma match_corners (hp : p.Prime) (T : Finset (Entry k d A)) (ht : regular T)
    (x y : V) (he : ∀ e ∈ T, e.g x = e.g y)
    (E : V → ℝ) (hn : ∀ v, 0 ≤ E v) (hb : av E ≤ eps k) :
    ∃ a b : Hops k V, agree T (x,a) (y,b) ∧
      ∀ s : Face k, s.Nonempty → E (corner s (x,a)) < 1 ∧ E (corner s (y,b)) < 1 := by
  classical
  obtain ⟨U,hu,ha⟩ := good_cubes k x E hn hb
  obtain ⟨W,hw,hb'⟩ := good_cubes k y E hn hb
  obtain ⟨a,h₁,b,h₂,h⟩ := overlap hp _ _ (ht x) (ht y) U W hu hw
  refine ⟨a,b,?_,fun s hs => ⟨ha _ h₁ _ hs,hb' _ h₂ _ hs⟩⟩
  intro e hE
  by_cases hs : e.s.Nonempty
  · exact congrFun h ⟨e,mem_filter.mpr ⟨hE,hs⟩⟩
  simp [observe,corner,not_nonempty_iff_eq_empty.mp hs,he e hE]

lemma recover (hp : p.Prime) (hi : WeakInverse p d) (m : ℕ) :
    ∃ b : ℕ, ∀ (V : Type) [AddCommGroup V] [Fintype V]
      (A : ℕ → (V → ZMod p) → Prop), ClosedUnderInc A →
      ∀ (f : V → ZMod p), Deg (d+1) f →
      ∀ (g : Fin m → V → ZMod p), (∀ i, A d (g i)) →
      ∀ E : V → ℝ, (∀ v, 0 ≤ E v) → av E ≤ eps (d+2) →
      (∀ x y, E x < 1 → E y < 1 → (∀ i, g i x = g i y) → f x = f y) →
      ∃ T : Finset (Entry (d+2) d A), T.card ≤ b ∧
        ∀ x y, (∀ e ∈ T, e.g x = e.g y) → f x = f y := by
  classical
  obtain ⟨b,hb⟩ := regularize hp hi (d+2) (m * 2^(d+2))
  refine ⟨b,fun V _ _ A hA f hf g hg E hn hE hsep => ?_⟩
  let F := fun a : Fin m × Face (d+2) =>
    (⟨a.2,d,le_rfl,g a.1,hg a.1⟩ : Entry (d+2) d A)
  obtain ⟨T,ht,hr,hreg⟩ := hb V A hA (univ.image F)
    (card_image_le.trans (by simp [Fintype.card_finset]))
  refine ⟨T,ht,fun x y he => ?_⟩
  obtain ⟨a,l,ha,hl⟩ := match_corners hp T hreg x y he E hn hE
  let s : Face (d+2) := univ
  have hs : d+1 < s.card := by simp [s]
  have h₀ : box s f (x,a) = box s f (y,l) :=
    (box_zero s hf hs _).trans (box_zero s hf hs _).symm
  have h := alt_det s (fun t => f (corner t (x,a))) (fun t => f (corner t (y,l))) ∅
    (empty_subset _) h₀ (fun t _ hne => by
      obtain ⟨h₁,h₂⟩ := hl t (nonempty_iff_ne_empty.mpr hne)
      exact hsep _ _ h₁ h₂ (fun i => hr _ _ ha (F (i,t)) (mem_image_of_mem _ (mem_univ _))))
  simpa [corner] using h

end MO373935

open Finset
namespace MO373935

variable {p : ℕ} [NeZero p] {V : Type} [AddCommGroup V] [Fintype V]

lemma skew_gap (hp : p.Prime) (f : V → ZMod p) {t : ℝ} (ht : 0 < t) (h : Skew t f)
    (a : ZMod p) (ha : a ≠ 0) : ∃ b, t / (2 * p) < |freq f b - freq f (b+a)| := by
  obtain ⟨c,hc⟩ := h
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  let u := t / (2 * p)
  have hu : 0 < u := by unfold u; positivity
  by_contra! h'
  have iter (k : ℕ) : |freq f c - freq f (c + k * a)| ≤ k * u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add ih (h' _))
  have bound (b : ZMod p) : |freq f c - freq f b| ≤ p * u := by
    have h := (iter ((b - c) * a⁻¹).val).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((b - c) * a⁻¹).val_lt.le) hu.le)
    rwa [ZMod.natCast_zmod_val, mul_assoc, mul_comm a⁻¹, ZMod.mul_inv_of_unit _ (prime_unit hp ha),
      mul_one, add_sub_cancel] at h
  have hh := (abs_sum_le_sum_abs (fun b => freq f c - freq f b) univ).trans
    (sum_le_card_nsmul _ _ _ (fun b _ => bound b))
  rw [sum_sub_distrib, freq_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    nsmul_eq_mul, show (p:ℝ) * freq f c - 1 = p * (freq f c - 1 / p) by field_simp,
    abs_mul, abs_of_pos pp] at hh
  have hle := hc.trans (le_of_mul_le_mul_left hh pp)
  rw [show (p:ℝ) * u = t / 2 by unfold u; field_simp] at hle
  linarith

noncomputable def noise (f : V → ZMod p) (a : V) (z : V × ZMod p) :=
  eqv (inc f a z.1) z.2 - freq f (z.2 + f z.1)

omit [NeZero p] in
lemma noise_zero (f : V → ZMod p) (z : V × ZMod p) : ∑ a, noise f a z = 0 := by
  have hc : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold noise freq av
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
  apply sub_eq_zero.mpr
  exact Fintype.sum_equiv (Equiv.addLeft z.1) _ _ fun a => by
    by_cases h : f (z.1 + a) = z.2 + f z.1 <;> simp [eqv, inc, sub_eq_iff_eq_add,h]

omit [NeZero p] in
lemma noise_sq (f : V → ZMod p) (a : V) (z : V × ZMod p) : noise f a z ^ 2 ≤ 1 ^ 2 := by
  have h (c) : 0 ≤ freq f c ∧ freq f c ≤ 1 := by
    have he (x) : 0 ≤ eqv (f x) c ∧ eqv (f x) c ≤ 1 := by unfold eqv; split <;> norm_num
    exact ⟨(av_const 0).symm.le.trans (av_le fun x => (he x).1),
      (av_le fun x => (he x).2).trans (av_const 1).le⟩
  obtain ⟨h₁,h₂⟩ := h (z.2 + f z.1)
  unfold noise eqv
  split <;> apply sq_le_sq' <;> linarith

lemma sampled (hp : p.Prime) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∃ m : ℕ, ∀ (V : Type) [AddCommGroup V] [Fintype V] (f : V → ZMod p), Skew t f →
      ∃ (j : Fin m → V) (E : V → ℝ), (∀ x, 0 ≤ E x) ∧ av E ≤ ε ∧
      ∀ x y, E x < 1 → E y < 1 → (∀ i, inc f (j i) x = inc f (j i) y) → f x = f y := by
  classical
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  let v := t / (2*p) / 2
  have hv : 0 < v := by unfold v; positivity
  let m := ⌈(p:ℝ) / (ε * v^2)⌉₊
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hle : (p:ℝ) ≤ m * (ε * v^2) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  refine ⟨m,fun V _ _ f hf => ?_⟩
  obtain ⟨j,hj⟩ := sample _ _ (noise_zero f) (noise_sq f) m
  let R := fun x c => ∑ i, noise f (j i) (x,c)
  let bad := fun x => ∃ c, (m:ℝ)*v < |R x c|
  refine ⟨j,fun x => if bad x then 1 else 0,fun x => by dsimp only; split <;> norm_num,?_,?_⟩
  · rw [av,sum_boole,div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    have hb := tail_bound R (univ.filter bad) _ (mul_pos hm hv).le
      (fun x hx => (mem_filter.mp hx).2)
    rw [Fintype.sum_prod_type,Fintype.card_prod,ZMod.card,Nat.cast_mul] at hj
    apply le_of_mul_le_mul_right _ (show 0 < ((m:ℝ)*v)^2 by positivity)
    refine (hb.trans hj).trans ?_
    convert mul_le_mul_of_nonneg_right hle
      (show 0 ≤ (m:ℝ) * Fintype.card V by positivity) using 1 <;> ring
  intro x y hx hy hxy
  dsimp only at hx hy
  by_contra hne
  obtain ⟨b,hb⟩ := skew_gap hp f ht hf _ (sub_ne_zero.mpr hne)
  let c := b - f y
  have h₁ : |R x c| ≤ m*v := le_of_not_gt fun h' => by
    rw [if_pos (show bad x from ⟨c,h'⟩)] at hx; exact lt_irrefl _ hx
  have h₂ : |R y c| ≤ m*v := le_of_not_gt fun h' => by
    rw [if_pos (show bad y from ⟨c,h'⟩)] at hy; exact lt_irrefl _ hy
  have e : c + f x = b + (f x - f y) := by unfold c; ring
  simp only [R,noise,hxy,e,show c + f y = b from sub_add_cancel _ _,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_le] at h₁ h₂
  have h₃ := mul_lt_mul_of_pos_left hb hm
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm, mul_sub, lt_abs] at h₃
  unfold v at *
  rcases h₃ with h | h <;> linarith

end MO373935

open Finset
namespace MO373935

variable {p d : ℕ} {V : Type} [AddCommGroup V]

def generated (d : ℕ) (f : V → ZMod p) (r : ℕ) (g : V → ZMod p) :=
  Deg r g ∧ r ≤ d ∧ ∃ U : Finset V, U.card ≤ 3^(d-r) ∧
    ∀ x y, (∀ a ∈ U, inc f a x = inc f a y) → g x = g y

lemma generated_closed (d : ℕ) (f : V → ZMod p) : ClosedUnderInc (generated d f) := by
  classical
  refine ⟨fun _ _ h => h.1,?_⟩
  rintro r g ⟨hg,hr,U,hu,he⟩ a
  let W := insert a (U ∪ U.image (a + ·))
  refine ⟨hg a,by omega,W,?_,?_⟩
  · have h := card_insert_le a (U ∪ U.image (a + ·))
    have h' := card_union_le U (U.image (a + ·))
    have h'' : (U.image (a + ·)).card ≤ U.card := card_image_le
    have hp : 0 < 3^(d-(r+1)) := by positivity
    rw [show d-r = d-(r+1)+1 by omega,pow_succ]
    unfold W
    omega
  intro x y h
  have h₁ := he x y fun b hb => h b (mem_insert_of_mem (mem_union_left _ hb))
  have h₂ : g (x+a) = g (y+a) := by
    apply he
    intro b hb
    have ha := h a (mem_insert_self _ _)
    have hab := h (a+b) (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hb)))
    unfold inc at *
    rw [add_assoc,add_assoc]
    linear_combination hab - ha
  exact congrArg₂ (· - ·) h₂ h₁

theorem weak_inverse [NeZero p] (hp : p.Prime) (d : ℕ) : WeakInverse p d := by
  classical
  induction d with
  | zero =>
    exact fun _ _ => ⟨0,fun _ _ _ _ hf _ => ⟨∅,le_rfl,fun x y _ => hf x y⟩⟩
  | succ d ih =>
    intro t ht
    obtain ⟨m,hm⟩ := sampled hp ht (show 0 < eps (d+2) by unfold eps; positivity)
    obtain ⟨b,hb⟩ := recover hp ih m
    refine ⟨b * 3^d,fun V _ _ f hf h => ?_⟩
    obtain ⟨j,E,hn,he,hs⟩ := hm V f h
    have hg (i) : generated d f d (inc f (j i)) :=
      ⟨hf _,le_rfl,{j i},by simp,fun x y hxy => hxy _ (mem_singleton_self _)⟩
    obtain ⟨T,hT,hsep⟩ := hb V _ (generated_closed d f) f hf _ hg E hn he hs
    choose U hu hr using fun e : Entry (d+2) d (generated d f) => e.hg.2.2
    refine ⟨T.biUnion U, card_biUnion_le.trans ?_,fun x y hxy => hsep x y fun e he' =>
      hr e x y fun a ha => hxy a (mem_biUnion.mpr ⟨e,he',ha⟩)⟩
    refine (sum_le_card_nsmul _ _ (3^d) (fun e _ => (hu e).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hT

end MO373935

open Finset
namespace MO373935

open MvPolynomial OMA.S_mo_373935
variable {p n d : ℕ}

def represented (r : ℕ) (g : Vec p n → ZMod p) :=
  ∃ P : Poly p n, P.totalDegree ≤ r ∧ ∀ x, eval x P = g x

lemma deg_eval [Nontrivial (ZMod p)] (P : Poly p n) (h : P.totalDegree ≤ d) :
    Deg d (fun x => eval x P) := by
  induction d generalizing P with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)]
    exact fun _ _ => by simp
  | succ d ih =>
    rw [Deg]
    intro a
    obtain ⟨Q,hq,eq⟩ := difference P a
    have he : inc (fun x => eval x P) a = fun x => eval x Q := funext fun x => (eq x).symm
    rw [he]
    exact ih Q (by omega)

lemma rep_closed [Nontrivial (ZMod p)] : ClosedUnderInc (represented (p := p) (n := n)) := by
  constructor
  · rintro r g ⟨P,hp,he⟩
    rw [← funext he]
    exact deg_eval P hp
  rintro r g ⟨P,hp,he⟩ a
  obtain ⟨Q,hq,eq⟩ := difference P a
  exact ⟨Q,by omega,fun x => by rw [eq,he,he]; rfl⟩

lemma rank_from_entries {b : ℕ} (P : Poly p n)
    (T : Finset (Entry (d+2) d (represented (p := p) (n := n)))) (ht : T.card ≤ b)
    (h : ∀ x y, (∀ e ∈ T, e.g x = e.g y) → eval x P = eval y P) :
    HasRankAtMost P (d+1) b := by
  classical
  let e := (Fintype.equivFin ↥T).symm
  choose Q hq eq using fun i => (e i).val.hg
  let A := fun x => fun i => eval x (Q i)
  have sep (x y) (hxy : A x = A y) : eval x P = eval y P := by
    refine h x y fun a ha => ?_
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
    have hh : eval x (Q i) = eval y (Q i) := congrFun hxy i
    rwa [eq,eq,hi] at hh
  have dec (v : Fin (Fintype.card ↥T) → ZMod p) : ∃ b, ∀ x, A x = v → eval x P = b := by
    by_cases hv : ∃ x, A x = v
    · obtain ⟨y,rfl⟩ := hv
      exact ⟨eval y P,fun x hxy => sep x y hxy⟩
    exact ⟨0,fun x hx => False.elim (hv ⟨x,hx⟩)⟩
  choose B hb using dec
  exact ⟨_,by rw [Fintype.card_coe]; exact ht,Q,B,
    fun i => Nat.lt_succ_of_le ((hq i).trans (e i).val.hr),fun x => hb _ _ rfl⟩

theorem exact_upgrade [NeZero p] (hp : p.Prime) (hd : 0 < d) : ExactUpgrade p d := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  cases d with
  | zero => omega
  | succ d =>
    refine ⟨eps (d+2),by unfold eps; positivity,fun m => ?_⟩
    obtain ⟨b,hb⟩ := recover hp (weak_inverse hp d) m
    refine ⟨b,fun n _ P hP Q B hQ hB => ?_⟩
    let A := fun x => fun i => eval x (Q i)
    let E := fun x => if eval x P ≠ B (A x) then (1:ℝ) else 0
    have hE : av E ≤ eps (d+2) := by
      have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
      unfold av E
      rw [sum_boole,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,div_le_iff₀
        (by positivity)]
      exact hB
    have he (x) (hx : E x < 1) : eval x P = B (A x) := by
      by_contra hne
      simp [E,hne] at hx
    obtain ⟨T,ht,h⟩ := hb _ _ rep_closed _ (deg_eval P hP.le)
      (fun i x => eval x (Q i)) (fun i => ⟨Q i,Nat.le_of_lt_succ (hQ i),fun _ => rfl⟩)
      E (fun x => by unfold E; split <;> norm_num) hE (fun x y hx hy hxy =>
        (he x hx).trans ((congrArg B (funext hxy)).trans (he y hy).symm))
    exact rank_from_entries P T ht h

theorem main_of_inverse
    (high : ∀ p k : ℕ, ∀ hp : p.Prime, 2 ≤ k → k + 1 < p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      InverseBound p k) : type_of% @OMA.S_mo_373935.main := by
  apply main_of_bounds _ high
  intro p d hp hd _
  have : NeZero p := ⟨hp.ne_zero⟩
  exact exact_upgrade hp (by omega)

end MO373935

open Finset
namespace MO373935

section
open scoped Classical

variable {V W : Type} [Fintype V] [AddCommGroup V] [AddCommGroup W]

noncomputable def idx (f : V → W) := (univ.image f).card
noncomputable def kerSet (f : V → W) := univ.filter fun y => f y = 0

omit [AddCommGroup V] in
lemma in_ker (f : V → W) (x) : x ∈ kerSet f ↔ f x = 0 := by simp [kerSet]

lemma idx_ker (f : V → W) (h : ∀ x y, f (x+y) = f x + f y) :
    idx f * (kerSet f).card = Fintype.card V := by
  have hc (w) (hw : w ∈ univ.image f) :
      (univ.filter fun x => f x = w).card = (kerSet f).card := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    apply card_bij' (fun x _ => x-z) (fun x _ => x+z)
    · intro x hx
      rw [in_ker]
      have he := h (x-z) z
      rw [sub_add_cancel,(mem_filter.mp hx).2] at he
      exact add_right_cancel (he.symm.trans (zero_add _).symm)
    · intro x hx
      simp [h,(in_ker f x).mp hx]
    · intro x _; exact sub_add_cancel _ _
    · intro x _; exact add_sub_cancel_right _ _
  calc
    _ = ∑ _ ∈ univ.image f, (kerSet f).card := by simp [idx]
    _ = ∑ w ∈ univ.image f, ∑ x, if f x = w then 1 else 0 := by
      refine sum_congr rfl fun w hw => ?_
      rw [sum_boole, Nat.cast_id,hc w hw]
    _ = _ := by
      rw [sum_comm]
      simp

omit [AddCommGroup W] in
lemma idx_pos (f : V → W) : 0 < idx f :=
  card_pos.mpr ⟨f 0,mem_image_of_mem _ (mem_univ _)⟩

omit [AddCommGroup V] in
lemma idx_diff (f g : V → W) :
    idx (fun x => f x - g x) ≤ idx f * idx g := by
  unfold idx
  rw [← card_product]
  apply card_le_card_of_surjOn (fun z : W × W => z.1 - z.2)
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact ⟨(f x,g x),mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩,rfl⟩

omit [AddCommGroup V] [AddCommGroup W] in
lemma idx_mono (f : V → W) (g : V → W) (h : ∀ x y, f x = f y → g x = g y) :
    idx g ≤ idx f := by
  choose r hr using fun w : ↥(univ.image f) => (show ∃ x, f x = w.val from by
    obtain ⟨x,_,hx⟩ := mem_image.mp w.property; exact ⟨x,hx⟩)
  have he : univ.image g ⊆ univ.image (fun w => g (r w)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨⟨f x,mem_image_of_mem _ hx⟩,mem_univ _,h _ _ (hr _)⟩
  exact (card_le_card he).trans (card_image_le.trans (by rw [card_univ,Fintype.card_coe]; exact le_rfl))

lemma idx_drop (f g : V → W) (hf : ∀ x y, f (x+y) = f x + f y)
    (hg : ∀ x y, g (x+y) = g x + g y) (hs : kerSet f ⊆ kerSet g)
    (hne : ¬kerSet g ⊆ kerSet f) : 2 * idx g ≤ idx f := by
  obtain ⟨a,ha,hna⟩ := not_subset.mp hne
  have h : (kerSet f).card ≤ (kerSet g \ kerSet f).card := by
    refine card_le_card_of_injOn (fun x => x+a) ?_ (fun _ _ _ _ e => add_right_cancel e)
    intro x hx
    exact mem_sdiff.mpr ⟨(in_ker _ _).mpr (by rw [hg,(in_ker _ _).mp (hs hx),
      (in_ker _ _).mp ha,zero_add]),fun hb => hna ((in_ker _ _).mpr
      (by simpa only [hf,(in_ker _ _).mp hx,zero_add] using (in_ker _ _).mp hb))⟩
  rw [card_sdiff_of_subset hs] at h
  have he := idx_ker f hf
  have hp : 0 < (kerSet f).card :=
    card_pos.mpr ⟨0,(in_ker _ _).mpr (by simpa using (hf 0 0).symm)⟩
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [he,← idx_ker g hg,mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := card_le_card hs; omega)
end

end MO373935

open Finset
namespace MO373935

variable {p n m : ℕ}

def lin (f : Vec p n → ZMod p) := ∀ x y, f (x+y) = f x + f y

lemma linear_mul [NeZero p] {f : Vec p n → ZMod p} (h : lin f) (c : ZMod p) (x : Vec p n) :
    f (c • x) = c * f x := by
  let g : Vec p n →+ ZMod p := {
    toFun := f
    map_zero' := by simpa using (h 0 0).symm
    map_add' := h }
  have he : c.val • x = c • x := by
    ext i
    simp [nsmul_eq_mul]
  rw [← he]
  change g _ = c * g x
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

inductive Cut (p n : ℕ) : ℕ → (Vec p n → Vec p n) → Prop
  | start : Cut p n 0 id
  | more {r P} (h : Cut p n r P) (L : Vec p n → ZMod p) (hl : lin L) (v : Vec p n) :
      Cut p n (r+1) (fun x => P x - L x • v)

lemma Cut.add {P} (h : Cut p n m P) (x y) : P (x+y) = P x + P y := by
  induction h with
  | start => rfl
  | more _ L hl v ih => dsimp only; rw [ih,hl,add_smul]; abel

lemma cut_list [NeZero p] (hp : p.Prime) (L : Fin m → Vec p n → ZMod p) (hl : ∀ i, lin (L i)) :
    ∃ a ≤ m, ∃ P, Cut p n a P ∧ ∀ x i, L i (P x) = 0 := by
  induction m with
  | zero => exact ⟨0,le_rfl,id,.start,fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a,ha,P,hP,he⟩ := ih (fun i => L i.succ) (fun i => hl _)
    by_cases hz : ∀ x, L 0 (P x) = 0
    · exact ⟨a,by omega,P,hP,fun x i => Fin.cases (hz x) (he x) i⟩
    push Not at hz
    obtain ⟨y,hy⟩ := hz
    let c := (L 0 (P y))⁻¹
    let M := fun x => L 0 (P x) * c
    have hm : lin M := fun x z => by unfold M; rw [hP.add,hl 0,add_mul]
    refine ⟨a+1,by omega,_,.more hP M hm (P y),fun x i => ?_⟩
    have e := hl i (P x - M x • P y) (M x • P y)
    rw [sub_add_cancel,linear_mul (hl i)] at e
    apply add_right_cancel (b := M x * L i (P y))
    rw [← e,zero_add]
    refine Fin.cases ?_ (fun j => ?_) i
    · unfold M c
      rw [mul_assoc,mul_comm (L 0 (P y))⁻¹,ZMod.mul_inv_of_unit _ (prime_unit hp hy),mul_one]
    · rw [he,he,mul_zero]

variable [NeZero p]

lemma cut_kernel (hp : p.Prime) (B : Vec p n → Vec p n → ZMod p)
    (hB : ∀ x y, B (x+y) = B x + B y) (hs : idx B ≤ 2^m) :
    ∃ a ≤ m+1, ∃ P, Cut p n a P ∧ ∀ x, B (P x) = 0 := by
  classical
  let L := fun i x => B x i
  have hl (i) : lin (L i) := fun x y => congrFun (hB x y) i
  have hk (x) (hx : x ∈ kerSet B) (i) : L i x = 0 := congrFun ((in_ker _ _).mp hx) i
  have ht : (univ : Finset (Vec p n)).card < 2^(m+1) * (kerSet B).card := by
    rw [card_univ,← idx_ker B hB]
    have hc : 0 < (kerSet B).card :=
      card_pos.mpr ⟨0,(in_ker _ _).mpr (by simpa using (hB 0 0).symm)⟩
    exact Nat.mul_lt_mul_of_pos_right (hs.trans_lt (by rw [pow_succ]; have := idx_pos B; omega)) hc
  obtain ⟨r,hr,j,hj⟩ := compress L hl _ hk (m+1) univ (subset_univ _) (by simp) ht
  obtain ⟨a,ha,P,hP,he⟩ := cut_list hp (fun i => L (j i)) fun _ => hl _
  exact ⟨a,ha.trans hr,P,hP,fun x => funext (hj _ (mem_univ _) (he x))⟩

end MO373935

open Finset
namespace MO373935

variable {p n : ℕ}

def bil (B : Vec p n → Vec p n → ZMod p) :=
  (∀ x y, B (x+y) = B x + B y) ∧ ∀ x, lin (B x)

lemma bil.flip {B : Vec p n → Vec p n → ZMod p} (h : bil B) :
    bil (fun x y => B y x) :=
  ⟨fun x y => funext fun z => h.2 z x y,fun z x y => congrFun (h.1 x y) z⟩

lemma bil.count [NeZero p] (hp : p.Prime) (hn : 0 < n) {B : Vec p n → Vec p n → ZMod p}
    (h : bil B) : (∑ x, ∑ y, eqv (B x y) 0) =
      (kerSet B).card * ((p:ℝ)^n - p^(n-1)) + Fintype.card (Vec p n) * (p:ℝ)^(n-1) := by
  classical
  have he (x) : ∑ y, eqv (B x y) 0 =
      (if B x = 0 then (p:ℝ)^n - p^(n-1) else 0) + (p:ℝ)^(n-1) := by
    by_cases hz : B x = 0
    · simp [hz,eqv,ZMod.card]
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hz
    rw [if_neg hz,zero_add]
    exact balanced hp hn (B x) y (B x y) hy (fun z => by rw [h.2 x,add_sub_cancel_left]) 0
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  rw [show (univ.filter fun x => B x = 0) = kerSet B by ext; simp [in_ker]]

lemma bil.symm_idx [NeZero p] (hp : p.Prime) (hn : 0 < n)
    {B : Vec p n → Vec p n → ZMod p} (h : bil B) :
    idx (fun x y => B y x) = idx B := by
  have hh := h.count hp hn
  rw [sum_comm,h.flip.count hp hn] at hh
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (p:ℝ)^n - p^(n-1) ≠ 0 := sub_ne_zero.mpr
    (pow_lt_pow_right₀ pp (show n-1<n by omega)).ne'
  have he : (kerSet (fun x y => B y x)).card = (kerSet B).card := by
    exact_mod_cast mul_right_cancel₀ ht (add_right_cancel hh)
  have hf := idx_ker (fun x y => B y x) h.flip.1
  rw [he,← idx_ker B h.1] at hf
  exact Nat.eq_of_mul_eq_mul_right (card_pos.mpr
    ⟨0,(in_ker _ _).mpr (by simpa using (h.1 0 0).symm)⟩) hf

set_option maxHeartbeats 600000 in
lemma pivot [NeZero p] {A B : Vec p n → Vec p n → ZMod p} (ha : bil A) (hb : bil B)
    (P Q : Vec p n → Vec p n) (hp : ∀ x, A (P x) = 0) (hq : ∀ z x, A x (Q z) = 0)
    (x : Vec p n) (hx : A x ≠ 0) :
    2 * idx (fun y z => B (P y) (Q z)) ≤ max (idx B) (idx (B+A)) := by
  classical
  let _ : DecidableEq (Vec p n → ZMod p) := Classical.typeDecidableEq _
  let F := fun y z => B y (Q z)
  let S := univ.image fun y => F (P y)
  have hf (u v) : F (u+v) = F u + F v := funext fun z => congrFun (hb.1 u v) _
  have hs : S ⊆ univ.image F := by
    intro a h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_univ _)
  have hd : idx (fun y z => B (P y) (Q z)) ≤ idx F := card_le_card hs
  have h₁ : kerSet B ⊆ kerSet F := fun y hy => (in_ker _ _).mpr
    (funext fun z => congrFun ((in_ker _ _).mp hy) (Q z))
  have h₂ : kerSet (B+A) ⊆ kerSet F := by
    intro y hy
    rw [in_ker] at hy ⊢
    exact funext fun z => by simpa [F,hq] using congrFun hy (Q z)
  by_cases e : kerSet F ⊆ kerSet B
  case neg =>
    exact (Nat.mul_le_mul_left _ hd).trans ((idx_drop _ _ hb.1 hf h₁ e).trans (le_max_left _ _))
  by_cases e' : kerSet F ⊆ kerSet (B+A)
  case neg =>
    have hh (u v) : (B+A) (u+v) = (B+A) u + (B+A) v := by
      simp only [Pi.add_apply,hb.1,ha.1]; abel
    exact (Nat.mul_le_mul_left _ hd).trans ((idx_drop _ _ hh hf h₂ e').trans (le_max_right _ _))
  have hu : S.card ≤ (univ.image F \ S).card := by
    refine card_le_card_of_injOn (fun a => a + F x) ?_ (fun _ _ _ _ h => add_right_cancel h)
    intro a h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨P y + x,mem_univ _,hf _ _⟩,?_⟩
    intro h'
    obtain ⟨z,_,hz⟩ := mem_image.mp h'
    let w := P y + x - P z
    have hw : w ∈ kerSet F := by
      rw [in_ker]
      apply add_right_cancel (b := F (P z))
      rw [← hf,sub_add_cancel,hf,zero_add,hz]
    have h₃ := (in_ker _ _).mp (e' hw)
    rw [Pi.add_apply,(in_ker _ _).mp (e hw),zero_add] at h₃
    have h₄ := ha.1 w (P z)
    rw [h₃,hp,zero_add,show w + P z = P y + x from sub_add_cancel _ _,ha.1,hp,zero_add] at h₄
    exact hx h₄
  rw [card_sdiff_of_subset hs] at hu
  have hle : 2 * S.card ≤ idx F := by
    change S.card ≤ idx F - S.card at hu
    omega
  exact hle.trans ((idx_mono B F (fun u v h => funext fun z => congrFun h (Q z))).trans
    (le_max_left _ _))

end MO373935

open Finset
namespace MO373935

variable {p n b : ℕ}

abbrev Tr (p n : ℕ) := Vec p n → Vec p n → Vec p n → ZMod p

def tri (T : Tr p n) :=
  (∀ u v, T (u+v) = T u + T v) ∧
  (∀ x u v, T x (u+v) = T x u + T x v) ∧ ∀ x y, lin (T x y)

def slices (T : Tr p n) (b : ℕ) :=
  ∃ m ≤ b, ∃ (L : Fin m → Vec p n → ZMod p) (B : Fin m → Vec p n → Vec p n → ZMod p)
    (e : Fin m → Equiv.Perm (Fin 3)), (∀ i, lin (L i)) ∧
    (∀ i x y z, B i (x+y) z = B i x z + B i y z) ∧ (∀ i x, lin (B i x)) ∧
    ∀ u : Fin 3 → Vec p n, T (u 0) (u 1) (u 2) =
      ∑ i, L i (u (e i 0)) * B i (u (e i 1)) (u (e i 2))

lemma slices.mono {T : Tr p n} (h : slices T b) {a : ℕ} (ha : b ≤ a) : slices T a := by
  obtain ⟨m,hm,r⟩ := h
  exact ⟨m,hm.trans ha,r⟩

lemma slices.push {T U : Tr p n} (h : slices U b)
    (L : Vec p n → ZMod p) (B : Vec p n → Vec p n → ZMod p) (e : Equiv.Perm (Fin 3))
    (hl : lin L) (ha : ∀ x y z, B (x+y) z = B x z + B y z) (hb : ∀ x, lin (B x))
    (he : ∀ u : Fin 3 → Vec p n, T (u 0) (u 1) (u 2) =
      L (u (e 0)) * B (u (e 1)) (u (e 2)) + U (u 0) (u 1) (u 2)) : slices T (b+1) := by
  obtain ⟨m,hm,F,G,E,hF,hG,hG',ht⟩ := h
  refine ⟨m+1,by omega,Fin.cons L F,Fin.cons B G,Fin.cons e E,?_,?_,?_,?_⟩
  · intro i
    exact Fin.cases hl hF i
  · intro i
    exact Fin.cases ha hG i
  · intro i
    exact Fin.cases hb hG' i
  intro u
  rw [he,ht]
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma slices.partition {T : Tr p n} (h : slices T b) :
    PartitionBound (fun u => T (u 0) (u 1) (u 2) : Form p n 3) b := by
  obtain ⟨m,hm,F,G,E,hF,hG,hG',ht⟩ := h
  refine ⟨m,hm,fun _ => 1,fun _ => 2,fun _ => by norm_num,fun _ => by norm_num,
    fun i => finSumFinEquiv.trans (E i),fun i u => F i (u 0),fun i u => G i (u 0) (u 1),?_,?_,?_⟩
  · intro i
    simp only [Multi,Fin.cons_zero]
    exact ⟨fun x y _ => hF i x y,fun _ => trivial⟩
  · intro i
    simp only [Multi,Fin.cons_zero,show (1:Fin 2) = Fin.succ 0 by rfl,Fin.cons_succ]
    exact ⟨fun x y _ => hG i x y _,fun x => ⟨fun y z _ => hG' i x y z,fun _ => trivial⟩⟩
  exact ht

end MO373935

open Finset
namespace MO373935

variable {p n b m : ℕ} {P : Vec p n → Vec p n} {T : Tr p n}

lemma tri.pre (h : tri T) (hP : Cut p n m P) : tri (fun x => T (P x)) :=
  ⟨fun u v => by simp only [hP.add,h.1],fun _ => h.2.1 _,fun _ => h.2.2 _⟩

lemma tri.mid (h : tri T) (hP : Cut p n m P) : tri (fun x y => T x (P y)) := by
  refine ⟨fun u v => funext fun y => congrFun (h.1 u v) (P y),?_,fun x y => h.2.2 x (P y)⟩
  intro x u v
  simp only [hP.add,h.2.1]

lemma tri.post (h : tri T) (hP : Cut p n m P) : tri (fun x y z => T x y (P z)) := by
  refine ⟨fun u v => funext fun y => funext fun z => congrFun (congrFun (h.1 u v) y) (P z),
    fun x u v => funext fun z => congrFun (h.2.1 x u v) (P z),?_⟩
  intro x y u v
  dsimp only
  rw [hP.add,h.2.2 x y]

variable [NeZero p]

lemma lin.cut {f : Vec p n → ZMod p} (h : lin f) (x v : Vec p n) (a : ZMod p) :
    f x = a * f v + f (x - a • v) := by
  have e := h (a • v) (x - a • v)
  rwa [add_sub_cancel,linear_mul h] at e

lemma restore₁ (h : tri T) (hP : Cut p n m P) (hs : slices (fun x => T (P x)) b) :
    slices T (b+m) := by
  induction hP generalizing b with
  | start => exact hs
  | @more r Q _ L hl v ih =>
    rw [show b+(r+1) = b+1+r by omega]
    apply ih
    refine hs.push L (T v) (Equiv.refl _) hl
      (fun x y z => congrFun (h.2.1 v x y) z) (h.2.2 v) ?_
    intro u
    have hh : lin (fun x => T x (u 1) (u 2)) :=
      fun a b => congrFun (congrFun (h.1 a b) _) _
    exact hh.cut (Q (u 0)) v (L (u 0))

lemma restore₂ (h : tri T) (hP : Cut p n m P) (hs : slices (fun x y => T x (P y)) b) :
    slices T (b+m) := by
  induction hP generalizing b with
  | start => exact hs
  | @more r Q _ L hl v ih =>
    rw [show b+(r+1) = b+1+r by omega]
    apply ih
    refine hs.push L (fun x => T x v) (Equiv.swap 0 1) hl
      (fun x y z => congrFun (congrFun (h.1 x y) v) z) (fun x => h.2.2 x v) ?_
    intro u
    have hh : lin (fun y => T (u 0) y (u 2)) := fun a b => congrFun (h.2.1 _ a b) _
    exact hh.cut (Q (u 1)) v (L (u 1))

lemma restore₃ (h : tri T) (hP : Cut p n m P) (hs : slices (fun x y z => T x y (P z)) b) :
    slices T (b+m) := by
  induction hP generalizing b with
  | start => exact hs
  | @more r Q _ L hl v ih =>
    rw [show b+(r+1) = b+1+r by omega]
    apply ih
    refine hs.push L (fun y x => T x y v) (Equiv.swap 0 2) hl
      (fun x y z => congrFun (h.2.1 z x y) v)
      (fun y x z => congrFun (congrFun (h.1 x z) y) v) ?_
    intro u
    exact (h.2.2 (u 0) (u 1)).cut (Q (u 2)) v (L (u 2))

end MO373935

open Finset
namespace MO373935

variable {p n r : ℕ} [NeZero p] {T : Tr p n}

lemma uniform_slices (hp : p.Prime) (hn : 0 < n) (h : tri T)
    (hs : ∀ x, idx (T x) ≤ 2^r) : slices T (2*(r+1)^2) := by
  classical
  have step (m : ℕ) (T : Tr p n) (h : tri T) (hs : ∀ x, idx (T x) ≤ 2^m)
      (hz : ∃ x y, T x y ≠ 0) :
      ∃ U : Tr p n, tri U ∧ (∀ x, 2 * idx (U x) ≤ 2^m) ∧
        ∀ l, slices U l → slices T (l + 2*(m+1)) := by
    obtain ⟨a,y,hy⟩ := hz
    have ha : bil (T a) := ⟨h.2.1 a,h.2.2 a⟩
    obtain ⟨b,hb,P,hP,he⟩ := cut_kernel hp (T a) ha.1 (hs a)
    obtain ⟨c,hc,Q,hQ,hf⟩ := cut_kernel hp (fun z w => T a w z) ha.flip.1
      ((ha.symm_idx hp hn).trans_le (hs a))
    let U := fun x v w => T x (P v) (Q w)
    have hu (x) : 2 * idx (U x) ≤ 2^m := by
      refine (pivot ha (show bil (T x) from ⟨h.2.1 x,h.2.2 x⟩) P Q he
        (fun z w => congrFun (hf z) w) y hy).trans (max_le (hs x) ?_)
      rw [← h.1]
      exact hs _
    refine ⟨U,(h.mid hP).post hQ,hu,fun l hh => ?_⟩
    exact (restore₂ h hP (restore₃ (h.mid hP) hQ hh)).mono (by omega)
  have hzero (W : Tr p n) (hz : ¬∃ x y, W x y ≠ 0) (l : ℕ) : slices W l := by
    push Not at hz
    exact ⟨0,Nat.zero_le _,Fin.elim0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),
        fun u => by rw [hz]; simp⟩
  induction r generalizing T with
  | zero =>
      by_cases hz : ∃ x y, T x y ≠ 0
      case neg => exact hzero _ hz _
      obtain ⟨U,_,hu,_⟩ := step 0 T h hs hz
      let a : Vec p n := 0
      have := hu a
      have := idx_pos (U a)
      omega
  | succ r ih =>
      by_cases hz : ∃ x y, T x y ≠ 0
      case neg => exact hzero _ hz _
      obtain ⟨U,ht,hu,hr⟩ := step _ T h hs hz
      have hv (x) : idx (U x) ≤ 2^r := by
        have := hu x
        rw [pow_succ] at this
        omega
      exact (hr _ (ih ht hv)).mono (by nlinarith)

end MO373935

open Finset
namespace MO373935

variable {V W : Type} [AddCommGroup V] [Fintype V] [AddCommGroup W]

lemma select_kernel (F : V → V → W)
    (h₁ : ∀ x y, F (x+y) = F x + F y) (h₂ : ∀ x y z, F x (y+z) = F x y + F x z)
    (R : ℕ) (h : Fintype.card V * Fintype.card V ≤ R * ∑ x, (kerSet (F x)).card) :
    ∃ y, idx (fun x => F x y) ≤ 2*R ∧ ∀ x, F x y = 0 → idx (F x) ≤ (4*R)^2 := by
  classical
  let N := Fintype.card V
  let K := fun y => kerSet (fun x => F x y)
  have swap (f : V → ℕ) :
      ∑ y, ∑ x ∈ K y, f x = ∑ x, (kerSet (F x)).card * f x := by
    unfold K kerSet
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter,sum_const,smul_eq_mul]
  have ht : ∑ y, (K y).card = ∑ x, (kerSet (F x)).card := by
    simpa using swap (fun _ => 1)
  have he : ∑ y, (N + ∑ x ∈ K y, idx (F x)) ≤ ∑ y, 2*R*(K y).card := by
    rw [sum_add_distrib,swap (fun x => idx (F x)),← mul_sum,ht]
    simp_rw [mul_comm (kerSet (F _)).card,idx_ker _ (h₂ _)]
    rw [sum_const,card_univ,smul_eq_mul,mul_assoc]
    unfold N
    omega
  obtain ⟨y,_,hy⟩ := exists_le_of_sum_le univ_nonempty he
  have hky (x z) : F (x+z) y = F x y + F z y := congrFun (h₁ x z) _
  have h0 : F 0 y = 0 := by simpa using (hky 0 0).symm
  have hn : (K y).Nonempty := ⟨0,(in_ker _ _).mpr h0⟩
  refine ⟨y,Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr hn),?_⟩
  · change idx (fun x => F x y) * (kerSet (fun x => F x y)).card ≤ _
    rw [idx_ker (fun x => F x y) hky]
    exact (Nat.le_add_right _ _).trans hy
  intro x hx
  have shift : ∑ z ∈ K y, idx (F (z+x)) = ∑ z ∈ K y, idx (F z) := by
    refine sum_bij' (fun z _ => z+x) (fun z _ => z-x) ?_ ?_
      (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)
    · intro z hz
      exact (in_ker _ _).mpr (by rw [hky,hx,add_zero]; exact (in_ker (fun x => F x y) z).mp hz)
    · intro z hz
      have h' := hky (z-x) x
      rw [sub_add_cancel,hx,add_zero] at h'
      exact (in_ker _ _).mpr (h'.symm.trans ((in_ker (fun x => F x y) z).mp hz))
  have hh : ∑ z ∈ K y, (idx (F (z+x)) + idx (F z)) ≤ ∑ _ ∈ K y, 4*R := by
    rw [sum_add_distrib,shift,sum_const,smul_eq_mul,mul_comm (K y).card,mul_assoc]
    rw [mul_assoc] at hy
    omega
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le hn hh
  have hd := idx_diff (F (z+x)) (F z)
  rw [h₁,show (fun u => (F z + F x) u - F z u) = F x by ext; simp] at hd
  rw [h₁] at hz
  rw [sq]
  exact hd.trans (Nat.mul_le_mul (by omega) (by omega))

end MO373935

open Finset
namespace MO373935

variable {p n r : ℕ} [NeZero p]

def curry3 (T : Form p n 3) : Tr p n :=
  fun x y z => T (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)))

omit [NeZero p] in
lemma curry3_tri (T : Form p n 3) (h : Multi 3 T) : tri (curry3 T) := by
  simp only [Multi] at h
  exact ⟨fun u v => funext fun y => funext fun z => h.1 u v _,
    fun x u v => funext fun z => (h.2 x).1 u v _,
    fun x y u v => ((h.2 x).2 y).1 u v _⟩

lemma cubic_density (T : Form p n 3) (h : 1 / (2:ℝ)^r ≤ nullProb 2 T) :
    Fintype.card (Vec p n) * Fintype.card (Vec p n) ≤ 2^r * ∑ x, (kerSet (curry3 T x)).card := by
  classical
  have e (x : Vec p n) :
      nullProb 1 (fun u => T (Fin.cons x u)) = (kerSet (curry3 T x)).card / (p:ℝ)^n := by
    rw [nullProb,avg]
    congr 1
    calc
      _ = ∑ y : Vec p n, if y ∈ kerSet (curry3 T x) then (1:ℝ) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [nullProb]
        have he : y ∈ kerSet (curry3 T x) ↔ ∀ z, curry3 T x y z = 0 :=
          (in_ker _ _).trans funext_iff
        simp only [he,curry3]
      _ = _ := by simp
  rw [nullProb,avg] at h
  simp_rw [e] at h
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  simp only [div_eq_mul_inv,← sum_mul] at h
  rw [← div_eq_mul_inv,← div_eq_mul_inv,← div_eq_mul_inv,div_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ ((2:ℝ)^r)] at h
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact_mod_cast h

theorem inverse_two (hp : p.Prime) : InverseBound p 2 := by
  refine ⟨60,2,fun r n hn T h ht => ?_⟩
  let F := curry3 T
  have hf : tri F := curry3_tri _ h
  obtain ⟨y,hy,hh⟩ := select_kernel F hf.1 hf.2.1 (2^r) (cubic_density T ht)
  have he (a b) : F (a+b) y = F a y + F b y := congrFun (hf.1 a b) y
  rw [← pow_succ'] at hy
  obtain ⟨s,hs,P,hP,hk⟩ := cut_kernel hp (fun x => F x y) he hy
  have hm (x) : idx (F (P x)) ≤ 2^((r+2)*2) := by
    rw [pow_mul,pow_add,mul_comm (2^r)]
    exact hh (P x) (hk x)
  have hh' := restore₁ hf hP (uniform_slices hp hn (hf.pre hP) hm)
  have eq : T = (fun u => F (u 0) (u 1) (u 2) : Form p n 3) := by
    funext u
    unfold F curry3
    apply congrArg T
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun e => Fin.elim0 e) l) j) i
    all_goals rfl
  rw [eq]
  exact (hh'.mono (show _ ≤ 60 * (1+r)^2 by nlinarith)).partition

end MO373935

open Finset
namespace MO373935

open MvPolynomial OMA.S_mo_373935

theorem all_qualitative (p d : ℕ) [NeZero p] (hp : p.Prime) (hd : 0 < d) :
    ∃ R : ℝ → ℕ, ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
      ∀ P : Poly p n, P.totalDegree = d →
        ¬HasRankAtMost P d (R δ) → IsEquidistributed P δ := by
  obtain ⟨ε, he, h⟩ := exact_upgrade hp hd
  choose r hr using h
  refine ⟨fun δ => r (sampleSize p δ ε), ?_⟩
  intro δ hδ n hn P hP hrank
  by_contra bad
  obtain ⟨Q, B, hQ, hB⟩ := approximate hp hn P (hP.symm ▸ hd) hδ he bad
  exact hrank (hr _ n hn P hP Q B (by rwa [← hP]) hB)

theorem verified_range (p d : ℕ) [NeZero p] (hp : p.Prime) (hd : 0 < d)
    (h : d ≤ 3 ∨ p ≤ d) : Target p d := by
  by_cases hle : p ≤ d
  · exact qualitative hp hd hle (exact_upgrade hp hd)
  by_cases h2 : d ≤ 2
  · exact degree_le_two p d hp hd h2
  have he : d = 3 := by omega
  subst d
  exact quantitative hp (by omega) (polynomial_split_of_inverse hp (inverse_two hp))

theorem main_of_higher
    (high : ∀ p k : ℕ, ∀ hp : p.Prime, 3 ≤ k → k + 1 < p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      InverseBound p k) : type_of% @OMA.S_mo_373935.main := by
  apply main_of_inverse
  intro p k hp hk hlt
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h : 3 ≤ k
  · exact high p k hp h hlt
  have he : k = 2 := by omega
  subst k
  exact inverse_two hp

end MO373935

open Finset
namespace MO373935

section
open scoped Classical
variable {V W Y : Type} [AddCommGroup V] [Fintype V] [AddCommGroup W]
    [Fintype Y] [Nonempty Y]

noncomputable def zerosOf (f : Y → W) := univ.filter fun y => f y = 0

lemma dense_kernel (F : V → Y → W) (h₁ : ∀ x y, F (x+y) = F x + F y)
    (R : ℕ) (h : Fintype.card V * Fintype.card Y ≤ R * ∑ x, (zerosOf (F x)).card) :
    ∃ y, idx (fun x => F x y) ≤ 2*R ∧ ∀ x, F x y = 0 →
      ∃ a b, x = a+b ∧ Fintype.card Y ≤ 4*R*(zerosOf (F a)).card ∧
        Fintype.card Y ≤ 4*R*(zerosOf (F b)).card := by
  let N := Fintype.card V
  let M := Fintype.card Y
  let K := fun y => kerSet (fun x => F x y)
  let cost := fun x => if M ≤ 4*R*(zerosOf (F x)).card then 0 else 4*R
  have swap (f : V → ℕ) :
      ∑ y, ∑ x ∈ K y, f x = ∑ x, (zerosOf (F x)).card * f x := by
    unfold K kerSet zerosOf
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter,sum_const,smul_eq_mul]
  have ht : ∑ y, (K y).card = ∑ x, (zerosOf (F x)).card := by
    simpa using swap (fun _ => 1)
  have he : ∑ y, (N + ∑ x ∈ K y, cost x) ≤ ∑ y, 2*R*(K y).card := by
    rw [sum_add_distrib,swap,← mul_sum,ht]
    have hb : ∑ x, (zerosOf (F x)).card * cost x < N*M := by
      rw [show N*M = ∑ _ : V, M by simp [N]]
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro x _
      unfold cost
      split
      · rw [mul_zero]; exact Fintype.card_pos
      rw [mul_comm]
      exact lt_of_not_ge (by assumption)
    rw [sum_const,card_univ,smul_eq_mul,mul_comm _ N,mul_assoc]
    unfold N M at *
    omega
  obtain ⟨y,_,hy⟩ := exists_le_of_sum_le univ_nonempty he
  have hky (x z) : F (x+z) y = F x y + F z y := congrFun (h₁ x z) _
  have h0 : F 0 y = 0 := by simpa using (hky 0 0).symm
  have hn : (K y).Nonempty := ⟨0,(in_ker _ _).mpr h0⟩
  refine ⟨y,Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr hn),?_⟩
  · change idx (fun x => F x y) * (kerSet (fun x => F x y)).card ≤ _
    rw [idx_ker (fun x => F x y) hky]
    exact (Nat.le_add_right _ _).trans hy
  intro x hx
  have shift : ∑ z ∈ K y, cost (x-z) = ∑ z ∈ K y, cost z := by
    have he (z) (hz : z ∈ K y) : x-z ∈ K y := by
      have h' := hky (x-z) z
      rw [sub_add_cancel,hx,(in_ker (fun x => F x y) z).mp hz,add_zero] at h'
      exact (in_ker _ _).mpr h'.symm
    exact sum_bij' (fun z _ => x-z) (fun z _ => x-z) he he
      (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) (fun _ _ => rfl)
  obtain ⟨a,_,ha⟩ : ∃ a ∈ K y, cost (x-a) + cost a < 4*R := by
    apply exists_lt_of_sum_lt
    rw [sum_add_distrib,shift,sum_const,smul_eq_mul,mul_comm (K y).card,mul_assoc]
    rw [mul_assoc] at hy
    have : 0 < N := Fintype.card_pos
    omega
  refine ⟨a,x-a,(add_sub_cancel _ _).symm,?_⟩
  unfold cost at ha
  change M ≤ _ ∧ M ≤ _
  split at ha <;> split at ha <;> omega
end

end MO373935

open Finset
namespace MO373935

variable {p n k r : ℕ}

def linesOf : (k : ℕ) → Form p n (k+1) → Hops k (Vec p n) → Vec p n → ZMod p
  | 0,T,_,z => T (Fin.cons z Fin.elim0)
  | k+1,T,u,z => linesOf k (fun v => T (Fin.cons (u 0) v)) (fun i => u i.succ) z

lemma lines_add (k : ℕ) (S T : Form p n (k+1)) :
    linesOf k (S+T) = linesOf k S + linesOf k T := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext u z
    exact congrFun (congrFun (ih (fun v => S (Fin.cons (u 0) v))
      (fun v => T (Fin.cons (u 0) v))) (fun i => u i.succ)) z

variable [NeZero p]

lemma null_count (k : ℕ) (T : Form p n (k+1)) :
    nullProb k T = av (fun u => eqv (linesOf k T u) 0) := by
  classical
  induction k with
  | zero =>
    rw [nullProb]
    by_cases h : ∀ x, T (Fin.cons x Fin.elim0) = 0
    · simp [h,eqv,show ∀ u, linesOf 0 T u = 0 from fun _ => funext h,av_const]
    have hn (u) : linesOf 0 T u ≠ 0 := fun he => h (fun x => congrFun he x)
    simp [h,eqv,hn,av_const]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Vec p n)
    let f := fun u => eqv (linesOf (k+1) T u) 0
    have he : av f = av (fun z => f (e z)) := by
      unfold av
      rw [Fintype.card_congr e, Fintype.sum_equiv e (fun z => f (e z)) f (fun _ => rfl)]
    change _ = av f
    rw [he,av_prod,nullProb]
    simp_rw [ih]
    have hh (z : Vec p n × Hops k (Vec p n)) : f (e z) =
        eqv (linesOf k (fun v => T (Fin.cons z.1 v)) z.2) 0 := by
      have hz : linesOf (k+1) T (e z) = linesOf k (fun v => T (Fin.cons z.1 v)) z.2 := by
        funext x
        change linesOf (k+1) T (Fin.cons z.1 z.2) x = _
        simp only [linesOf,Fin.cons_zero,Fin.cons_succ]
      rw [← hz]
    simp only [hh]
    unfold avg av
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow]

lemma null_iff (T : Form p n (k+1)) :
    1 / (2:ℝ)^r ≤ nullProb k T ↔
      Fintype.card (Hops k (Vec p n)) ≤ 2^r * (zerosOf (linesOf k T)).card := by
  classical
  rw [null_count,av]
  have he : ∑ u, eqv (linesOf k T u) 0 = ((zerosOf (linesOf k T)).card : ℝ) := by
    unfold eqv
    rw [sum_boole]
    congr 2
    ext
    simp [zerosOf]
  have hc : (0:ℝ) < Fintype.card (Hops k (Vec p n)) := by exact_mod_cast Fintype.card_pos
  rw [he,div_le_div_iff₀ (by positivity) hc,one_mul,mul_comm]
  norm_cast

lemma null_fibers (T : Form p n (k+2)) (h : 1 / (2:ℝ)^r ≤ nullProb (k+1) T) :
    Fintype.card (Vec p n) * Fintype.card (Hops k (Vec p n)) ≤
      2^r * ∑ x, (zerosOf (linesOf k (fun u => T (Fin.cons x u)))).card := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Vec p n)
  have hh (z : Vec p n × Hops k (Vec p n)) :
      linesOf (k+1) T (e z) = linesOf k (fun u => T (Fin.cons z.1 u)) z.2 := by
    funext x
    change linesOf (k+1) T (Fin.cons z.1 z.2) x = _
    simp only [linesOf,Fin.cons_zero,Fin.cons_succ]
  have hc : (zerosOf (linesOf (k+1) T)).card =
      ∑ x, (zerosOf (linesOf k (fun u => T (Fin.cons x u)))).card := by
    let f := fun u => if linesOf (k+1) T u = 0 then 1 else (0:ℕ)
    have count {Y : Type} [Fintype Y] (g : Y → Vec p n → ZMod p) :
        ∑ v, (if g v = 0 then 1 else (0:ℕ)) = (zerosOf g).card := by
      rw [sum_boole,Nat.cast_id]
      apply congrArg Finset.card
      ext
      simp [zerosOf]
    calc
      _ = ∑ u, f u := (count _).symm
      _ = ∑ z, f (e z) := (Fintype.sum_equiv e _ f (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [f,hh]; exact sum_congr rfl fun x _ => count _
  have hh' := (null_iff _).mp h
  rw [hc,← Fintype.card_congr e,Fintype.card_prod] at hh'
  exact hh'

end MO373935

open Finset
namespace MO373935

variable {p n k a b : ℕ}

structure Piece (p n k : ℕ) where
  i : ℕ
  j : ℕ
  hi : i < k
  hj : j < k
  e : (Fin i ⊕ Fin j) ≃ Fin k
  L : Form p n i
  R : Form p n j
  hL : Multi i L
  hR : Multi j R

def Piece.evalForm (s : Piece p n k) (u : Hops k (Vec p n)) :=
  s.L (fun j => u (s.e (.inl j))) * s.R (fun j => u (s.e (.inr j)))

lemma pieces {T : Form p n k} :
    PartitionBound T a ↔ ∃ m ≤ a, ∃ F : Fin m → Piece p n k, ∀ u, T u = ∑ i, (F i).evalForm u := by
  constructor
  · rintro ⟨m,hm,I,J,hi,hj,e,L,R,hL,hR,h⟩
    exact ⟨m,hm,fun i => ⟨I i,J i,hi i,hj i,e i,L i,R i,hL i,hR i⟩,h⟩
  rintro ⟨m,hm,F,h⟩
  exact ⟨m,hm,fun i => (F i).i,fun i => (F i).j,fun i => (F i).hi,fun i => (F i).hj,
    fun i => (F i).e,fun i => (F i).L,fun i => (F i).R,fun i => (F i).hL,fun i => (F i).hR,h⟩

lemma PartitionBound.mono {T : Form p n k} (h : PartitionBound T a) (he : a ≤ b) :
    PartitionBound T b := by
  obtain ⟨m,hm,r⟩ := h
  exact ⟨m,hm.trans he,r⟩

lemma PartitionBound.add {S T : Form p n k} (h : PartitionBound S a) (g : PartitionBound T b) :
    PartitionBound (S+T) (a+b) := by
  obtain ⟨m,hm,F,hF⟩ := pieces.mp h
  obtain ⟨l,hl,G,hG⟩ := pieces.mp g
  refine pieces.mpr ⟨m+l,Nat.add_le_add hm hl,Fin.append F G,fun u => ?_⟩
  rw [Pi.add_apply,hF,hG,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

def front (P : Vec p n → Vec p n) (T : Form p n (k+1)) : Form p n (k+1) :=
  fun u => T (Fin.cons (P (u 0)) (Fin.tail u))

lemma multi_front {T : Form p n (k+1)} (h : Multi (k+1) T) {P}
    (hP : Cut p n a P) : Multi (k+1) (front P T) := by
  rw [Multi] at *
  have he (x) (u : Hops k (Vec p n)) : front P T (Fin.cons x u) = T (Fin.cons (P x) u) := by
    simp [front]
  simp_rw [he]
  exact ⟨fun x y u => by rw [hP.add,h.1],fun x => h.2 _⟩

lemma restore_front [NeZero p] {T : Form p n (k+1)} (hk : 0 < k)
    (h : Multi (k+1) T) {P} (hP : Cut p n a P) (hb : PartitionBound (front P T) b) :
    PartitionBound T (b+a) := by
  induction hP generalizing b with
  | start =>
    have he : front id T = T := funext fun u => by simp [front]
    rwa [he] at hb
  | @more r Q _ L hl v ih =>
    rw [show b+(r+1) = b+1+r by omega]
    apply ih
    obtain ⟨m,hm,F,hF⟩ := pieces.mp hb
    rw [Multi] at h
    let e := (finSumFinEquiv (m := 1) (n := k)).trans (finCongr (Nat.add_comm _ _))
    let G : Piece p n (k+1) := ⟨1,k,by omega,by omega,e,fun u => L (u 0),
      fun u => T (Fin.cons v u),by
        simp only [Multi,Fin.cons_zero]
        exact ⟨fun x y _ => hl x y,fun _ => trivial⟩,h.2 v⟩
    refine pieces.mpr ⟨m+1,by omega,Fin.cons G F,fun u => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← hF]
    have he : G.evalForm u = L (u 0) * T (Fin.cons v (Fin.tail u)) := by
      have h₁ : e (.inl 0) = 0 := rfl
      have h₂ (j : Fin k) : e (.inr j) = j.succ := by
        apply Fin.ext
        change 1 + j.val = j.val + 1
        omega
      simp only [G,Piece.evalForm,h₁,h₂]
      rfl
    rw [he]
    have hf : lin (fun x => T (Fin.cons x (Fin.tail u))) := fun x y => h.1 _ _ _
    exact hf.cut (Q (u 0)) v (L (u 0))

end MO373935

open Finset
namespace MO373935

variable {p k : ℕ} [NeZero p]

def UniformBound (p k : ℕ) :=
  ∃ C e : ℕ, ∀ m n : ℕ, 0 < n → ∀ T : Form p n (k+2), Multi (k+2) T →
    (∀ x, PartitionBound (fun u => T (Fin.cons x u) : Form p n (k+1)) m) →
    PartitionBound T (C * (1+m)^e)

lemma compose_bound (A a C e r : ℕ) :
    C * (1 + (A * (1 + (r+2))^a + A * (1 + (r+2))^a))^e + (r+2) ≤
      (C * (1 + 2*A*3^a)^e + 2) * (1+r)^(a*e+1) := by
  have hp : 1 ≤ (1+r)^a := by exact Nat.one_le_pow _ _ (by omega)
  have h : A * (1 + (r+2))^a ≤ A * (3 * (1+r))^a :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  rw [mul_pow] at h
  have he : 1 + (A * (1 + (r+2))^a + A * (1 + (r+2))^a) ≤
      (1 + 2*A*3^a) * (1+r)^a := by linarith
  rw [add_mul]
  refine Nat.add_le_add ?_ ?_
  · rw [mul_assoc C]
    refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left he _).trans ?_)
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  · have : 1+r ≤ (1+r)^(a*e+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 1+r by omega)
        (show 1 ≤ a*e+1 by omega)
    omega

theorem lift_inverse (hp : p.Prime) (ih : InverseBound p k) (hu : UniformBound p k) :
    InverseBound p (k+1) := by
  classical
  obtain ⟨A,a,hA⟩ := ih
  obtain ⟨C,e,hC⟩ := hu
  refine ⟨C * (1 + 2*A*3^a)^e + 2,a*e+1,fun r n hn T h ht => ?_⟩
  let G := fun x (u : Hops (k+1) (Vec p n)) => T (Fin.cons x u)
  let F := fun x => linesOf k (G x)
  have hg (x y) : G (x+y) = G x + G y := funext fun u => h.1 x y u
  have hf (x y) : F (x+y) = F x + F y := by unfold F; rw [hg,lines_add]
  obtain ⟨y,hy,hh⟩ := dense_kernel F hf (2^r) (null_fibers T ht)
  rw [← pow_succ'] at hy
  obtain ⟨s,hs,P,hP,hk⟩ := cut_kernel hp (fun x => F x y)
    (fun u v => congrFun (hf u v) y) hy
  let m := A * (1+(r+2))^a
  have good (x) (hx : Fintype.card (Hops k (Vec p n)) ≤ 4*2^r*(zerosOf (F x)).card) :
      PartitionBound (G x) m := by
    apply hA (r+2) n hn (G x) (h.2 x)
    apply (null_iff _).mpr
    rw [pow_add,mul_comm (2^r)]
    exact hx
  have hall (x) : PartitionBound (fun u => front P T (Fin.cons x u) : Form p n (k+1)) (m+m) := by
    obtain ⟨u,v,he,hu,hv⟩ := hh (P x) (hk x)
    have eq : (fun w => front P T (Fin.cons x w) : Form p n (k+1)) = G (P x) := by
      funext w
      simp [front,G]
    rw [eq,he,hg]
    exact (good u hu).add (good v hv)
  have hr := restore_front (Nat.succ_pos _) h hP (hC (m+m) n hn _ (multi_front h hP) hall)
  exact hr.mono ((Nat.add_le_add_left hs _).trans (compose_bound A a C e r))

theorem inverse_of_uniform (hp : p.Prime) (hk : 2 ≤ k)
    (hu : ∀ j, 2 ≤ j → j < k → UniformBound p j) : InverseBound p k := by
  induction k, hk using Nat.le_induction with
  | base => exact inverse_two hp
  | succ k hk ih =>
    exact lift_inverse hp (ih (fun j hj hj' => hu j hj (by omega))) (hu k hk (by omega))

theorem main_of_uniform
    (hu : ∀ p j : ℕ, p.Prime → 2 ≤ j → j+2 < p → UniformBound p j) :
    type_of% @OMA.S_mo_373935.main := by
  apply main_of_higher
  intro p k hp hk hlt
  have : NeZero p := ⟨hp.ne_zero⟩
  exact inverse_of_uniform hp (by omega) fun j hj hj' => hu p j hp hj (by omega)

end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

abbrev X (p n k : ℕ) := Hops k (Vec p n)
abbrev Test (p n k : ℕ) := X p n k → ZMod p

variable {W : Type} [AddCommGroup W] {i : Fin k} {s : Face k}

def Active (i : Fin k) (f : X p n k → W) :=
  ∀ x u v, f (update x i (u+v)) = f (update x i u) + f (update x i v)

def Idle (i : Fin k) (f : X p n k → W) :=
  ∀ x u, f (update x i u) = f x

def Shaped (s : Face k) (f : X p n k → W) :=
  (∀ i ∈ s, Active i f) ∧ ∀ i, i ∉ s → Idle i f

def Valid (s : Face k) (f : Test p n k) :=
  f 0 = 0 ∧ (∀ i, Active i f ∨ Idle i f) ∧ ∀ i, i ∉ s → Idle i f

def OK (D : Finset (Test p n k)) (x : X p n k) := ∀ f ∈ D, f x = 0

def System (s : Face k) (D : Finset (Test p n k)) := ∀ f ∈ D, Valid s f

lemma Active.zero {f : X p n k → W} (h : Active i f) (x) :
    f (update x i 0) = 0 := by simpa using (h x 0 0).symm

lemma freeze {f : X p n k → W} (h : Shaped s f) (i : Fin k) (v : Vec p n) :
    Shaped (s.erase i) (fun x => f (update x i v)) := by
  constructor
  · intro j hj x y z
    obtain ⟨hn,hs⟩ := mem_erase.mp hj
    simp only [update_comm hn]
    exact h.1 j hs _ _ _
  intro j hj x y
  by_cases he : j = i
  · subst j; simp
  simp only [update_comm he]
  exact h.2 j (fun a => hj (mem_erase.mpr ⟨he,a⟩)) _ _

omit [AddCommGroup W] in
lemma agrees {f : X p n k → W} (h : ∀ i, i ∉ s → Idle i f)
    (x y : X p n k) (he : ∀ i ∈ s, x i = y i) : f x = f y := by
  suffices ∀ t : Face k, (∀ i, i ∉ t → x i = y i) → f x = f y from this univ (by simp)
  intro t
  induction t using Finset.induction_on generalizing x with
  | empty =>
    intro ht
    rw [show x = y from funext fun i => ht i (by simp)]
  | @insert i t hi ih =>
    intro ht
    have hh : f (update x i (y i)) = f x := by
      by_cases ha : i ∈ s
      · rw [← he i ha,update_eq_self]
      exact h i ha x _
    rw [← hh]
    apply ih
    · intro j hj
      by_cases a : j = i
      · subst j; simp
      rw [update_of_ne a,he j hj]
    intro j hj
    by_cases a : j = i
    · subst j; simp
    rw [update_of_ne a,ht j (by simp [a,hj])]

variable [NeZero p] {D : Finset (Test p n k)}

lemma many_ok (h : System s D) (x : X p n k) (hx : OK D x) (i : Fin k) :
    ∃ S : Finset (Vec p n), Fintype.card (Vec p n) ≤ p^D.card * S.card ∧
      ∀ y ∈ S, OK D (update x i y) := by
  classical
  let L := fun y (f : ↥D) => f.val (update x i y) - f.val (update x i 0)
  have hl (a b) : L (a+b) = L a + L b := by
    funext f
    rcases (h _ f.property).2.1 i with ha | ha
    · simp [L,ha x a b,ha.zero]
    simp [L,ha x]
  refine ⟨kerSet L,?_,?_⟩
  · rw [← idx_ker L hl]
    apply Nat.mul_le_mul_right
    apply (card_le_univ _).trans
    simp [ZMod.card]
  intro y hy f hf
  have he := sub_eq_zero.mp (show L y ⟨f,hf⟩ = 0 from congrFun ((in_ker L y).mp hy) ⟨f,hf⟩)
  change f (update x i y) = f (update x i 0) at he
  rw [he]
  rcases (h f hf).2.1 i with ha | ha
  · exact ha.zero _
  rw [ha x,hx f hf]

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p]

noncomputable def mass {A : Type} [Fintype A] (B : A → Prop) :=
  ∑ x, if B x then 1 else (0:ℕ)

lemma mass_eq {A : Type} [Fintype A] (B : A → Prop) :
    mass B = (univ.filter B).card := by simp [mass]

lemma resample (i : Fin k) (f : X p n k → ℕ) :
    ∑ v, ∑ x, f (update x i v) = Fintype.card (Vec p n) * ∑ x, f x := by
  let e : Vec p n × X p n k ≃ Vec p n × X p n k :=
    ⟨fun z => (z.2 i,update z.2 i z.1),fun z => (z.2 i,update z.2 i z.1),
      fun z => by simp,fun z => by simp⟩
  have h := e.sum_comp (fun z => f z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  dsimp only at h
  rw [sum_const,card_univ,smul_eq_mul] at h
  exact h

lemma spread (s : Face k) (B : ℕ → X p n k → Prop) (M : ℕ)
    (h : ∀ t i, i ∈ s → ∀ x, B (t+1) x → Fintype.card (Vec p n) ≤
      M * mass (fun v => B t (update x i v)))
    (x : X p n k) (hx : B s.card x)
    (he : ∀ t y z, (∀ i ∈ s, y i = z i) → B t y → B t z) :
    Fintype.card (X p n k) ≤ M^s.card * mass (B 0) := by
  induction s using Finset.induction_on generalizing B x with
  | empty =>
    have hh (y) : B 0 y := he 0 x y (by simp) hx
    simp [mass,hh]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hx ⊢
    have H := h s.card i (mem_insert_self _ _) x hx
    have hh (v : Vec p n) :
        (if B s.card (update x i v) then 1 else (0:ℕ)) * Fintype.card (X p n k) ≤
        M^s.card * mass (fun y => B 0 (update y i v)) := by
      split
      case isFalse => simp
      case isTrue hv =>
        rw [one_mul]
        apply ih (fun t y => B t (update y i v)) _ x hv
        · intro t y z hy
          apply he
          intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · simp
          have hn : j ≠ i := fun e => hi (e ▸ hj)
          rw [update_of_ne hn,update_of_ne hn,hy j hj]
        intro t j hj y hy
        have hn : j ≠ i := fun e => hi (e ▸ hj)
        simp only [update_comm hn]
        exact h t j (mem_insert_of_mem hj) _ hy
    have hs := sum_le_sum (s := univ) fun v _ => hh v
    rw [← sum_mul,← mul_sum] at hs
    change mass _ * _ ≤ _ * ∑ v, ∑ y, (if B 0 (update y i v) then 1 else (0:ℕ)) at hs
    rw [resample i (fun y => if B 0 y then 1 else 0)] at hs
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card (Vec p n) from Fintype.card_pos)
    refine (Nat.mul_le_mul_right _ H).trans ?_
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ hs).trans ?_
    unfold mass
    rw [pow_succ']
    exact le_of_eq (by ring)

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p] {s : Face k} {D : Finset (Test p n k)}
    {W : Type} [AddCommGroup W]

lemma twice (S : Finset (Vec p n)) (x : Vec p n) (P : Vec p n → Prop)
    (h : ∀ y ∈ S, P y ∨ P (x+y)) : S.card ≤ 2 * mass P := by
  have hh : S ⊆ (univ.filter P) ∪ (univ.filter P).image (fun z => z-x) := by
    intro y hy
    rcases h y hy with ha | ha
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha⟩)
    exact mem_union_right _ (mem_image.mpr ⟨x+y,mem_filter.mpr ⟨mem_univ _,ha⟩,by abel⟩)
  rw [two_mul,mass_eq]
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

omit [NeZero p] in
lemma OK.congr {x y : X p n k} (hd : System s D) (h : OK D x)
    (he : ∀ i ∈ s, x i = y i) : OK D y := fun f hf =>
  (agrees (hd f hf).2.2 x y he).symm.trans (h f hf)

lemma fill (F : X p n k → Vec p n → W) (hf : Shaped s F) (hd : System s D)
    (r : ℕ) (small : (2*p^D.card)^s.card * mass (fun x => OK D x ∧ 2^r < idx (F x)) <
      Fintype.card (X p n k)) :
    ∀ x, OK D x → idx (F x) ≤ 2^(r*2^s.card) := by
  let B := fun (t : ℕ) x => OK D x ∧ 2^(r*2^t) < idx (F x)
  intro x hx
  by_contra! hb
  have hr : Fintype.card (X p n k) ≤ (2*p^D.card)^s.card * mass (B 0) := by
    refine spread s B _ ?_ x ⟨hx,hb⟩ ?_
    · intro t i hi y hy
      obtain ⟨S,hS,hY⟩ := many_ok hd y hy.1 i
      rw [mul_comm 2,mul_assoc]
      refine hS.trans (Nat.mul_le_mul_left _ (twice S (y i) _ ?_))
      intro z hz
      have ho : OK D (update y i (y i + z)) := by
        intro f h
        rcases (hd f h).2.1 i with ha | ha
        · rw [ha y,update_eq_self,hy.1 f h,hY z hz f h,zero_add]
        rw [ha y,hy.1 f h]
      by_contra! hn
      have hc := idx_diff (F (update y i (y i + z))) (F (update y i z))
      have he : (fun w => F (update y i (y i + z)) w - F (update y i z) w) = F y := by
        rw [hf.1 i hi y,update_eq_self]
        funext w
        simp
      rw [he] at hc
      apply hy.2.not_ge
      rw [pow_succ,← mul_assoc,mul_two,pow_add]
      exact hc.trans (Nat.mul_le_mul (le_of_not_gt fun h => hn.2 ⟨ho,h⟩)
        (le_of_not_gt fun h => hn.1 ⟨hY z hz,h⟩))
    intro t y z he hy
    exact ⟨OK.congr hd hy.1 he,by rw [← agrees hf.2 y z he]; exact hy.2⟩
  exact small.not_ge (by simpa [B] using hr)

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p] {W : Type} [AddCommGroup W]

lemma choose_axis (F : X p n k → Vec p n → W)
    (hf : ∀ x u v, F x (u+v) = F x u + F x v) (R A : ℕ) 
    (hd : Fintype.card (Vec p n) * Fintype.card (X p n k) ≤
      R * ∑ v, mass (fun x => F x v = 0)) :
    ∃ v, Fintype.card (X p n k) ≤ 2*R * mass (fun x => F x v = 0) ∧
      A * mass (fun x => F x v = 0 ∧ 2*R*A < idx (F x)) < Fintype.card (X p n k) := by
  let B := fun v x => F x v = 0 ∧ 2*R*A < idx (F x)
  let N := Fintype.card (X p n k)
  let M := Fintype.card (Vec p n)
  have hsmall : 2*R*A * (∑ v, mass (B v)) < N*M := by
    unfold mass
    rw [sum_comm,mul_sum,show N*M = ∑ _ : X p n k, M by simp [N]]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro x _
    by_cases h : 2*R*A < idx (F x)
    · have he : mass (fun v => B v x) = (kerSet (F x)).card := by
        rw [mass_eq]; simp [B,h,kerSet]
      change 2*R*A * mass (fun v => B v x) < M
      rw [he,show M = _ from (idx_ker (F x) (hf x)).symm]
      exact Nat.mul_lt_mul_of_pos_right h (card_pos.mpr
        ⟨0,(in_ker _ _).mpr (by simpa using (hf x 0 0).symm)⟩)
    simpa [B,h,M] using (Fintype.card_pos : 0 < Fintype.card (Vec p n))
  have hall : ∑ v, (N + 2*R*A * mass (B v)) < ∑ v, 2*R * mass (fun x => F x v = 0) := by
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,← mul_sum, mul_assoc 2 R (∑ v, mass (fun x => F x v = 0))]
    change M*N + _ < _
    change M*N ≤ _ at hd
    rw [mul_comm N M] at hsmall
    omega
  obtain ⟨v,_,hv⟩ := exists_lt_of_sum_lt hall
  have hh : mass (fun x => F x v = 0) ≤ N := by rw [mass_eq]; exact card_le_univ _
  refine ⟨v,(Nat.le_add_right _ _).trans hv.le,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 2*R)
  rw [← mul_assoc]
  exact ((Nat.le_add_left _ _).trans_lt hv).trans_le (Nat.mul_le_mul_left _ hh)

lemma axis_density (f : X p n k → W) (i : Fin k) (R : ℕ)
    (h : Fintype.card (X p n k) ≤ R * mass (fun x => f x = 0)) :
    Fintype.card (Vec p n) * Fintype.card (X p n k) ≤
      R * ∑ v, mass (fun x => f (update x i v) = 0) := by
  unfold mass
  rw [resample i (fun x => if f x = 0 then 1 else 0),mul_left_comm]
  exact Nat.mul_le_mul_left _ h

omit [NeZero p] in
lemma pbound (m : ℕ) : p^m ≤ 2^(p*m) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p] {s : Face k}

abbrev MapV (p n k : ℕ) := X p n k → Vec p n → ZMod p

lemma halve (F : MapV p n k) (hl : ∀ x, lin (F x)) (P : X p n k → Prop)
    (hn : ∀ x, P x → F x ≠ 0) :
    ∃ z, 2 * mass (fun x => P x ∧ F x z = 0) ≤ mass P := by
  have h : ∑ z, 2 * mass (fun x => P x ∧ F x z = 0) ≤ ∑ _ : Vec p n, mass P := by
    unfold mass
    rw [← mul_sum,sum_comm,sum_comm (f := fun (_ : Vec p n) x => if P x then 1 else (0:ℕ)),mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : P x
    · obtain ⟨z,hz⟩ := Function.ne_iff.mp (hn x hx)
      have hh : 2 ≤ idx (F x) := by
        have he : F x 0 = 0 := by simpa using (hl x 0 0).symm
        have hu : F x z ≠ F x 0 := by rw [he]; exact hz
        have hs : {F x z,F x 0} ⊆ univ.image (F x) := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact mem_image_of_mem _ (mem_univ _)
          rw [mem_singleton.mp hy]
          exact mem_image_of_mem _ (mem_univ _)
        have hc : 2 ≤ (univ.image (F x)).card := by simpa [hu] using card_le_card hs
        convert hc using 2
        exact congrArg Finset.card (by ext; simp)
      simp only [hx,true_and,sum_boole,Nat.cast_id,filter_true,card_univ]
      refine le_trans ?_ ( (Nat.mul_le_mul_right (kerSet (F x)).card hh).trans_eq
        (idx_ker _ (hl x)))
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro y hy
      exact (in_ker _ _).mpr (mem_filter.mp hy).2
    simp [hx]
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨z,hz⟩

lemma shrink (F : MapV p n k) (hf : Shaped s F) (hl : ∀ x, lin (F x))
    (hs : s.Nonempty) (r : ℕ) :
    ∃ D : Finset (Test p n k), System s D ∧ D.card ≤ r ∧
      (∀ x, F x = 0 → OK D x) ∧
      2^r * mass (fun x => OK D x ∧ F x ≠ 0) ≤ Fintype.card (X p n k) := by
  induction r with
  | zero =>
    refine ⟨∅,fun _ h => by simp at h,by simp,fun _ _ _ h => by simp at h,?_⟩
    rw [pow_zero,one_mul,mass_eq]
    exact card_le_univ _
  | succ r ih =>
    obtain ⟨D,hD,hc,ho,hh⟩ := ih
    obtain ⟨z,hz⟩ := halve F hl (fun x => OK D x ∧ F x ≠ 0) fun x h => h.2
    let f := fun x => F x z
    have hv : Valid s f := by
      obtain ⟨i,hi⟩ := hs
      have ha (j) (hj : j ∈ s) : Active j f := fun x a b => congrFun (hf.1 j hj x a b) z
      have hb (j) (hj : j ∉ s) : Idle j f := fun x a => congrFun (hf.2 j hj x a) z
      refine ⟨?_,fun j => (em (j ∈ s)).imp (ha j) (hb j),hb⟩
      simpa using (ha i hi).zero 0
    refine ⟨insert f D,?_,(card_insert_le _ _).trans (by omega),?_,?_⟩
    · intro g hg
      rcases mem_insert.mp hg with rfl | h
      · exact hv
      exact hD _ h
    · intro x hx g hg
      rcases mem_insert.mp hg with rfl | h
      · exact congrFun hx z
      exact ho x hx g h
    rw [pow_succ,mul_assoc]
    have eq : (fun x => OK (insert f D) x ∧ F x ≠ 0) =
        fun x => (OK D x ∧ F x ≠ 0) ∧ F x z = 0 := by
      funext x
      simp [OK,f,and_left_comm,and_comm]
    rw [eq]
    exact (Nat.mul_le_mul_left _ hz).trans hh

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p] {s : Face k}

def Covered (F : MapV p n k) (s : Face k) (m : ℕ) :=
  ∃ D : Finset (Test p n k), System s D ∧ D.card ≤ m ∧ ∀ x, OK D x → F x = 0

def DenseStep (p k j C : ℕ) [NeZero p] :=
  ∀ n (s : Face k), s.card = j → ∀ F : MapV p n k, Shaped s F → (∀ x, lin (F x)) →
    ∀ r : ℕ, Fintype.card (X p n k) ≤ 2^r * mass (fun x => F x = 0) →
    Covered F s (C*(r+1))

lemma thick {j C r : ℕ} (ih : DenseStep p k j C) (hs : s.card = j+1)
    (F : MapV p n k) (hf : Shaped s F) (hl : ∀ x, lin (F x))
    (hd : Fintype.card (X p n k) ≤ 2^r * mass (fun x => F x = 0))
    (i : Fin k) (hi : i ∈ s) :
    ∃ D : Finset (Test p n k), System (s.erase i) D ∧ D.card ≤ C*(r+2) ∧
      ∀ x, OK D x → idx (fun v => F (update x i v)) ≤ 2^((r+1+(1+p*(C*(r+2)))*j)*2^j) := by
  let G := fun x v => F (update x i v)
  let A := (1+p*(C*(r+2)))*j
  have hj : (s.erase i).card = j := by rw [card_erase_of_mem hi,hs]; omega
  obtain ⟨v,hv,hb⟩ := choose_axis G (hf.1 i hi) (2^r) (2^A) (axis_density F i _ hd)
  rw [← pow_succ'] at hv hb
  rw [← pow_add] at hb
  obtain ⟨D,hD,hc,he⟩ := ih n _ hj _ (freeze hf i v) (fun _ => hl _) _ hv
  refine ⟨D,hD,hc,?_⟩
  have hg : Shaped (s.erase i) G := by
    constructor
    · intro b h x y z
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      funext w
      simp only [G,Pi.add_apply,update_comm hne]
      exact hf.1 b hm _ _ _
    intro b h x y
    funext w
    by_cases e : b = i
    · subst b; simp [G]
    simp only [G,update_comm e]
    exact hf.2 b (fun a => h (mem_erase.mpr ⟨e,a⟩)) _ _
  have hle : (2*p^D.card)^(s.erase i).card ≤ 2^A := by
    rw [hj,show 2^A = (2*2^(p*(C*(r+2))))^j by rw [← pow_succ',add_comm _ 1,← pow_mul]]
    apply Nat.pow_le_pow_left
    exact Nat.mul_le_mul_left _ ((pbound _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)))
  have hh := fill G hg hD (r+1+A) (by
    refine lt_of_le_of_lt (Nat.mul_le_mul hle ?_) hb
    unfold mass
    apply sum_le_sum
    intro x _
    split
    · next hx => rw [if_pos (And.intro (he x hx.1) hx.2)]
    exact Nat.zero_le _)
  rw [hj] at hh
  exact hh

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p] {s : Face k} {D : Finset (Test p n k)}

lemma many_both (h : System s D) (x : X p n k) (hx : OK D x) (i : Fin k)
    (G : Vec p n → Vec p n → ZMod p) (hg : ∀ a b, G (a+b) = G a + G b) :
    ∃ S : Finset (Vec p n), Fintype.card (Vec p n) ≤ (p^D.card * idx G) * S.card ∧
      ∀ y ∈ S, OK D (update x i y) ∧ G y = 0 := by
  let L := fun y (f : ↥D) => f.val (update x i y) - f.val (update x i 0)
  let J := fun y => (L y,G y)
  have hl (a b) : J (a+b) = J a + J b := by
    refine Prod.ext ?_ (hg a b)
    funext f
    rcases (h _ f.property).2.1 i with ha | ha
    · simp [J,L,ha x a b,ha.zero]
    simp [J,L,ha x]
  refine ⟨kerSet J,?_,?_⟩
  · rw [← idx_ker J hl]
    apply Nat.mul_le_mul_right
    have hh : idx J ≤ Fintype.card (↥D → ZMod p) * idx G := by
      let _ : DecidableEq ((↥D → ZMod p) × (Vec p n → ZMod p)) := Classical.typeDecidableEq _
      let _ : DecidableEq (Vec p n → ZMod p) := Classical.typeDecidableEq _
      unfold idx
      rw [← card_univ,← card_product]
      apply card_le_card
      intro a ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp ha
      exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ y)⟩
    simpa [ZMod.card] using hh
  intro y hy
  have he := (in_ker J y).mp hy
  refine ⟨?_,congrArg Prod.snd he⟩
  intro f hf
  have ha : f (update x i y) - f (update x i 0) = 0 :=
    congrFun (congrArg Prod.fst he) ⟨f,hf⟩
  rw [sub_eq_zero.mp ha]
  rcases (h f hf).2.1 i with h' | h'
  · exact h'.zero _
  rw [h' x,hx f hf]

lemma remove_bad {b : ℕ} (F : MapV p n k) (hf : Shaped s F) (hl : ∀ x, lin (F x))
    (hs : s.Nonempty) (hD : System s D)
    (hb : ∀ i ∈ s, ∀ x, OK D x → idx (fun v => F (update x i v)) ≤ 2^b) :
    Covered F s (D.card + (p*D.card+b)*s.card+1) := by
  let m := (p*D.card+b)*s.card
  obtain ⟨E,hE,hc,ho,he⟩ := shrink F hf hl hs (m+1)
  refine ⟨D ∪ E,fun f h => (mem_union.mp h).elim (hD f) (hE f),
    (card_union_le _ _).trans (by omega),?_⟩
  let B := fun x => OK D x ∧ OK E x ∧ F x ≠ 0
  intro x hx
  by_contra hn
  have hu : B x := ⟨fun f h => hx f (mem_union_left _ h),
    fun f h => hx f (mem_union_right _ h),hn⟩
  have hh : Fintype.card (X p n k) ≤ (2^(p*D.card+b))^s.card * mass B := by
    refine spread s (fun _ => B) _ ?_ x hu ?_
    · intro t i hi y hy
      obtain ⟨S,hS,hY⟩ := many_both hD y hy.1 i (fun v => F (update y i v)) (hf.1 i hi y)
      rw [pow_add]
      refine hS.trans (Nat.mul_le_mul (Nat.mul_le_mul (pbound _) (hb i hi y hy.1)) ?_)
      rw [mass_eq]
      refine card_le_card_of_injOn (fun v => y i + v) ?_ (fun _ _ _ _ e => add_left_cancel e)
      intro v hv
      obtain ⟨hv',hz⟩ := hY v hv
      have eq : F (update y i (y i + v)) = F y := by
        rw [hf.1 i hi y,update_eq_self,hz,add_zero]
      have add (U) (h : System s U) (hy : OK U y) (hv : OK U (update y i v)) :
          OK U (update y i (y i + v)) := by
        intro f h'
        rcases (h _ h').2.1 i with ha | ha
        · rw [ha y,update_eq_self,hy f h',hv f h',zero_add]
        rw [ha y,hy f h']
      let _ : DecidablePred (fun v => B (update y i v)) := fun _ => Classical.propDecidable _
      exact mem_filter.mpr ⟨mem_univ _,add D hD hy.1 hv',
        add E hE hy.2.1 (ho _ hz),fun e => hy.2.2 (eq.symm.trans e)⟩
    intro t y z h hy
    exact ⟨OK.congr hD hy.1 h,OK.congr hE hy.2.1 h,by rw [← agrees hf.2 y z h]; exact hy.2.2⟩
  have hm : mass B ≤ mass (fun x => OK E x ∧ F x ≠ 0) := by
    unfold mass
    apply sum_le_sum
    intro y _
    split
    · next h => rw [if_pos h.2]
    exact Nat.zero_le _
  rw [← pow_mul] at hh
  have ht := hh.trans (Nat.mul_le_mul_left _ hm)
  rw [pow_succ',mul_assoc] at he
  have : 0 < Fintype.card (X p n k) := Fintype.card_pos
  unfold m at he
  omega

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p]

theorem dense_grid (p k j : ℕ) [NeZero p] : ∃ C, DenseStep p k j C := by
  induction j with
  | zero =>
    refine ⟨0,fun n s hs F hf _ r hd => ?_⟩
    have he := card_eq_zero.mp hs
    subst s
    have hz : ∃ x, F x = 0 := by
      by_contra! hn
      have : 0 < Fintype.card (X p n k) := Fintype.card_pos
      simp [mass,hn] at hd
      exact NeZero.ne p hd.1.1
    obtain ⟨x,hx⟩ := hz
    exact ⟨∅,fun f h => by simp at h,by simp,fun y _ =>
      (agrees hf.2 y x (by simp)).trans hx⟩
  | succ j ih =>
    obtain ⟨C,ih⟩ := ih
    let A := (j+1)*(C*2)
    let B := (1+(1+p*(C*2))*j)*2^j
    refine ⟨A+(p*A+B)*(j+1)+1,fun n s hs F hf hl r hd => ?_⟩
    choose! E he hc hb using fun i hi => thick ih hs F hf hl hd i hi
    let D := s.biUnion E
    have hD : System s D := by
      intro f h
      obtain ⟨i,hi,hf⟩ := mem_biUnion.mp h
      obtain ⟨h₁,h₂,h₃⟩ := he i hi _ hf
      exact ⟨h₁,h₂,fun a ha => h₃ a (fun e => ha (mem_of_mem_erase e))⟩
    have hm : C*(r+2) ≤ C*2*(r+1) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have ha : D.card ≤ A*(r+1) := by
      apply card_biUnion_le.trans
      refine (sum_le_sum (fun i hi => (hc i hi).trans hm)).trans ?_
      rw [sum_const,smul_eq_mul,hs,← mul_assoc]
    let b := (r+1+(1+p*(C*(r+2)))*j)*2^j
    have hB : b ≤ B*(r+1) := by
      unfold B b
      rw [mul_right_comm _ (2^j),add_mul _ _ (r+1),one_mul,mul_right_comm _ j (r+1),add_mul _ _ (r+1),one_mul,mul_assoc p _ (r+1)]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hm))) _)
    have h : ∀ i ∈ s, ∀ x, OK D x → idx (fun v => F (update x i v)) ≤ 2^b :=
      fun i hi x hx => hb i hi x (fun f h => hx f (mem_biUnion.mpr ⟨i,hi,h⟩))
    obtain ⟨U,hU,hu,hf⟩ := remove_bad F hf hl (card_pos.mp (by omega)) hD h
    refine ⟨U,hU,hu.trans ?_,hf⟩
    rw [hs,add_mul _ _ (r+1),one_mul,add_mul _ _ (r+1),mul_right_comm _ (j+1) (r+1),add_mul _ _ (r+1),mul_assoc p _ (r+1)]
    exact Nat.add_le_add (Nat.add_le_add ha (Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.mul_le_mul_left _ ha) hB))) (by omega)

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

variable [NeZero p] {I : Type}

lemma dual_rows (hp : p.Prime) (S : Finset I) (L : I → Vec p n → ZMod p)
    (hl : ∀ i ∈ S, lin (L i)) :
    ∃ v : I → Vec p n, ∀ x i, i ∈ S → L i x = ∑ j ∈ S, L j x * L i (v j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨v,hv⟩ := ih (fun j h => hl j (mem_insert_of_mem h))
    let P := fun x => ∑ j ∈ S, L j x • v j
    have he (x j) (hj : j ∈ insert i S) : L j (P x) = ∑ a ∈ S, L a x * L j (v a) := by
      let g : Vec p n →+ ZMod p :=
        ⟨⟨L j,by simpa using (hl j hj 0 0).symm⟩,hl j hj⟩
      change g _ = _
      unfold P
      rw [map_sum]
      exact sum_congr rfl fun a _ => linear_mul (hl j hj) _ _
    have hu (x j) (hj : j ∈ S) : L j x = L j (P x) :=
      (hv x j hj).trans (he x j (mem_insert_of_mem hj)).symm
    have hh : ∃ w : Vec p n, (∀ j ∈ S, L j w = 0) ∧
        ∀ x, L i x = L i (P x) + (L i x - L i (P x)) * L i w := by
      by_cases h : ∀ x, L i x = L i (P x)
      · exact ⟨0,fun j hj => by simpa using (hl j (mem_insert_of_mem hj) 0 0).symm,
          fun x => by rw [h x,sub_self,zero_mul,add_zero]⟩
      push Not at h
      obtain ⟨x,hx⟩ := h
      let y := x - P x
      have hy (j) (hj : j ∈ insert i S) : L j y = L j x - L j (P x) := by
        rw [eq_sub_iff_add_eq,← hl j hj,sub_add_cancel]
      have hi' := mem_insert_self i S
      have hn : L i y ≠ 0 := by rw [hy i hi']; exact sub_ne_zero.mpr hx
      refine ⟨(L i y)⁻¹ • y,fun j hj => ?_,fun a => ?_⟩
      · rw [linear_mul (hl j (mem_insert_of_mem hj)),hy j (mem_insert_of_mem hj),
          ← hu x j hj,sub_self,mul_zero]
      rw [linear_mul (hl i hi'),mul_comm (L i y)⁻¹,ZMod.mul_inv_of_unit _ (prime_unit hp hn)]
      ring
    obtain ⟨w,hw,hw'⟩ := hh
    refine ⟨update (fun j => v j - L i (v j) • w) i w,fun x j hj => ?_⟩
    rw [sum_insert hi,update_self]
    have hem : (∑ a ∈ S, L a x * L j (update (fun b => v b - L i (v b) • w) i w a)) =
        L j (P x) - L i (P x) * L j w := by
      rw [he x j hj,he x i (mem_insert_self _ _),sum_mul,← sum_sub_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [update_of_ne (show a ≠ i by rintro rfl; contradiction)]
      have eq := (hl j hj).cut (v a) w (L i (v a))
      linear_combination -(L a x) * eq
    rw [hem]
    rcases mem_insert.mp hj with rfl | hj
    · linear_combination hw' x
    rw [hw j hj,mul_zero,mul_zero,zero_add,sub_zero]
    exact hu x j hj

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p] {I : Type} [Fintype I]

lemma lin.sumRows {g : Vec p n → ZMod p} (hg : lin g) (c : I → ZMod p)
    (v : I → Vec p n) : g (∑ j, c j • v j) = ∑ j, c j * g (v j) := by
  let h : Vec p n →+ ZMod p := ⟨⟨g,by simpa using (hg 0 0).symm⟩,hg⟩
  change h _ = _
  rw [map_sum]
  exact sum_congr rfl fun j _ => linear_mul hg _ _

lemma transfer (A B : Vec p n → I → ZMod p) (v : I → Vec p n)
    (hB : ∀ i, lin (fun y => B y i))
    (hv : ∀ x i, A x i = ∑ j, A x j * A (v j) i)
    (he : ∀ j, B (v j) = A (v j)) (hle : idx B ≤ idx A)
    (g : Vec p n → ZMod p) (hg : lin g) (hk : ∀ x, B x = 0 → g x = 0) (x) :
    g x = ∑ j, B x j * g (v j) := by
  let _ : DecidableEq (I → ZMod p) := Classical.typeDecidableEq _
  have h (y) : B (∑ j, A y j • v j) = A y := by
    funext i
    exact (lin.sumRows (hB i) (A y) v).trans (by simp only [he]; exact (hv y i).symm)
  have hs : univ.image A ⊆ univ.image B := by
    intro a ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_,mem_univ _,h y⟩
  have ht := eq_of_subset_of_card_le hs hle
  obtain ⟨y,_,hy⟩ := mem_image.mp (show B x ∈ univ.image A by rw [ht]; exact mem_image_of_mem _ (mem_univ _))
  rw [← lin.sumRows hg]
  let z := ∑ j, B x j • v j
  have hz : B z = B x := by unfold z; rw [← hy,h]
  have hu : B (x-z) = 0 := by
    funext i
    apply add_right_cancel (b := B z i)
    rw [← hB i,sub_add_cancel,hz,Pi.zero_apply,zero_add]
  have hg' := hg (x-z) z
  rw [sub_add_cancel,hk _ hu,zero_add] at hg'
  exact hg'

variable {D : Finset (Test p n k)} {s : Face k}

def Full (T : MapV p n k) := (∀ j, Active j T) ∧ ∀ x, lin (T x)

lemma frame (hp : p.Prime) (T : MapV p n k) (hT : Full T)
    (hD : System s D) (h : ∀ x, OK D x → T x = 0) (i : Fin k) :
    ∃ (a : X p n k) (v : ↥D → Vec p n), OK D (update a i 0) ∧ ∀ x,
      (∀ f ∈ D, f (update x i 0) = f (update a i 0)) →
      (∀ j, ∀ f ∈ D, f (update x i (v j)) = f (update a i (v j))) →
      ∀ z, T x z = ∑ j : ↥D, j.val x * T (update x i (v j)) z := by
  let L := fun x y (f : ↥D) => f.val (update x i y)
  let U := univ.filter (fun x => OK D (update x i 0))
  have hu : U.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,fun f hf => by
    simpa using (hD f hf).1⟩⟩
  have hl (x) (hx : x ∈ U) (j : ↥D) : lin (fun y => L x y j) := by
    rcases (hD j.val j.property).2.1 i with ha | ha
    · exact ha x
    have hz := (mem_filter.mp hx).2 j.val j.property
    rw [ha x] at hz
    intro y z
    simp only [L,ha x,hz,zero_add]
  obtain ⟨a,ha,hm⟩ := exists_max_image U (fun x => idx (L x)) hu
  obtain ⟨v,hv⟩ := dual_rows hp univ (fun j y => L a y j) (fun j _ => hl a ha j)
  refine ⟨a,v,(mem_filter.mp ha).2,fun x hx he z => ?_⟩
  have hu' : x ∈ U := mem_filter.mpr ⟨mem_univ _,fun f hf =>
    (hx f hf).trans ((mem_filter.mp ha).2 f hf)⟩
  have eq := transfer (L a) (L x) v (hl x hu') (fun y j => hv y j (mem_univ _))
    (fun j => funext fun f => he j _ f.property) (hm x hu') (fun y => T (update x i y) z)
    (fun u w => congrFun (hT.1 i x u w) z)
    (fun y hy => congrFun (h _ (fun f hf => congrFun hy ⟨f,hf⟩)) z) (x i)
  simpa only [L,update_eq_self] using eq

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

variable {s : Face k} {i j : Fin k} {A : Test p n k} {B : MapV p n k}

def fixed {W : Type} (j : Fin k) (v : Vec p n) (f : X p n k → W) : X p n k → W :=
  fun x => f (update x j v)

section
variable {W : Type} [AddCommGroup W] {f : X p n k → W}

lemma Active.fixedAt (h : Active i f) (hn : i ≠ j) (v : Vec p n) :
    Active i (fixed j v f) := by
  intro x y z
  simp only [fixed,update_comm hn]
  exact h _ _ _

omit [AddCommGroup W] in
lemma Idle.fixedAt (h : Idle i f) (hn : i ≠ j) (v : Vec p n) :
    Idle i (fixed j v f) := by
  intro x y
  simp only [fixed,update_comm hn]
  exact h _ _

omit [AddCommGroup W] in
lemma idle_fixed (j : Fin k) (v : Vec p n) (f : X p n k → W) : Idle j (fixed j v f) :=
  fun x y => by simp [fixed]
end

def Pairing (i : Fin k) (s : Face k) (A : Test p n k) (B : MapV p n k) :=
  Active i A ∧ (∀ x, lin (B x)) ∧
  (∀ j ∈ s, (Active j A ∨ Idle j A) ∧ Active j B) ∧
  ∀ j, j ∉ s → (Active j A ∧ Idle j B) ∨ (Idle j A ∧ Active j B)

lemma pairing_left (h : Pairing i (insert j s) A B) (hn : j ∉ s) (ha : Active j A)
    (v : Vec p n) : Pairing i s A (fixed j v B) := by
  refine ⟨h.1,fun x => h.2.1 _,?_,?_⟩
  · intro l hl
    have he := h.2.2.1 l (mem_insert_of_mem hl)
    exact ⟨he.1,he.2.fixedAt (j := j) (fun e => hn (e ▸ hl)) v⟩
  intro l hl
  by_cases he : l = j
  · subst l; exact Or.inl ⟨ha,idle_fixed _ _ _⟩
  exact (h.2.2.2 l (by simp [he,hl])).imp
    (fun g => ⟨g.1,g.2.fixedAt he v⟩) (fun g => ⟨g.1,g.2.fixedAt he v⟩)

lemma pairing_right (h : Pairing i (insert j s) A B) (hi : i ≠ j)
    (v : Vec p n) : Pairing i s (fixed j v A) B := by
  refine ⟨h.1.fixedAt hi v,h.2.1,?_,?_⟩
  · intro l hl
    have he := h.2.2.1 l (mem_insert_of_mem hl)
    by_cases e : l = j
    · subst l; exact ⟨Or.inr (idle_fixed _ _ _),he.2⟩
    exact ⟨he.1.imp (fun a => a.fixedAt e v) (fun a => a.fixedAt e v),he.2⟩
  intro l hl
  by_cases he : l = j
  · subst l
    exact Or.inr ⟨idle_fixed _ _ _,(h.2.2.1 j (mem_insert_self _ _)).2⟩
  exact (h.2.2.2 l (by simp [he,hl])).imp
    (fun g => ⟨g.1.fixedAt he v,g.2⟩) (fun g => ⟨g.1.fixedAt he v,g.2⟩)

lemma pairing_zero (h : Pairing i s A B) : Pairing i s A (0 : MapV p n k) := by
  have a (l) : Active l (0 : MapV p n k) := fun _ _ _ => (zero_add _).symm
  exact ⟨h.1,fun _ _ _ => (zero_add _).symm,
    fun l hl => ⟨(h.2.2.1 l hl).1,a _⟩,fun l hl => (h.2.2.2 l hl).imp
      (fun g => ⟨g.1,fun _ _ => rfl⟩) (fun g => ⟨g.1,a _⟩)⟩

lemma pair_step (h : Pairing i (insert j s) A B) (hi : i ≠ j) (hn : j ∉ s) (v : Vec p n) :
    ∃ L R, Pairing i s L R ∧ ∀ x z,
      A (update x j (v+x j)) * B (update x j (v+x j)) z -
      A (update x j (v+ -x j)) * B (update x j (v+ -x j)) z =
      2 * (L x * R x z + fixed j v A x * B x z) := by
  obtain ⟨ha,hb⟩ := h.2.2.1 j (mem_insert_self _ _)
  have neg {W : Type} [AddCommGroup W] (f : X p n k → W) (hf : Active j f) (x : X p n k) :
      f (update x j (-x j)) = -f x := by
    apply eq_neg_of_add_eq_zero_left
    have e := hf x (-x j) (x j)
    rw [neg_add_cancel,hf.zero,update_eq_self] at e
    exact e.symm
  rcases ha with ha | ha
  · refine ⟨A,fixed j v B,pairing_left h hn ha v,fun x z => ?_⟩
    simp only [ha x v,hb x v,neg A ha,neg B hb,update_eq_self,fixed,Pi.add_apply,Pi.neg_apply]
    ring
  have hh := pairing_right h hi v
  refine ⟨_,_,pairing_zero hh,fun x z => ?_⟩
  simp only [fixed,ha x,hb x v,neg B hb,update_eq_self,Pi.add_apply,Pi.neg_apply,Pi.zero_apply]
  ring

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable {s t : Face k} {D : Finset (Test p n k)} {j : Fin k}

def Within (s : Face k) (D : Finset (Test p n k)) :=
  ∀ f ∈ D, (∀ i, Active i f ∨ Idle i f) ∧ ∀ i, i ∉ s → Idle i f

def Same (D : Finset (Test p n k)) (a x : X p n k) := ∀ f ∈ D, f x = f a

lemma Within.fixed (h : Within s D) (j : Fin k) (v : Vec p n) :
    Within (s.erase j) (D.image (Grid.fixed j v)) := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  constructor
  · intro i
    by_cases he : i = j
    · subst i; exact Or.inr (idle_fixed _ _ _)
    exact ((h g hg).1 i).imp (fun e => e.fixedAt he v) (fun e => e.fixedAt he v)
  intro i hi
  by_cases he : i = j
  · subst i; exact idle_fixed _ _ _
  exact ((h g hg).2 i (fun e => hi (mem_erase.mpr ⟨he,e⟩))).fixedAt he v

lemma match_step (h : Within s D) (a : X p n k) (j : Fin k) :
    ∃ E, Within s E ∧ E.card ≤ D.card*2 ∧
      ∀ x, Same E (update a j 0) x →
        Same D a (update x j (a j+x j)) ∧ Same D a (update x j (a j+ -x j)) := by
  let U := D.image (fixed j (a j))
  refine ⟨D ∪ U,?_,(card_union_le _ _).trans (by
    rw [mul_two]; exact Nat.add_le_add_left card_image_le _),?_⟩
  · intro f hf
    rcases mem_union.mp hf with hf | hf
    · exact h f hf
    have he := h.fixed j (a j) f hf
    exact ⟨he.1,fun i hi => he.2 i (fun b => hi (mem_of_mem_erase b))⟩
  intro x hx
  have aux (y) (hy : y = x j ∨ y = -x j) : Same D a (update x j (a j+y)) := by
    intro f hf
    have e := hx (fixed j (a j) f) (mem_union_right _ (mem_image_of_mem _ hf))
    simp only [fixed,update_idem,update_eq_self] at e
    rcases (h f hf).1 j with ha | ha
    · have z := hx f (mem_union_left _ hf)
      rw [ha.zero] at z
      rw [ha x,e]
      rcases hy with rfl | rfl
      · rw [update_eq_self,z,add_zero]
      have b := ha x (x j) (-x j)
      rw [add_neg_cancel,ha.zero,update_eq_self,z,zero_add] at b
      rw [← b,add_zero]
    rw [ha x] at e ⊢
    exact e
  exact ⟨aux _ (Or.inl rfl),aux _ (Or.inr rfl)⟩

lemma same_zero (h : Within s D) (a : X p n k) (ha : ∀ i ∈ s, a i = 0) :
    ∃ E, System s E ∧ E.card ≤ D.card ∧ ∀ x, OK E x → Same D a x := by
  refine ⟨D.filter (fun f => f 0 = 0),fun f hf =>
    ⟨(mem_filter.mp hf).2,h _ (mem_filter.mp hf).1⟩,card_filter_le _ _,?_⟩
  intro x hx f hf
  rw [agrees (h f hf).2 a 0 ha]
  by_cases he : f 0 = 0
  · exact (hx f (mem_filter.mpr ⟨hf,he⟩)).trans he.symm
  have hi (i) (_ : i ∉ (∅ : Face k)) : Idle i f := by
    rcases (h f hf).1 i with b | b
    · exact False.elim (he (by simpa using b.zero 0))
    exact b
  exact agrees hi x 0 (by simp)

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable {s t : Face k} {D : Finset (Test p n k)} {i : Fin k}
  {T : MapV p n k} {I : Type} [Fintype I]

def Decomp (i : Fin k) (m : ℕ) (G : MapV p n k) :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ m ∧
    ∃ (L : J → Test p n k) (R : J → MapV p n k),
      (∀ b, Pairing i ∅ (L b) (R b)) ∧ ∀ x z, G x z = ∑ b, L b x * R b x z

set_option maxHeartbeats 800000 in
lemma separate (h2 : IsUnit (2 : ZMod p)) (ht : Full T) (h : Within s D)
    (hi : i ∉ t) (a : X p n k) (ha : ∀ j ∈ s, j ∉ t → a j = 0)
    (A : I → Test p n k) (B : I → MapV p n k)
    (hp : ∀ b, Pairing i t (A b) (B b))
    (he : ∀ x, Same D a x → ∀ z, T x z = ∑ b, A b x * B b x z) :
    ∃ E, System s E ∧ E.card ≤ D.card*2^t.card ∧
      ∃ G, Decomp i (Fintype.card I * 2^t.card) G ∧ ∀ x, OK E x → T x = G x := by
  induction t using Finset.induction_on generalizing D a I with
  | empty =>
    obtain ⟨E,hE,hc,hu⟩ := same_zero h a (fun j hj => ha j hj (by simp))
    simp only [card_empty,pow_zero,mul_one]
    exact ⟨E,hE,hc,fun x z => ∑ b, A b x * B b x z,⟨I,_,le_rfl,A,B,hp,fun _ _ => rfl⟩,
      fun x hx => funext (he x (hu x hx))⟩
  | @insert j t hj ih =>
    have hij : i ≠ j := fun e => hi (by simp [e])
    obtain ⟨E,hE,hc,hu⟩ := match_step h a j
    choose L R hp' eq using fun b => pair_step (hp b) hij hj (a j)
    let U : I ⊕ I → Test p n k := Sum.elim L (fun b => fixed j (a j) (A b))
    let V : I ⊕ I → MapV p n k := Sum.elim R B
    have hUV (b) : Pairing i t (U b) (V b) := by
      cases b with
      | inl b => exact hp' b
      | inr b => exact pairing_right (hp b) hij _
    have hz (l) (hl : l ∈ s) (hn : l ∉ t) : update a j 0 l = 0 := by
      by_cases e : l = j
      · subst l; simp
      rw [update_of_ne e,ha l hl (by simp [e,hn])]
    have hw (x) (hx : Same E (update a j 0) x) (z) :
        T x z = ∑ b, U b x * V b x z := by
      obtain ⟨hg,hh⟩ := hu x hx
      have ee := congrArg₂ (· - ·) (he _ hg z) (he _ hh z)
      rw [← sum_sub_distrib] at ee
      simp_rw [eq] at ee
      rw [← mul_sum,sum_add_distrib] at ee
      have en := ht.1 j x (x j) (-x j)
      rw [add_neg_cancel,(ht.1 j).zero,update_eq_self] at en
      have en' := eq_neg_of_add_eq_zero_right en.symm
      rw [ht.1 j x (a j),ht.1 j x (a j),update_eq_self,en'] at ee
      simp only [Pi.add_apply,Pi.neg_apply] at ee
      rw [Fintype.sum_sum_type]
      apply h2.mul_left_cancel
      refine Eq.trans ?_ ee
      ring
    obtain ⟨Q,hQ,hq,G,hG,hg⟩ := ih hE (fun he => hi (mem_insert_of_mem he)) _ hz U V hUV hw
    rw [card_insert_of_notMem hj,pow_succ',← mul_assoc,← mul_assoc]
    rw [Fintype.card_sum,← mul_two] at hG
    exact ⟨Q,hQ,hq.trans (Nat.mul_le_mul_right _ hc),G,hG,hg⟩

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

open scoped Classical
variable [NeZero p] {s : Face k} {D : Finset (Test p n k)} {i : Fin k}
  {T : MapV p n k}

set_option maxHeartbeats 800000 in
lemma eliminate (hp : p.Prime) (h2 : IsUnit (2 : ZMod p)) (ht : Full T)
    (hi : i ∉ s) (hd : System (insert i s) D)
    (he : ∀ x, OK D x → T x = 0) :
    ∃ E, System s E ∧ E.card ≤ (1+D.card)*D.card*2^s.card ∧
      ∃ G, Decomp i (D.card*2^s.card) G ∧ ∀ x, OK E x → T x = G x := by
  obtain ⟨a,v,ha0,hv⟩ := frame hp T ht hd he i
  let U := insert (0 : Vec p n) (univ.image v)
  let _ : DecidableEq (Test p n k) := Classical.typeDecidableEq _
  let Q := U.biUnion (fun w => D.image (fixed i w))
  have hw : Within (insert i s) D := fun f hf => (hd f hf).2
  have hQ : Within s Q := by
    intro f hf
    obtain ⟨w,_,hf⟩ := mem_biUnion.mp hf
    have hh := hw.fixed i w f hf
    rwa [erase_insert hi] at hh
  have hq : Q.card ≤ (1+D.card)*D.card := by
    have hu : U.card ≤ 1+D.card := by
      apply (card_insert_le _ _).trans
      rw [add_comm 1]
      exact Nat.add_le_add_right (card_image_le.trans (by simp)) _
    apply card_biUnion_le.trans
    refine (sum_le_sum (fun w _ => show (D.image (fixed i w)).card ≤ D.card from card_image_le)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hu
  let A := fun b : ↥D => if Active i b.val then b.val else (0 : Test p n k)
  let B := fun b => fixed i (v b) T
  have hab (b : ↥D) : Pairing i s (A b) (B b) := by
    have ha : Active i (A b) := by
      unfold A
      split
      · assumption
      exact fun x y z => (zero_add _).symm
    refine ⟨ha,fun x => ht.2 _,?_,?_⟩
    · intro j hj
      refine ⟨?_,(ht.1 j).fixedAt (show j ≠ i by rintro rfl; contradiction) _⟩
      unfold A
      split
      · exact (hw _ b.property).1 _
      exact Or.inr fun _ _ => rfl
    intro j hj
    by_cases hji : j = i
    · subst j; exact Or.inl ⟨ha,idle_fixed _ _ _⟩
    refine Or.inr ⟨?_,(ht.1 j).fixedAt hji _⟩
    unfold A
    split
    · exact (hw _ b.property).2 _ (by simp [hji,hj])
    exact fun _ _ => rfl
  have eq (x) (hx : Same Q a x) (z) : T x z = ∑ b, A b x * B b x z := by
    have hh (w) (hw : w ∈ U) (f) (hf : f ∈ D) : f (update x i w) = f (update a i w) :=
      hx (fixed i w f) (mem_biUnion.mpr ⟨w,hw,mem_image_of_mem _ hf⟩)
    rw [hv x (hh _ (mem_insert_self _ _)) (fun b => hh _ (mem_insert_of_mem
      (mem_image_of_mem _ (mem_univ b))))]
    apply sum_congr rfl
    intro b _
    unfold A
    split
    · rfl
    next hn =>
      have h' := ((hd _ b.property).2.1 i).resolve_left hn
      have hz := hh _ (mem_insert_self _ _) _ b.property
      rw [h' x,h' a] at hz
      have hu : b.val a = 0 := by
        rw [← h' a 0]; exact ha0 _ b.property
      simp [hz,hu]
  obtain ⟨E,hE,hc,G,hG,hg⟩ := separate h2 ht hQ (t := s) hi a (fun j hj hn => (hn hj).elim) A B hab eq
  rw [Fintype.card_coe] at hG
  exact ⟨E,hE,hc.trans (Nat.mul_le_mul_right _ hq),G,hG,hg⟩

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

variable {d m : ℕ}

lemma multi_active (T : Form p n d) (h : Multi d T) : ∀ i, Active i T := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ d ih =>
    intro i x y z
    obtain ⟨a,b,rfl⟩ : ∃ a b, x = Fin.cons a b := ⟨_,_,(Fin.cons_self_tail x).symm⟩
    rw [Multi] at h
    cases i using Fin.cases with
    | zero =>
      have e (v : Vec p n) : update (Fin.cons a b : X p n (d+1)) 0 v = Fin.cons v b := by
        funext j
        cases j using Fin.cases <;> simp
      rw [e,e,e,h.1]
    | succ i =>
      rw [← Fin.cons_update,← Fin.cons_update,← Fin.cons_update]
      exact ih _ (h.2 a) i b y z

lemma active_multi (T : Form p n d) (h : ∀ i, Active i T) : Multi d T := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [Multi]
    constructor
    · intro x y u
      have e (v : Vec p n) : update (Fin.cons x u : X p n (d+1)) 0 v = Fin.cons v u := by
        funext j
        cases j using Fin.cases <;> simp
      simpa only [e] using h 0 (Fin.cons x u) x y
    intro x
    apply ih
    intro i u a b
    simp only [Fin.cons_update]
    exact h i.succ _ a b

def unline (T : MapV p n k) : Form p n (k+1) := fun u => T (Fin.init u) (u (Fin.last k))

lemma lines_eq (T : Form p n (k+1)) (x : X p n k) (z : Vec p n) :
    linesOf k T x z = T (Fin.snoc x z) := by
  induction k with
  | zero =>
    rw [linesOf]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  | succ k ih =>
    rw [linesOf,ih]
    change T (Fin.cons (x 0) (Fin.snoc (Fin.tail x) z)) = _
    rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail]

lemma unline_lines (T : Form p n (k+1)) : unline (linesOf k T) = T := by
  funext u
  rw [unline,lines_eq,Fin.snoc_init_self]

lemma full_lines (T : Form p n (k+1)) (h : Multi (k+1) T) : Full (linesOf k T) := by
  have hh := multi_active T h
  constructor
  · intro i x y w
    funext z
    simp only [Pi.add_apply,lines_eq,Fin.snoc_update]
    exact hh i.castSucc _ _ _
  intro x y w
  have e (v : Vec p n) : update (Fin.snoc x y : X p n (k+1)) (Fin.last k) v = Fin.snoc x v := by
    funext j
    cases j using Fin.lastCases <;> simp
  simp only [lines_eq]
  simpa only [e] using hh (Fin.last k) (Fin.snoc x y) y w

lemma init_upd (x : X p n (k+1)) (i : Fin k) (y : Vec p n) :
    Fin.init (update x i.castSucc y) = update (Fin.init x) i y := by
  funext j
  by_cases e : j = i
  · subst j; simp [Fin.init]
  simp [Fin.init,update_of_ne e,update_of_ne (show j.castSucc ≠ i.castSucc from fun he => e (Fin.castSucc_injective _ he))]

lemma init_last (x : X p n (k+1)) (y : Vec p n) :
    Fin.init (update x (Fin.last k) y) = Fin.init x := by
  funext j
  simp [Fin.init]

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

variable {m : ℕ}

lemma subform (f : Test p n k) (P : Fin k → Prop) [DecidablePred P]
    (e : Fin m ≃ {i // P i}) (ha : ∀ i, P i → Active i f) (hb : ∀ i, ¬P i → Idle i f) :
    ∃ g : Form p n m, Multi m g ∧ ∀ u, g (fun j => u (e j).val) = f u := by
  let E := fun (x : X p n m) (i : Fin k) => if h : P i then x (e.symm ⟨i,h⟩) else 0
  refine ⟨fun x => f (E x),active_multi _ ?_,?_⟩
  · intro j x a b
    have eq (y) : E (update x j y) = update (E x) (e j).val y := by
      funext i
      by_cases he : i = (e j).val
      · subst i; simp [E,(e j).property]
      rw [update_of_ne he]
      unfold E
      split
      next h =>
        have hn : e.symm ⟨i,h⟩ ≠ j := by
          intro hh
          have h' := e.symm_apply_eq.mp hh
          exact he (congrArg Subtype.val h')
        rw [update_of_ne hn]
      rfl
    simp only [eq]
    exact ha _ (e j).property _ _ _
  intro u
  refine agrees (s := univ.filter P) (fun i hi => hb i (by simpa using hi)) _ u ?_
  intro i hi
  simp [E,(mem_filter.mp hi).2]

lemma pair_piece (A B : Test p n k) (P : Fin k → Prop) (a b : Fin k)
    (ha : P a) (hb : ¬P b) (hl : ∀ i, P i → Active i A ∧ Idle i B)
    (hr : ∀ i, ¬P i → Idle i A ∧ Active i B) :
    ∃ G : Piece p n k, ∀ x, G.evalForm x = A x * B x := by
  classical
  let e := (Fintype.equivFin {i // P i}).symm
  let d := (Fintype.equivFin {i // ¬P i}).symm
  obtain ⟨L,hL,hL'⟩ := subform A P e (fun i h => (hl i h).1) (fun i h => (hr i h).1)
  obtain ⟨R,hR,hR'⟩ := subform B (fun i => ¬P i) d (fun i h => (hr i h).2)
    (fun i h => (hl i (not_not.mp h)).2)
  have he := Fintype.card_subtype_lt (p := P) hb
  have hd := Fintype.card_subtype_lt (p := fun i => ¬P i) (x := a) (not_not.mpr ha)
  rw [Fintype.card_fin] at he hd
  refine ⟨⟨_,_,he,hd,(Equiv.sumCongr e d).trans (Equiv.sumCompl P),L,R,hL,hR⟩,fun x => ?_⟩
  exact congrArg₂ (· * ·) (hL' x) (hR' x)

lemma pair_full {i : Fin k} {A : Test p n k} {B : MapV p n k}
    (h : Pairing i ∅ A B) : Full (fun x z => A x * B x z) := by
  constructor
  · intro j x y z
    funext a
    rcases h.2.2.2 j (by simp) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp only [ha x,hb x,add_mul,Pi.add_apply]
    simp only [ha x,hb x,mul_add,Pi.add_apply]
  intro x y z
  simp only [h.2.1 x y z,mul_add]

lemma pair_or_zero {i : Fin k} {A : Test p n k} {B : MapV p n k}
    (h : Pairing i ∅ A B) :
    ∃ G : Piece p n (k+1), ∀ u, G.evalForm u = A (Fin.init u) * unline B u := by
  classical
  let L : Test p n (k+1) := fun u => A (Fin.init u)
  have hh (j : Fin k) : (Active j.castSucc L ∧ Idle j.castSucc (unline B)) ∨
      (Idle j.castSucc L ∧ Active j.castSucc (unline B)) := by
    rcases h.2.2.2 j (by simp) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · left
      constructor
      · intro x a b; simp only [L,init_upd,ha (Fin.init x)]
      intro x a; simp only [unline,init_upd,hb (Fin.init x),
      update_of_ne (show Fin.last k ≠ j.castSucc by exact (Fin.castSucc_ne_last j).symm)]
    right
    constructor
    · intro x a; simp only [L,init_upd,ha (Fin.init x)]
    intro x a b; simp only [unline,init_upd,hb (Fin.init x),
      update_of_ne (show Fin.last k ≠ j.castSucc by exact (Fin.castSucc_ne_last j).symm)]
    rfl
  have hlast : Idle (Fin.last k) L ∧ Active (Fin.last k) (unline B) := by
    constructor
    · intro x a; simp only [L,init_last]
    intro x a b; simp only [unline,update_self,init_last,h.2.1 (Fin.init x) a b]
  rcases hh i with ht | ht
  · let P := fun j => j ≠ Fin.last k ∧ Active j L ∧ Idle j (unline B)
    refine pair_piece L (unline B) P i.castSucc (Fin.last k) ⟨by simp,ht⟩
      (by simp [P]) (fun j hj => hj.2) ?_
    intro j hj
    cases j using Fin.lastCases with
    | last => exact hlast
    | cast j => exact (hh j).resolve_left fun a => hj ⟨by simp,a⟩
  have hz (x) : L x = 0 := by
    rw [← ht.1 x 0]
    exact (congrArg A (init_upd x i 0)).trans (h.1.zero _)
  obtain ⟨G,hG⟩ := pair_piece (0 : Test p n (k+1)) 0 (fun j => j = i.castSucc)
    i.castSucc (Fin.last k) rfl (Fin.castSucc_ne_last i).symm
    (fun _ _ => ⟨fun _ _ _ => (zero_add _).symm,fun _ _ => rfl⟩)
    (fun _ _ => ⟨fun _ _ => rfl,fun _ _ _ => (zero_add _).symm⟩)
  exact ⟨G,fun x => by change _ = L x * _; rw [hG,hz]; simp⟩

end Grid
end MO373935

open Finset Function
namespace MO373935
namespace Grid

variable {p n k : ℕ}

variable {i : Fin k} {G T : MapV p n k} {m : ℕ}

lemma Decomp.full (h : Decomp i m G) : Full G := by
  obtain ⟨I,_,_,A,B,hp,he⟩ := h
  constructor
  · intro j x y z
    funext w
    rw [Pi.add_apply,he,he,he,← sum_add_distrib]
    exact sum_congr rfl fun b _ => congrFun ((pair_full (hp b)).1 j x y z) w
  intro x y z
  rw [he,he,he,← sum_add_distrib]
  exact sum_congr rfl fun b _ => (pair_full (hp b)).2 x y z

lemma Decomp.partition (h : Decomp i m G) : PartitionBound (unline G) m := by
  obtain ⟨I,_,hc,A,B,hp,he⟩ := h
  choose F hf using fun b => pair_or_zero (hp b)
  let e := Fintype.equivFin I
  refine pieces.mpr ⟨_,hc,fun j => F (e.symm j),fun x => ?_⟩
  rw [unline,he]
  apply Fintype.sum_equiv e
  intro b
  simp only [e.symm_apply_apply,hf,unline]

lemma Full.sub (h : Full T) (g : Full G) : Full (T-G) := by
  constructor
  · intro j x y z
    simp only [Pi.sub_apply,h.1 j x,g.1 j x]
    abel
  intro x y z
  simp only [Pi.sub_apply,h.2 x y z,g.2 x y z]
  abel

lemma poly_step (C e j m : ℕ) :
    C * (1 + (1+m)*m*2^j)^e + m*2^j ≤
      (C*(1+2^j)^e + 2^j) * (1+m)^(2*e+1) := by
  have hu : 1+(1+m)*m*2^j ≤ (1+2^j)*(1+m)^2 := by
    have : 0 ≤ 2^j*m := Nat.zero_le _
    nlinarith [Nat.zero_le (m^2),Nat.zero_le (2^j)]
  rw [add_mul _ _ ((1+m)^(2*e+1))]
  apply Nat.add_le_add
  · rw [mul_assoc C]
    apply Nat.mul_le_mul_left
    refine (Nat.pow_le_pow_left hu _).trans ?_
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [mul_comm m]
  apply Nat.mul_le_mul_left
  have hh := Nat.pow_le_pow_right (show 0 < 1+m by omega) (show 1 ≤ 2*e+1 by omega)
  rw [pow_one] at hh
  omega

theorem recover_rank (hp : p.Prime) (h2 : IsUnit (2 : ZMod p)) (k j : ℕ) [NeZero p] :
    ∃ C e : ℕ, ∀ n (s : Face k), s.card = j → ∀ T : MapV p n k, Full T →
      ∀ D, System s D → (∀ x, OK D x → T x = 0) →
      PartitionBound (unline T) (C * (1+D.card)^e) := by
  induction j with
  | zero =>
    refine ⟨0,0,fun n s hs T _ D hd he => ?_⟩
    have ho (x) : OK D x := by
      intro f hf
      exact (agrees (hd f hf).2.2 x 0 (by simp [card_eq_zero.mp hs])).trans (hd f hf).1
    exact pieces.mpr ⟨0,Nat.zero_le _,Fin.elim0,fun x => by simp [unline,he _ (ho _)]⟩
  | succ j ih =>
    obtain ⟨C,e,ih⟩ := ih
    refine ⟨C*(1+2^j)^e+2^j,2*e+1,fun n s hs T ht D hd he => ?_⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have hj : (s.erase i).card = j := by rw [card_erase_of_mem hi,hs]; omega
    obtain ⟨E,hE,hc,G,hG,hg⟩ := eliminate hp h2 ht (notMem_erase i s)
      (show System (insert i (s.erase i)) D by rwa [insert_erase hi]) he
    have ha := ih n _ hj (T-G) (ht.sub hG.full) E hE
      (fun x hx => sub_eq_zero.mpr (hg x hx))
    have hb := ha.add hG.partition
    have eq : unline (T-G) + unline G = unline T := by
      funext u
      simp [unline]
    rw [eq,hj] at hb
    rw [hj] at hc
    apply hb.mono
    refine le_trans ?_ (poly_step C e j D.card)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left hc _) _)) _

end Grid
end MO373935

open Finset
namespace MO373935

open Grid

theorem inverse_odd {p : ℕ} [NeZero p] (hp : p.Prime) (h : 2 < p) (k : ℕ) :
    InverseBound p k := by
  classical
  have h2 : IsUnit (2 : ZMod p) := by
    simpa [Nat.factorial] using factorial_unit hp h
  obtain ⟨A,hA⟩ := dense_grid p k k
  obtain ⟨C,e,hC⟩ := recover_rank hp h2 k k
  refine ⟨C*(1+A)^e,e,fun r n _ T ht hn => ?_⟩
  let F := linesOf k T
  have hf : Full F := full_lines T ht
  have hc : (univ : Face k).card = k := by simp
  have hu : Shaped univ F := ⟨fun j _ => hf.1 j,fun j h => (h (mem_univ j)).elim⟩
  have hm : Fintype.card (Grid.X p n k) ≤ 2^r * Grid.mass (fun x => F x = 0) := by
    rw [Grid.mass_eq]
    exact (null_iff T).mp hn
  obtain ⟨D,hd,hs,hz⟩ := hA n _ hc F hu hf.2 r hm
  have hp' := hC n _ hc F hf D hd hz
  unfold F at hp'
  rw [unline_lines] at hp'
  apply hp'.mono
  rw [mul_assoc,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [add_mul,one_mul]
  rw [add_comm r] at hs
  omega

theorem higher_all (p k : ℕ) (hp : p.Prime) (hk : 3 ≤ k) (hlt : k+1 < p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    InverseBound p k := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact inverse_odd hp (by omega) k

end MO373935

theorem OMA.solution : type_of% @OMA.S_mo_373935.main :=
  MO373935.main_of_higher MO373935.higher_all

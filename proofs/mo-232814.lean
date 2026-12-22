import OMAStatements.S_mo_232814

open Polynomial OMA.S_mo_232814

namespace ShiftProof

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

lemma shiftAdd (a b : K) (f : K[X]) :
    unipShift a (unipShift b f) = unipShift (a + b) f := by
  simp [unipShift, comp_assoc, add_comp, add_assoc]

lemma generator (p : ℕ) [Fact p.Prime] (f : K[X]) :
    IsUnipInvariant p f ↔ unipShift 1 f = f := by
  constructor
  · intro h
    simpa only [ZMod.val_one, Nat.cast_one] using h 1
  · intro h a
    suffices ∀ n : ℕ, unipShift (n : K) f = f from this a.val
    intro n
    induction n with
    | zero => simp [unipShift]
    | succ n ih => rw [Nat.cast_succ, ← shiftAdd, h, ih]

lemma deg (K : Type) [Field K] (p : ℕ) [h : Fact p.Prime] :
    (artinSchreier K p).natDegree = p :=
  FiniteField.X_pow_card_sub_X_natDegree_eq K h.out.one_lt

lemma inj (p : ℕ) [h : Fact p.Prime] {f g : K[X]}
    (e : f.comp (artinSchreier K p) = g.comp (artinSchreier K p)) : f = g := by
  have z : (f - g).comp (artinSchreier K p) = 0 := by rw [sub_comp, e, sub_self]
  have d := congrArg natDegree z
  rw [natDegree_comp, deg, natDegree_zero] at d
  have eq := eq_C_of_natDegree_eq_zero ((Nat.mul_eq_zero.mp d).resolve_right h.out.ne_zero)
  rw [eq, C_comp] at z
  exact sub_eq_zero.mp (eq.trans z)

lemma fixed (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsUnipInvariant p (artinSchreier K p) := by
  rw [generator]
  simp only [unipShift, artinSchreier, sub_comp, pow_comp, X_comp, map_one,
    add_pow_char, one_pow, add_sub_add_right_eq_sub]

lemma atZero {f : K[X]} (h : IsUnipInvariant p f) (a : ZMod p) :
    f.eval (a.val : K) = f.eval 0 := by
  simpa [unipShift, eval_comp] using congrArg (eval 0) (h a)

variable [CharP K p]

lemma factor {f : K[X]} (h : IsUnipInvariant p f) :
    artinSchreier K p ∣ f - C (f.eval 0) := by
  classical
  let t := artinSchreier K p
  let g := f - C (f.eval 0)
  have ht : t.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hp.out.one_lt
  have ht1 : t ≠ 1 := by
    intro e
    have d : t.natDegree = p := deg K p
    rw [e, natDegree_one] at d
    exact hp.out.ne_zero d.symm
  apply (modByMonic_eq_zero_iff_dvd ht).mp
  let r := g %ₘ t
  change r = 0
  by_contra hr
  have dr : r.natDegree < p := (natDegree_modByMonic_lt g ht ht1).trans_eq (deg K p)
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have mem (a : ZMod p) : φ a ∈ r.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hr, IsRoot.def]
    have et : t.eval (a.val : K) = 0 := by
      rw [atZero (fixed K p) a]
      simp [artinSchreier, hp.out.ne_zero]
    have e := congrArg (eval (a.val : K)) (modByMonic_add_div g t)
    rw [eval_add, eval_mul, et, zero_mul, add_zero] at e
    change r.eval (a.val : K) = g.eval (a.val : K) at e
    rw [show φ a = (a.val : K) from ZMod.cast_eq_val a, e]
    simp only [g, eval_sub, eval_C, atZero h a, sub_self]
  have sz := Finset.card_le_card (show Finset.univ.image φ ⊆ r.roots.toFinset by
    exact Finset.image_subset_iff.mpr fun a _ => mem a)
  rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, ZMod.card] at sz
  exact dr.not_ge (sz.trans ((Multiset.toFinset_card_le _).trans (card_roots' r)))

lemma represent (f : K[X]) (h : IsUnipInvariant p f) :
    ∃ g : K[X], f = g.comp (artinSchreier K p) := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨q, eq⟩ := factor h
    have ne := FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt
    change artinSchreier K p ≠ 0 at ne
    by_cases hq : q = 0
    · rw [hq, mul_zero] at eq
      exact ⟨C (f.eval 0), by rw [C_comp]; exact sub_eq_zero.mp eq⟩
    have d := natDegree_sub_le f (C (f.eval 0))
    rw [eq, natDegree_mul ne hq, deg, natDegree_C, max_eq_left (Nat.zero_le _)] at d
    have lt : q.natDegree < n := by have := hp.out.pos; omega
    have inv : IsUnipInvariant p q := by
      intro a
      apply mul_left_cancel₀ ne
      have u := fixed K p a
      have v := h a
      unfold unipShift at *
      have e := congrArg (fun w : K[X] => w.comp (X + C (a.val : K))) eq
      rw [sub_comp, v, C_comp, mul_comp, u, eq] at e
      exact e.symm
    obtain ⟨g, hg⟩ := ih _ lt q inv rfl
    refine ⟨X * g + C (f.eval 0), ?_⟩
    rw [add_comp, mul_comp, X_comp, C_comp, ← hg]
    exact sub_eq_iff_eq_add.mp eq

lemma classify (p : ℕ) [h : Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (k : ℕ) (f : K[X]) :
    (f.natDegree ≤ k ∧ IsUnipInvariant p f) ↔
      ∃! g : K[X], g.natDegree ≤ k / p ∧ f = g.comp (artinSchreier K p) := by
  constructor
  · rintro ⟨d, inv⟩
    obtain ⟨g, e⟩ := represent f inv
    rw [e, natDegree_comp, deg] at d
    exact ⟨g, ⟨(Nat.le_div_iff_mul_le h.out.pos).mpr d, e⟩,
      fun _ he => inj p (he.2.symm.trans e)⟩
  · rintro ⟨g, ⟨d, rfl⟩, _⟩
    constructor
    · rw [natDegree_comp, deg]
      exact (Nat.le_div_iff_mul_le h.out.pos).mp d
    · intro a
      unfold unipShift
      rw [comp_assoc, show (artinSchreier K p).comp (X + C (a.val : K)) = _ from fixed K p a]

lemma readCoeff {n : ℕ} (c : Fin (n + 1) → K) (j : Fin (n + 1)) :
    (dehomog c).coeff j.val = c j := by
  simp [dehomog, finsetSum_coeff, Fin.val_inj]

lemma subst {n : ℕ} (c : Fin (n + 1) → K) (t : K[X]) :
    (dehomog c).comp t = ∑ i, C (c i) * t ^ i.val := by
  simp [dehomog, sum_comp, mul_comp, pow_comp]

lemma uniqueCoeffs {n : ℕ} (p : ℕ) [Fact p.Prime] (c d : Fin (n + 1) → K)
    (e : (∑ i, C (c i) * artinSchreier K p ^ i.val) =
      ∑ i, C (d i) * artinSchreier K p ^ i.val) : c = d := by
  rw [← subst, ← subst] at e
  funext j
  rw [← readCoeff c j, inj p e, readCoeff]

omit [CharP K p] in
lemma expandIn {n : ℕ} (g : K[X]) (d : g.natDegree ≤ n) :
    ∃! c : Fin (n + 1) → K,
      g.comp (artinSchreier K p) = ∑ i, C (c i) * artinSchreier K p ^ i.val := by
  let c : Fin (n + 1) → K := fun i => g.coeff i.val
  have e : g = dehomog c := by
    unfold dehomog
    rw [← Finset.sum_range (fun i => C (g.coeff i) * X ^ i)]
    exact g.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le d)
  have he := (congrArg (fun w : K[X] => w.comp (artinSchreier K p)) e).trans
    (subst c (artinSchreier K p))
  exact ⟨c, he, fun b hb => uniqueCoeffs p b c (hb.symm.trans he)⟩

omit [CharP K p] in
lemma pairForm (g : K[X]) (d : g.natDegree ≤ 1) :
    ∃! ab : K × K, g.comp (artinSchreier K p) =
      C ab.1 + C ab.2 * artinSchreier K p := by
  have ex := expandIn (p := p) g d
  change ∃! c : Fin 2 → K, g.comp (artinSchreier K p) = ∑ i, C (c i) * artinSchreier K p ^ i.val at ex
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one] at ex
  obtain ⟨c, e, u⟩ := ex
  refine ⟨(c 0, c 1), e, ?_⟩
  rintro ⟨a, b⟩ hab
  have h := u ![a, b] hab
  rw [← h]
  rfl

def homogeneous (k : ℕ) (f : ℤ → ℤ → ℤ) : Prop :=
  ∃ c : Fin (k + 1) → ℤ, ∀ x y, evalHomog c x y = f x y

lemma timesLinear {k : ℕ} {f : ℤ → ℤ → ℤ} (h : homogeneous k f) (a b : ℤ) :
    homogeneous (k + 1) (fun x y => (a * x + b * y) * f x y) := by
  obtain ⟨c, hc⟩ := h
  let u : Fin (k + 2) → ℤ := Fin.snoc c 0
  let v : Fin (k + 2) → ℤ := Fin.cons 0 c
  refine ⟨fun i => a * u i + b * v i, fun x y => ?_⟩
  have hu : evalHomog u x y = x * evalHomog c x y := by
    unfold evalHomog
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    simp only [u, Fin.snoc_last, zero_mul, add_zero, Fin.snoc_castSucc, Fin.val_castSucc]
    apply Finset.sum_congr rfl
    intro i _
    rw [show k + 1 - i.val = k - i.val + 1 by omega, pow_succ]
    ring
  have hv : evalHomog v x y = y * evalHomog c x y := by
    unfold evalHomog
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [v, Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  calc
    _ = a * evalHomog u x y + b * evalHomog v x y := by
      simp only [evalHomog, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [hu, hv, hc]; ring

lemma timesPower {k : ℕ} {f : ℤ → ℤ → ℤ} (h : homogeneous k f) (a b : ℤ) (n : ℕ) :
    homogeneous (k + n) (fun x y => (a * x + b * y) ^ n * f x y) := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [pow_succ', mul_assoc, Nat.add_assoc] using timesLinear ih a b

lemma integral (k : ℕ) (c : Fin (k + 1) → ℤ) (a b d e : ℤ) :
    ∃ c' : Fin (k + 1) → ℤ,
      ∀ x y, evalHomog c' x y = evalHomog c (a * x + d * y) (b * x + e * y) := by
  have term (i : Fin (k + 1)) : homogeneous k (fun x y =>
      c i * (a * x + d * y) ^ (k - i.val) * (b * x + e * y) ^ i.val) := by
    have hc : homogeneous 0 (fun _ _ => c i) := ⟨fun _ => c i, by simp [evalHomog]⟩
    have h := timesPower (timesPower hc a d (k - i.val)) b e i.val
    rw [zero_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)] at h
    simpa only [mul_comm, mul_assoc, mul_left_comm] using h
  unfold homogeneous at term
  choose v hv using term
  refine ⟨fun j => ∑ i, v i j, fun x y => ?_⟩
  simp only [evalHomog, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => hv i x y

end ShiftProof

open ShiftProof

theorem OMA.solution : type_of% @OMA.S_mo_232814.main := by
  refine ⟨?_, classify, ?_, integral, ?_, ?_⟩
  · intro p hp K _ _
    refine ⟨by simp [unipShift], shiftAdd, ?_, generator p⟩
    intro a k f h
    simpa [unipShift, natDegree_comp] using h
  · intro p hp K _ _ k
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c h j
      have e := uniqueCoeffs p c (fun _ => 0) (by simpa using h)
      exact congrFun e j
    · intro f d h
      obtain ⟨g, ⟨dg, rfl⟩, _⟩ := (classify p K k f).mp ⟨d, h⟩
      exact expandIn g dg
    · intro hk f d h
      obtain ⟨g, ⟨dg, rfl⟩, _⟩ := (classify p K k f).mp ⟨d, h⟩
      rw [Nat.div_eq_of_lt hk] at dg
      exact ⟨g.coeff 0, by rw [eq_C_of_natDegree_le_zero dg, C_comp] <;> simp⟩
    · intro lo hi
      refine ⟨⟨by rwa [deg], fixed K p, ?_⟩, ?_⟩
      · intro c e
        have d := deg K p
        rw [e, natDegree_C] at d
        exact hp.out.ne_zero d.symm
      · intro f d h
        obtain ⟨g, ⟨dg, rfl⟩, _⟩ := (classify p K k f).mp ⟨d, h⟩
        exact pairForm g (dg.trans (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.out.pos).mpr hi)))
  · intro R _ k c m t
    simp [evalHomog, unipShift, dehomog, eval_comp, eval_finsetSum, add_comm m t]
  · intro p hp
    have hc : (unipShift (1 : ZMod (p ^ 2)) (artinSchreier _ p) -
        artinSchreier _ p).coeff 1 = (p : ZMod (p ^ 2)) := by
      simp [unipShift, artinSchreier, sub_comp, pow_comp, coeff_X_add_one_pow,
        coeff_X_pow, coeff_one, hp.out.ne_one, Ne.symm hp.out.ne_one]
      <;> ring
    refine ⟨hc, fun e => ?_⟩
    rw [e, sub_self, coeff_zero, eq_comm, ZMod.natCast_eq_zero_iff] at hc
    exact (Nat.not_dvd_of_pos_of_lt hp.out.pos
      (by rw [sq]; exact lt_mul_of_one_lt_right hp.out.pos hp.out.one_lt)) hc

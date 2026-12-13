import OMAStatements.S_mo_319036

/-!
# A computable bound for prime exponents of integral matrix powers

For each positive dimension, every power matrix admits a prime exponent below a
computable bound in its entries. This leaves two integral root tests, for squares
and for odd prime exponents supplied with the input.

François Brunault suggested using Mahler measure to bound the exponent in the
growing case, in a comment on Dominic van der Zypen's question. The unit-disk
case uses a dimension-dependent period and reduction modulo the prime exponent.
The finiteness and root-of-unity theorems used below are from Fabrizio Barroero's
`Mathlib.NumberTheory.MahlerMeasure`. [Original discussion](https://mathoverflow.net/questions/319036)
-/

namespace OMA.R_mo_319036_R1

open Polynomial

variable {n : ℕ}

/-- Frobenius for commuting matrices turns nilpotence into an entrywise divisibility test. -/
private theorem mod_prime_period (A : Matrix (Fin n) (Fin n) ℤ) {p d : ℕ}
    (hp : p.Prime) (hn : n ≤ p) (h : (A ^ d - A) ^ n = 0) (i j : Fin n) :
    (p : ℤ) ∣ (((A ^ p) ^ d - A ^ p) i j) := by
  let : Nonempty (Fin n) := ⟨i⟩
  let : Fact p.Prime := ⟨hp⟩
  let f := (Int.castRingHom (ZMod p)).mapMatrix (m := Fin n)
  have hzero := congrArg f (pow_eq_zero_of_le hn h)
  simp only [map_pow, map_sub, map_zero] at hzero
  rw [sub_pow_char_of_commute p ((Commute.refl (f A)).pow_left d),
    pow_right_comm (f A) d p] at hzero
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have heq : f ((A ^ p) ^ d - A ^ p) = 0 := by simpa only [map_pow, map_sub] using hzero
  exact congrFun (congrFun heq i) j

/-- Cayley–Hamilton accounts for all Jordan blocks, including blocks at zero. -/
private theorem nilpotent_of_spectral_period (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : 0 < n) (d : ℕ)
    (h : ∀ z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix A), z ^ d = z) :
    (A ^ d - A) ^ n = 0 := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let f := (Int.castRingHom ℂ).mapMatrix (m := Fin n)
  let B := (f A) ^ d - f A
  have hspec : ∀ z ∈ spectrum ℂ B, z = 0 := by
    have hmap := spectrum.map_polynomial_aeval_of_nonempty (f A) (X ^ d - X : ℂ[X])
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (f A))
    simp only [map_sub, map_pow, aeval_X, eval_sub, eval_pow, eval_X] at hmap
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hmap.le hz
    exact sub_eq_zero.mpr (h x hx)
  have hroots : B.charpoly.roots = Multiset.replicate n 0 := by
    have hc : B.charpoly.roots.card = n := by
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim,
        Fintype.card_fin]
    refine (Multiset.eq_replicate_card.mpr ?_).trans (congrArg (fun m => Multiset.replicate m 0) hc)
    exact fun z hz => hspec z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz))
  have hchar : B.charpoly = X ^ n := by
    simpa [hroots] using (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic B.charpoly_monic
  have hzero := B.aeval_self_charpoly
  rw [hchar, map_pow, aeval_X] at hzero
  apply Matrix.map_injective (Int.castRingHom ℂ).injective_int
  change f ((A ^ d - A) ^ n) = f 0
  simpa only [map_pow, map_sub, map_zero] using hzero

private theorem measure_le_of_spectrum (A : Matrix (Fin n) (Fin n) ℤ)
    {b : ℝ} (hb : 1 ≤ b)
    (h : ∀ z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix A), ‖z‖ ≤ b) :
    (A.charpoly.map (Int.castRingHom ℂ)).mahlerMeasure ≤ b ^ n := by
  let B := (Int.castRingHom ℂ).mapMatrix A
  have hc : B.charpoly = A.charpoly.map (Int.castRingHom ℂ) := A.charpoly_map _
  rw [← hc, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, B.charpoly_monic.leadingCoeff,
    norm_one, one_mul]
  have hprod (s : Multiset ℂ) (hs : ∀ x ∈ s, ‖x‖ ≤ b) :
      (s.map (fun x => max 1 ‖x‖)).prod ≤ b ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_le_mul (max_le hb (hs x (Multiset.mem_cons_self ..)))
        (ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))) ?_ (by linarith)
      apply Multiset.prod_nonneg
      simp
  have he := hprod B.charpoly.roots fun z hz => h z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz))
  simpa only [← (IsAlgClosed.splits _).natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim,
    Fintype.card_fin] using he

/-- For all integral matrices of a given dimension, either a dimension-dependent
polynomial in the matrix is nilpotent or some eigenvalue grows at a uniform rate. -/
private theorem uniform_alternative (n : ℕ) (hn : 0 < n) :
    ∃ d t : ℕ, 1 < d ∧ ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (A ^ d - A) ^ n = 0 ∨
        ∃ z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix A), 1 < ‖z‖ ∧ 2 ≤ ‖z‖ ^ t := by
  classical
  let P : Set ℤ[X] := {q | q.natDegree ≤ n ∧ (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : ℝ) ^ n}
  have hf : P.Finite := by
    simpa [P] using Polynomial.finite_mahlerMeasure_le n ((2 : NNReal) ^ n)
  let S : Set ℂ := ⋃ q ∈ P, {z | z ∈ q.aroots ℂ}
  have hs : S.Finite := hf.biUnion fun q _ => (q.aroots ℂ).finite_toSet
  have htime (z : ℂ) : ∃ k : ℕ, 1 < ‖z‖ → 2 ≤ ‖z‖ ^ k := by
    by_cases h : 1 < ‖z‖
    · obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_ge_atTop 2).exists
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hz => (h hz).elim⟩
  choose time htime using htime
  let t := hs.toFinset.sup time + 1
  let l := (hs.toFinset.sup orderOf).factorial
  refine ⟨l + 1, t, Nat.lt_succ_of_le (Nat.factorial_pos _), ?_⟩
  intro A
  let B := (Int.castRingHom ℂ).mapMatrix A
  have hroot {z : ℂ} (hz : z ∈ spectrum ℂ B) : z ∈ A.charpoly.aroots ℂ := by
    change z ∈ (A.charpoly.map (Int.castRingHom ℂ)).roots
    rw [← A.charpoly_map]
    exact (mem_roots B.charpoly_monic.ne_zero).mpr (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz)
  by_cases htwo : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ 2
  · have hP : A.charpoly ∈ P := ⟨by simp [A.charpoly_natDegree_eq_dim], measure_le_of_spectrum A (by norm_num) htwo⟩
    have hS {z : ℂ} (hz : z ∈ spectrum ℂ B) : z ∈ hs.toFinset := by
      apply hs.mem_toFinset.mpr
      exact Set.mem_iUnion.mpr ⟨A.charpoly, Set.mem_iUnion.mpr ⟨hP, hroot hz⟩⟩
    by_cases hone : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ 1
    · left
      have hm : (A.charpoly.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
        exact le_antisymm (by simpa using measure_le_of_spectrum A le_rfl hone)
          (Polynomial.one_le_mahlerMeasure_of_ne_zero A.charpoly_monic.ne_zero)
      apply nilpotent_of_spectral_period A hn
      intro z hz
      by_cases hz0 : z = 0
      · simp [hz0]
      have hfin := isOfFinOrder_iff_pow_eq_one.mpr
        (Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hm hz0 (hroot hz))
      have hdvd : orderOf z ∣ l := Nat.dvd_factorial hfin.orderOf_pos (Finset.le_sup (hS hz))
      rw [pow_succ, orderOf_dvd_iff_pow_eq_one.mp hdvd, one_mul]
    · push Not at hone
      obtain ⟨z, hz, hg⟩ := hone
      exact Or.inr ⟨z, hz, hg, (htime z hg).trans
        (pow_le_pow_right₀ hg.le (Nat.le_succ_of_le (Finset.le_sup (hS hz))))⟩
  · push Not at htwo
    obtain ⟨z, hz, hg⟩ := htwo
    have hg' : 1 < ‖z‖ := by linarith
    exact Or.inr ⟨z, hz, hg', hg.le.trans (le_self_pow₀ hg'.le (Nat.succ_ne_zero _))⟩

private theorem spectrum_bound (M : Matrix (Fin n) (Fin n) ℤ) {b : ℕ}
    (hb : ∀ i j, (M i j).natAbs ≤ b) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix M)) : ‖z‖ ≤ (((n + 1) * b : ℕ) : ℝ) := by
  let B := (Int.castRingHom ℂ).mapMatrix M
  have hentry (i j : Fin n) : ‖B i j‖ ≤ (b : ℝ) := by
    change ‖((M i j : ℤ) : ℂ)‖ ≤ (b : ℝ)
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hb i j
  have he : Module.End.HasEigenvalue B.toLin' z :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by simpa only [Matrix.spectrum_toLin'] using hz)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  let s := Finset.univ.erase k
  have hsum : ∑ j ∈ s, ‖B k j‖ ≤ (n : ℝ) * b := calc
    _ ≤ ∑ _j ∈ s, (b : ℝ) := Finset.sum_le_sum (fun j _ => hentry k j)
    _ = (s.card : ℝ) * b := by simp
    _ ≤ (n : ℝ) * b := by
      gcongr
      exact_mod_cast (show s.card ≤ n by simpa using s.card_le_univ)
  push_cast
  linarith [norm_sub_norm_le z (B k k), hentry k k, hk.trans hsum]

private theorem entry_pow_bound (M : Matrix (Fin n) (Fin n) ℤ) {b : ℕ}
    (hb : ∀ i j, (M i j).natAbs ≤ b) (k : ℕ) (i j : Fin n) :
    ((M ^ k) i j).natAbs ≤ (n * b + 1) ^ k := by
  induction k generalizing i j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      _ ≤ ∑ a, ((M ^ k) i a * M a j).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _a : Fin n, (n * b + 1) ^ k * b := by
        apply Finset.sum_le_sum
        intro a _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ih i a) (hb a j)
      _ = n * ((n * b + 1) ^ k * b) := by simp
      _ = (n * b + 1) ^ k * (n * b) := by ring
      _ ≤ (n * b + 1) ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem computable_height (n : ℕ) :
    ∃ H : (Fin n → Fin n → ℤ) → ℕ, Computable H ∧ ∀ M i j, (M i j).natAbs ≤ H M := by
  let a (i j : Fin n) (M : Fin n → Fin n → ℤ) := Encodable.encode (M i j)
  have ha (i j : Fin n) : Computable (a i j) := Computable.encode.comp
    (Computable.fin_app.comp (Computable.fin_app.comp Computable.id (Computable.const i))
      (Computable.const j))
  have hsum {ι : Type} (s : Finset ι) (f : ι → (Fin n → Fin n → ℤ) → ℕ)
      (hf : ∀ i, Computable (f i)) : Computable (fun M => ∑ i ∈ s, f i M) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Computable.const (α := Fin n → Fin n → ℤ) 0)
    | insert i s hi ih => simpa [hi] using Primrec.nat_add.to_comp.comp (hf i) ih
  refine ⟨fun M => ∑ i, ∑ j, a i j M, hsum _ _ (fun i => hsum _ _ (ha i)), ?_⟩
  intro M i j
  have habs (x : ℤ) : x.natAbs ≤ Encodable.encode x := by
    cases x with
    | ofNat m => change m ≤ 2 * m; omega
    | negSucc m => change m + 1 ≤ 2 * m + 1; omega
  exact (habs (M i j)).trans <| (Finset.single_le_sum (f := fun u => a i u M)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans <| Finset.single_le_sum
    (f := fun v => ∑ u, a v u M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem prime_root_of_power {S : Type*} [Monoid S] (A : S) (k : ℕ) (hk : 1 < k) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ ∃ B : S, B ^ p = A ^ k := by
  refine ⟨k.minFac, Nat.minFac_prime (by omega), Nat.minFac_le (by omega), ?_⟩
  obtain ⟨m, hm⟩ := Nat.minFac_dvd k
  exact ⟨A ^ m, by rw [← pow_mul, Nat.mul_comm m, ← hm]⟩

/-- Every power matrix has a prime exponent witness below a computable input bound.
The bound is computable for each dimension, as in the original question. -/
theorem exists_computable_prime_bound (n : ℕ) (hn : 0 < n) :
    ∃ K : (Fin n → Fin n → ℤ) → ℕ, Computable K ∧ ∀ M,
      S_mo_319036.IsPow n M ↔ ∃ p ≤ K M, p.Prime ∧
        ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ p = Matrix.of M := by
  obtain ⟨d, t, hd, halt⟩ := uniform_alternative n hn
  obtain ⟨H, hH, hentry⟩ := computable_height n
  let K (M : Fin n → Fin n → ℤ) := d + n + t * ((n + 1) * H M) + (n * H M + 1) ^ d + H M
  have hpow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hrow := Primrec.nat_mul.to_comp.comp (Computable.const (n + 1)) hH
  have hgrowthBound := Primrec.nat_mul.to_comp.comp (Computable.const t) hrow
  have hbase := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const n) hH) (Computable.const 1)
  have hperiodBound := hpow.comp hbase (Computable.const d)
  have hK : Computable K := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const (d + n)) hgrowthBound) hperiodBound) hH
  refine ⟨K, hK, fun M => ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, B, hB⟩
    obtain ⟨p, hp, _, A, hA⟩ := prime_root_of_power B k hk
    replace hA := hA.trans hB
    by_cases hsmall : p ≤ K M
    · exact ⟨p, hsmall, hp, A, hA⟩
    have hlarge : d + n + t * ((n + 1) * H M) + (n * H M + 1) ^ d + H M < p :=
      Nat.lt_of_not_ge hsmall
    have hM (i j : Fin n) : ((Matrix.of M) i j).natAbs ≤ H M := hentry M i j
    rcases halt A with hnil | ⟨z, hz, hg, hgrowth⟩
    · have hperiod : (Matrix.of M) ^ d = Matrix.of M := by
        apply sub_eq_zero.mp
        ext i j
        by_contra he
        have hdiv := mod_prime_period A hp (by omega) hnil i j
        rw [hA] at hdiv
        have hlow := Int.natAbs_le_of_dvd_ne_zero hdiv he
        rw [Int.natAbs_natCast] at hlow
        have hu := (Int.natAbs_sub_le (((Matrix.of M) ^ d) i j) ((Matrix.of M) i j)).trans
          (Nat.add_le_add (entry_pow_bound (Matrix.of M) hM d i j) (hM i j))
        change p ≤ ((((Matrix.of M) ^ d) i j) - ((Matrix.of M) i j)).natAbs at hlow
        omega
      obtain ⟨q, hq, hqd, C, hC⟩ := prime_root_of_power (Matrix.of M) d hd
      exact ⟨q, by dsimp [K]; omega, hq, C, hC.trans hperiod⟩
    · let r := (n + 1) * H M
      have hzM : z ^ p ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix (Matrix.of M)) := by
        rw [← hA, map_pow]
        exact spectrum.pow_mem_pow _ p hz
      have hupper : ‖z‖ ^ p ≤ (r : ℝ) := by
        rw [← norm_pow]
        exact spectrum_bound (Matrix.of M) hM hzM
      have hlower : (2 : ℝ) ^ r ≤ ‖z‖ ^ p := calc
        _ ≤ (‖z‖ ^ t) ^ r := pow_le_pow_left₀ (by norm_num) hgrowth r
        _ = ‖z‖ ^ (t * r) := (pow_mul ..).symm
        _ ≤ ‖z‖ ^ p := pow_le_pow_right₀ hg.le (by dsimp [r]; omega)
      have hpowr : (r : ℝ) < 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r))
      exact (hpowr.not_ge (hlower.trans hupper)).elim
  · rintro ⟨p, _, hp, A, hA⟩
    exact ⟨p, hp.one_lt, A, hA⟩

private theorem bounded_decision {α : Type} [Primcodable α] {P : α → Prop} {Q : α × ℕ → Prop}
    {b : α → ℕ} (hP : ComputablePred P) (hQ : ComputablePred Q) (hb : Computable b) :
    ComputablePred (fun x => P x ∨ ∃ j < b x, Q (x, j)) := by
  classical
  let step (x : α) (u : ℕ × Bool) := u.2 || decide (Q (x, u.1))
  have hc : Computable₂ step := (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
    (hQ.decide.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  let test (x : α) := Nat.rec (motive := fun _ => Bool) (decide (P x)) (fun j v => step x (j, v))
  have ht : Computable (fun x => test x (b x)) := Computable.nat_rec hb hP.decide hc
  have htest (x : α) (k : ℕ) : test x k = true ↔ P x ∨ ∃ j < k, Q (x, j) := by
    induction k with
    | zero => simp [test]
    | succ k ih =>
      change ((test x k) || decide (Q (x, k))) = true ↔ _
      rw [Bool.or_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ((hp | ⟨j, hj, hq⟩) | hq)
        · exact Or.inl hp
        · exact Or.inr ⟨j, by omega, hq⟩
        · exact Or.inr ⟨k, by omega, hq⟩
      · rintro (hp | ⟨j, hj, hq⟩)
        · exact Or.inl (Or.inl hp)
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · exact Or.inl (Or.inr ⟨j, h, hq⟩)
          · exact Or.inr hq
  exact ComputablePred.computable_iff.mpr ⟨_, ht, funext fun x => propext (htest x _).symm⟩

/-- Recognition of integral matrix squares in each positive dimension. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ComputablePred (fun M : Fin n → Fin n → ℤ =>
  ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M)

/-- Recognition of integral roots when an odd prime exponent is supplied as input. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ComputablePred (fun x : (Fin n → Fin n → ℤ) × ℕ =>
  2 < x.2 ∧ x.2.Prime ∧ ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ x.2 = Matrix.of x.1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_319036.main := by
  intro h₁ h₂ n hn
  obtain ⟨K, hK, hcrit⟩ := exists_computable_prime_bound n hn
  have htest := bounded_decision (h₁ n hn) (h₂ n hn)
    (Primrec.nat_add.to_comp.comp hK (Computable.const 1))
  apply htest.of_eq
  intro M
  constructor
  · rintro (⟨A, ha⟩ | ⟨p, _, _, hp, A, ha⟩)
    · exact ⟨2, by decide, A, ha⟩
    · exact ⟨p, hp.one_lt, A, ha⟩
  · intro h
    obtain ⟨p, hbound, hp, A, ha⟩ := (hcrit M).mp h
    by_cases he : p = 2
    · exact Or.inl ⟨A, he ▸ ha⟩
    · exact Or.inr ⟨p, Nat.lt_succ_of_le hbound, lt_of_le_of_ne hp.two_le (Ne.symm he), hp, A, ha⟩

end OMA.R_mo_319036_R1

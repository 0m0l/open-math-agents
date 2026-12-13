import OMAStatements.S_oeis_a275386

/-!
# A275386 via prime progressions and finite prefixes

If an admissible m never occurs, then all sufficiently large x = m + 10k
for which the concatenation (10k, m) is prime must themselves be omitted.
Otherwise the greedy successor of x is at most m, which can happen only
finitely often. Divergence of the prime log-weight in a reduced residue
class forces unbounded log-weight of these holes.
-/

namespace OMA.R_oeis_a275386_R2

open OMA.S_oeis_a275386 Filter ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- The greedy rule always finds a positive successor. -/
def H1 : Prop := ∀ k : ℕ, 0 < a (k + 1)

/-- Along arbitrarily late prefixes, the log-weight of admissible holes
below the last term stays bounded by the same constant. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∃ k ≥ N,
    (∑ x ∈ Finset.range (a (k + 1)),
      if x % 2 = 1 ∧ x % 10 ≠ 5 ∧ x ∉ terms k then Real.log x / x else 0) ≤ C

lemma in_terms (x k : ℕ) : x ∈ terms k ↔ ∃ j ≤ k, a (j + 1) = x := by
  induction k with
  | zero => simp [a, terms, eq_comm]
  | succ k ih =>
    change x ∈ a (k + 2) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact ⟨k+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | lt
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, rfl⟩

lemma chosen (live : H1) (k : ℕ) :
    0 < a (k+2) ∧ a (k+2) ∉ terms k ∧
    (cat (Int.natAbs ((a (k+1) : ℤ) - a (k+2))) (a (k+2))).Prime := by
  let S := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
    (cat (Int.natAbs ((a (k+1) : ℤ) - m)) m).Prime}
  have ne : S.Nonempty := by
    by_contra h
    have pos : 0 < sInf S := live (k+1)
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at pos
    omega
  exact Nat.sInf_mem ne

lemma distinct (live : H1) : Function.Injective (fun k => a (k+1)) := by
  have h (i j : ℕ) (lt : i < j) (e : a (i+1) = a (j+1)) : False := by
    cases j with
    | zero => omega
    | succ j => exact (chosen live j).2.1 ((in_terms _ _).mpr ⟨i,by omega,e⟩)
  intro i j e
  exact le_antisymm (le_of_not_gt fun g => h j i g e.symm) (le_of_not_gt fun g => h i j g e)

lemma admissible (live : H1) (j : ℕ) :
    a (j+1) % 2 = 1 ∧ a (j+1) % 10 ≠ 5 := by
  cases j with
  | zero => change 1 % 2 = 1 ∧ 1 % 10 ≠ 5; decide
  | succ j =>
    let m := a (j+2)
    let b := Int.natAbs ((a (j+1) : ℤ) - m)
    have hm : 0 < m := live (j+1)
    have hn : a (j+1) ≠ m := fun e => Nat.ne_of_lt (Nat.lt_succ_self j) (distinct live e)
    have hb : 0 < b := by unfold b; omega
    have hp : (b * 10 ^ (Nat.digits 10 m).length + m).Prime := (chosen live j).2.2
    have hl := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.mpr hm.ne')
    obtain ⟨z,hz⟩ : 10 ∣ b * 10 ^ (Nat.digits 10 m).length :=
      dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) hl.ne') _
    have hz' : 0 < b * 10 ^ (Nat.digits 10 m).length := by positivity
    rw [hz] at hp hz'
    have odd := hp.odd_of_ne_two (by omega)
    have n5 : ¬5 ∣ 10*z+m := fun h =>
      (show 5 ≠ 10*z+m by omega) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h)
    change m % 2 = 1 ∧ m % 10 ≠ 5
    obtain ⟨i,hi⟩ := odd
    omega

lemma eventually_missing (live : H1) (m : ℕ) (pos : 0 < m)
    (hm : m ∉ Set.range (fun k => a (k+1))) :
    ∀ᶠ k : ℕ in atTop, (cat (10*k) m).Prime → m + 10*k ∉ Set.range (fun i => a (i+1)) := by
  have tend : Tendsto (fun k => a (k+1)) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using (distinct live).tendsto_cofinite
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tend.eventually (eventually_gt_atTop m))
  filter_upwards [eventually_gt_atTop ((Finset.range N).sup fun j => a (j+1))] with k hk
  rintro prime ⟨j,eq⟩
  change a (j+1) = m + 10*k at eq
  have hj : N ≤ j := by
    by_contra! lt
    have h := Finset.le_sup (f := fun i => a (i+1)) (Finset.mem_range.mpr lt)
    omega
  have hu : m ∉ terms j := by
    intro h
    obtain ⟨i,_,hi⟩ := (in_terms _ _).mp h
    exact hm ⟨i,hi⟩
  have hd : Int.natAbs ((a (j+1) : ℤ) - m) = 10*k := by omega
  have le : a (j+2) ≤ m := by
    apply Nat.sInf_le (s := {n : ℕ | 0 < n ∧ n ∉ terms j ∧
      (cat (Int.natAbs ((a (j+1) : ℤ) - n)) n).Prime})
    exact ⟨pos,hu,hd.symm ▸ prime⟩
  exact (not_lt.mpr le) (hN (j+1) (by omega))

lemma weight_nonneg (x : ℕ) : 0 ≤ Real.log x / x := by
  cases x with
  | zero => simp
  | succ y =>
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos y)) (by positivity)

lemma summable_holes (live : H1) (bound : H2) :
    Summable ({x : ℕ | x % 2 = 1 ∧ x % 10 ≠ 5 ∧ x ∉ Set.range (fun i => a (i+1))}.indicator
      (fun x => Real.log x / x)) := by
  obtain ⟨C,hC⟩ := bound
  have tend : Tendsto (fun k => a (k+1)) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using (distinct live).tendsto_cofinite
  refine summable_of_sum_range_le (c := C) ?_ ?_
  · intro x
    exact Set.indicator_apply_nonneg fun _ => weight_nonneg x
  intro b
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tend.eventually (eventually_ge_atTop b))
  obtain ⟨k,hk,upper⟩ := hC N
  refine le_trans ?_ upper
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hN k hk))
    ?_).trans ?_
  · intro x _ _
    exact Set.indicator_apply_nonneg fun _ => weight_nonneg x
  apply Finset.sum_le_sum
  intro x _
  apply Set.indicator_apply_le'
  · rintro ⟨h2,h5,missing⟩
    have hx : x ∉ terms k := by
      intro h
      obtain ⟨i,_,hi⟩ := (in_terms _ _).mp h
      exact missing ⟨i,hi⟩
    rw [if_pos ⟨h2,h5,hx⟩]
  · intro _
    split
    · exact weight_nonneg x
    · exact le_rfl

lemma digit_coprime (m : ℕ) (h2 : m % 2 = 1) (h5 : m % 10 ≠ 5) : m.Coprime 10 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec 10 m]
  have h : m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

lemma compare_weight {x p : ℕ} (q : ℕ) (r : ZMod q)
    (hp : p.Prime) (hx : 0 < x) (lo : x ≤ p) (hi : p ≤ x*x) :
    ‖residueClass r p / (p : ℝ)‖ ≤ 2 * (Real.log x / x) := by
  have pos : 0 < (x : ℝ) := by exact_mod_cast hx
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have nn := residueClass_nonneg r p
  rw [Real.norm_of_nonneg (div_nonneg nn pp.le), ← mul_div_assoc]
  refine (div_le_div_of_nonneg_left nn pos (by exact_mod_cast lo)).trans ?_
  apply div_le_div_of_nonneg_right _ pos.le
  refine (residueClass_le r p).trans ?_
  rw [vonMangoldt_apply_prime hp]
  have h := Real.log_le_log pp (show (p : ℝ) ≤ x * (x : ℝ) by exact_mod_cast hi)
  rwa [Real.log_mul pos.ne' pos.ne', ← two_mul] at h

lemma covers (live : H1) (bound : H2) (m : ℕ) (h2 : m % 2 = 1) (h5 : m % 10 ≠ 5) :
    m ∈ Set.range (fun i => a (i+1)) := by
  by_contra missing
  let D := 10 ^ (Nat.digits 10 m).length
  let Q := 10 * D
  let P := fun k : ℕ => m + Q*k
  let X := fun k : ℕ => m + 10*k
  have hm : 0 < m := by omega
  have hd : m < D := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hq : 0 < Q := by unfold Q; omega
  let _ : NeZero Q := ⟨hq.ne'⟩
  have cop := digit_coprime m h2 h5
  have unit : IsUnit (m : ZMod Q) :=
    (ZMod.isUnit_iff_coprime m Q).mpr (cop.mul_right (cop.pow_right _))
  have injP : Function.Injective P := fun _ _ eq =>
    mul_left_cancel₀ hq.ne' (Nat.add_left_cancel eq)
  have injX : Function.Injective X := by intro i j; unfold X; omega
  apply not_summable_residueClass_prime_div unit
  refine (injP.summable_iff ?_).mp ?_
  · intro n hn
    have ne : (n : ZMod Q) ≠ (m : ZMod Q) := by
      intro eq
      have h : n % Q = m % Q := (ZMod.natCast_eq_natCast_iff n m Q).mp eq
      rw [Nat.mod_eq_of_lt (show m < Q by unfold Q; omega)] at h
      have e := Nat.mod_add_div n Q
      rw [h] at e
      exact hn ⟨n/Q,e⟩
    simp [residueClass, Set.indicator, ne]
  refine Summable.of_norm_bounded_eventually
    (((summable_holes live bound).comp_injective injX).mul_left (2 : ℝ)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_missing live m hm missing, eventually_ge_atTop D] with k om hk
  simp only [Function.comp_apply]
  by_cases hp : (P k).Prime
  · have he : P k = cat (10*k) m := by unfold P Q D cat; ring
    have hx : X k ∉ Set.range (fun i => a (i+1)) := om (he ▸ hp)
    have mem : X k ∈ {x : ℕ | x % 2 = 1 ∧ x % 10 ≠ 5 ∧
        x ∉ Set.range (fun i => a (i+1))} :=
      ⟨by unfold X; omega, by unfold X; omega, hx⟩
    rw [if_pos hp, Set.indicator_of_mem mem]
    have px : 0 < X k := by unfold X; omega
    have low : X k ≤ P k := by
      unfold X P
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold Q; omega)) _
    have high : P k ≤ X k * X k := by
      refine le_trans (b := X k * D) ?_ (Nat.mul_le_mul_left _ (by unfold X; omega))
      unfold X P Q
      nlinarith
    exact compare_weight Q _ hp px low high
  · rw [if_neg hp, zero_div, norm_zero]
    exact mul_nonneg (by norm_num) (Set.indicator_apply_nonneg fun _ => weight_nonneg _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275386.main := by
  intro live bound
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | n) hn
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact admissible live n
  · rintro (_ | n) hn (_ | m) hm eq
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact False.elim (Nat.not_succ_le_zero _ hm)
    · exact congrArg Nat.succ (distinct live eq)
  · rintro m ⟨h2,h5⟩
    obtain ⟨i,hi⟩ := covers live bound m h2 h5
    exact ⟨i+1, Nat.succ_pos _, hi⟩

end OMA.R_oeis_a275386_R2

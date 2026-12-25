import OMAStatements.S_mo_253803
import Mathlib

open OMA.S_mo_253803 Finset PowerSeries
open scoped Classical
namespace OMA_Helpers

lemma convolution (F G : PowerSeries ℚ) (n : ℕ) :
    coeff n (F * G) = ∑ i : Fin (n+1), coeff i.val F * coeff (n-i.val) G := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G)]
  exact (Fin.sum_univ_eq_sum_range (fun i => coeff i F * coeff (n-i) G) _).symm

lemma base (f : ℕ → ℚ) (h : f 0 = 1) :
    derivative ℚ (mk f) = mk f * mk (constants f) := by
  ext n
  rw [coeff_derivative, mul_comm (mk f), convolution, Fin.sum_univ_castSucc]
  simp only [coeff_mk, Fin.val_castSucc, Fin.val_last, tsub_self, h, mul_one]
  conv_rhs => rhs; rw [constants]
  ring

lemma unique (F : PowerSeries ℚ) (c : ℕ → ℚ) (h : constantCoeff F = 1)
    (hd : derivative ℚ F = F * mk c) (n : ℕ) : coeff n F = evaluate c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [evaluate, coeff_zero_eq_constantCoeff, h]
    | succ k =>
      rw [evaluate, eq_div_iff (by positivity), ← coeff_derivative, hd, convolution]
      exact sum_congr rfl fun i _ => by rw [coeff_mk, ih i.val i.isLt]

noncomputable def L (r : ℤ) (d : Axis → ℕ) : PowerSeries ℚ :=
  ∑ j, C (d j : ℚ) * mk (constants (test r j))

lemma derivD (r : ℤ) (d : Axis → ℕ) :
    derivative ℚ (disjoint r d) = disjoint r d * L r d := by
  unfold disjoint L
  induction (univ : Finset Axis) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hp : derivative ℚ (mk (test r j) ^ d j) =
        mk (test r j) ^ d j * (C (d j : ℚ) * mk (constants (test r j))) := by
      rw [Derivation.leibniz_pow, base _ (by simp [test]), smul_eq_mul, nsmul_eq_mul, map_natCast]
      cases d j with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one, pow_succ]; ring
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, hp, ih, smul_eq_mul, smul_eq_mul]
    ring

lemma compute (n : ℕ) (r : ℤ) (a : Axis → ℤ) :
    diagonal n r a = algorithm n r a := by
  let p := fun j => (a j).toNat
  let q := fun j => (-(a j)).toNat
  let P := disjoint r p
  let Q := disjoint r q
  let F := P * Q⁻¹
  have hc (d : Axis → ℕ) : constantCoeff (disjoint r d) = 1 := by
    simp [disjoint, map_prod, test]
  have hQ : constantCoeff Q = 1 := hc q
  have he : F * Q = P := by
    rw [show F = P * Q⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel Q (by simp [hQ]), mul_one]
  trans coeff n F
  · change coeff n (P * ∑ k ∈ range (n+1), (1-Q)^k) = _
    have hg := geom_sum_mul_neg (1-Q) (n+1)
    rw [sub_sub_cancel, mul_comm] at hg
    rw [← he, mul_assoc, hg, coeff_mul_one_sub_of_lt_order]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n)
      (le_order_pow_of_constantCoeff_eq_zero (n+1) (by simp [hQ]))
  apply unique
  · simpa [map_mul, hQ, hc p, P] using congrArg constantCoeff he
  have hl : mk (fun k => ∑ j, (a j : ℚ) * constants (test r j) k) = L r p - L r q := by
    ext k
    simp only [L, coeff_mk, map_sub, map_sum, coeff_C_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sub_mul]
    congr 1
    exact_mod_cast (show a j = (p j : ℤ) - q j by dsimp [p, q]; omega)
  rw [hl]
  have hd := congrArg (derivative ℚ) he
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, show derivative ℚ Q = Q * L r q from derivD r q,
    show derivative ℚ P = P * L r p from derivD r p, ← he] at hd
  apply mul_left_cancel₀ (show Q ≠ 0 by intro h; simp [h] at hQ)
  linear_combination hd

lemma polarization (d : ℕ) (R : Type) [CommRing R] (v : Fin d → R) :
    (∑ s ∈ (univ : Finset (Fin d)).powerset, (-1 : R)^(d-s.card) * (∑ i ∈ s, v i)^d) =
      (Nat.factorial d : R) * ∏ i, v i := by
  let S := fun i : Fin d => univ.filter fun f : Fin d → Fin d => ¬ ∃ x, f x = i
  let F := fun f : Fin d → Fin d => ∏ i, v (f i)
  trans ∑ f ∈ univ.inf (fun i => (S i)ᶜ), F f
  · rw [inclusion_exclusion_sum_inf_compl]
    refine sum_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) (by simp) (by simp)
      (by simp) (by simp) ?_
    intro s _
    have hm (f : Fin d → Fin d) : f ∈ sᶜ.inf S ↔ ∀ i, f i ∈ s := by
      simp only [mem_inf, S, mem_filter, mem_univ, true_and, mem_compl]
      exact ⟨fun h i => by_contra fun hn => h _ hn ⟨i, rfl⟩,
        fun h _ hn ⟨i, hi⟩ => hn (hi ▸ h i)⟩
    rw [card_compl, Fintype.card_fin, zsmul_eq_mul]
    push_cast
    congr 1
    trans ∏ _ : Fin d, ∑ i : s, v i.val
    · rw [prod_const, card_univ, Fintype.card_fin, ← sum_attach]; rfl
    rw [Fintype.prod_sum]
    refine sum_bij (fun f _ i => (f i).val) (fun f _ => (hm _).2 fun i => (f i).property)
      (fun f _ g _ h => funext fun i => Subtype.ext (congrFun h i))
      (fun f hf => ⟨fun i => ⟨f i, (hm f).1 hf i⟩, mem_univ _, rfl⟩) (by intros; rfl)
  · have hm (f : Fin d → Fin d) : f ∈ univ.inf (fun i => (S i)ᶜ) ↔ Function.Bijective f := by
      rw [← Finite.surjective_iff_bijective]
      simp only [mem_inf, S, mem_compl, mem_filter, mem_univ, true_and,
        not_not, forall_const, Function.Surjective]
    symm
    trans ∑ _ : Equiv.Perm (Fin d), ∏ i, v i
    · simp [Fintype.card_perm]
    refine sum_bij (fun e _ => e.toFun) (fun e _ => (hm _).2 e.bijective)
      (fun e _ g _ h => Equiv.ext fun i => congrFun h i)
      (fun f hf => ⟨Equiv.ofBijective f ((hm _).1 hf), mem_univ _, rfl⟩) ?_
    exact fun e _ => (Equiv.prod_comp e v).symm

lemma hooks (j : Axis) (p n a l : ℕ) (ha : a ≤ n) (hl : l ≤ n) :
    let t := frame j n p
    (((a : ℤ)+1)*t.1 - l*t.2.1) * (((l : ℤ)+1)*t.2.1 - a*t.1) ≠ 0 := by
  have aux (x y : ℤ) (hx : 0 < x) (hx' : x < (n : ℤ)+2) :
      x ≠ y * ((n : ℤ)+2) := by
    rcases le_or_gt y 0 with h|h <;> intro he <;> nlinarith
  have h1 := aux (a+1) l (by omega) (by omega)
  have h2 := aux (l+1) (l+1-a) (by omega) (by omega)
  have h3 : (a : ℤ) ≠ (l+1)*((n : ℤ)+2) := by nlinarith
  have h4 : (l : ℤ) ≠ (l-a-1)*((n : ℤ)+2) := by
    by_cases h : l = 0
    · subst l; push_cast; intro; nlinarith
    exact aux l _ (by omega) (by omega)
  have hn := Int.natCast_nonneg (n*l)
  push_cast at hn
  dsimp [frame]
  split_ifs <;> apply mul_ne_zero <;> intro e <;>
    first | (apply h1; linarith only [e]) | (apply h2; linarith only [e]) |
      (apply h3; linarith only [e]) | (apply h4; linarith only [e]) | linarith

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_253803.main := by
  refine ⟨?_, ?_, ?_, polarization, ?_⟩
  · intro x y z w h k
    simp [invariants, coords]
    omega
  · intro n j p A b h
    unfold hook
    generalize ha : (A.filter fun c => c.1 > b.1 ∧ c.2 = b.2).card = a
    generalize hl : (A.filter fun c => c.2 > b.2 ∧ c.1 = b.1).card = l
    have ha' : a ≤ n := ha ▸ (card_filter_le _ _).trans h
    have hl' : l ≤ n := hl ▸ (card_filter_le _ _).trans h
    exact hooks j p n a l ha' hl'
  · intros
    rw [compute]
  · intros
    simp only [polarize, compute]

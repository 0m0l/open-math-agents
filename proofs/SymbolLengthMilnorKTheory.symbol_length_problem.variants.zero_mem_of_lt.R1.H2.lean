import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_zero_mem_of_lt_R1
import Mathlib

/-! Combined Milnor K-theory symbol-length vanishing over complex rational function
fields: the quadratic-form proof at `p = 2` and the odd-prime Bloch–Kato/Tsen-style
argument. Assembled from the merged child proofs. Credits: @hyprspacecoyote, @yus100,
and the original child-proof authors. -/


-- Reduction SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt.R1.H2.R1 of step SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt.R1.H2
-- Credit: @hyprspacecoyote
--
-- Step H2 asks for K_{m+1}(C(x_1, ..., x_m))/p = 0 for m >= 3 and every prime p. The prime 2 and
-- the odd primes need different mathematics, so they are split:
--   H1  p = 2: elementary from quadratic forms. C(x_1, ..., x_m) has u-invariant 2^m (Lang's
--       degree count), so the form <<a_1, ..., a_m>> + <c> in 2^m + 1 variables is isotropic;
--       a nonzero pure value e of the Pfister form is a slot of {a_1, ..., a_m} and a norm
--       from F(sqrt(-c)), hence {a_1, ..., a_m, c} = 0. A complete Lean proof is ready as the
--       step proof (all m, not only m >= 3).
--   H2  p odd: needs Bass-Tate (Milnor's exact sequence with norms) or cd = m plus Bloch-Kato.

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_zero_mem_of_lt_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 3 ≤ m →
  0 ∈ MilnorK.symbolLengthBounds (MvRatFunc (Fin m) ℂ) 2 (m + 1)

def H2 : Prop := ∀ m p : ℕ, 3 ≤ m → p.Prime → p ≠ 2 →
  0 ∈ MilnorK.symbolLengthBounds (MvRatFunc (Fin m) ℂ) p (m + 1)

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_zero_mem_of_lt_R1.H2 := by
  intro h1 h2 m p hm hp
  by_cases hp2 : p = 2
  · subst hp2
    exact h1 m hm
  · exact h2 m p hm hp hp2

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_zero_mem_of_lt_R1_H2_R1



-- Step SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt.R1.H2.R1.H1:
-- K_{m+1}(C(x_1, ..., x_m))/2 = 0 (proved here for every m, the step asks m >= 3).
-- Credit: @hyprspacecoyote
--
-- Proof.
-- (1) Over C, R polynomials without constant term in N > R variables have a common nonzero
--     zero (Krull's height theorem against an explicit chain of primes, plus the
--     Nullstellensatz).
-- (2) Lang's box count over C[x_1, ..., x_m]: a diagonal quadratic form in more than 2^m
--     variables has a nonzero zero (N S^m unknowns against (r + 2S - 1)^m equations, S from a
--     limit argument). Clearing denominators: u(C(x_1, ..., x_m)) <= 2^m.
-- (3) Pfister values by recursion, Q(a :: l) = Q(l) + a Q(l) and P(a :: l) = P(l) + a Q(l).
--     In K_*/2 with -1 a square: a nonzero value q of Q(l) gives {l}{q} = 0 (norm lemma), and
--     a nonzero value e of P(l) gives {l} = {e}{l'} (slot lemma).
-- (4) <<a_1, ..., a_m>> + <c> has 2^m + 1 entries, so it is isotropic. Its pure part takes a
--     value e = -(x^2 + c z^2). Then {a_1, ..., a_m, c} = {l'}{e, c} = 0, and the degenerate
--     cases come from universality of an isotropic pure part.
namespace OMA.Artin2

open MvPolynomial

variable {k : Type*} [Field k]

/-- Substitute `0` for the variables `X j` with `j < i`. -/
noncomputable def kill (N i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j ↦ if (j : ℕ) < i then 0 else X j

theorem kill_succ_comp (N i : ℕ) :
    (kill (k := k) N (i + 1)).comp (kill N i) = kill N (i + 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [kill, AlgHom.comp_apply, aeval_X]
  split_ifs with h1 h2 <;> simp_all
  omega

theorem ker_kill_le (N i : ℕ) :
    RingHom.ker (kill (k := k) N i) ≤ RingHom.ker (kill (k := k) N (i + 1)) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← kill_succ_comp, AlgHom.comp_apply]
  erw [hf]
  simp

theorem height_ker_kill (N : ℕ) :
    ∀ i ≤ N, (i : ℕ∞) ≤ (RingHom.ker (kill (k := k) N i)).height := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have : (RingHom.ker (kill (k := k) N i)).IsPrime := RingHom.ker_isPrime _
    have : (RingHom.ker (kill (k := k) N (i + 1))).IsPrime := RingHom.ker_isPrime _
    have hlt : RingHom.ker (kill (k := k) N i) < RingHom.ker (kill (k := k) N (i + 1)) := by
      refine lt_of_le_of_ne (ker_kill_le N i) ?_
      intro h
      have hx : (X ⟨i, by omega⟩ : MvPolynomial (Fin N) k) ∈ RingHom.ker (kill (k := k) N (i + 1)) := by
        rw [RingHom.mem_ker]; simp [kill]
      rw [← h, RingHom.mem_ker] at hx
      simp [kill, X_ne_zero] at hx
    have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((i + 1 : ℕ) : ℕ∞) = (i : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (RingHom.ker (kill (k := k) N i)).height + 1 := by gcongr
      _ ≤ _ := this

theorem mem_ker_kill_N {N : ℕ} (f : MvPolynomial (Fin N) k) :
    f ∈ RingHom.ker (kill (k := k) N N) ↔ constantCoeff f = 0 := by
  have : kill (k := k) N N = aeval 0 := by
    apply MvPolynomial.algHom_ext; intro j; simp [kill]
  rw [RingHom.mem_ker, this, aeval_zero]
  simp

/-- Over an algebraically closed field, finitely many polynomials without constant term, fewer
than the number of variables, have a common nonzero zero. -/
theorem exists_common_zero [IsAlgClosed k] {N : ℕ} (s : Finset (MvPolynomial (Fin N) k))
    (hs : s.card < N) (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  by_contra hcon
  push Not at hcon
  set I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (s : Set _)
  set M := RingHom.ker (kill (k := k) N N)
  have hM : M.IsPrime := RingHom.ker_isPrime _
  have hIM : I ≤ M := by
    rw [Ideal.span_le]
    intro f hf
    exact (mem_ker_kill_N f).mpr (h0 f hf)
  -- every common zero of `I` is `0`
  have hzero : ∀ v ∈ zeroLocus k I, v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨f, hf, hfv⟩ := hcon v hv0
    apply hfv
    have := (mem_zeroLocus_iff.mp hv) f (Ideal.subset_span hf)
    simpa [aeval_eq_eval] using this
  have hMrad : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro f hf v hv
    rw [hzero v hv]
    have := (mem_ker_kill_N f).mp hf
    simpa [aeval_zero] using this
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hM, hIM⟩, fun q hq hqM ↦ ?_⟩
    exact hMrad.trans ((Ideal.IsPrime.radical_le_iff hq.1).mpr hq.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := height_ker_kill (k := k) N N le_rfl
  have : ((N : ℕ) : ℕ∞) ≤ s.card := h2.trans h1
  exact absurd (by exact_mod_cast this) (not_le.mpr hs)

theorem exists_common_zero' [IsAlgClosed k] {σ : Type*} [Fintype σ]
    (s : Finset (MvPolynomial σ k)) (hs : s.card < Fintype.card σ)
    (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  classical
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := exists_common_zero (s.image (rename e))
    (lt_of_le_of_lt Finset.card_image_le (by simpa using hs)) (by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      rw [constantCoeff_rename]; exact h0 g hg)
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · intro f hf
    have := hw (rename e f) (Finset.mem_image_of_mem _ hf)
    rwa [eval_rename] at this

/-- The exponent of `x ^ j * y ^ l`. -/
noncomputable def mono (j l : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 l

@[simp] lemma mono_zero (j l : ℕ) : mono j l 0 = j := by simp [mono]
@[simp] lemma mono_one (j l : ℕ) : mono j l 1 = l := by simp [mono]
/-- Exponent vector of the monomial `∏ x_i ^ e_i`. -/
noncomputable def expo {m : ℕ} (e : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp] lemma expo_apply {m : ℕ} (e : Fin m → ℕ) (i : Fin m) : expo e i = e i := by
  simp [expo]

lemma expo_injective {m : ℕ} : Function.Injective (expo (m := m)) := by
  intro e e' h; funext i; simpa using congrArg (fun f ↦ f i) h

lemma degreeOf_map_le'' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m : ℕ}
    (n : Fin m) (p : MvPolynomial (Fin m) R) : degreeOf n (map f p) ≤ degreeOf n p := by
  rw [degreeOf_le_iff]
  intro d hd
  exact monomial_le_degreeOf n (support_map_subset f p hd)

/-- Lang's count over `C[x_1, ..., x_m]`, for a box of side `S`. -/
theorem lang_poly_gen {m : ℕ} {ι : Type*} [Fintype ι] (P : ι → MvPolynomial (Fin m) ℂ)
    (r S : ℕ) (hr : ∀ j n, degreeOf n (P j) ≤ r) (hS : 0 < S)
    (hcnt : (r + 2 * S - 1) ^ m < Fintype.card ι * S ^ m) :
    ∃ W : ι → MvPolynomial (Fin m) ℂ, W ≠ 0 ∧ ∑ j, P j * W j ^ 2 = 0 := by
  classical
  set E := r + 2 * S - 1 with hE
  let U := ι × (Fin m → Fin S)
  let V : ι → MvPolynomial (Fin m) (MvPolynomial U ℂ) := fun j ↦
    ∑ e : Fin m → Fin S, monomial (expo fun i ↦ (e i : ℕ)) (X (j, e))
  let Q : MvPolynomial (Fin m) (MvPolynomial U ℂ) := ∑ j, map C (P j) * V j ^ 2
  let eqs : Finset (MvPolynomial U ℂ) :=
    (Finset.univ : Finset (Fin m → Fin E)).image fun e ↦ coeff (expo fun i ↦ (e i : ℕ)) Q
  have hV : ∀ j n, degreeOf n (V j) ≤ S - 1 := by
    intro j n
    rw [degreeOf_le_iff]
    intro d hd
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    have := support_monomial_subset he
    rw [Finset.mem_singleton] at this
    subst this
    have := (e n).isLt
    simp only [expo_apply]
    omega
  have hQ : ∀ n, degreeOf n Q ≤ r + 2 * (S - 1) := by
    intro n
    refine (degreeOf_sum_le n _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    refine (degreeOf_mul_le n _ _).trans (add_le_add ((degreeOf_map_le'' C n _).trans (hr j n))
      ((degreeOf_pow_le n _ 2).trans ?_))
    exact Nat.mul_le_mul_left 2 (hV j n)
  have hcoeff : ∀ d : Fin m →₀ ℕ, (∃ n, E ≤ d n) → coeff d Q = 0 := by
    rintro d ⟨n, hn⟩
    by_contra hc
    have := (monomial_le_degreeOf n (mem_support_iff.mpr hc)).trans (hQ n)
    omega
  have hmap0 : map (constantCoeff : MvPolynomial U ℂ →+* ℂ) Q = 0 := by
    have : ∀ j, map (constantCoeff : MvPolynomial U ℂ →+* ℂ) (V j) = 0 := by
      intro j
      simp [V, map_sum, map_monomial]
    simp [Q, map_sum, this]
  have hcard : eqs.card < Fintype.card U := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, U]
    simpa using hcnt
  have h0 : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, hmap0, coeff_zero]
  obtain ⟨t, ht0, ht⟩ := exists_common_zero' (k := ℂ) eqs hcard h0
  let W : ι → MvPolynomial (Fin m) ℂ := fun j ↦ map (eval t) (V j)
  have hmapQ : map (eval t) Q = ∑ j, P j * W j ^ 2 := by
    have hc : (eval t).comp (C : ℂ →+* MvPolynomial U ℂ) = RingHom.id ℂ := by
      ext; simp
    simp only [Q, W, map_sum, map_mul, map_pow, map_map, hc, map_id]
  have hQ0 : map (eval t) Q = 0 := by
    ext d
    rw [coeff_map, coeff_zero]
    by_cases hd : ∀ n, d n < E
    · apply ht
      refine Finset.mem_image.mpr ⟨fun n ↦ ⟨d n, hd n⟩, Finset.mem_univ _, ?_⟩
      congr 1
      ext n
      simp
    · push Not at hd
      rw [hcoeff d hd, map_zero]
  refine ⟨W, ?_, hmapQ ▸ hQ0⟩
  obtain ⟨⟨j, e⟩, hu⟩ := Function.ne_iff.mp ht0
  intro hW
  apply hu
  have hWj : W j = 0 := congrFun hW j
  have key : coeff (expo fun i ↦ (e i : ℕ)) (W j) = t (j, e) := by
    simp only [W, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      rw [if_neg]
      intro h
      apply hne
      funext i
      have := congrArg (fun f ↦ f i) (expo_injective h)
      exact Fin.ext (by simpa using this)
    · simp
  rw [← key, hWj, coeff_zero]
  rfl

/-- A box side that makes Lang's count work when there are more than `2 ^ m` variables. -/
theorem exists_side (m r N : ℕ) (hN : 2 ^ m < N) :
    ∃ S, 0 < S ∧ (r + 2 * S - 1) ^ m < N * S ^ m := by
  have hlim : Filter.Tendsto (fun S : ℕ ↦ ((r : ℝ) / S + 2) ^ m) Filter.atTop
      (nhds ((0 + 2) ^ m)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).add_const 2).pow m
  have hlt : ((0 : ℝ) + 2) ^ m < N := by
    rw [zero_add]; exact_mod_cast hN
  obtain ⟨S, hS1, hS⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hlt))).exists
  refine ⟨S, hS1, ?_⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
  have h1 : ((r + 2 * S : ℕ) : ℝ) ^ m < N * (S : ℝ) ^ m := by
    have : ((r : ℝ) / S + 2) ^ m * (S : ℝ) ^ m = ((r + 2 * S : ℕ) : ℝ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; field_simp
    rw [← this]
    exact mul_lt_mul_of_pos_right hS (pow_pos hSpos m)
  have h2 : (r + 2 * S) ^ m < N * S ^ m := by exact_mod_cast h1
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le _ _) m) h2

/-- `C(x_1, ..., x_m)` has `u`-invariant at most `2 ^ m`. -/
theorem isotropic_gen {m : ℕ} {ι : Type*} [Fintype ι] (hι : 2 ^ m < Fintype.card ι)
    (q : ι → MvRatFunc (Fin m) ℂ) :
    ∃ v : ι → MvRatFunc (Fin m) ℂ, v ≠ 0 ∧ ∑ j, q j * v j ^ 2 = 0 := by
  classical
  have hex : ∀ j, ∃ nd : MvPolynomial (Fin m) ℂ × MvPolynomial (Fin m) ℂ, nd.2 ≠ 0 ∧
      q j = algebraMap _ (MvRatFunc (Fin m) ℂ) nd.1 / algebraMap _ (MvRatFunc (Fin m) ℂ) nd.2 := by
    intro j
    obtain ⟨n, d, hd, h⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin m) ℂ) (q j)
    exact ⟨(n, d), nonZeroDivisors.ne_zero hd, h.symm⟩
  choose nd hd hq using hex
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ)) :=
    IsFractionRing.injective _ _
  let P : ι → MvPolynomial (Fin m) ℂ := fun j ↦
    (nd j).1 * ∏ k ∈ Finset.univ.erase j, (nd k).2
  set r := ∑ j, ∑ n, degreeOf n (P j)
  have hr : ∀ j n, degreeOf n (P j) ≤ r := by
    intro j n
    exact (Finset.single_le_sum (f := fun n ↦ degreeOf n (P j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ n)).trans (Finset.single_le_sum (f := fun j ↦ ∑ n, degreeOf n (P j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  obtain ⟨S, hS, hcnt⟩ := exists_side m r (Fintype.card ι) hι
  obtain ⟨W, hW0, hW⟩ := lang_poly_gen P r S hr hS hcnt
  set Dn := ∏ k, (nd k).2
  have hDn : algebraMap _ (MvRatFunc (Fin m) ℂ) Dn ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k)
  have hP : ∀ j, algebraMap _ (MvRatFunc (Fin m) ℂ) (P j) =
      q j * algebraMap _ (MvRatFunc (Fin m) ℂ) Dn := by
    intro j
    have hdj : algebraMap _ (MvRatFunc (Fin m) ℂ) (nd j).2 ≠ 0 := (map_ne_zero_iff _ hinj).mpr (hd j)
    simp only [P, Dn, map_mul, map_prod, hq j]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ algebraMap _ (MvRatFunc (Fin m) ℂ) (nd k).2) (Finset.mem_univ j)]
    field_simp
  refine ⟨fun j ↦ algebraMap _ (MvRatFunc (Fin m) ℂ) (W j), ?_, ?_⟩
  · intro h
    apply hW0
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this ⊢
    exact (map_eq_zero_iff _ hinj).mp this
  · have := congrArg (algebraMap _ (MvRatFunc (Fin m) ℂ)) hW
    simp only [map_sum, map_mul, map_pow, map_zero, hP] at this
    have h2 : (∑ j, q j * algebraMap _ (MvRatFunc (Fin m) ℂ) (W j) ^ 2) *
        algebraMap _ (MvRatFunc (Fin m) ℂ) Dn = 0 := by
      rw [Finset.sum_mul, ← this]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact (mul_eq_zero.mp h2).resolve_right hDn

end OMA.Artin2

namespace OMA.Artin2K

open MilnorK

variable {F : Type*} [Field F]

theorem add_self_eq_zero (x : MilnorK F 2) : x + x = 0 := by
  have h2 : (2 : MilnorK F 2) = 0 := by exact_mod_cast natCast_eq_zero (F := F) 2
  rw [← two_mul, h2, zero_mul]

theorem neg_eq_self (x : MilnorK F 2) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_eq_zero]

theorem of_sq (u : Fˣ) : of 2 (u ^ 2) = 0 := by
  rw [of_pow, two_smul, add_self_eq_zero]

theorem of_neg_one (hi : ∃ i : F, i * i = -1) : of 2 (-1 : Fˣ) = 0 := by
  obtain ⟨i, hi⟩ := hi
  have hi0 : i ≠ 0 := by
    rintro rfl; simp at hi
  have : (-1 : Fˣ) = (Units.mk0 i hi0) ^ 2 := by
    ext; simp [sq, hi]
  rw [this, of_sq]

theorem of_neg (hi : ∃ i : F, i * i = -1) (a : Fˣ) : of 2 (-a) = of 2 a := by
  rw [show -a = (-1) * a by simp, of_mul, of_neg_one hi, zero_add]

theorem of_mul_self (hi : ∃ i : F, i * i = -1) (a : Fˣ) : of 2 a * of 2 a = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have h1 : (1 : F) - a ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1; linear_combination -h
  have h2 : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1
    have : ((a⁻¹ : Fˣ) : F) = 1 := by linear_combination -h
    simpa using congrArg (fun z : F ↦ z⁻¹) this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : of 2 a * of 2 b = 0 := of_mul_of_eq_zero 2 a b (by simp [b])
  have hc : of 2 a⁻¹ * of 2 c = 0 := of_mul_of_eq_zero 2 a⁻¹ c (by simp [c])
  have hc' : of 2 a * of 2 c = 0 := by
    rw [of_inv, neg_eq_self] at hc; exact hc
  have hneg : -a = b * c⁻¹ := by
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    ext
    simp only [Units.val_neg, Units.val_mul, b, c, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
    have : (a : F) - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  have : of 2 a * of 2 (-a) = 0 := by
    rw [hneg, of_mul, of_inv, neg_eq_self, mul_add, hb, hc', add_zero]
  rwa [of_neg hi] at this

theorem of_comm (hi : ∃ i : F, i * i = -1) (a b : Fˣ) : of 2 a * of 2 b = of 2 b * of 2 a := by
  have h := of_mul_self hi (a * b)
  rw [of_mul, add_mul, mul_add, mul_add, of_mul_self hi a, of_mul_self hi b, zero_add,
    add_zero] at h
  rw [← neg_eq_self (of 2 b * of 2 a)]
  exact eq_neg_of_add_eq_zero_left h

/-- `{s, t} = {e, s t}` when `s + t = e`. -/
theorem steinberg2 (hi : ∃ i : F, i * i = -1) (s t e : Fˣ) (h : (s : F) + t = e) :
    of 2 s * of 2 t = of 2 e * of 2 (s * t) := by
  have hst : of 2 (s * e⁻¹) * of 2 (t * e⁻¹) = 0 :=
    of_mul_of_eq_zero 2 _ _ (by
      have he : (e : F) ≠ 0 := e.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp; linear_combination h)
  simp only [of_mul, of_inv, neg_eq_self] at hst
  rw [add_mul, mul_add, mul_add, of_mul_self hi e, add_zero] at hst
  rw [of_mul, mul_add, of_comm hi e s]
  have h3 : of 2 s * of 2 t = -(of 2 s * of 2 e + of 2 e * of 2 t) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hst)
  rw [h3, neg_eq_self]

/-- If `e = a x² + b y²` then `{a, b} = {e, a b}`. -/
theorem slot2 (hi : ∃ i : F, i * i = -1) (a b e : Fˣ) (x y : F) (h : (e : F) = a * x ^ 2 + b * y ^ 2) :
    of 2 a * of 2 b = of 2 e * of 2 (a * b) := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by rintro rfl; subst hx; simp at h
    have he : e = b * (Units.mk0 y hy) ^ 2 := by ext; simp [h, hx]
    rw [he, of_mul, of_sq, add_zero, of_mul, mul_add, of_mul_self hi, add_zero, of_comm hi]
  by_cases hy : y = 0
  · have he : e = a * (Units.mk0 x hx) ^ 2 := by ext; simp [h, hy]
    rw [he, of_mul, of_sq, add_zero, of_mul, mul_add, of_mul_self hi, zero_add]
  set s := a * (Units.mk0 x hx) ^ 2
  set t := b * (Units.mk0 y hy) ^ 2
  have hst := steinberg2 hi s t e (by simp [s, t, h])
  have e1 : of 2 s = of 2 a := by simp only [s, of_mul, of_sq, add_zero]
  have e2 : of 2 t = of 2 b := by simp only [t, of_mul, of_sq, add_zero]
  have e3 : of 2 (s * t) = of 2 (a * b) := by
    simp only [s, t, of_mul, of_sq, add_zero]
  rw [e1, e2, e3] at hst
  exact hst

/-- If `u = x² + b z² ≠ 0` then `{u, b} = 0`. -/
theorem norm_slot (hi : ∃ i : F, i * i = -1) (b u : Fˣ) (x z : F) (h : (u : F) = x ^ 2 + b * z ^ 2) :
    of 2 u * of 2 b = 0 := by
  have := slot2 hi b 1 u z x (by rw [h]; simp; ring)
  rw [of_one, mul_zero, mul_one] at this
  exact this.symm

end OMA.Artin2K

namespace OMA.PfK

open MilnorK OMA.Artin2K

variable {F : Type*} [Field F]

/-- The class `{a_1, ..., a_n}` of a list of units. -/
noncomputable def S (l : List Fˣ) : MilnorK F 2 := (l.map (of 2)).prod

@[simp] lemma S_nil : S ([] : List Fˣ) = 1 := rfl

@[simp] lemma S_cons (a : Fˣ) (l : List Fˣ) : S (a :: l) = of 2 a * S l := by
  simp [S]

lemma commute_S (hi : ∃ i : F, i * i = -1) (a : Fˣ) (l : List Fˣ) :
    Commute (of 2 a) (S l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons b l ih => rw [S_cons]; exact Commute.mul_right (of_comm hi a b) ih

/-- Values (including `0`) of the Pfister form `<<l>>`. -/
def Qv : List Fˣ → Set F
  | [] => {y | ∃ x, y = x ^ 2}
  | a :: l => {y | ∃ q₁ ∈ Qv l, ∃ q₂ ∈ Qv l, y = q₁ + a * q₂}

/-- Values (including `0`) of the pure part of `<<l>>`. -/
def Pv : List Fˣ → Set F
  | [] => {0}
  | a :: l => {y | ∃ p ∈ Pv l, ∃ q ∈ Qv l, y = p + a * q}

/-- Values of a Pfister form are norms: `{l, q} = 0`. -/
theorem norm_Qv (hi : ∃ i : F, i * i = -1) :
    ∀ (l : List Fˣ) (q : Fˣ), (q : F) ∈ Qv l → S l * of 2 q = 0 := by
  intro l
  induction l with
  | nil =>
    rintro q ⟨x, hx⟩
    have hx0 : x ≠ 0 := by rintro rfl; exact q.ne_zero (by simpa using hx)
    have : q = (Units.mk0 x hx0) ^ 2 := by ext; simp [hx]
    rw [this, of_sq, mul_zero]
  | cons a l ih =>
    rintro q ⟨q₁, h₁, q₂, h₂, hq⟩
    have hcomm := commute_S hi a l
    rw [S_cons]
    by_cases hq₂ : q₂ = 0
    · have hq₁ : q₁ ≠ 0 := by rintro rfl; apply q.ne_zero; rw [hq, hq₂]; simp
      have hu : ((Units.mk0 q₁ hq₁ : Fˣ) : F) ∈ Qv l := by simpa using h₁
      have : q = Units.mk0 q₁ hq₁ := by ext; simp [hq, hq₂]
      rw [this, mul_assoc, ih _ hu, mul_zero]
    by_cases hq₁ : q₁ = 0
    · have hu : ((Units.mk0 q₂ hq₂ : Fˣ) : F) ∈ Qv l := by simpa using h₂
      have : q = a * Units.mk0 q₂ hq₂ := by ext; simp [hq, hq₁]
      rw [this, of_mul, mul_add]
      have t1 : of 2 a * S l * of 2 a = 0 := by
        rw [mul_assoc, ← hcomm.eq, ← mul_assoc, of_mul_self hi, zero_mul]
      have t2 : of 2 a * S l * of 2 (Units.mk0 q₂ hq₂) = 0 := by
        rw [mul_assoc, ih _ hu, mul_zero]
      rw [t1, t2, add_zero]
    set u₁ := Units.mk0 q₁ hq₁ with hu₁def
    set u₂ := Units.mk0 q₂ hq₂ with hu₂def
    have hu1 : (u₁ : F) ∈ Qv l := by simpa [hu₁def] using h₁
    have hu2 : (u₂ : F) ∈ Qv l := by simpa [hu₂def] using h₂
    set c := a * u₂ * u₁⁻¹ with hcdef
    have hw : (1 : F) + c ≠ 0 := by
      intro h
      apply q.ne_zero
      rw [hq]
      have : (q₁ : F) + a * q₂ = q₁ * (1 + c) := by
        simp only [hcdef, hu₁def, hu₂def, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
        field_simp
      rw [this, h, mul_zero]
    set w := Units.mk0 _ hw with hwdef
    have hqw : q = u₁ * w := by
      ext
      simp only [hq, hwdef, hu₁def, hcdef, hu₂def, Units.val_mul, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      field_simp
    have ha : a = c * u₁ * u₂⁻¹ := by
      rw [hcdef]; group
    have hcw : of 2 c * of 2 w = 0 := by
      have := of_mul_of_eq_zero 2 (-c) w (by simp only [hwdef, Units.val_neg, Units.val_mk0]; ring)
      rwa [of_neg hi] at this
    rw [hqw, of_mul, mul_add]
    have t1 : of 2 a * S l * of 2 u₁ = 0 := by rw [mul_assoc, ih u₁ hu1, mul_zero]
    have t2 : of 2 a * S l * of 2 w = 0 := by
      rw [hcomm.eq, mul_assoc]
      have hsplit : of 2 a * of 2 w = of 2 u₁ * of 2 w + of 2 u₂ * of 2 w := by
        rw [ha, of_mul, of_mul, of_inv, OMA.Artin2K.neg_eq_self, add_mul, add_mul, hcw, zero_add]
      rw [hsplit, mul_add, ← mul_assoc, ← mul_assoc, ih u₁ hu1, ih u₂ hu2, zero_mul, add_zero]
    rw [t1, t2, add_zero]

/-- Slot lemma: a nonzero value `e` of the pure part of `<<l>>` is a slot of `{l}`. -/
theorem slot_Pv (hi : ∃ i : F, i * i = -1) :
    ∀ (l : List Fˣ) (e : Fˣ), (e : F) ∈ Pv l → ∃ l' : List Fˣ, S l = of 2 e * S l' := by
  intro l
  induction l with
  | nil =>
    rintro e he
    exact absurd (show (e : F) = 0 from he) e.ne_zero
  | cons a l ih =>
    rintro e ⟨p, hp, q, hq, he⟩
    by_cases hq0 : q = 0
    · obtain ⟨l', hl'⟩ := ih e (by rw [he, hq0, mul_zero, add_zero]; exact hp)
      refine ⟨a :: l', ?_⟩
      rw [S_cons, hl', S_cons, ← mul_assoc, ← mul_assoc, of_comm hi a e]
    set uq := Units.mk0 q hq0 with huqdef
    have hnorm := norm_Qv hi l uq (by simpa [huqdef] using hq)
    have hSa : S (a :: l) = S l * of 2 (a * uq) := by
      rw [S_cons, (commute_S hi a l).eq, of_mul, mul_add, hnorm, add_zero]
    by_cases hp0 : p = 0
    · refine ⟨l, ?_⟩
      have : e = a * uq := by ext; simp [he, hp0, huqdef]
      rw [hSa, ← this, (commute_S hi e l).eq]
    set up := Units.mk0 p hp0 with hupdef
    obtain ⟨l', hl'⟩ := ih up (by simpa [hupdef] using hp)
    set c := a * uq
    have hst := steinberg2 hi up c e (by simp [hupdef, c, huqdef, he])
    refine ⟨(up * c) :: l', ?_⟩
    rw [hSa, hl', S_cons, mul_assoc, ← (commute_S hi c l').eq, ← mul_assoc, hst, mul_assoc]

/-- The coefficient `∏_{i ∈ s} a_i` of the Pfister form. -/
noncomputable def coef {n : ℕ} (a : Fin n → Fˣ) (s : Fin n → Bool) : F :=
  ∏ i, if s i then (a i : F) else 1

lemma coef_ne_zero {n : ℕ} (a : Fin n → Fˣ) (s : Fin n → Bool) : coef a s ≠ 0 := by
  unfold coef
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  split_ifs
  · exact (a i).ne_zero
  · exact one_ne_zero

lemma coef_false {n : ℕ} (a : Fin n → Fˣ) : coef a (fun _ ↦ false) = 1 := by
  simp [coef]

lemma coef_cons {n : ℕ} (a : Fin (n + 1) → Fˣ) (b : Bool) (t : Fin n → Bool) :
    coef a (Fin.cons b t) = (if b then (a 0 : F) else 1) * coef (fun i ↦ a i.succ) t := by
  simp [coef, Fin.prod_univ_succ]

lemma sum_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → F) :
    ∑ s, g s = ∑ t : Fin n → Bool, g (Fin.cons true t) + ∑ t : Fin n → Bool, g (Fin.cons false t) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Bool) (fun p ↦ g (Fin.cons p.1 p.2)) g
    (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]

/-- Values of the diagonal form `∑ coef a s * x_s ^ 2` lie in `Qv`, and in `Pv` when the
coefficient of `1` is not used. -/
theorem mem_Qv_Pv : ∀ (n : ℕ) (a : Fin n → Fˣ) (x : (Fin n → Bool) → F),
    (∑ s, coef a s * x s ^ 2 ∈ Qv (List.ofFn a)) ∧
    (x (fun _ ↦ false) = 0 → ∑ s, coef a s * x s ^ 2 ∈ Pv (List.ofFn a)) := by
  intro n
  induction n with
  | zero =>
    intro a x
    have hs : ∀ s : Fin 0 → Bool, s = fun _ ↦ false := fun s ↦ funext fun i ↦ i.elim0
    have hsum : ∑ s, coef a s * x s ^ 2 = x (fun _ ↦ false) ^ 2 := by
      rw [Fintype.sum_eq_single (fun _ ↦ false) (fun s h ↦ absurd (hs s) h), coef_false, one_mul]
    refine ⟨⟨x (fun _ ↦ false), hsum⟩, fun h0 ↦ ?_⟩
    show _ = (0 : F)
    rw [hsum, h0]; ring
  | succ n ih =>
    intro a x
    rw [List.ofFn_succ]
    have hsplit : ∑ s, coef a s * x s ^ 2 =
        ∑ t, coef (fun i ↦ a i.succ) t * x (Fin.cons false t) ^ 2 +
        a 0 * ∑ t, coef (fun i ↦ a i.succ) t * x (Fin.cons true t) ^ 2 := by
      rw [sum_cons, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [coef_cons]; simp
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [coef_cons]; simp; ring
    obtain ⟨h1, h1'⟩ := ih (fun i ↦ a i.succ) (fun t ↦ x (Fin.cons false t))
    obtain ⟨h2, -⟩ := ih (fun i ↦ a i.succ) (fun t ↦ x (Fin.cons true t))
    refine ⟨⟨_, h1, _, h2, hsplit⟩, fun h0 ↦ ⟨_, h1' ?_, _, h2, hsplit⟩⟩
    have : (Fin.cons false (fun _ ↦ false) : Fin (n + 1) → Bool) = fun _ ↦ false := by
      funext i; refine Fin.cases rfl (fun j ↦ rfl) i
    simpa [this] using h0

/-- An isotropic pure part represents `1`. -/
theorem pure_universal {n : ℕ} (h2 : (2 : F) ≠ 0) (a : Fin n → Fˣ)
    (x : (Fin n → Bool) → F) (hx0 : x (fun _ ↦ false) = 0) (hx : x ≠ 0)
    (hsum : ∑ s, coef a s * x s ^ 2 = 0) :
    ∃ y : (Fin n → Bool) → F, y (fun _ ↦ false) = 0 ∧ ∑ s, coef a s * y s ^ 2 = 1 := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hk0 : k ≠ fun _ ↦ false := by rintro rfl; exact hk hx0
  have hck := coef_ne_zero a k
  have hk' : x k ≠ 0 := hk
  set lam := (1 - coef a k) / (2 * coef a k * x k)
  refine ⟨fun s ↦ lam * x s + if s = k then 1 else 0, ?_, ?_⟩
  · simp [hx0, Ne.symm hk0]
  · have : ∀ s, coef a s * (lam * x s + if s = k then 1 else 0) ^ 2 =
        lam ^ 2 * (coef a s * x s ^ 2) +
          (if s = k then 2 * lam * coef a k * x k + coef a k else 0) := by
      intro s
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun s _ ↦ this s, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
      mul_zero, zero_add, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
    simp only [lam]
    field_simp
    ring

/-- `K_{m+1}/2 = 0` once `-1` is a square, `2 ≠ 0`, and forms of dimension `2^m + 1` are
isotropic: `{a_1, ..., a_m, c} = 0`. -/
theorem kill (hi : ∃ i : F, i * i = -1) (h2 : (2 : F) ≠ 0) {m : ℕ}
    (hu : ∀ q : ((Fin m → Bool) ⊕ Unit) → F, ∃ v : ((Fin m → Bool) ⊕ Unit) → F, v ≠ 0 ∧
      ∑ j, q j * v j ^ 2 = 0)
    (a : Fin m → Fˣ) (c : Fˣ) : S (List.ofFn a) * of 2 c = 0 := by
  classical
  obtain ⟨i, hi'⟩ := hi
  obtain ⟨v, hv0, hv⟩ := hu (Sum.elim (coef a) fun _ ↦ (c : F))
  rw [Fintype.sum_sum_type] at hv
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.univ_unit, Finset.sum_singleton] at hv
  set x : (Fin m → Bool) → F := fun s ↦ v (Sum.inl s)
  set z := v (Sum.inr ())
  set o : Fin m → Bool := fun _ ↦ false
  set x' := Function.update x o 0
  set E := ∑ s, coef a s * x' s ^ 2
  have hv' : ∑ s, coef a s * x s ^ 2 + c * z ^ 2 = 0 := hv
  have hx_split : ∑ s, coef a s * x s ^ 2 =
      x o ^ 2 + ∑ s ∈ Finset.univ.erase o, coef a s * x s ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), coef_false, one_mul]
  have hE_split : E = ∑ s ∈ Finset.univ.erase o, coef a s * x s ^ 2 := by
    simp only [E]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
    simp only [x', Function.update_self]
    rw [zero_pow two_ne_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  have hE : E + x o ^ 2 + c * z ^ 2 = 0 := by
    rw [hx_split] at hv'; rw [hE_split]; linear_combination hv'
  have hEP : E ∈ Pv (List.ofFn a) := (mem_Qv_Pv m a x').2 (by show x' o = 0; simp [x'])
  by_cases hE0 : E = 0
  · have hoz : x o ^ 2 + (c : F) * z ^ 2 = 0 := by linear_combination hE - hE0
    by_cases hz : z = 0
    · have hxo : x o = 0 := by simpa [hz] using hoz
      -- pure part isotropic
      have hx' : x' = x := by
        funext s; by_cases hs : s = o
        · subst hs; simp [x', hxo]
        · simp [x', Function.update_of_ne hs]
      have hxne : x ≠ 0 := by
        intro h; apply hv0; funext j
        rcases j with s | u
        · exact congrFun h s
        · cases u; exact hz
      obtain ⟨y, hy0, hy⟩ := pure_universal h2 a x hxo hxne (by rw [← hx']; exact hE0)
      have h1 : ((1 : Fˣ) : F) ∈ Pv (List.ofFn a) := by
        rw [Units.val_one, ← hy]; exact (mem_Qv_Pv m a y).2 hy0
      obtain ⟨l', hl'⟩ := slot_Pv ⟨i, hi'⟩ _ 1 h1
      rw [hl', of_one, zero_mul, zero_mul]
    · have hxo : x o ≠ 0 := by
        intro h; apply hz
        have : (c : F) * z ^ 2 = 0 := by simpa [h] using hoz
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
          ((mul_eq_zero.mp this).resolve_left c.ne_zero)
      have hc : c = -(Units.mk0 (x o) hxo * (Units.mk0 z hz)⁻¹) ^ 2 := by
        ext
        simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0,
          Units.val_inv_eq_inv_val]
        field_simp
        linear_combination hoz
      rw [hc, of_neg ⟨i, hi'⟩, of_sq, mul_zero]
  · set e := Units.mk0 E hE0
    obtain ⟨l', hl'⟩ := slot_Pv ⟨i, hi'⟩ _ e hEP
    have hec : of 2 e * of 2 c = 0 :=
      norm_slot ⟨i, hi'⟩ c e (i * x o) (i * z) (by
        simp only [e, Units.val_mk0]
        linear_combination (-(x o) ^ 2 - (c : F) * z ^ 2) * hi' + hE)
    rw [hl', mul_assoc, ← (commute_S ⟨i, hi'⟩ c l').eq, ← mul_assoc, hec, zero_mul]

end OMA.PfK

namespace OMA.PfK

open MilnorK

theorem sqrt_neg_one (m : ℕ) : ∃ i : MvRatFunc (Fin m) ℂ, i * i = -1 :=
  ⟨algebraMap (MvPolynomial (Fin m) ℂ) _ (MvPolynomial.C Complex.I), by
    rw [← map_mul, ← MvPolynomial.C_mul, Complex.I_mul_I, MvPolynomial.C_neg,
      MvPolynomial.C_1, map_neg, map_one]⟩

theorem two_ne_zero' (m : ℕ) : (2 : MvRatFunc (Fin m) ℂ) ≠ 0 := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ)
  have h : (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin m) ℂ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]; norm_num
  have h' := (map_ne_zero_iff _ hinj).mpr h
  have e : (algebraMap (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ)) (MvPolynomial.C 2) = 2 := by
    rw [show (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin m) ℂ) = 2 from map_ofNat _ 2, map_ofNat]
  rwa [e] at h'

/-- Bass-Tate vanishing for `p = 2`: `K_{m+1}(C(x_1, ..., x_m))/2 = 0`. -/
theorem grade_succ_bot (m : ℕ) : grade (MvRatFunc (Fin m) ℂ) 2 (m + 1) = ⊥ := by
  rw [eq_bot_iff, MilnorK.grade, AddSubgroup.closure_le]
  rintro _ ⟨s, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_bot, symbol_succ]
  have hS : symbol 2 (fun i ↦ s i.succ) = S (List.ofFn fun i ↦ s i.succ) := by
    simp [symbol, S, List.map_ofFn, Function.comp_def]
  rw [hS, (commute_S (sqrt_neg_one m) (s 0) _).eq]
  refine kill (sqrt_neg_one m) (two_ne_zero' m) (fun q ↦ OMA.Artin2.isotropic_gen ?_ q) _ (s 0)
  simp [Fintype.card_sum]

end OMA.PfK

theorem symbolLengthEvenPrimeProof : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_zero_mem_of_lt_R1_H2_R1.H1 :=
  fun m _ ↦ (MilnorK.zero_mem_symbolLengthBounds_iff _ _).mpr (OMA.PfK.grade_succ_bot m)



-- Step SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt.R1.H2.R1.H2: hypothesis H2 of reduction SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt.R1.H2.R1
-- Credit: @yus100
-- H2 := ∀ m p : ℕ, 3 ≤ m → p.Prime → p ≠ 2 →   0 ∈ MilnorK.symbolLengthBounds (MvRatFunc (Fin m) ℂ) p (m + 1)

/-!
Step `SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt.R1.H2.R1.H2`:
for an odd prime `p` and `m ≥ 3`, `K^M_{m+1}(ℂ(x_1, …, x_m)) / p = 0`.

The proof builds no norm maps on Milnor K-theory. It shows, by induction on `n`, that over an
algebraically closed field `k` of characteristic `0` the symbol `{a_1, …, a_n}` of units of a field
`L ⊇ k` that are algebraically dependent over `k` vanishes modulo `p` (`main_vanish`).
For `{a_0, a_1, …, a_n}` with `a_0` transcendental, `y = {a_1, …, a_n}` dies over the compositum of
`L` with the algebraic closure of `k(a_0)` (induction), hence in a finite extension `L(T)`
(`milnor_continuity`); `a_0` is a norm from `L(T)` by Tsen's theorem (`tsen_norm`); and a class
that dies in a finite extension is killed by every norm from it (`norm_kills`).

The last statement replaces the norm maps. It follows from a grade-free form of Milnor's theorem
on `K(E(t))` (`milnor_ker`: a class with zero residue at every monic irreducible polynomial is
constant), proved through Milnor's degree filtration and the action of `K(E[X]/q)` on a quotient of
the filtration (`key_lemma`): if `y ∈ K(E)` dies in `K(E[X]/π)` then `y {π} = 0` in `K(E(t))`
(`pf_t`), so `y {π(0)} = 0` (`pf_zero`) and `y = 0` when `p ∤ deg π` (`inj_of_not_dvd`).

Reused code, with credit to the authors of the merged files it comes from: the sections
`BasicOddMilnorK`, `TwistDualAndResidue` and `RatFuncValuations` (functoriality, parity, twisted
dual numbers, residue maps, the valuations of `E(t)`) are copied from the merged proof
`proofs/…zero_mem_of_lt.R1.H1.lean`; `exists_lift` and the trichotomy and two-irreducibles lemmas
follow the merged reduction `reductions/…zero_mem_of_lt.R1.H1.R1.lean`; the Tsen–Lang count and
Lang's step follow the merged proof `proofs/…zero_mem_of_lt.R1.H1.R1.H1.lean`.
-/

namespace OMA.ZML

section ZMLPrelude

open MilnorK Polynomial

section BasicOddMilnorK

variable {F : Type*} [Field F]

theorem mk_neg_mul {p : ℕ} (x y : MilnorK F p) : (-x) * y = -(x * y) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← add_mul, neg_add_cancel, zero_mul]

theorem mk_mul_neg {p : ℕ} (x y : MilnorK F p) : x * (-y) = -(x * y) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mul_add, neg_add_cancel, mul_zero]

theorem mk_neg_mul_neg {p : ℕ} (x y : MilnorK F p) : (-x) * (-y) = x * y := by
  rw [mk_neg_mul, mk_mul_neg, neg_neg]

theorem p_nsmul_eq_zero (p : ℕ) (x : MilnorK F p) : p • x = 0 := by
  rw [nsmul_eq_mul, natCast_eq_zero, zero_mul]

theorem of_pow_p (p : ℕ) (a : Fˣ) : of p (a ^ p) = 0 := by
  rw [of_pow, p_nsmul_eq_zero]

theorem of_neg_one_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    of p (-1 : Fˣ) = 0 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpow : (-1 : Fˣ) ^ p = -1 := by
    ext
    simp [hodd.neg_one_pow]
  rw [← hpow, of_pow_p]

theorem of_neg_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : Fˣ) :
    of p (-a) = of p a := by
  have : (-a : Fˣ) = (-1 : Fˣ) * a := by simp
  rw [this, of_mul, of_neg_one_odd hp hp2, zero_add]

theorem of_mul_self_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : Fˣ) :
    of p a * of p a = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have h1 : (1 : F) - (a : F) ≠ 0 := by
    intro h
    apply ha
    apply Units.ext
    show (a : F) = 1
    linear_combination -h
  have h2 : (1 : F) - ((a⁻¹ : Fˣ) : F) ≠ 0 := by
    intro h
    apply ha
    apply Units.ext
    show (a : F) = 1
    have hinv : ((a⁻¹ : Fˣ) : F) = 1 := by linear_combination -h
    have := congrArg Inv.inv hinv
    simpa using this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : of p a * of p b = 0 := of_mul_of_eq_zero p a b (by simp [b])
  have hc : of p a⁻¹ * of p c = 0 := of_mul_of_eq_zero p a⁻¹ c (by simp [c])
  have hc' : of p a * of p c = 0 := by
    rw [of_inv, mk_neg_mul, neg_eq_zero] at hc
    exact hc
  have hneg : (-a : Fˣ) = b * c⁻¹ := by
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    have ha1 : (a : F) - 1 ≠ 0 := fun h => h1 (by linear_combination -h)
    apply Units.ext
    simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, b, c]
    have h2' : (1 : F) - (a : F)⁻¹ = ((a : F) - 1) / (a : F) := by field_simp
    rw [h2']
    field_simp
    ring
  calc of p a * of p a
      = of p a * of p (-a) := by rw [of_neg_odd hp hp2]
    _ = of p a * of p (b * c⁻¹) := by rw [hneg]
    _ = of p a * of p b - of p a * of p c := by
        rw [of_mul, of_inv, mul_add, mk_mul_neg, sub_eq_add_neg]
    _ = 0 := by rw [hb, hc', sub_self]

theorem of_mul_anticomm {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : Fˣ) :
    of p a * of p b = -(of p b * of p a) := by
  have h := of_mul_self_odd hp hp2 (a * b)
  rw [of_mul, mul_add, add_mul, add_mul, of_mul_self_odd hp hp2 a, of_mul_self_odd hp hp2 b,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem of_mul_eq_zero_of_add_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : Fˣ)
    (h : (a : F) + (b : F) = 0) : of p a * of p b = 0 := by
  have hab : b = -a := Units.ext (by show (b : F) = -(a : F); linear_combination h)
  rw [hab, of_neg_odd hp hp2, of_mul_self_odd hp hp2]

/-- Functoriality of `MilnorK · p` along a ring homomorphism between fields. -/
noncomputable def mapRingHom {E : Type*} [Field E] (p : ℕ) (f : F →+* E) :
    MilnorK F p →+* MilnorK E p :=
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ
      ((ofHom (F := E) p).comp
        (AddMonoidHom.mk' (fun a : Additive Fˣ => Additive.ofMul (Units.map f.toMonoidHom a.toMul))
          (fun a b => by simp))).toIntLinearMap).toRingHom, by
    intro x y h
    cases h with
    | steinberg a b hab =>
      simp only [RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_mul, map_zero, TensorAlgebra.lift_ι_apply, AddMonoidHom.coe_toIntLinearMap,
        AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, ofHom_apply, toMul_ofMul]
      apply of_mul_of_eq_zero
      simpa [map_add, map_one] using congrArg f hab
    | natCast =>
      simp⟩

@[simp]
theorem mapRingHom_of {E : Type*} [Field E] (p : ℕ) (f : F →+* E) (a : Fˣ) :
    mapRingHom p f (of p a) = of p (Units.map f.toMonoidHom a) := by
  simp [mapRingHom, of, RingQuot.lift_mkRingHom_apply]

theorem mapRingHom_grade {E : Type*} [Field E] (p : ℕ) (f : F →+* E) (n : ℕ)
    {x : MilnorK F p} (hx : x ∈ grade F p n) :
    mapRingHom p f x ∈ grade E p n := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    have : mapRingHom p f (symbol p s) = symbol p (fun i => Units.map f.toMonoidHom (s i)) := by
      simp only [symbol, map_list_prod, List.map_ofFn]
      congr 1
      ext i
      simp
    rw [this]
    exact symbol_mem_grade E p _
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact (grade E p n).add_mem ha hb
  · intro a _ ha
    rw [map_neg]
    exact (grade E p n).neg_mem ha

theorem grade_eq_bot_of_ringEquiv {E : Type*} [Field E] (p n : ℕ) (e : F ≃+* E)
    (h : grade E p n = ⊥) : grade F p n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : mapRingHom p (e : F →+* E) x ∈ grade E p n := mapRingHom_grade p _ n hx
  rw [h, AddSubgroup.mem_bot] at h1
  have hcomp : ∀ z : MilnorK F p,
      mapRingHom p (e.symm : E →+* F) (mapRingHom p (e : F →+* E) z) = z := by
    intro z
    obtain ⟨y, rfl⟩ := RingQuot.mkRingHom_surjective (MilnorK.Rel F p) z
    induction y using TensorAlgebra.induction with
    | algebraMap r => simp
    | ι a =>
      change mapRingHom p (e.symm : E →+* F) (mapRingHom p (e : F →+* E) (of p a.toMul)) =
        of p a.toMul
      rw [mapRingHom_of, mapRingHom_of]
      congr 1
      ext
      simp
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul a b iha ihb => simp [map_mul, iha, ihb]
  have hx0 : x = 0 := by
    rw [← hcomp x, h1, map_zero]
  simpa using hx0

/-- Parity involution on `MilnorK F p` sending `{a}` to `-{a}`. -/
noncomputable def parity (F : Type*) [Field F] (p : ℕ) : MilnorK F p →+* MilnorK F p :=
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ (-(ofHom (F := F) p)).toIntLinearMap).toRingHom, by
    intro x y h
    cases h with
    | steinberg a b hab =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_zero,
        TensorAlgebra.lift_ι_apply, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.neg_apply,
        ofHom_apply, toMul_ofMul]
      rw [mk_neg_mul_neg]
      exact of_mul_of_eq_zero p a b hab
    | natCast => simp⟩

@[simp]
theorem parity_of (p : ℕ) (a : Fˣ) : parity F p (of p a) = -of p a := by
  simp [parity, of, RingQuot.lift_mkRingHom_apply]

end BasicOddMilnorK

section TwistDualAndResidue

/-- Twisted dual numbers over `MilnorK κ p` with multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, a₁ * b₂ + b₁ * parity a₂)`. -/
structure TwistDual (κ : Type*) [Field κ] (p : ℕ) where
  fst : MilnorK κ p
  snd : MilnorK κ p

namespace TwistDual

variable {κ : Type*} [Field κ] {p : ℕ}

theorem ext {x y : TwistDual κ p} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

instance : Zero (TwistDual κ p) := ⟨⟨0, 0⟩⟩
instance : One (TwistDual κ p) := ⟨⟨1, 0⟩⟩
instance : Add (TwistDual κ p) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (TwistDual κ p) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (TwistDual κ p) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
noncomputable instance : Mul (TwistDual κ p) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * parity κ p y.fst⟩⟩
instance : NatCast (TwistDual κ p) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (TwistDual κ p) := ⟨fun n => ⟨n, 0⟩⟩

noncomputable instance : Ring (TwistDual κ p) where
  add_assoc a b c := by apply TwistDual.ext <;> exact add_assoc _ _ _
  zero_add a := by apply TwistDual.ext <;> exact zero_add _
  add_zero a := by apply TwistDual.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply TwistDual.ext <;> exact neg_add_cancel _
  add_comm a b := by apply TwistDual.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply TwistDual.ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    apply TwistDual.ext
    · exact mul_assoc _ _ _
    · show (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * parity κ p b.fst) * parity κ p c.fst =
        a.fst * (b.fst * c.snd + b.snd * parity κ p c.fst) +
          a.snd * parity κ p (b.fst * c.fst)
      rw [map_mul, mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc, add_assoc]
  one_mul a := by
    apply TwistDual.ext
    · exact one_mul _
    · show 1 * a.snd + 0 * parity κ p a.fst = a.snd
      simp
  mul_one a := by
    apply TwistDual.ext
    · exact mul_one _
    · show a.fst * 0 + a.snd * parity κ p 1 = a.snd
      simp
  left_distrib a b c := by
    apply TwistDual.ext
    · exact left_distrib _ _ _
    · show a.fst * (b.snd + c.snd) + a.snd * parity κ p (b.fst + c.fst) =
        (a.fst * b.snd + a.snd * parity κ p b.fst) + (a.fst * c.snd + a.snd * parity κ p c.fst)
      rw [map_add, mul_add, mul_add]
      abel
  right_distrib a b c := by
    apply TwistDual.ext
    · exact right_distrib _ _ _
    · show (a.fst + b.fst) * c.snd + (a.snd + b.snd) * parity κ p c.fst =
        (a.fst * c.snd + a.snd * parity κ p c.fst) + (b.fst * c.snd + b.snd * parity κ p c.fst)
      rw [add_mul, add_mul]
      abel
  zero_mul a := by
    apply TwistDual.ext
    · exact zero_mul _
    · show 0 * a.snd + 0 * parity κ p a.fst = 0
      simp
  mul_zero a := by
    apply TwistDual.ext
    · exact mul_zero _
    · show a.fst * 0 + a.snd * parity κ p 0 = 0
      simp
  natCast_zero := by apply TwistDual.ext <;> exact Nat.cast_zero
  natCast_succ n := by
    apply TwistDual.ext
    · exact Nat.cast_succ n
    · exact (add_zero 0).symm
  intCast_ofNat n := by apply TwistDual.ext <;> rfl
  intCast_negSucc n := by
    apply TwistDual.ext
    · exact Int.cast_negSucc n
    · exact neg_zero.symm

@[simp] theorem fst_zero : (0 : TwistDual κ p).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : TwistDual κ p).snd = 0 := rfl
@[simp] theorem fst_one : (1 : TwistDual κ p).fst = 1 := rfl
@[simp] theorem snd_one : (1 : TwistDual κ p).snd = 0 := rfl
@[simp] theorem fst_add (x y : TwistDual κ p) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : TwistDual κ p) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : TwistDual κ p) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : TwistDual κ p) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_mul (x y : TwistDual κ p) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem snd_mul (x y : TwistDual κ p) :
    (x * y).snd = x.fst * y.snd + x.snd * parity κ p y.fst := rfl
@[simp] theorem fst_natCast (n : ℕ) : (n : TwistDual κ p).fst = (n : MilnorK κ p) := rfl
@[simp] theorem snd_natCast (n : ℕ) : (n : TwistDual κ p).snd = 0 := rfl

end TwistDual

/-- Data of a discrete valuation with a chosen uniformizer, giving a residue map on `MilnorK`. -/
structure DiscreteValData (K κ : Type*) [Field K] [Field κ] where
  val : Additive Kˣ →+ ℤ
  res : Kˣ →* κˣ
  steinberg_pos : ∀ a b : Kˣ, (a : K) + (b : K) = 1 → 0 < val (Additive.ofMul a) →
    val (Additive.ofMul b) = 0 ∧ res b = 1
  steinberg_zero_pos : ∀ a b : Kˣ, (a : K) + (b : K) = 1 →
    val (Additive.ofMul a) = 0 → 0 < val (Additive.ofMul b) → res a = 1
  steinberg_zero_zero : ∀ a b : Kˣ, (a : K) + (b : K) = 1 →
    val (Additive.ofMul a) = 0 → val (Additive.ofMul b) = 0 → (res a : κ) + (res b : κ) = 1
  steinberg_neg : ∀ a b : Kˣ, (a : K) + (b : K) = 1 → val (Additive.ofMul a) < 0 →
    val (Additive.ofMul b) = val (Additive.ofMul a) ∧ res b = -(res a)

/-- The full Milnor residue ring homomorphism `MilnorK K p →+* TwistDual κ p`. -/
noncomputable def DiscreteValData.theta {K κ : Type*} [Field K] [Field κ]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (D : DiscreteValData K κ) :
    MilnorK K p →+* TwistDual κ p :=
  let φ : Additive Kˣ →+ TwistDual κ p :=
    { toFun := fun a => ⟨of p (D.res a.toMul), (D.val a : MilnorK κ p)⟩
      map_zero' := by apply TwistDual.ext <;> simp
      map_add' := fun a b => by
        apply TwistDual.ext
        · change of p (D.res (a.toMul * b.toMul)) = of p (D.res a.toMul) + of p (D.res b.toMul)
          rw [map_mul, of_mul]
        · change ((D.val (a + b) : ℤ) : MilnorK κ p) = (D.val a : MilnorK κ p) + (D.val b : MilnorK κ p)
          rw [map_add, Int.cast_add] }
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ φ.toIntLinearMap).toRingHom, by
    intro x y h
    cases h with
    | steinberg a b hab =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_zero,
        TensorAlgebra.lift_ι_apply, AddMonoidHom.coe_toIntLinearMap]
      change (⟨of p (D.res a), (D.val (Additive.ofMul a) : MilnorK κ p)⟩ : TwistDual κ p) *
        ⟨of p (D.res b), (D.val (Additive.ofMul b) : MilnorK κ p)⟩ = 0
      rcases lt_trichotomy (D.val (Additive.ofMul a)) 0 with hneg | hzero | hpos
      · obtain ⟨hvb, hrb⟩ := D.steinberg_neg a b hab hneg
        apply TwistDual.ext
        · simp only [TwistDual.fst_mul, TwistDual.fst_zero, hrb, of_neg_odd hp hp2,
            of_mul_self_odd hp hp2]
        · simp only [TwistDual.snd_mul, TwistDual.snd_zero, hvb, hrb, of_neg_odd hp hp2,
            parity_of]
          rw [mk_mul_neg, ← Int.cast_comm (D.val (Additive.ofMul a)) (of p (D.res a))]
          exact add_neg_cancel _
      · rcases lt_trichotomy (D.val (Additive.ofMul b)) 0 with hbneg | hbzero | hbpos
        · have hab' : (b : K) + (a : K) = 1 := by rw [add_comm]; exact hab
          obtain ⟨hva, _⟩ := D.steinberg_neg b a hab' hbneg
          omega
        · have hres := D.steinberg_zero_zero a b hab hzero hbzero
          apply TwistDual.ext
          · simp only [TwistDual.fst_mul, TwistDual.fst_zero]
            exact of_mul_of_eq_zero p _ _ hres
          · simp [hzero, hbzero]
        · have hra := D.steinberg_zero_pos a b hab hzero hbpos
          apply TwistDual.ext
          · simp [hra]
          · simp [hzero, hra]
      · obtain ⟨hvb, hrb⟩ := D.steinberg_pos a b hab hpos
        apply TwistDual.ext
        · simp [hrb]
        · simp [hvb, hrb]
    | natCast =>
      apply TwistDual.ext
      · simp
      · simp⟩

@[simp]
theorem DiscreteValData.theta_of {K κ : Type*} [Field K] [Field κ]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (D : DiscreteValData K κ) (a : Kˣ) :
    D.theta hp hp2 (of p a) = ⟨of p (D.res a), (D.val (Additive.ofMul a) : MilnorK κ p)⟩ := by
  simp [DiscreteValData.theta, of, RingQuot.lift_mkRingHom_apply]

/-- The additive residue homomorphism `∂_v : MilnorK K p →+ MilnorK κ p`. -/
noncomputable def DiscreteValData.partialHom {K κ : Type*} [Field K] [Field κ]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (D : DiscreteValData K κ) :
    MilnorK K p →+ MilnorK κ p where
  toFun x := (D.theta hp hp2 x).snd
  map_zero' := by simp
  map_add' x y := by simp

theorem DiscreteValData.partialHom_of_mul_of_val_zero {K κ : Type*} [Field K] [Field κ]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (D : DiscreteValData K κ) (a : Kˣ)
    (ha : D.val (Additive.ofMul a) = 0) (y : MilnorK K p) :
    D.partialHom hp hp2 (of p a * y) = of p (D.res a) * D.partialHom hp hp2 y := by
  simp [DiscreteValData.partialHom, ha]

theorem DiscreteValData.partialHom_mul_of_val_zero {K κ : Type*} [Field K] [Field κ]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (D : DiscreteValData K κ)
    (x y : MilnorK K p) (hx : (D.theta hp hp2 x).snd = 0) (hy : (D.theta hp hp2 y).snd = 0) :
    D.partialHom hp hp2 (x * y) = 0 := by
  simp [DiscreteValData.partialHom, hx, hy]

theorem DiscreteValData.partialHom_grade_succ {K κ : Type*} [Field K] [Field κ]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (D : DiscreteValData K κ)
    (n : ℕ) {x : MilnorK K p} (hx : x ∈ grade K p (n + 1)) :
    D.partialHom hp hp2 x ∈ grade κ p n := by
  have hgen : ∀ (m : ℕ) (s : Fin m → Kˣ),
      (D.theta hp hp2 (symbol p s)).fst ∈ grade κ p m ∧
      (∀ k, m = k + 1 → (D.theta hp hp2 (symbol p s)).snd ∈ grade κ p k) := by
    intro m
    induction m with
    | zero =>
      intro s
      refine ⟨?_, fun k hk => by omega⟩
      simp only [symbol_zero, map_one, TwistDual.fst_one]
      exact one_mem_grade_zero κ p
    | succ m ih =>
      intro s
      obtain ⟨hfst, hsnd⟩ := ih (fun i => s i.succ)
      have hsym : symbol p s = of p (s 0) * symbol p (fun i => s i.succ) := symbol_succ p s
      have hmul_grade : ∀ (u : κˣ) (r : ℕ) {y : MilnorK κ p},
          y ∈ grade κ p r → of p u * y ∈ grade κ p (r + 1) := by
        intro u r y hy
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨t, rfl⟩
          have : of p u * symbol p t = symbol p (Fin.cons u t) := by
            rw [symbol_succ]
            simp
          rw [this]
          exact symbol_mem_grade κ p _
        · simp
        · intro a b _ _ ha hb; rw [mul_add]; exact (grade κ p (r + 1)).add_mem ha hb
        · intro a _ ha; rw [mk_mul_neg]; exact (grade κ p (r + 1)).neg_mem ha
      have hpar_grade : ∀ (r : ℕ) {y : MilnorK κ p},
          y ∈ grade κ p r → parity κ p y ∈ grade κ p r := by
        intro r y hy
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨t, rfl⟩
          have hps : ∀ (j : ℕ) (t : Fin j → κˣ),
              parity κ p (symbol p t) = (-1 : ℤ) ^ j • symbol p t := by
            intro j
            induction j with
            | zero => intro _; simp
            | succ j ihj =>
              intro t
              rw [symbol_succ, map_mul, parity_of, ihj, pow_succ, mul_comm, mul_zsmul,
                neg_one_zsmul, mk_neg_mul, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc,
                ← Int.cast_comm ((-1 : ℤ) ^ j) (of p (t 0)), mul_assoc]
          rw [hps]
          exact (grade κ p r).zsmul_mem (symbol_mem_grade κ p t) _
        · simp
        · intro a b _ _ ha hb; rw [map_add]; exact (grade κ p r).add_mem ha hb
        · intro a _ ha; rw [map_neg]; exact (grade κ p r).neg_mem ha
      refine ⟨?_, ?_⟩
      · rw [hsym, map_mul, TwistDual.fst_mul, DiscreteValData.theta_of]
        exact hmul_grade _ _ hfst
      · intro k hk
        have hmk : m = k := by omega
        subst hmk
        rw [hsym, map_mul, TwistDual.snd_mul, DiscreteValData.theta_of]
        refine (grade κ p m).add_mem ?_ ?_
        · cases m with
          | zero =>
            simp only [symbol_zero, map_one, TwistDual.snd_one, mul_zero]
            exact (grade κ p 0).zero_mem
          | succ m' =>
            exact hmul_grade _ m' (hsnd m' rfl)
        · rw [← zsmul_eq_mul]
          exact (grade κ p m).zsmul_mem (hpar_grade m hfst) _
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    exact (hgen (n + 1) s).2 n rfl
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact (grade κ p n).add_mem ha hb
  · intro a _ ha; rw [map_neg]; exact (grade κ p n).neg_mem ha

end TwistDualAndResidue

section RatFuncValuations

variable {E : Type*} [Field E]

/-- Helper: `algMap` of a nonzero polynomial is a unit in `RatFunc E`. -/
noncomputable def polyUnit (f : Polynomial E) (hf : f ≠ 0) : (RatFunc E)ˣ :=
  Units.mk0 (algebraMap (Polynomial E) (RatFunc E) f)
    ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial E) (RatFunc E))).mpr hf)

@[simp]
theorem val_polyUnit (f : Polynomial E) (hf : f ≠ 0) :
    (polyUnit f hf : RatFunc E) = algebraMap (Polynomial E) (RatFunc E) f := rfl

theorem polyUnit_mul (f g : Polynomial E) (hf : f ≠ 0) (hg : g ≠ 0) :
    polyUnit (f * g) (mul_ne_zero hf hg) = polyUnit f hf * polyUnit g hg := by
  apply Units.ext
  simp [polyUnit]

theorem polyUnit_one : polyUnit (1 : Polynomial E) one_ne_zero = 1 := by
  apply Units.ext
  simp [polyUnit]

theorem ratFunc_unit_eq_div (x : (RatFunc E)ˣ) :
    x = polyUnit x.1.num (RatFunc.num_ne_zero x.ne_zero) *
      (polyUnit x.1.denom (RatFunc.denom_ne_zero x.1))⁻¹ := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, val_polyUnit]
  rw [← div_eq_mul_inv, RatFunc.num_div_denom]

/-- The infinite discrete valuation on `RatFunc E` with uniformizer `t⁻¹`. -/
noncomputable def valInftyData (E : Type*) [Field E] : DiscreteValData (RatFunc E) E := by
  have hinj := IsFractionRing.injective (Polynomial E) (RatFunc E)
  have hval_wd : ∀ (f₁ g₁ f₂ g₂ : Polynomial E) (hf₁ : f₁ ≠ 0) (hg₁ : g₁ ≠ 0)
      (hf₂ : f₂ ≠ 0) (hg₂ : g₂ ≠ 0),
      algebraMap (Polynomial E) (RatFunc E) f₁ / algebraMap _ _ g₁ =
      algebraMap (Polynomial E) (RatFunc E) f₂ / algebraMap _ _ g₂ →
      ((g₁.natDegree : ℤ) - (f₁.natDegree : ℤ) = (g₂.natDegree : ℤ) - (f₂.natDegree : ℤ)) ∧
      (f₁.leadingCoeff / g₁.leadingCoeff = f₂.leadingCoeff / g₂.leadingCoeff) := by
    intro f₁ g₁ f₂ g₂ hf₁ hg₁ hf₂ hg₂ h
    have hg₁' : algebraMap (Polynomial E) (RatFunc E) g₁ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg₁
    have hg₂' : algebraMap (Polynomial E) (RatFunc E) g₂ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg₂
    have hcross : f₁ * g₂ = f₂ * g₁ := by
      apply hinj
      rw [map_mul, map_mul]
      field_simp at h
      linear_combination h
    constructor
    · have hdeg := congrArg Polynomial.natDegree hcross
      rw [Polynomial.natDegree_mul hf₁ hg₂, Polynomial.natDegree_mul hf₂ hg₁] at hdeg
      omega
    · have hlc := congrArg Polynomial.leadingCoeff hcross
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul] at hlc
      have hlc1 : g₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₁
      have hlc2 : g₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₂
      field_simp
      linear_combination hlc
  refine
    { val :=
        { toFun := fun a =>
            (a.toMul.1.denom.natDegree : ℤ) - (a.toMul.1.num.natDegree : ℤ)
          map_zero' := by simp [RatFunc.num_one, RatFunc.denom_one]
          map_add' := fun a b => by
            set x := a.toMul
            set y := b.toMul
            have h1 := RatFunc.num_ne_zero x.ne_zero
            have h2 := RatFunc.denom_ne_zero x.1
            have h3 := RatFunc.num_ne_zero y.ne_zero
            have h4 := RatFunc.denom_ne_zero y.1
            have h5 := RatFunc.num_ne_zero (x * y).ne_zero
            have h6 := RatFunc.denom_ne_zero (x * y).1
            have heq : algebraMap (Polynomial E) (RatFunc E) (x * y).1.num /
                algebraMap _ _ (x * y).1.denom =
                algebraMap (Polynomial E) (RatFunc E) (x.1.num * y.1.num) /
                algebraMap _ _ (x.1.denom * y.1.denom) := by
              rw [RatFunc.num_div_denom, map_mul, map_mul, ← div_mul_div_comm,
                RatFunc.num_div_denom, RatFunc.num_div_denom]
              rfl
            have hwd := (hval_wd _ _ _ _ h5 h6 (mul_ne_zero h1 h3) (mul_ne_zero h2 h4) heq).1
            rw [Polynomial.natDegree_mul h1 h3, Polynomial.natDegree_mul h2 h4] at hwd
            change ((x * y).1.denom.natDegree : ℤ) - ((x * y).1.num.natDegree : ℤ) =
              ((x.1.denom.natDegree : ℤ) - (x.1.num.natDegree : ℤ)) +
              ((y.1.denom.natDegree : ℤ) - (y.1.num.natDegree : ℤ))
            omega }
      res :=
        { toFun := fun x =>
            Units.mk0 (x.1.num.leadingCoeff / x.1.denom.leadingCoeff)
              (div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero x.ne_zero))
                (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero x.1)))
          map_one' := by
            apply Units.ext
            simp [RatFunc.num_one, RatFunc.denom_one]
          map_mul' := fun x y => by
            apply Units.ext
            have h1 := RatFunc.num_ne_zero x.ne_zero
            have h2 := RatFunc.denom_ne_zero x.1
            have h3 := RatFunc.num_ne_zero y.ne_zero
            have h4 := RatFunc.denom_ne_zero y.1
            have h5 := RatFunc.num_ne_zero (x * y).ne_zero
            have h6 := RatFunc.denom_ne_zero (x * y).1
            have heq : algebraMap (Polynomial E) (RatFunc E) (x * y).1.num /
                algebraMap _ _ (x * y).1.denom =
                algebraMap (Polynomial E) (RatFunc E) (x.1.num * y.1.num) /
                algebraMap _ _ (x.1.denom * y.1.denom) := by
              rw [RatFunc.num_div_denom, map_mul, map_mul, ← div_mul_div_comm,
                RatFunc.num_div_denom, RatFunc.num_div_denom]
              rfl
            have hwd := (hval_wd _ _ _ _ h5 h6 (mul_ne_zero h1 h3) (mul_ne_zero h2 h4) heq).2
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, ← div_mul_div_comm] at hwd
            exact hwd }
      steinberg_pos := ?_
      steinberg_zero_pos := ?_
      steinberg_zero_zero := ?_
      steinberg_neg := ?_ }
  all_goals
    intro a b hab
    set f := a.1.num
    set g := a.1.denom
    have hf : f ≠ 0 := RatFunc.num_ne_zero a.ne_zero
    have hg : g ≠ 0 := RatFunc.denom_ne_zero a.1
    have hgf : g - f ≠ 0 := by
      intro h
      have ha1 : (a : RatFunc E) = 1 := by
        rw [← RatFunc.num_div_denom a.1, show a.1.num = a.1.denom by linear_combination -h,
          div_self ((map_ne_zero_iff _ hinj).mpr hg)]
      have : (b : RatFunc E) = 0 := by linear_combination hab - ha1
      exact b.ne_zero this
    have hb_eq : algebraMap (Polynomial E) (RatFunc E) b.1.num /
        algebraMap _ _ b.1.denom =
        algebraMap (Polynomial E) (RatFunc E) (g - f) / algebraMap _ _ g := by
      rw [RatFunc.num_div_denom, map_sub, sub_div, div_self ((map_ne_zero_iff _ hinj).mpr hg),
        RatFunc.num_div_denom]
      linear_combination hab
    have hwd := hval_wd _ _ _ _ (RatFunc.num_ne_zero b.ne_zero) (RatFunc.denom_ne_zero b.1)
      hgf hg hb_eq
  · intro hpos
    change (0 : ℤ) < (g.natDegree : ℤ) - (f.natDegree : ℤ) at hpos
    have hlt : f.natDegree < g.natDegree := by omega
    have hdeg : (g - f).natDegree = g.natDegree := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt)]
    have hlc : (g - f).leadingCoeff = g.leadingCoeff := by
      rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' (by
        rw [Polynomial.degree_neg]
        exact Polynomial.degree_lt_degree hlt)]
    constructor
    · change (b.1.denom.natDegree : ℤ) - (b.1.num.natDegree : ℤ) = 0
      omega
    · apply Units.ext
      change b.1.num.leadingCoeff / b.1.denom.leadingCoeff = 1
      rw [hwd.2, hlc, div_self (Polynomial.leadingCoeff_ne_zero.mpr hg)]
  · intro hz hbpos
    change (g.natDegree : ℤ) - (f.natDegree : ℤ) = 0 at hz
    have hdeg_fg : f.natDegree = g.natDegree := by omega
    have hlt : (g - f).natDegree < g.natDegree := by
      change (b.1.denom.natDegree : ℤ) - (b.1.num.natDegree : ℤ) > 0 at hbpos
      omega
    have hlc_eq : f.leadingCoeff = g.leadingCoeff := by
      by_contra hne
      have hsub : (g - f).coeff g.natDegree ≠ 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, ← hdeg_fg,
          Polynomial.coeff_natDegree]
        exact sub_ne_zero.mpr (Ne.symm hne)
      have hle : g.natDegree ≤ (g - f).natDegree := Polynomial.le_natDegree_of_ne_zero hsub
      omega
    apply Units.ext
    change f.leadingCoeff / g.leadingCoeff = 1
    rw [hlc_eq, div_self (Polynomial.leadingCoeff_ne_zero.mpr hg)]
  · intro hz hbz
    change (g.natDegree : ℤ) - (f.natDegree : ℤ) = 0 at hz
    have hdeg_fg : f.natDegree = g.natDegree := by omega
    have hdeg_sub : (g - f).natDegree = g.natDegree := by
      change (b.1.denom.natDegree : ℤ) - (b.1.num.natDegree : ℤ) = 0 at hbz
      omega
    have hlc_sub : (g - f).leadingCoeff = g.leadingCoeff - f.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg_sub, Polynomial.coeff_sub, Polynomial.coeff_natDegree,
        ← hdeg_fg, Polynomial.coeff_natDegree]
    change f.leadingCoeff / g.leadingCoeff + b.1.num.leadingCoeff / b.1.denom.leadingCoeff = 1
    rw [hwd.2, hlc_sub]
    have hg0 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    field_simp
    ring
  · intro hneg
    change (g.natDegree : ℤ) - (f.natDegree : ℤ) < 0 at hneg
    have hlt : g.natDegree < f.natDegree := by omega
    have hdeg : (g - f).natDegree = f.natDegree := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using hlt),
        Polynomial.natDegree_neg]
    have hlc : (g - f).leadingCoeff = -f.leadingCoeff := by
      rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt' (by
        rw [Polynomial.degree_neg]
        exact Polynomial.degree_lt_degree hlt), Polynomial.leadingCoeff_neg]
    constructor
    · change (b.1.denom.natDegree : ℤ) - (b.1.num.natDegree : ℤ) =
        (g.natDegree : ℤ) - (f.natDegree : ℤ)
      omega
    · apply Units.ext
      change b.1.num.leadingCoeff / b.1.denom.leadingCoeff = -(f.leadingCoeff / g.leadingCoeff)
      rw [hwd.2, hlc, neg_div]

theorem valInftyData_polyUnit (f : Polynomial E) (hf : f ≠ 0) :
    (valInftyData E).val (Additive.ofMul (polyUnit f hf)) = -(f.natDegree : ℤ) ∧
    ((valInftyData E).res (polyUnit f hf) : E) = f.leadingCoeff := by
  have hinj := IsFractionRing.injective (Polynomial E) (RatFunc E)
  set x := polyUnit f hf
  have h1 := RatFunc.num_ne_zero x.ne_zero
  have h2 := RatFunc.denom_ne_zero x.1
  have hcross : x.1.num * 1 = f * x.1.denom := by
    apply hinj
    rw [map_mul, map_one, map_mul]
    have hnd := RatFunc.num_div_denom x.1
    have hd0 : algebraMap (Polynomial E) (RatFunc E) x.1.denom ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr h2
    rw [div_eq_iff hd0] at hnd
    simpa [x, val_polyUnit] using hnd
  rw [mul_one] at hcross
  constructor
  · change (x.1.denom.natDegree : ℤ) - (x.1.num.natDegree : ℤ) = -(f.natDegree : ℤ)
    have hdeg := congrArg Polynomial.natDegree hcross
    rw [Polynomial.natDegree_mul hf h2] at hdeg
    omega
  · change x.1.num.leadingCoeff / x.1.denom.leadingCoeff = f.leadingCoeff
    have hlc := congrArg Polynomial.leadingCoeff hcross
    rw [Polynomial.leadingCoeff_mul] at hlc
    rw [hlc, mul_div_cancel_right₀ _ (Polynomial.leadingCoeff_ne_zero.mpr h2)]

/-- Monic irreducible polynomial over `E`. -/
structure MonicIrred (E : Type*) [Field E] where
  poly : Polynomial E
  monic : poly.Monic
  irred : Irreducible poly

theorem MonicIrred.ne_zero (π : MonicIrred E) : π.poly ≠ 0 := π.irred.ne_zero

theorem MonicIrred.natDegree_pos (π : MonicIrred E) : 0 < π.poly.natDegree := by
  by_contra h
  have h0 : π.poly.natDegree = 0 := by omega
  have h1 : π.poly = 1 := Polynomial.eq_one_of_monic_natDegree_zero π.monic h0
  exact π.irred.not_isUnit (h1 ▸ isUnit_one)

theorem MonicIrred.prime (π : MonicIrred E) : Prime π.poly :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp π.irred

/-- Order of vanishing and stripped polynomial at a monic irreducible `π`. -/
theorem exists_ord_strip (π : MonicIrred E) (f : Polynomial E) (hf : f ≠ 0) :
    ∃ (k : ℕ) (r : Polynomial E), f = π.poly ^ k * r ∧ ¬ π.poly ∣ r := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hdvd : π.poly ∣ f
    · obtain ⟨g, rfl⟩ := hdvd
      have hg : g ≠ 0 := right_ne_zero_of_mul hf
      have hdeg : g.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul π.ne_zero hg]
        have := π.natDegree_pos
        omega
      obtain ⟨k, r, hr, hndvd⟩ := ih g.natDegree hdeg g hg rfl
      refine ⟨k + 1, r, ?_, hndvd⟩
      rw [pow_succ', mul_assoc, ← hr]
    · exact ⟨0, f, by simp, hdvd⟩

noncomputable def ordPi (π : MonicIrred E) (f : Polynomial E) : ℕ :=
  open Classical in
  if hf : f ≠ 0 then (exists_ord_strip π f hf).choose else 0

noncomputable def stripPi (π : MonicIrred E) (f : Polynomial E) : Polynomial E :=
  open Classical in
  if hf : f ≠ 0 then (exists_ord_strip π f hf).choose_spec.choose else 0

theorem eq_pow_mul_stripPi (π : MonicIrred E) {f : Polynomial E} (hf : f ≠ 0) :
    f = π.poly ^ ordPi π f * stripPi π f := by
  classical
  simp only [ordPi, stripPi, dif_pos hf]
  exact (exists_ord_strip π f hf).choose_spec.choose_spec.1

theorem not_dvd_stripPi (π : MonicIrred E) {f : Polynomial E} (hf : f ≠ 0) :
    ¬ π.poly ∣ stripPi π f := by
  classical
  simp only [stripPi, dif_pos hf]
  exact (exists_ord_strip π f hf).choose_spec.choose_spec.2

theorem stripPi_ne_zero (π : MonicIrred E) {f : Polynomial E} (hf : f ≠ 0) :
    stripPi π f ≠ 0 := by
  intro h
  exact not_dvd_stripPi π hf (h ▸ dvd_zero _)

theorem ordPi_stripPi_unique (π : MonicIrred E) {f : Polynomial E} (hf : f ≠ 0)
    {k : ℕ} {r : Polynomial E} (hfr : f = π.poly ^ k * r) (hr : ¬ π.poly ∣ r) :
    ordPi π f = k ∧ stripPi π f = r := by
  have h1 := eq_pow_mul_stripPi π hf
  have h2 := not_dvd_stripPi π hf
  have heq : π.poly ^ ordPi π f * stripPi π f = π.poly ^ k * r := h1.symm.trans hfr
  have hk : ordPi π f = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
      have heq' : π.poly ^ ordPi π f * stripPi π f =
          π.poly ^ ordPi π f * (π.poly ^ (m + 1) * r) := by
        rw [heq, hm, add_assoc, pow_add, mul_assoc]
      have hc := mul_left_cancel₀ (pow_ne_zero (ordPi π f) π.ne_zero) heq'
      exact h2 ⟨π.poly ^ m * r, by rw [hc, pow_succ']; ring⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hgt
      have heq' : π.poly ^ k * (π.poly ^ (m + 1) * stripPi π f) = π.poly ^ k * r := by
        rw [← mul_assoc, ← pow_add, ← add_assoc, ← hm, heq]
      have hc := mul_left_cancel₀ (pow_ne_zero k π.ne_zero) heq'
      exact hr ⟨π.poly ^ m * stripPi π f, by rw [← hc, pow_succ']; ring⟩
  refine ⟨hk, ?_⟩
  rw [hk] at heq
  exact mul_left_cancel₀ (pow_ne_zero k π.ne_zero) heq

theorem ordPi_mul_stripPi_mul (π : MonicIrred E) {f g : Polynomial E} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordPi π (f * g) = ordPi π f + ordPi π g ∧ stripPi π (f * g) = stripPi π f * stripPi π g := by
  refine ordPi_stripPi_unique π (mul_ne_zero hf hg) ?_ ?_
  · rw [pow_add, mul_mul_mul_comm, ← eq_pow_mul_stripPi π hf, ← eq_pow_mul_stripPi π hg]
  · intro h
    rcases π.prime.dvd_or_dvd h with h1 | h2
    · exact not_dvd_stripPi π hf h1
    · exact not_dvd_stripPi π hg h2

theorem ordPi_stripPi_of_not_dvd (π : MonicIrred E) {f : Polynomial E} (hf : f ≠ 0)
    (hd : ¬ π.poly ∣ f) : ordPi π f = 0 ∧ stripPi π f = f :=
  ordPi_stripPi_unique π hf (by simp) hd

theorem ordPi_stripPi_self (π : MonicIrred E) :
    ordPi π π.poly = 1 ∧ stripPi π π.poly = 1 :=
  ordPi_stripPi_unique π π.ne_zero (by simp) (fun h => π.irred.not_isUnit (isUnit_of_dvd_one h))

/-- The discrete valuation on `RatFunc E` at a monic irreducible `π`, with residue field `AdjoinRoot π.poly`. -/
noncomputable def valPiData (π : MonicIrred E) :
    letI : Fact (Irreducible π.poly) := ⟨π.irred⟩
    DiscreteValData (RatFunc E) (AdjoinRoot π.poly) := by
  letI : Fact (Irreducible π.poly) := ⟨π.irred⟩
  have hinj := IsFractionRing.injective (Polynomial E) (RatFunc E)
  have hmk_ne : ∀ {r : Polynomial E}, ¬ π.poly ∣ r → AdjoinRoot.mk π.poly r ≠ 0 := by
    intro r hr h
    exact hr ((AdjoinRoot.mk_eq_zero).mp h)
  have hwd : ∀ (f₁ g₁ f₂ g₂ : Polynomial E) (hf₁ : f₁ ≠ 0) (hg₁ : g₁ ≠ 0)
      (hf₂ : f₂ ≠ 0) (hg₂ : g₂ ≠ 0),
      algebraMap (Polynomial E) (RatFunc E) f₁ / algebraMap _ _ g₁ =
      algebraMap (Polynomial E) (RatFunc E) f₂ / algebraMap _ _ g₂ →
      ((ordPi π f₁ : ℤ) - (ordPi π g₁ : ℤ) = (ordPi π f₂ : ℤ) - (ordPi π g₂ : ℤ)) ∧
      (AdjoinRoot.mk π.poly (stripPi π f₁) / AdjoinRoot.mk π.poly (stripPi π g₁) =
       AdjoinRoot.mk π.poly (stripPi π f₂) / AdjoinRoot.mk π.poly (stripPi π g₂)) := by
    intro f₁ g₁ f₂ g₂ hf₁ hg₁ hf₂ hg₂ h
    have hg₁' : algebraMap (Polynomial E) (RatFunc E) g₁ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg₁
    have hg₂' : algebraMap (Polynomial E) (RatFunc E) g₂ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg₂
    have hcross : f₁ * g₂ = f₂ * g₁ := by
      apply hinj
      rw [map_mul, map_mul]
      field_simp at h
      linear_combination h
    have h1 := ordPi_mul_stripPi_mul π hf₁ hg₂
    have h2 := ordPi_mul_stripPi_mul π hf₂ hg₁
    rw [hcross] at h1
    constructor
    · omega
    · have hst : stripPi π f₁ * stripPi π g₂ = stripPi π f₂ * stripPi π g₁ := h1.2.symm.trans h2.2
      have hmk := congrArg (AdjoinRoot.mk π.poly) hst
      rw [map_mul, map_mul] at hmk
      have hng₁ := hmk_ne (not_dvd_stripPi π hg₁)
      have hng₂ := hmk_ne (not_dvd_stripPi π hg₂)
      field_simp
      linear_combination hmk
  refine
    { val :=
        { toFun := fun a => (ordPi π a.toMul.1.num : ℤ) - (ordPi π a.toMul.1.denom : ℤ)
          map_zero' := by
            change (ordPi π (1 : RatFunc E).num : ℤ) - (ordPi π (1 : RatFunc E).denom : ℤ) = 0
            simp [RatFunc.num_one, RatFunc.denom_one]
          map_add' := fun a b => by
            set x := a.toMul
            set y := b.toMul
            have h1 := RatFunc.num_ne_zero x.ne_zero
            have h2 := RatFunc.denom_ne_zero x.1
            have h3 := RatFunc.num_ne_zero y.ne_zero
            have h4 := RatFunc.denom_ne_zero y.1
            have h5 := RatFunc.num_ne_zero (x * y).ne_zero
            have h6 := RatFunc.denom_ne_zero (x * y).1
            have heq : algebraMap (Polynomial E) (RatFunc E) (x * y).1.num /
                algebraMap _ _ (x * y).1.denom =
                algebraMap (Polynomial E) (RatFunc E) (x.1.num * y.1.num) /
                algebraMap _ _ (x.1.denom * y.1.denom) := by
              rw [RatFunc.num_div_denom, map_mul, map_mul, ← div_mul_div_comm,
                RatFunc.num_div_denom, RatFunc.num_div_denom]
              rfl
            have h := (hwd _ _ _ _ h5 h6 (mul_ne_zero h1 h3) (mul_ne_zero h2 h4) heq).1
            rw [(ordPi_mul_stripPi_mul π h1 h3).1, (ordPi_mul_stripPi_mul π h2 h4).1] at h
            change (ordPi π (x * y).1.num : ℤ) - (ordPi π (x * y).1.denom : ℤ) =
              ((ordPi π x.1.num : ℤ) - (ordPi π x.1.denom : ℤ)) +
              ((ordPi π y.1.num : ℤ) - (ordPi π y.1.denom : ℤ))
            omega }
      res :=
        { toFun := fun x =>
            Units.mk0
              (AdjoinRoot.mk π.poly (stripPi π x.1.num) /
                AdjoinRoot.mk π.poly (stripPi π x.1.denom))
              (div_ne_zero (hmk_ne (not_dvd_stripPi π (RatFunc.num_ne_zero x.ne_zero)))
                (hmk_ne (not_dvd_stripPi π (RatFunc.denom_ne_zero x.1))))
          map_one' := by
            apply Units.ext
            change AdjoinRoot.mk π.poly (stripPi π (1 : RatFunc E).num) /
              AdjoinRoot.mk π.poly (stripPi π (1 : RatFunc E).denom) = 1
            rw [RatFunc.num_one, RatFunc.denom_one,
              div_self (hmk_ne (not_dvd_stripPi π one_ne_zero))]
          map_mul' := fun x y => by
            apply Units.ext
            have h1 := RatFunc.num_ne_zero x.ne_zero
            have h2 := RatFunc.denom_ne_zero x.1
            have h3 := RatFunc.num_ne_zero y.ne_zero
            have h4 := RatFunc.denom_ne_zero y.1
            have h5 := RatFunc.num_ne_zero (x * y).ne_zero
            have h6 := RatFunc.denom_ne_zero (x * y).1
            have heq : algebraMap (Polynomial E) (RatFunc E) (x * y).1.num /
                algebraMap _ _ (x * y).1.denom =
                algebraMap (Polynomial E) (RatFunc E) (x.1.num * y.1.num) /
                algebraMap _ _ (x.1.denom * y.1.denom) := by
              rw [RatFunc.num_div_denom, map_mul, map_mul, ← div_mul_div_comm,
                RatFunc.num_div_denom, RatFunc.num_div_denom]
              rfl
            have h := (hwd _ _ _ _ h5 h6 (mul_ne_zero h1 h3) (mul_ne_zero h2 h4) heq).2
            rw [(ordPi_mul_stripPi_mul π h1 h3).2, (ordPi_mul_stripPi_mul π h2 h4).2,
              map_mul, map_mul, ← div_mul_div_comm] at h
            exact h }
      steinberg_pos := ?_
      steinberg_zero_pos := ?_
      steinberg_zero_zero := ?_
      steinberg_neg := ?_ }
  all_goals
    intro a b hab
    set f := a.1.num
    set g := a.1.denom
    have hf : f ≠ 0 := RatFunc.num_ne_zero a.ne_zero
    have hg : g ≠ 0 := RatFunc.denom_ne_zero a.1
    have hgf : g - f ≠ 0 := by
      intro h
      have ha1 : (a : RatFunc E) = 1 := by
        rw [← RatFunc.num_div_denom a.1, show a.1.num = a.1.denom by linear_combination -h,
          div_self ((map_ne_zero_iff _ hinj).mpr hg)]
      have : (b : RatFunc E) = 0 := by linear_combination hab - ha1
      exact b.ne_zero this
    have hb_eq : algebraMap (Polynomial E) (RatFunc E) b.1.num /
        algebraMap _ _ b.1.denom =
        algebraMap (Polynomial E) (RatFunc E) (g - f) / algebraMap _ _ g := by
      rw [RatFunc.num_div_denom, map_sub, sub_div, div_self ((map_ne_zero_iff _ hinj).mpr hg),
        RatFunc.num_div_denom]
      linear_combination hab
    have hw := hwd _ _ _ _ (RatFunc.num_ne_zero b.ne_zero) (RatFunc.denom_ne_zero b.1)
      hgf hg hb_eq
  · intro hpos
    change (0 : ℤ) < (ordPi π f : ℤ) - (ordPi π g : ℤ) at hpos
    have hlt : ordPi π g < ordPi π f := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
    have hfac : g - f = π.poly ^ ordPi π g *
        (stripPi π g - π.poly ^ (m + 1) * stripPi π f) := by
      conv_lhs => rw [eq_pow_mul_stripPi π hf, eq_pow_mul_stripPi π hg, hm, add_assoc, pow_add]
      ring
    have hnd : ¬ π.poly ∣ (stripPi π g - π.poly ^ (m + 1) * stripPi π f) := by
      intro hd
      have h1 : π.poly ∣ π.poly ^ (m + 1) * stripPi π f := by
        rw [pow_succ', mul_assoc]; exact dvd_mul_right _ _
      exact not_dvd_stripPi π hg ((dvd_sub_left h1).mp hd)
    obtain ⟨hord, hstr⟩ := ordPi_stripPi_unique π hgf hfac hnd
    constructor
    · change (ordPi π b.1.num : ℤ) - (ordPi π b.1.denom : ℤ) = 0
      omega
    · apply Units.ext
      change AdjoinRoot.mk π.poly (stripPi π b.1.num) /
        AdjoinRoot.mk π.poly (stripPi π b.1.denom) = 1
      rw [hw.2, hstr, map_sub, map_mul, map_pow, AdjoinRoot.mk_self,
        zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero, div_self (hmk_ne (not_dvd_stripPi π hg))]
  · intro hz hbpos
    change (ordPi π f : ℤ) - (ordPi π g : ℤ) = 0 at hz
    have heq_ord : ordPi π f = ordPi π g := by omega
    have hlt : ordPi π g < ordPi π (g - f) := by
      change (ordPi π b.1.num : ℤ) - (ordPi π b.1.denom : ℤ) > 0 at hbpos
      omega
    have hfac : g - f = π.poly ^ ordPi π g * (stripPi π g - stripPi π f) := by
      conv_lhs => rw [eq_pow_mul_stripPi π hf, eq_pow_mul_stripPi π hg, heq_ord]
      ring
    have hdvd : π.poly ∣ stripPi π g - stripPi π f := by
      conv_lhs at hfac => rw [eq_pow_mul_stripPi π hgf]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
      have hfac' : π.poly ^ ordPi π g * (π.poly ^ (m + 1) * stripPi π (g - f)) =
          π.poly ^ ordPi π g * (stripPi π g - stripPi π f) := by
        rw [← mul_assoc, ← pow_add, ← add_assoc, ← hm, hfac]
      have hc := mul_left_cancel₀ (pow_ne_zero (ordPi π g) π.ne_zero) hfac'
      exact ⟨π.poly ^ m * stripPi π (g - f), by rw [← hc, pow_succ']; ring⟩
    have hmk_eq : AdjoinRoot.mk π.poly (stripPi π f) = AdjoinRoot.mk π.poly (stripPi π g) := by
      have h0 : AdjoinRoot.mk π.poly (stripPi π g - stripPi π f) = 0 :=
        AdjoinRoot.mk_eq_zero.mpr hdvd
      rw [map_sub] at h0
      exact (sub_eq_zero.mp h0).symm
    apply Units.ext
    change AdjoinRoot.mk π.poly (stripPi π f) / AdjoinRoot.mk π.poly (stripPi π g) = 1
    rw [hmk_eq, div_self (hmk_ne (not_dvd_stripPi π hg))]
  · intro hz hbz
    change (ordPi π f : ℤ) - (ordPi π g : ℤ) = 0 at hz
    have heq_ord : ordPi π f = ordPi π g := by omega
    have heq_sub : ordPi π (g - f) = ordPi π g := by
      change (ordPi π b.1.num : ℤ) - (ordPi π b.1.denom : ℤ) = 0 at hbz
      omega
    have hfac : g - f = π.poly ^ ordPi π g * (stripPi π g - stripPi π f) := by
      conv_lhs => rw [eq_pow_mul_stripPi π hf, eq_pow_mul_stripPi π hg, heq_ord]
      ring
    have hstr : stripPi π (g - f) = stripPi π g - stripPi π f := by
      conv_lhs at hfac => rw [eq_pow_mul_stripPi π hgf, heq_sub]
      exact mul_left_cancel₀ (pow_ne_zero (ordPi π g) π.ne_zero) hfac
    change AdjoinRoot.mk π.poly (stripPi π f) / AdjoinRoot.mk π.poly (stripPi π g) +
      AdjoinRoot.mk π.poly (stripPi π b.1.num) / AdjoinRoot.mk π.poly (stripPi π b.1.denom) = 1
    rw [hw.2, hstr, map_sub]
    have hng := hmk_ne (not_dvd_stripPi π hg)
    field_simp
    ring
  · intro hneg
    change (ordPi π f : ℤ) - (ordPi π g : ℤ) < 0 at hneg
    have hlt : ordPi π f < ordPi π g := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
    have hfac : g - f = π.poly ^ ordPi π f *
        (π.poly ^ (m + 1) * stripPi π g - stripPi π f) := by
      conv_lhs => rw [eq_pow_mul_stripPi π hf, eq_pow_mul_stripPi π hg, hm, add_assoc, pow_add]
      ring
    have hnd : ¬ π.poly ∣ (π.poly ^ (m + 1) * stripPi π g - stripPi π f) := by
      intro hd
      have h1 : π.poly ∣ π.poly ^ (m + 1) * stripPi π g := by
        rw [pow_succ', mul_assoc]; exact dvd_mul_right _ _
      exact not_dvd_stripPi π hf ((dvd_sub_right h1).mp hd)
    obtain ⟨hord, hstr⟩ := ordPi_stripPi_unique π hgf hfac hnd
    constructor
    · change (ordPi π b.1.num : ℤ) - (ordPi π b.1.denom : ℤ) =
        (ordPi π f : ℤ) - (ordPi π g : ℤ)
      omega
    · apply Units.ext
      change AdjoinRoot.mk π.poly (stripPi π b.1.num) /
        AdjoinRoot.mk π.poly (stripPi π b.1.denom) =
        -(AdjoinRoot.mk π.poly (stripPi π f) / AdjoinRoot.mk π.poly (stripPi π g))
      rw [hw.2, hstr, map_sub, map_mul, map_pow, AdjoinRoot.mk_self,
        zero_pow (Nat.succ_ne_zero m), zero_mul, zero_sub, neg_div]

theorem valPiData_polyUnit (π : MonicIrred E) (f : Polynomial E) (hf : f ≠ 0) :
    letI : Fact (Irreducible π.poly) := ⟨π.irred⟩
    (valPiData π).val (Additive.ofMul (polyUnit f hf)) = (ordPi π f : ℤ) ∧
    ((valPiData π).res (polyUnit f hf) : AdjoinRoot π.poly) =
      AdjoinRoot.mk π.poly (stripPi π f) := by
  letI : Fact (Irreducible π.poly) := ⟨π.irred⟩
  have hinj := IsFractionRing.injective (Polynomial E) (RatFunc E)
  set x := polyUnit f hf
  have h1 := RatFunc.num_ne_zero x.ne_zero
  have h2 := RatFunc.denom_ne_zero x.1
  have hcross : x.1.num = f * x.1.denom := by
    apply hinj
    rw [map_mul]
    have hnd := RatFunc.num_div_denom x.1
    have hd0 : algebraMap (Polynomial E) (RatFunc E) x.1.denom ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr h2
    rw [div_eq_iff hd0] at hnd
    simpa [x, val_polyUnit] using hnd
  have hm := ordPi_mul_stripPi_mul π hf h2
  rw [← hcross] at hm
  constructor
  · change (ordPi π x.1.num : ℤ) - (ordPi π x.1.denom : ℤ) = (ordPi π f : ℤ)
    omega
  · change AdjoinRoot.mk π.poly (stripPi π x.1.num) /
      AdjoinRoot.mk π.poly (stripPi π x.1.denom) = AdjoinRoot.mk π.poly (stripPi π f)
    rw [hm.2, map_mul]
    have hnd : AdjoinRoot.mk π.poly (stripPi π x.1.denom) ≠ 0 := by
      intro h
      exact not_dvd_stripPi π h2 (AdjoinRoot.mk_eq_zero.mp h)
    exact mul_div_cancel_right₀ _ hnd

theorem valPiData_polyUnit_not_dvd (π : MonicIrred E) (f : Polynomial E) (hf : f ≠ 0)
    (hd : ¬ π.poly ∣ f) :
    letI : Fact (Irreducible π.poly) := ⟨π.irred⟩
    (valPiData π).val (Additive.ofMul (polyUnit f hf)) = 0 ∧
    ((valPiData π).res (polyUnit f hf) : AdjoinRoot π.poly) = AdjoinRoot.mk π.poly f := by
  letI : Fact (Irreducible π.poly) := ⟨π.irred⟩
  obtain ⟨h1, h2⟩ := valPiData_polyUnit π f hf
  obtain ⟨h3, h4⟩ := ordPi_stripPi_of_not_dvd π hf hd
  rw [h3] at h1
  rw [h4] at h2
  exact ⟨by simpa using h1, h2⟩

theorem valPiData_self (π : MonicIrred E) :
    letI : Fact (Irreducible π.poly) := ⟨π.irred⟩
    (valPiData π).val (Additive.ofMul (polyUnit π.poly π.ne_zero)) = 1 ∧
    (valPiData π).res (polyUnit π.poly π.ne_zero) = 1 := by
  letI : Fact (Irreducible π.poly) := ⟨π.irred⟩
  obtain ⟨h1, h2⟩ := valPiData_polyUnit π π.poly π.ne_zero
  obtain ⟨h3, h4⟩ := ordPi_stripPi_self π
  rw [h3] at h1
  rw [h4] at h2
  refine ⟨by simpa using h1, Units.ext ?_⟩
  simpa using h2

theorem MonicIrred.not_dvd_of_ne {π₁ π₂ : MonicIrred E} (hne : π₁ ≠ π₂) :
    ¬ π₁.poly ∣ π₂.poly := by
  intro hd
  rcases π₂.irred.dvd_iff.mp hd with hu | hass
  · exact π₁.irred.not_isUnit hu
  · have heq : π₁.poly = π₂.poly := Polynomial.eq_of_monic_of_associated π₁.monic π₂.monic hass.symm
    apply hne
    cases π₁; cases π₂; simp_all


end RatFuncValuations

section Universal

open MilnorK

/-- Induction principle for `MilnorK F ℓ`: it is generated as a ring by the classes `{a}`. -/
theorem milnor_induction {F : Type*} [Field F] {ℓ : ℕ} {P : MilnorK F ℓ → Prop}
    (hof : ∀ a : Fˣ, P (of ℓ a)) (hint : ∀ n : ℤ, P (n : MilnorK F ℓ))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y)) :
    ∀ x, P x := by
  intro x
  obtain ⟨y, rfl⟩ := RingQuot.mkRingHom_surjective (MilnorK.Rel F ℓ) x
  induction y using TensorAlgebra.induction with
  | algebraMap r =>
    have : RingQuot.mkRingHom (MilnorK.Rel F ℓ) (algebraMap ℤ _ r) = ((r : ℤ) : MilnorK F ℓ) := by
      simp
    rw [this]; exact hint r
  | ι a => exact hof a.toMul
  | add a b iha ihb => rw [map_add]; exact hadd _ _ iha ihb
  | mul a b iha ihb => rw [map_mul]; exact hmul _ _ iha ihb

/-- Two ring homomorphisms out of `MilnorK F ℓ` that agree on the classes `{a}` are equal. -/
theorem milnor_hom_ext {F : Type*} [Field F] {ℓ : ℕ} {R : Type*} [Ring R]
    (f g : MilnorK F ℓ →+* R) (h : ∀ a : Fˣ, f (of ℓ a) = g (of ℓ a)) : f = g := by
  refine RingHom.ext fun x => ?_
  induction x using milnor_induction with
  | hof a => exact h a
  | hint n => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hmul x y hx hy => rw [map_mul, map_mul, hx, hy]

/-- Ring maps out of `MilnorK F ℓ`: an additive map from `Fˣ` into a ring that kills the
Steinberg relations and `ℓ` (copied from the merged reduction `zero_mem_of_lt.R1.H1.R1`). -/
theorem exists_lift {F : Type*} [Field F] (ℓ : ℕ) {R : Type*} [Ring R] (f : Additive Fˣ →+ R)
    (hst : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0)
    (hℓ : (ℓ : R) = 0) :
    ∃ θ : MilnorK F ℓ →+* R, ∀ a : Fˣ, θ (MilnorK.of ℓ a) = f (Additive.ofMul a) := by
  refine ⟨RingQuot.lift ⟨(TensorAlgebra.lift ℤ f.toIntLinearMap).toRingHom, ?_⟩, ?_⟩
  · intro x y h
    cases h with
    | steinberg a b h => simpa using hst a b h
    | natCast => simpa using hℓ
  · intro a
    simp [MilnorK.of, RingQuot.lift_mkRingHom_apply]

variable {F : Type*} [Field F]

theorem mapRingHom_comp {E G : Type*} [Field E] [Field G] (p : ℕ) (f : F →+* E) (g : E →+* G) :
    (mapRingHom p g).comp (mapRingHom p f) = mapRingHom p (g.comp f) := by
  apply milnor_hom_ext
  intro a
  simp only [RingHom.comp_apply, mapRingHom_of]
  congr 1

theorem mapRingHom_comp_apply {E G : Type*} [Field E] [Field G] (p : ℕ) (f : F →+* E)
    (g : E →+* G) (x : MilnorK F p) :
    mapRingHom p g (mapRingHom p f x) = mapRingHom p (g.comp f) x := by
  rw [← mapRingHom_comp]; rfl

theorem mapRingHom_id (p : ℕ) (x : MilnorK F p) : mapRingHom p (RingHom.id F) x = x := by
  have : mapRingHom p (RingHom.id F) = RingHom.id _ := by
    apply milnor_hom_ext
    intro a
    simp only [mapRingHom_of, RingHom.id_apply]
    congr 1
  rw [this]; rfl

theorem mapRingHom_symbol {E : Type*} [Field E] (p : ℕ) (f : F →+* E) {n : ℕ} (s : Fin n → Fˣ) :
    mapRingHom p f (symbol p s) = symbol p (fun i => Units.map f.toMonoidHom (s i)) := by
  simp only [symbol, map_list_prod, List.map_ofFn]
  congr 1
  ext i
  simp

theorem parity_mapRingHom {E : Type*} [Field E] (p : ℕ) (f : F →+* E) (x : MilnorK F p) :
    parity E p (mapRingHom p f x) = mapRingHom p f (parity F p x) := by
  have : (parity E p).comp (mapRingHom p f) = (mapRingHom p f).comp (parity F p) := by
    apply milnor_hom_ext
    intro a
    simp
  exact congrArg (fun h => h x) this

theorem parity_parity (p : ℕ) (x : MilnorK F p) : parity F p (parity F p x) = x := by
  have : (parity F p).comp (parity F p) = RingHom.id _ := by
    apply milnor_hom_ext
    intro a
    simp
  exact congrArg (fun h => h x) this

/-- Graded commutativity: `{a} x = x̂ {a}`. -/
theorem of_mul_comm {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : Fˣ) (x : MilnorK F p) :
    of p a * x = parity F p x * of p a := by
  induction x using milnor_induction with
  | hof b => rw [parity_of, mk_neg_mul, of_mul_anticomm hp hp2]
  | hint n => rw [map_intCast]; exact (Int.cast_comm n (of p a)).symm
  | hadd x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul]

/-- Graded commutativity: `x {a} = {a} x̂`. -/
theorem mul_of_comm {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : Fˣ) (x : MilnorK F p) :
    x * of p a = of p a * parity F p x := by
  rw [of_mul_comm hp hp2, parity_parity]

end Universal

end ZMLPrelude

section ZMLCore

open MilnorK Polynomial

section Core

variable {E : Type*} [Field E]

instance MonicIrred.instFact (π : MonicIrred E) : Fact (Irreducible π.poly) := ⟨π.irred⟩

/-- The first component of the twisted dual numbers, as a ring homomorphism. -/
noncomputable def TwistDual.fstHom (κ : Type*) [Field κ] (p : ℕ) : TwistDual κ p →+* MilnorK κ p where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem TwistDual.fstHom_apply {κ : Type*} [Field κ] {p : ℕ} (x : TwistDual κ p) :
    TwistDual.fstHom κ p x = x.fst := rfl

@[simp] theorem TwistDual.snd_intCast {κ : Type*} [Field κ] {p : ℕ} (n : ℤ) :
    (n : TwistDual κ p).snd = 0 := rfl

@[simp] theorem TwistDual.fst_intCast {κ : Type*} [Field κ] {p : ℕ} (n : ℤ) :
    (n : TwistDual κ p).fst = (n : MilnorK κ p) := rfl

/-- The classes with zero residue form a subring. -/
noncomputable def unram {K κ : Type*} [Field K] [Field κ] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (D : DiscreteValData K κ) : Subring (MilnorK K p) where
  carrier := {x | (D.theta hp hp2 x).snd = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, TwistDual.snd_mul, ha, hb, mul_zero, zero_mul, add_zero]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, TwistDual.snd_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, TwistDual.snd_neg, ha, neg_zero]

theorem mem_unram {K κ : Type*} [Field K] [Field κ] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (D : DiscreteValData K κ) (x : MilnorK K p) :
    x ∈ unram hp hp2 D ↔ (D.theta hp hp2 x).snd = 0 := Iff.rfl

variable {p : ℕ}

/-- The class of a nonzero polynomial. -/
noncomputable def cls (p : ℕ) (f : Polynomial E) (hf : f ≠ 0) : MilnorK (RatFunc E) p :=
  of p (polyUnit f hf)

theorem cls_mul (f g : Polynomial E) (hf : f ≠ 0) (hg : g ≠ 0) :
    cls p (f * g) (mul_ne_zero hf hg) = cls p f hf + cls p g hg := by
  rw [cls, polyUnit_mul f g hf hg, of_mul]; rfl

theorem cls_congr {f g : Polynomial E} (h : f = g) (hf : f ≠ 0) :
    cls p f hf = cls p g (h ▸ hf) := by subst h; rfl

/-- The constants, as a ring homomorphism `K(E) → K(E(t))`. -/
noncomputable def iota (E : Type*) [Field E] (p : ℕ) : MilnorK E p →+* MilnorK (RatFunc E) p :=
  mapRingHom p (algebraMap E (RatFunc E))

theorem iota_of (c : Eˣ) :
    iota E p (of p c) = cls p (C (c : E)) (C_ne_zero.mpr c.ne_zero) := by
  rw [iota, mapRingHom_of, cls]
  congr 1
  apply Units.ext
  simp [polyUnit, RatFunc.algebraMap_C]

/-- The residue homomorphism at a monic irreducible polynomial. -/
noncomputable def thetaPi (hp : p.Prime) (hp2 : p ≠ 2) (π : MonicIrred E) :
    MilnorK (RatFunc E) p →+* TwistDual (AdjoinRoot π.poly) p :=
  (valPiData π).theta hp hp2

/-- The specialization homomorphism at a monic irreducible polynomial. -/
noncomputable def spPi (hp : p.Prime) (hp2 : p ≠ 2) (π : MonicIrred E) :
    MilnorK (RatFunc E) p →+* MilnorK (AdjoinRoot π.poly) p :=
  (TwistDual.fstHom _ p).comp (thetaPi hp hp2 π)

theorem mk_ne_zero_of_not_dvd (π : MonicIrred E) {f : Polynomial E} (h : ¬ π.poly ∣ f) :
    AdjoinRoot.mk π.poly f ≠ 0 := fun h0 => h (AdjoinRoot.mk_eq_zero.mp h0)

theorem thetaPi_cls_not_dvd (hp : p.Prime) (hp2 : p ≠ 2) (π : MonicIrred E) (f : Polynomial E)
    (hf : f ≠ 0) (hd : ¬ π.poly ∣ f) :
    thetaPi hp hp2 π (cls p f hf) =
      ⟨of p (Units.mk0 (AdjoinRoot.mk π.poly f) (mk_ne_zero_of_not_dvd π hd)), 0⟩ := by
  obtain ⟨h1, h2⟩ := valPiData_polyUnit_not_dvd π f hf hd
  rw [thetaPi, cls, DiscreteValData.theta_of, h1]
  apply TwistDual.ext
  · show of p ((valPiData π).res (polyUnit f hf)) = _
    congr 1
    exact Units.ext h2
  · simp

theorem thetaPi_cls_self (hp : p.Prime) (hp2 : p ≠ 2) (π : MonicIrred E) :
    thetaPi hp hp2 π (cls p π.poly π.ne_zero) = ⟨0, 1⟩ := by
  obtain ⟨h1, h2⟩ := valPiData_self π
  rw [thetaPi, cls, DiscreteValData.theta_of, h1, h2]
  apply TwistDual.ext
  · simp
  · simp

theorem not_dvd_of_natDegree_lt' (π : MonicIrred E) {f : Polynomial E} (hf : f ≠ 0)
    (h : f.natDegree < π.poly.natDegree) : ¬ π.poly ∣ f :=
  Polynomial.not_dvd_of_natDegree_lt hf h

/-- Milnor's filtration: the subring generated by the classes of the polynomials of degree `≤ d`. -/
noncomputable def Afil (E : Type*) [Field E] (p d : ℕ) : Subring (MilnorK (RatFunc E) p) :=
  Subring.closure {x | ∃ (f : Polynomial E) (hf : f ≠ 0), f.natDegree ≤ d ∧ x = cls p f hf}

theorem cls_mem_Afil {d : ℕ} (f : Polynomial E) (hf : f ≠ 0) (hd : f.natDegree ≤ d) :
    cls p f hf ∈ Afil E p d :=
  Subring.subset_closure ⟨f, hf, hd, rfl⟩

theorem Afil_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : Afil E p d₁ ≤ Afil E p d₂ := by
  apply Subring.closure_mono
  rintro _ ⟨f, hf, hd, rfl⟩
  exact ⟨f, hf, hd.trans h, rfl⟩

theorem parity_mem_Afil {d : ℕ} {x : MilnorK (RatFunc E) p} (hx : x ∈ Afil E p d) :
    parity (RatFunc E) p x ∈ Afil E p d := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨f, hf, hd, rfl⟩ := hx
    rw [cls, parity_of]
    exact Subring.neg_mem _ (cls_mem_Afil f hf hd)
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact Subring.neg_mem _ hx
  | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

theorem exists_mem_Afil (x : MilnorK (RatFunc E) p) : ∃ d, x ∈ Afil E p d := by
  induction x using milnor_induction with
  | hof a =>
    refine ⟨max a.1.num.natDegree a.1.denom.natDegree, ?_⟩
    have h : of p a = cls p a.1.num (RatFunc.num_ne_zero a.ne_zero) +
        -cls p a.1.denom (RatFunc.denom_ne_zero a.1) := by
      conv_lhs => rw [ratFunc_unit_eq_div a]
      rw [of_mul, of_inv]; rfl
    rw [h]
    exact Subring.add_mem _ (cls_mem_Afil _ _ (le_max_left _ _))
      (Subring.neg_mem _ (cls_mem_Afil _ _ (le_max_right _ _)))
  | hint n => exact ⟨0, intCast_mem _ n⟩
  | hadd x y hx hy =>
    obtain ⟨d₁, h₁⟩ := hx
    obtain ⟨d₂, h₂⟩ := hy
    exact ⟨max d₁ d₂, Subring.add_mem _ (Afil_mono (le_max_left _ _) h₁)
      (Afil_mono (le_max_right _ _) h₂)⟩
  | hmul x y hx hy =>
    obtain ⟨d₁, h₁⟩ := hx
    obtain ⟨d₂, h₂⟩ := hy
    exact ⟨max d₁ d₂, Subring.mul_mem _ (Afil_mono (le_max_left _ _) h₁)
      (Afil_mono (le_max_right _ _) h₂)⟩

theorem Afil_le_unram (hp : p.Prime) (hp2 : p ≠ 2) (π : MonicIrred E) {d : ℕ}
    (hd : d < π.poly.natDegree) : Afil E p d ≤ unram hp hp2 (valPiData π) := by
  rw [Afil, Subring.closure_le]
  rintro _ ⟨f, hf, hfd, rfl⟩
  have := thetaPi_cls_not_dvd hp hp2 π f hf (not_dvd_of_natDegree_lt' π hf (by omega))
  show ((valPiData π).theta hp hp2 (cls p f hf)).snd = 0
  rw [thetaPi] at this
  rw [this]

theorem Afil_zero_le_range : Afil E p 0 ≤ (iota E p).range := by
  rw [Afil, Subring.closure_le]
  rintro _ ⟨f, hf, hfd, rfl⟩
  have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_le_zero hfd
  have hc : f.coeff 0 ≠ 0 := by
    intro h; apply hf; rw [hfC, h, C_0]
  refine ⟨of p (Units.mk0 _ hc), ?_⟩
  rw [iota_of]
  exact (cls_congr hfC hf).symm

/-! ### The structure of `A_{d+1}` over `A_d` -/

theorem poly_trichotomy {d : ℕ} (f : Polynomial E) (hf : f ≠ 0) (hd : f.natDegree ≤ d + 1) :
    f.natDegree ≤ d ∨
    (∃ f₁ f₂ : Polynomial E, f = f₁ * f₂ ∧ f₁.natDegree ≤ d ∧ f₂.natDegree ≤ d) ∨
    (∃ (c : E) (π : MonicIrred E), c ≠ 0 ∧ π.poly.natDegree = d + 1 ∧ f = C c * π.poly) := by
  classical
  by_cases hlow : f.natDegree ≤ d
  · exact Or.inl hlow
  have hfdeg : f.natDegree = d + 1 := by omega
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  set m := f * C f.leadingCoeff⁻¹ with hm
  have hmon : m.Monic := monic_mul_leadingCoeff_inv hf
  have hmdeg : m.natDegree = d + 1 := by
    rw [hm, natDegree_mul_C (inv_ne_zero hlc), hfdeg]
  have hfm : f = C f.leadingCoeff * m := by
    rw [hm, mul_comm, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]
  by_cases hirr : Irreducible m
  · exact Or.inr (Or.inr ⟨f.leadingCoeff, ⟨m, hmon, hirr⟩, hlc, hmdeg, hfm⟩)
  · right; left
    have hnu : ¬IsUnit m := by
      intro h; rw [natDegree_eq_zero_of_isUnit h] at hmdeg; omega
    have : ∃ a b : Polynomial E, m = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
      by_contra hcon
      push Not at hcon
      exact hirr ⟨hnu, fun a b h ↦ by
        by_contra hab; push Not at hab; exact hab.2 (hcon a b h hab.1)⟩
    obtain ⟨a, b, hab, ha, hb⟩ := this
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hmon.ne_zero hab
    have hda : 0 < a.natDegree := natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_ne_zero_of_nonunit ha0 ha)
    have hdb : 0 < b.natDegree := natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_ne_zero_of_nonunit hb0 hb)
    have hsum : a.natDegree + b.natDegree = d + 1 := by
      rw [← hmdeg, hab, natDegree_mul ha0 hb0]
    refine ⟨C f.leadingCoeff * a, b, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← hab, ← hfm]
    · rw [natDegree_C_mul hlc]; omega
    · omega

theorem MonicIrred.ext' {π π' : MonicIrred E} (h : π.poly = π'.poly) : π = π' := by
  cases π; cases π'; simp_all

theorem cls_two_pi (hp : p.Prime) (hp2 : p ≠ 2) {π π' : MonicIrred E}
    (hdeg : π.poly.natDegree = π'.poly.natDegree) (hne : π ≠ π') :
    ∃ (r : Polynomial E) (hr : r ≠ 0), r.natDegree < π.poly.natDegree ∧
      cls p π.poly π.ne_zero * cls p π'.poly π'.ne_zero =
        cls p r hr * cls p π'.poly π'.ne_zero - cls p r hr * cls p π.poly π.ne_zero := by
  have hinj := IsFractionRing.injective (Polynomial E) (RatFunc E)
  set r := π.poly - π'.poly with hr
  have hr0 : r ≠ 0 := fun h => hne (MonicIrred.ext' (sub_eq_zero.mp h))
  have hrd : r.natDegree < π.poly.natDegree := by
    have hlt : r.degree < π.poly.degree := by
      rw [hr]
      exact degree_sub_lt_left (by rw [degree_eq_natDegree π.ne_zero, degree_eq_natDegree π'.ne_zero,
        hdeg]) π.ne_zero (by rw [π.monic.leadingCoeff, π'.monic.leadingCoeff])
    exact natDegree_lt_natDegree hr0 hlt
  refine ⟨r, hr0, hrd, ?_⟩
  set P := polyUnit π.poly π.ne_zero
  set P' := polyUnit π'.poly π'.ne_zero
  set R := polyUnit r hr0
  have hS : ((R * P⁻¹ : (RatFunc E)ˣ) : RatFunc E) + ((P' * P⁻¹ : (RatFunc E)ˣ) : RatFunc E) = 1 := by
    have hP : algebraMap (Polynomial E) (RatFunc E) π.poly ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr π.ne_zero
    simp only [R, P, P', Units.val_mul, Units.val_inv_eq_inv_val, val_polyUnit, hr, map_sub]
    field_simp
    ring
  have hst := of_mul_of_eq_zero p _ _ hS
  simp only [of_mul, of_inv] at hst
  have hPP := of_mul_self_odd hp hp2 P
  have h2 : (of p R + -of p P) * (of p P' + -of p P) =
      of p R * of p P' - of p R * of p P - of p P * of p P' + of p P * of p P := by
    rw [add_mul, mul_add, mul_add, mk_mul_neg, mk_neg_mul, mk_neg_mul_neg]
    abel
  rw [h2, hPP, add_zero] at hst
  exact (sub_eq_zero.mp hst).symm

/-- `A_d + ∑_{π ∈ S} A_d {π}`, the sum over the monic irreducibles of degree `d + 1` in `S`. -/
noncomputable def Bfil (E : Type*) [Field E] (p d : ℕ) (S : Set (MonicIrred E)) :
    AddSubgroup (MilnorK (RatFunc E) p) :=
  AddSubgroup.closure ((Afil E p d : Set (MilnorK (RatFunc E) p)) ∪
    {x | ∃ z ∈ Afil E p d, ∃ π ∈ S, π.poly.natDegree = d + 1 ∧ x = z * cls p π.poly π.ne_zero})

theorem Afil_le_Bfil {d : ℕ} {S : Set (MonicIrred E)} {x : MilnorK (RatFunc E) p}
    (hx : x ∈ Afil E p d) : x ∈ Bfil E p d S :=
  AddSubgroup.subset_closure (Or.inl hx)

theorem mul_cls_mem_Bfil {d : ℕ} {S : Set (MonicIrred E)} {z : MilnorK (RatFunc E) p}
    (hz : z ∈ Afil E p d) {π : MonicIrred E} (hπ : π ∈ S) (hdeg : π.poly.natDegree = d + 1) :
    z * cls p π.poly π.ne_zero ∈ Bfil E p d S :=
  AddSubgroup.subset_closure (Or.inr ⟨z, hz, π, hπ, hdeg, rfl⟩)

theorem Bfil_mono {d : ℕ} {S S' : Set (MonicIrred E)} (h : S ⊆ S') :
    Bfil E p d S ≤ Bfil E p d S' := by
  apply AddSubgroup.closure_mono
  rintro x (hx | ⟨z, hz, π, hπ, hdeg, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨z, hz, π, h hπ, hdeg, rfl⟩

theorem Bfil_mul_Afil (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} {S : Set (MonicIrred E)}
    {b a : MilnorK (RatFunc E) p} (hb : b ∈ Bfil E p d S) (ha : a ∈ Afil E p d) :
    b * a ∈ Bfil E p d S := by
  induction hb using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hπ, hdeg, rfl⟩
    · exact Afil_le_Bfil (Subring.mul_mem _ hx ha)
    · rw [mul_assoc, cls, of_mul_comm hp hp2, ← mul_assoc]
      exact mul_cls_mem_Bfil (Subring.mul_mem _ hz (parity_mem_Afil ha)) hπ hdeg
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [mk_neg_mul]; exact neg_mem hx

theorem Bfil_univ_mul_cls (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ}
    {b : MilnorK (RatFunc E) p} (hb : b ∈ Bfil E p d Set.univ) (π' : MonicIrred E)
    (hdeg' : π'.poly.natDegree = d + 1) :
    b * cls p π'.poly π'.ne_zero ∈ Bfil E p d Set.univ := by
  induction hb using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hπ, hdeg, rfl⟩
    · exact mul_cls_mem_Bfil hx trivial hdeg'
    · by_cases h : π = π'
      · subst h
        rw [mul_assoc, cls, of_mul_self_odd hp hp2, mul_zero]
        exact zero_mem _
      · obtain ⟨r, hr, hrdeg, hid⟩ := cls_two_pi (p := p) hp hp2 (hdeg.trans hdeg'.symm) h
        rw [mul_assoc, hid, mul_sub, ← mul_assoc, ← mul_assoc]
        have hzr : z * cls p r hr ∈ Afil E p d :=
          Subring.mul_mem _ hz (cls_mem_Afil r hr (by omega))
        exact sub_mem (mul_cls_mem_Bfil hzr trivial hdeg') (mul_cls_mem_Bfil hzr trivial hdeg)
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [mk_neg_mul]; exact neg_mem hx

theorem Afil_succ_le_Bfil (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} {x : MilnorK (RatFunc E) p}
    (hx : x ∈ Afil E p (d + 1)) : x ∈ Bfil E p d Set.univ := by
  suffices h : ∀ b ∈ Bfil E p d Set.univ, b * x ∈ Bfil E p d Set.univ by
    simpa using h 1 (Afil_le_Bfil (Subring.one_mem _))
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨f, hf, hfd, rfl⟩ := hx
    intro b hb
    rcases poly_trichotomy f hf hfd with h | ⟨f₁, f₂, rfl, h₁, h₂⟩ | ⟨c, π, hc, hdeg, rfl⟩
    · exact Bfil_mul_Afil hp hp2 hb (cls_mem_Afil f hf h)
    · have hf₁ : f₁ ≠ 0 := left_ne_zero_of_mul hf
      have hf₂ : f₂ ≠ 0 := right_ne_zero_of_mul hf
      rw [cls_mul f₁ f₂ hf₁ hf₂]
      exact Bfil_mul_Afil hp hp2 hb
        (Subring.add_mem _ (cls_mem_Afil f₁ hf₁ h₁) (cls_mem_Afil f₂ hf₂ h₂))
    · rw [cls_mul (C c) π.poly (C_ne_zero.mpr hc) π.ne_zero, mul_add]
      exact add_mem (Bfil_mul_Afil hp hp2 hb (cls_mem_Afil _ _ (by simp)))
        (Bfil_univ_mul_cls hp hp2 hb π hdeg)
  | zero => intro b hb; rw [mul_zero]; exact zero_mem _
  | one => intro b hb; rw [mul_one]; exact hb
  | add x y _ _ hx hy => intro b hb; rw [mul_add]; exact add_mem (hx b hb) (hy b hb)
  | neg x _ hx => intro b hb; rw [mk_mul_neg]; exact neg_mem (hx b hb)
  | mul x y _ _ hx hy => intro b hb; rw [← mul_assoc]; exact hy _ (hx b hb)

theorem exists_finset_Bfil {d : ℕ} {x : MilnorK (RatFunc E) p}
    (hx : x ∈ Bfil E p d Set.univ) :
    ∃ S : Finset (MonicIrred E), (∀ π ∈ S, π.poly.natDegree = d + 1) ∧
      x ∈ Bfil E p d (S : Set (MonicIrred E)) := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hπ, hdeg, rfl⟩
    · exact ⟨∅, by simp, Afil_le_Bfil hx⟩
    · exact ⟨{π}, by simpa using hdeg, mul_cls_mem_Bfil hz (by simp) hdeg⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S₁, hd₁, h₁⟩ := hx
    obtain ⟨S₂, hd₂, h₂⟩ := hy
    refine ⟨S₁ ∪ S₂, ?_, add_mem (Bfil_mono (by simp) h₁) (Bfil_mono (by simp) h₂)⟩
    intro π hπ
    rcases Finset.mem_union.mp hπ with h | h
    · exact hd₁ π h
    · exact hd₂ π h
  | neg x _ hx =>
    obtain ⟨S, hd, h⟩ := hx
    exact ⟨S, hd, neg_mem h⟩

theorem Bfil_insert {d : ℕ} {q : MonicIrred E} {S : Set (MonicIrred E)}
    {x : MilnorK (RatFunc E) p} (hx : x ∈ Bfil E p d (insert q S)) :
    ∃ z ∈ Afil E p d, x - z * cls p q.poly q.ne_zero ∈ Bfil E p d S := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hπ, hdeg, rfl⟩
    · exact ⟨0, Subring.zero_mem _, by simpa using Afil_le_Bfil hx⟩
    · rcases Set.mem_insert_iff.mp hπ with rfl | hπS
      · exact ⟨z, hz, by rw [sub_self]; exact zero_mem _⟩
      · exact ⟨0, Subring.zero_mem _, by simpa using mul_cls_mem_Bfil hz hπS hdeg⟩
  | zero => exact ⟨0, Subring.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z₁, hz₁, h₁⟩ := hx
    obtain ⟨z₂, hz₂, h₂⟩ := hy
    refine ⟨z₁ + z₂, Subring.add_mem _ hz₁ hz₂, ?_⟩
    have := add_mem h₁ h₂
    rw [add_mul]
    convert this using 1
    abel
  | neg x _ hx =>
    obtain ⟨z, hz, h⟩ := hx
    refine ⟨-z, Subring.neg_mem _ hz, ?_⟩
    have := neg_mem h
    rw [mk_neg_mul]
    convert this using 1
    abel

theorem Bfil_snd_zero (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} {q : MonicIrred E}
    {S : Set (MonicIrred E)} (hq : q.poly.natDegree = d + 1) (hqS : q ∉ S)
    {x : MilnorK (RatFunc E) p} (hx : x ∈ Bfil E p d S) : (thetaPi hp hp2 q x).snd = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hπ, hdeg, rfl⟩
    · exact Afil_le_unram hp hp2 q (by omega) hx
    · have h1 : (thetaPi hp hp2 q z).snd = 0 := Afil_le_unram hp hp2 q (by omega) hz
      have hne : q ≠ π := fun h => hqS (h ▸ hπ)
      have h2 := thetaPi_cls_not_dvd hp hp2 q π.poly π.ne_zero (MonicIrred.not_dvd_of_ne hne)
      rw [map_mul, TwistDual.snd_mul, h2, h1, mul_zero, zero_mul, add_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, TwistDual.snd_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, TwistDual.snd_neg, hx, neg_zero]

/-! ### The key lemma: the action of `K(E[X]/q)` on `A_d / I` -/

noncomputable def repPoly (q : MonicIrred E) (x : AdjoinRoot q.poly) : Polynomial E :=
  Function.surjInv AdjoinRoot.mk_surjective x %ₘ q.poly

theorem mk_repPoly (q : MonicIrred E) (x : AdjoinRoot q.poly) :
    AdjoinRoot.mk q.poly (repPoly q x) = x := by
  have h := modByMonic_add_div (Function.surjInv AdjoinRoot.mk_surjective x) q.poly
  have hx := Function.surjInv_eq (f := AdjoinRoot.mk q.poly) AdjoinRoot.mk_surjective x
  have := congrArg (AdjoinRoot.mk q.poly) h
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, hx] at this
  exact this

theorem repPoly_natDegree_lt (q : MonicIrred E) (x : AdjoinRoot q.poly) :
    (repPoly q x).natDegree < q.poly.natDegree := by
  refine natDegree_modByMonic_lt _ q.monic ?_
  intro h
  have := q.natDegree_pos
  rw [h, natDegree_one] at this
  omega

theorem repPoly_unique (q : MonicIrred E) {g : Polynomial E}
    (hg : g.natDegree < q.poly.natDegree) : g = repPoly q (AdjoinRoot.mk q.poly g) := by
  have hdvd : q.poly ∣ g - repPoly q (AdjoinRoot.mk q.poly g) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, mk_repPoly, sub_self]
  have hlt : (g - repPoly q (AdjoinRoot.mk q.poly g)).natDegree < q.poly.natDegree :=
    (natDegree_sub_le _ _).trans_lt (max_lt hg (repPoly_natDegree_lt q _))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hdvd hlt)

theorem repPoly_ne_zero (q : MonicIrred E) {x : AdjoinRoot q.poly} (hx : x ≠ 0) :
    repPoly q x ≠ 0 := by
  intro h; apply hx; rw [← mk_repPoly q x, h, map_zero]

/-- The class of the lift of degree `< deg q` of a unit of `E[X]/q`. -/
noncomputable def repCls (p : ℕ) (q : MonicIrred E) (x : (AdjoinRoot q.poly)ˣ) :
    MilnorK (RatFunc E) p :=
  cls p (repPoly q x) (repPoly_ne_zero q x.ne_zero)

theorem repCls_mem {d : ℕ} (q : MonicIrred E) (hq : q.poly.natDegree = d + 1)
    (x : (AdjoinRoot q.poly)ˣ) : repCls p q x ∈ Afil E p d :=
  cls_mem_Afil _ _ (by have := repPoly_natDegree_lt q (x : AdjoinRoot q.poly); omega)

theorem repCls_mk {d : ℕ} (q : MonicIrred E) (hq : q.poly.natDegree = d + 1)
    (f : Polynomial E) (hf : f ≠ 0) (hfd : f.natDegree ≤ d) (h : AdjoinRoot.mk q.poly f ≠ 0) :
    repCls p q (Units.mk0 _ h) = cls p f hf :=
  (cls_congr (repPoly_unique q (by omega)) hf).symm

/-- The left ideal `{z ∈ A_d : z {q} ∈ A_d}` of `A_d`. -/
noncomputable def keyIdeal (p d : ℕ) (q : MonicIrred E) :
    Submodule ↥(Afil E p d) ↥(Afil E p d) where
  carrier := {z | (z : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d}
  add_mem' := by
    intro a b ha hb
    show ((a + b : ↥(Afil E p d)) : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d
    rw [Subring.coe_add, add_mul]
    exact Subring.add_mem _ ha hb
  zero_mem' := by
    show ((0 : ↥(Afil E p d)) : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d
    rw [Subring.coe_zero, zero_mul]
    exact Subring.zero_mem _
  smul_mem' := by
    intro c z hz
    show ((c • z : ↥(Afil E p d)) : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d
    rw [smul_eq_mul, Subring.coe_mul, mul_assoc]
    exact Subring.mul_mem _ c.2 hz

theorem mem_keyIdeal {d : ℕ} (q : MonicIrred E) (z : ↥(Afil E p d)) :
    z ∈ keyIdeal p d q ↔ (z : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d :=
  Iff.rfl

theorem repCls_defect {d : ℕ} (q : MonicIrred E)
    (hq : q.poly.natDegree = d + 1) (a b : (AdjoinRoot q.poly)ˣ) :
    (repCls p q a + repCls p q b - repCls p q (a * b)) * cls p q.poly q.ne_zero ∈ Afil E p d := by
  have hinj := IsFractionRing.injective (Polynomial E) (RatFunc E)
  set ra := repPoly q (a : AdjoinRoot q.poly) with hra
  set rb := repPoly q (b : AdjoinRoot q.poly) with hrb
  set rab := repPoly q ((a * b : (AdjoinRoot q.poly)ˣ) : AdjoinRoot q.poly) with hrab
  have ha0 : ra ≠ 0 := repPoly_ne_zero q a.ne_zero
  have hb0 : rb ≠ 0 := repPoly_ne_zero q b.ne_zero
  have hab0 : rab ≠ 0 := repPoly_ne_zero q (a * b).ne_zero
  have hda : ra.natDegree ≤ d := by
    have := repPoly_natDegree_lt q (a : AdjoinRoot q.poly)
    rw [hq] at this; exact Nat.lt_succ_iff.mp this
  have hdb : rb.natDegree ≤ d := by
    have := repPoly_natDegree_lt q (b : AdjoinRoot q.poly)
    rw [hq] at this; exact Nat.lt_succ_iff.mp this
  have hdab : rab.natDegree ≤ d := by
    have := repPoly_natDegree_lt q ((a * b : (AdjoinRoot q.poly)ˣ) : AdjoinRoot q.poly)
    rw [hq] at this; exact Nat.lt_succ_iff.mp this
  have hdvd : q.poly ∣ ra * rb - rab := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, mk_repPoly, mk_repPoly, mk_repPoly,
      Units.val_mul, sub_self]
  obtain ⟨h, hh⟩ := hdvd
  have hA : repCls p q a ∈ Afil E p d := repCls_mem q hq a
  have hB : repCls p q b ∈ Afil E p d := repCls_mem q hq b
  have hAB : repCls p q (a * b) ∈ Afil E p d := repCls_mem q hq (a * b)
  by_cases hh0 : h = 0
  · have hprod : ra * rb = rab := by rw [hh0, mul_zero, sub_eq_zero] at hh; exact hh
    have : repCls p q a + repCls p q b = repCls p q (a * b) := by
      show cls p ra ha0 + cls p rb hb0 = cls p rab hab0
      rw [← cls_mul ra rb ha0 hb0]
      exact cls_congr hprod _
    rw [this, sub_self, zero_mul]
    exact Subring.zero_mem _
  have hdh : (-h).natDegree ≤ d := by
    rw [natDegree_neg]
    have h1 : (ra * rb - rab).natDegree ≤ d + d := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by omega)
      · omega
    rw [hh, natDegree_mul q.ne_zero hh0, hq] at h1
    omega
  have hnh : -h ≠ 0 := neg_ne_zero.mpr hh0
  set Ua := polyUnit ra ha0
  set Ub := polyUnit rb hb0
  set Uab := polyUnit rab hab0
  set Q := polyUnit q.poly q.ne_zero
  set H := polyUnit (-h) hnh
  have hS : ((Ua * Ub * Uab⁻¹ : (RatFunc E)ˣ) : RatFunc E) +
      ((H * Q * Uab⁻¹ : (RatFunc E)ˣ) : RatFunc E) = 1 := by
    have hr : algebraMap (Polynomial E) (RatFunc E) rab ≠ 0 := (map_ne_zero_iff _ hinj).mpr hab0
    have hk : ra * rb = rab + q.poly * h := by rw [← hh]; ring
    have hk' := congrArg (algebraMap (Polynomial E) (RatFunc E)) hk
    simp only [map_mul, map_add] at hk'
    simp only [Ua, Ub, Uab, Q, H, Units.val_mul, Units.val_inv_eq_inv_val, val_polyUnit, map_neg]
    field_simp
    linear_combination hk'
  have hst := of_mul_of_eq_zero p _ _ hS
  simp only [of_mul, of_inv] at hst
  have hD : repCls p q a + repCls p q b - repCls p q (a * b) = of p Ua + of p Ub + -of p Uab := by
    rw [sub_eq_add_neg]; rfl
  have hH : of p H ∈ Afil E p d := cls_mem_Afil (-h) hnh hdh
  have hDm : of p Ua + of p Ub + -of p Uab ∈ Afil E p d := by
    rw [← hD]; exact Subring.sub_mem _ (Subring.add_mem _ hA hB) hAB
  rw [hD]
  have h2 : (of p Ua + of p Ub + -of p Uab) * (of p H + of p Q + -of p Uab) =
      (of p Ua + of p Ub + -of p Uab) * of p H + (of p Ua + of p Ub + -of p Uab) * of p Q -
        (of p Ua + of p Ub + -of p Uab) * of p Uab := by
    rw [mul_add, mul_add, mk_mul_neg]
    abel
  have h3 : (of p Ua + of p Ub + -of p Uab) * of p Q =
      (of p Ua + of p Ub + -of p Uab) * of p Uab - (of p Ua + of p Ub + -of p Uab) * of p H := by
    rw [h2] at hst
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hst]
    abel
  show (of p Ua + of p Ub + -of p Uab) * of p Q ∈ Afil E p d
  rw [h3]
  exact Subring.sub_mem _ (Subring.mul_mem _ hDm hAB) (Subring.mul_mem _ hDm hH)

theorem repPoly_add_eq_one (q : MonicIrred E) (a b : (AdjoinRoot q.poly)ˣ)
    (hab : (a : AdjoinRoot q.poly) + (b : AdjoinRoot q.poly) = 1) :
    repPoly q (a : AdjoinRoot q.poly) + repPoly q (b : AdjoinRoot q.poly) = 1 := by
  have hpos := q.natDegree_pos
  have h1 := repPoly_unique q (g := repPoly q (a : AdjoinRoot q.poly) + repPoly q (b : AdjoinRoot q.poly))
    ((natDegree_add_le _ _).trans_lt (max_lt (repPoly_natDegree_lt q _) (repPoly_natDegree_lt q _)))
  have h2 := repPoly_unique q (g := (1 : Polynomial E)) (by rw [natDegree_one]; exact hpos)
  rw [map_add, mk_repPoly, mk_repPoly, hab] at h1
  rw [map_one] at h2
  rw [h1, ← h2]

/-- The action of `K(E[X]/q)` on `A_d / I` through the lifts of degree `< deg q`. -/
theorem exists_keyHom (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} (q : MonicIrred E)
    (hq : q.poly.natDegree = d + 1) :
    ∃ Θ : MilnorK (AdjoinRoot q.poly) p →+* AddMonoid.End (↥(Afil E p d) ⧸ keyIdeal p d q),
      ∀ a : (AdjoinRoot q.poly)ˣ, Θ (of p a) =
        Module.toAddMonoidEnd ↥(Afil E p d) (↥(Afil E p d) ⧸ keyIdeal p d q)
          ⟨repCls p q a, repCls_mem q hq a⟩ := by
  let c : (AdjoinRoot q.poly)ˣ → ↥(Afil E p d) := fun a => ⟨repCls p q a, repCls_mem q hq a⟩
  let T := Module.toAddMonoidEnd ↥(Afil E p d) (↥(Afil E p d) ⧸ keyIdeal p d q)
  have hadd : ∀ a b : (AdjoinRoot q.poly)ˣ, T (c (a * b)) = T (c a) + T (c b) := by
    intro a b
    rw [← map_add]
    refine DFunLike.ext _ _ fun w => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    show c (a * b) • (Submodule.Quotient.mk z : ↥(Afil E p d) ⧸ keyIdeal p d q) =
      (c a + c b) • (Submodule.Quotient.mk z : ↥(Afil E p d) ⧸ keyIdeal p d q)
    rw [← Submodule.Quotient.mk_smul (keyIdeal p d q), ← Submodule.Quotient.mk_smul (keyIdeal p d q),
      Submodule.Quotient.eq, mem_keyIdeal]
    have hdef := repCls_defect (p := p) q hq a b
    have hz : parity (RatFunc E) p (z : MilnorK (RatFunc E) p) ∈ Afil E p d := parity_mem_Afil z.2
    have : ((c (a * b) • z - (c a + c b) • z : ↥(Afil E p d)) : MilnorK (RatFunc E) p) *
        cls p q.poly q.ne_zero =
        -((repCls p q a + repCls p q b - repCls p q (a * b)) * cls p q.poly q.ne_zero *
          parity (RatFunc E) p (z : MilnorK (RatFunc E) p)) := by
      have hcomm : (z : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero =
          cls p q.poly q.ne_zero * parity (RatFunc E) p (z : MilnorK (RatFunc E) p) :=
        mul_of_comm hp hp2 _ _
      show (repCls p q (a * b) * (z : MilnorK (RatFunc E) p) -
          (repCls p q a + repCls p q b) * (z : MilnorK (RatFunc E) p)) * cls p q.poly q.ne_zero = _
      calc (repCls p q (a * b) * (z : MilnorK (RatFunc E) p) -
            (repCls p q a + repCls p q b) * (z : MilnorK (RatFunc E) p)) * cls p q.poly q.ne_zero
          = -((repCls p q a + repCls p q b - repCls p q (a * b)) *
              (z : MilnorK (RatFunc E) p)) * cls p q.poly q.ne_zero := by
            rw [sub_mul (repCls p q a + repCls p q b), neg_sub]
        _ = -((repCls p q a + repCls p q b - repCls p q (a * b)) *
              ((z : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero)) := by
            rw [mk_neg_mul, mul_assoc]
        _ = _ := by rw [hcomm, mul_assoc]
    rw [this]
    exact Subring.neg_mem _ (Subring.mul_mem _ hdef hz)
  let f : Additive (AdjoinRoot q.poly)ˣ →+ AddMonoid.End (↥(Afil E p d) ⧸ keyIdeal p d q) :=
    AddMonoidHom.mk' (fun a => T (c a.toMul)) (fun a b => hadd a.toMul b.toMul)
  obtain ⟨Θ, hΘ⟩ := exists_lift (F := AdjoinRoot q.poly) p f (by
    intro a b hab
    show T (c a) * T (c b) = 0
    rw [← map_mul]
    have : c a * c b = 0 := by
      apply Subtype.ext
      show repCls p q a * repCls p q b = 0
      apply of_mul_of_eq_zero
      simp only [val_polyUnit, ← map_add, repPoly_add_eq_one q a b hab, map_one]
    rw [this, map_zero])
    (by
      refine DFunLike.ext _ _ fun w => ?_
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [AddMonoid.End.natCast_apply, AddMonoid.End.zero_apply,
        ← Submodule.Quotient.mk_smul (keyIdeal p d q)]
      have : p • z = 0 := by
        apply Subtype.ext
        show ((p • z : ↥(Afil E p d)) : MilnorK (RatFunc E) p) = 0
        rw [AddSubmonoidClass.coe_nsmul]
        exact p_nsmul_eq_zero p _
      rw [this, Submodule.Quotient.mk_zero])
  exact ⟨Θ, fun a => hΘ a⟩

theorem keyHom_agree (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} (q : MonicIrred E)
    (hq : q.poly.natDegree = d + 1)
    (Θ : MilnorK (AdjoinRoot q.poly) p →+* AddMonoid.End (↥(Afil E p d) ⧸ keyIdeal p d q))
    (hΘ : ∀ a : (AdjoinRoot q.poly)ˣ, Θ (of p a) =
        Module.toAddMonoidEnd ↥(Afil E p d) (↥(Afil E p d) ⧸ keyIdeal p d q)
          ⟨repCls p q a, repCls_mem q hq a⟩)
    {z : MilnorK (RatFunc E) p} (hz : z ∈ Afil E p d) :
    Θ (spPi hp hp2 q z) =
      Module.toAddMonoidEnd ↥(Afil E p d) (↥(Afil E p d) ⧸ keyIdeal p d q) ⟨z, hz⟩ := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨f, hf, hfd, rfl⟩ := hx
    have hnd : ¬ q.poly ∣ f := not_dvd_of_natDegree_lt' q hf (by omega)
    have hsp : spPi hp hp2 q (cls p f hf) =
        of p (Units.mk0 (AdjoinRoot.mk q.poly f) (mk_ne_zero_of_not_dvd q hnd)) := by
      rw [spPi, RingHom.comp_apply, thetaPi_cls_not_dvd hp hp2 q f hf hnd]; rfl
    rw [hsp, hΘ]
    congr 1
    exact Subtype.ext (repCls_mk q hq f hf hfd _)
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | one => rw [map_one, map_one]; exact (map_one _).symm
  | add x y hx hy ihx ihy => rw [map_add, map_add, ihx, ihy, ← map_add]; rfl
  | neg x hx ih => rw [map_neg, map_neg, ih, ← map_neg]; rfl
  | mul x y hx hy ihx ihy => rw [map_mul, map_mul, ihx, ihy, ← map_mul]; rfl

/-- **Key lemma.** If `z ∈ A_d` specializes to `0` at a monic irreducible `q` of degree `d + 1`,
then `z {q} ∈ A_d`. -/
theorem key_lemma (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} (q : MonicIrred E)
    (hq : q.poly.natDegree = d + 1) {z : MilnorK (RatFunc E) p} (hz : z ∈ Afil E p d)
    (h0 : spPi hp hp2 q z = 0) : z * cls p q.poly q.ne_zero ∈ Afil E p d := by
  obtain ⟨Θ, hΘ⟩ := exists_keyHom (p := p) hp hp2 q hq
  have h := keyHom_agree hp hp2 q hq Θ hΘ hz
  rw [h0, map_zero] at h
  have h1 := congrArg (fun T => T (Submodule.Quotient.mk (1 : ↥(Afil E p d)))) h
  have h2 : (⟨z, hz⟩ : ↥(Afil E p d)) • (Submodule.Quotient.mk (1 : ↥(Afil E p d)) :
      ↥(Afil E p d) ⧸ keyIdeal p d q) = 0 := h1.symm
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_keyIdeal] at h2
  simpa using h2

/-! ### Milnor's theorem: a class with zero residue at every finite place is constant -/

@[simp] theorem TwistDual.snd_sub {κ : Type*} [Field κ] {p : ℕ} (x y : TwistDual κ p) :
    (x - y).snd = x.snd - y.snd := rfl

/-- The classes without `ξ`-component, as a ring homomorphism. -/
noncomputable def TwistDual.inlHom (κ : Type*) [Field κ] (p : ℕ) : MilnorK κ p →+* TwistDual κ p where
  toFun x := ⟨x, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply TwistDual.ext
    · rfl
    · show (0 : MilnorK κ p) = x * 0 + 0 * parity κ p y
      simp
  map_zero' := rfl
  map_add' x y := by
    apply TwistDual.ext
    · rfl
    · show (0 : MilnorK κ p) = 0 + 0
      simp

theorem Bfil_empty_le {d : ℕ} {x : MilnorK (RatFunc E) p}
    (hx : x ∈ Bfil E p d (∅ : Set (MonicIrred E))) : x ∈ Afil E p d := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hπ, _, rfl⟩
    · exact hx
    · exact absurd hπ (Set.notMem_empty _)
  | zero => exact Subring.zero_mem _
  | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
  | neg x _ hx => exact Subring.neg_mem _ hx

theorem thetaPi_snd_mul_cls_self (hp : p.Prime) (hp2 : p ≠ 2) (q : MonicIrred E)
    (z : MilnorK (RatFunc E) p) :
    (thetaPi hp hp2 q (z * cls p q.poly q.ne_zero)).snd = spPi hp hp2 q z := by
  rw [map_mul, TwistDual.snd_mul, thetaPi_cls_self]
  simp [spPi]

theorem Afil_desc_aux (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} :
    ∀ S : Finset (MonicIrred E), (∀ π ∈ S, π.poly.natDegree = d + 1) →
      ∀ x ∈ Bfil E p d (S : Set (MonicIrred E)),
        (∀ q : MonicIrred E, q.poly.natDegree = d + 1 → (thetaPi hp hp2 q x).snd = 0) →
        x ∈ Afil E p d := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ x hx _
    rw [Finset.coe_empty] at hx
    exact Bfil_empty_le hx
  | insert q S hqS ih =>
    intro hdeg x hx h
    rw [Finset.coe_insert] at hx
    obtain ⟨z, hz, hx'⟩ := Bfil_insert hx
    have hqd : q.poly.natDegree = d + 1 := hdeg q (Finset.mem_insert_self q S)
    have h1 := Bfil_snd_zero hp hp2 hqd (by simpa using hqS) hx'
    rw [map_sub, TwistDual.snd_sub, h q hqd, thetaPi_snd_mul_cls_self, zero_sub, neg_eq_zero] at h1
    have hk := key_lemma hp hp2 q hqd hz h1
    have hxS : x ∈ Bfil E p d (S : Set (MonicIrred E)) := by
      have := add_mem hx' (Afil_le_Bfil (S := (S : Set (MonicIrred E))) hk)
      rwa [sub_add_cancel] at this
    exact ih (fun π hπ => hdeg π (Finset.mem_insert_of_mem hπ)) x hxS h

theorem Afil_desc (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} {x : MilnorK (RatFunc E) p}
    (hx : x ∈ Afil E p (d + 1))
    (h : ∀ q : MonicIrred E, q.poly.natDegree = d + 1 → (thetaPi hp hp2 q x).snd = 0) :
    x ∈ Afil E p d := by
  obtain ⟨S, hS, hxS⟩ := exists_finset_Bfil (Afil_succ_le_Bfil hp hp2 hx)
  exact Afil_desc_aux hp hp2 S hS x hxS h

/-- **Milnor's theorem** (grade-free): zero residue at every monic irreducible implies constant. -/
theorem milnor_ker (hp : p.Prime) (hp2 : p ≠ 2) {x : MilnorK (RatFunc E) p}
    (h : ∀ q : MonicIrred E, (thetaPi hp hp2 q x).snd = 0) : x ∈ Afil E p 0 := by
  obtain ⟨d, hd⟩ := exists_mem_Afil x
  induction d with
  | zero => exact hd
  | succ d ih => exact ih (Afil_desc hp hp2 hd (fun q _ => h q))

theorem thetaPi_iota (hp : p.Prime) (hp2 : p ≠ 2) (q : MonicIrred E) (y : MilnorK E p) :
    thetaPi hp hp2 q (iota E p y) =
      ⟨mapRingHom p (algebraMap E (AdjoinRoot q.poly)) y, 0⟩ := by
  have : (thetaPi hp hp2 q).comp (iota E p) =
      (TwistDual.inlHom _ p).comp (mapRingHom p (algebraMap E (AdjoinRoot q.poly))) := by
    apply milnor_hom_ext
    intro c
    have hnd : ¬ q.poly ∣ C (c : E) :=
      not_dvd_of_natDegree_lt' q (C_ne_zero.mpr c.ne_zero) (by
        rw [natDegree_C]; exact q.natDegree_pos)
    rw [RingHom.comp_apply, iota_of, thetaPi_cls_not_dvd hp hp2 q _ _ hnd, RingHom.comp_apply,
      mapRingHom_of]
    show _ = (⟨_, 0⟩ : TwistDual (AdjoinRoot q.poly) p)
    congr 2
    apply Units.ext
    simp [AdjoinRoot.algebraMap_eq]
  exact congrArg (fun h => h y) this

/-- The residue homomorphism at infinity. -/
noncomputable def thetaInf (hp : p.Prime) (hp2 : p ≠ 2) :
    MilnorK (RatFunc E) p →+* TwistDual E p :=
  (valInftyData E).theta hp hp2

theorem thetaInf_cls (hp : p.Prime) (hp2 : p ≠ 2) (f : Polynomial E) (hf : f ≠ 0) :
    thetaInf hp hp2 (cls p f hf) =
      ⟨of p (Units.mk0 f.leadingCoeff (leadingCoeff_ne_zero.mpr hf)),
        ((-(f.natDegree : ℤ) : ℤ) : MilnorK E p)⟩ := by
  obtain ⟨h1, h2⟩ := valInftyData_polyUnit f hf
  rw [thetaInf, cls, DiscreteValData.theta_of, h1]
  apply TwistDual.ext
  · show of p ((valInftyData E).res (polyUnit f hf)) = _
    congr 1
    exact Units.ext h2
  · rfl

theorem thetaInf_iota (hp : p.Prime) (hp2 : p ≠ 2) (y : MilnorK E p) :
    thetaInf hp hp2 (iota E p y) = ⟨y, 0⟩ := by
  have : (thetaInf hp hp2).comp (iota E p) = TwistDual.inlHom E p := by
    apply milnor_hom_ext
    intro c
    rw [RingHom.comp_apply, iota_of, thetaInf_cls]
    apply TwistDual.ext
    · show of p _ = of p c
      congr 1
      apply Units.ext
      simp
    · show ((-((C (c : E)).natDegree : ℤ) : ℤ) : MilnorK E p) = 0
      simp
  exact congrArg (fun h => h y) this

/-- **(PF-t)** If `y ∈ K(E)` dies in `K(E[X]/π)`, then `y {π} = 0` in `K(E(t))`. -/
theorem pf_t (hp : p.Prime) (hp2 : p ≠ 2) (π : MonicIrred E) (y : MilnorK E p)
    (hy : mapRingHom p (algebraMap E (AdjoinRoot π.poly)) y = 0) :
    iota E p y * cls p π.poly π.ne_zero = 0 := by
  have hker : iota E p y * cls p π.poly π.ne_zero ∈ Afil E p 0 := by
    apply milnor_ker hp hp2
    intro q
    rw [map_mul, TwistDual.snd_mul, thetaPi_iota]
    by_cases h : q = π
    · subst h
      rw [thetaPi_cls_self, hy]
      simp
    · rw [thetaPi_cls_not_dvd hp hp2 q π.poly π.ne_zero (MonicIrred.not_dvd_of_ne h)]
      simp
  obtain ⟨x₀, hx₀⟩ := Afil_zero_le_range hker
  have h1 := congrArg (fun t => (thetaInf hp hp2 t).fst) hx₀
  simp only [thetaInf_iota, map_mul, TwistDual.fst_mul, thetaInf_cls] at h1
  have hone : Units.mk0 π.poly.leadingCoeff (leadingCoeff_ne_zero.mpr π.ne_zero) = 1 :=
    Units.ext π.monic.leadingCoeff
  rw [hone, of_one, mul_zero] at h1
  rw [← hx₀, h1, map_zero]

/-- The place `t = 0`. -/
noncomputable def monicIrredX (M : Type*) [Field M] : MonicIrred M := ⟨X, monic_X, irreducible_X⟩

theorem monicIrredX_poly (M : Type*) [Field M] : (monicIrredX M).poly = X := rfl

theorem pf_zero (hp : p.Prime) (hp2 : p ≠ 2) (M : Type) [Field M] (μ : Polynomial M)
    [hμi : Fact (Irreducible μ)] (hμ : μ.Monic) (y : MilnorK M p)
    (hy : mapRingHom p (algebraMap M (AdjoinRoot μ)) y = 0) (h0 : μ.coeff 0 ≠ 0) :
    y * of p (Units.mk0 _ h0) = 0 := by
  have ht := pf_t hp hp2 (⟨μ, hμ, hμi.out⟩ : MonicIrred M) y hy
  set qX : MonicIrred M := monicIrredX M with hqX
  have hX : ¬ qX.poly ∣ μ := fun h => h0 (X_dvd_iff.mp (by rwa [hqX, monicIrredX_poly] at h))
  have h1 := congrArg (spPi hp hp2 qX) ht
  rw [map_mul, map_zero] at h1
  have e1 : spPi hp hp2 qX (iota M p y) = mapRingHom p (algebraMap M (AdjoinRoot qX.poly)) y := by
    rw [spPi, RingHom.comp_apply, thetaPi_iota]; rfl
  have e2 : spPi hp hp2 qX (cls p μ hμ.ne_zero) =
      of p (Units.mk0 (AdjoinRoot.mk qX.poly μ) (mk_ne_zero_of_not_dvd qX hX)) := by
    rw [spPi, RingHom.comp_apply, thetaPi_cls_not_dvd hp hp2 qX μ hμ.ne_zero hX]; rfl
  rw [e1, e2] at h1
  let ev : AdjoinRoot qX.poly →+* M := AdjoinRoot.lift (RingHom.id M) 0 (by simp [hqX, monicIrredX_poly])
  have h2 := congrArg (mapRingHom p ev) h1
  rw [map_mul, map_zero, mapRingHom_comp_apply, mapRingHom_of] at h2
  have hid : ev.comp (algebraMap M (AdjoinRoot qX.poly)) = RingHom.id M := by
    ext c
    simp [ev, AdjoinRoot.algebraMap_eq]
  rw [hid, mapRingHom_id] at h2
  have hu : Units.map ev.toMonoidHom (Units.mk0 (AdjoinRoot.mk qX.poly μ)
      (mk_ne_zero_of_not_dvd qX hX)) = Units.mk0 _ h0 := by
    apply Units.ext
    show ev (AdjoinRoot.mk qX.poly μ) = μ.coeff 0
    simp [ev, coeff_zero_eq_eval_zero, eval₂_id]
  rw [hu] at h2
  exact h2

theorem inj_of_not_dvd (hp : p.Prime) (hp2 : p ≠ 2) (M : Type) [Field M] (μ : Polynomial M)
    [hμi : Fact (Irreducible μ)] (hμ : μ.Monic) (y : MilnorK M p)
    (hy : mapRingHom p (algebraMap M (AdjoinRoot μ)) y = 0) (hdeg : ¬ p ∣ μ.natDegree) :
    y = 0 := by
  have ht := pf_t hp hp2 (⟨μ, hμ, hμi.out⟩ : MonicIrred M) y hy
  have h1 := congrArg (fun t => (thetaInf hp hp2 t).snd) ht
  simp only [map_mul, TwistDual.snd_mul, thetaInf_iota, thetaInf_cls, map_zero,
    TwistDual.snd_zero, zero_mul, add_zero] at h1
  rw [← zsmul_eq_mul'] at h1
  have hn0 : (μ.natDegree : ℤ) • y = 0 := by
    rw [neg_zsmul, neg_eq_zero] at h1
    exact h1
  have hp0 : (p : ℤ) • y = 0 := by
    rw [natCast_zsmul]; exact p_nsmul_eq_zero p y
  have hcop : IsCoprime (p : ℤ) (μ.natDegree : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdeg)
  obtain ⟨u, v, huv⟩ := hcop
  calc y = (1 : ℤ) • y := (one_zsmul y).symm
    _ = (u * (p : ℤ) + v * (μ.natDegree : ℤ)) • y := by rw [huv]
    _ = u • ((p : ℤ) • y) + v • ((μ.natDegree : ℤ) • y) := by
        rw [add_zsmul, mul_smul, mul_smul]
    _ = 0 := by rw [hp0, hn0, zsmul_zero, zsmul_zero, add_zero]

end Core

end ZMLCore

section ZMLCont

open MilnorK

/-- Index type: the finite subsets of `S`. -/
abbrev cont_J {Ω : Type} (S : Set Ω) : Type := {T : Finset Ω // (T : Set Ω) ⊆ S}

/-- The Milnor K-ring of the subfield generated by a finite subset of `S`. -/
abbrev cont_K (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω)
    (T : cont_J S) : Type :=
  MilnorK ↥(IntermediateField.adjoin L (T.1 : Set Ω)) p

noncomputable def cont_sup {Ω : Type} {S : Set Ω} (T₁ T₂ : cont_J S) : cont_J S :=
  haveI : DecidableEq Ω := Classical.decEq Ω
  ⟨T₁.1 ∪ T₂.1, by
    rw [Finset.coe_union]
    exact Set.union_subset T₁.2 T₂.2⟩

theorem cont_sup_left {Ω : Type} {S : Set Ω} (T₁ T₂ : cont_J S) : T₁.1 ⊆ (cont_sup T₁ T₂).1 := by
  unfold cont_sup
  classical
  exact Finset.subset_union_left

theorem cont_sup_right {Ω : Type} {S : Set Ω} (T₁ T₂ : cont_J S) : T₂.1 ⊆ (cont_sup T₁ T₂).1 := by
  unfold cont_sup
  classical
  exact Finset.subset_union_right

def cont_bot {Ω : Type} (S : Set Ω) : cont_J S := ⟨∅, by simp⟩

/-- Two families are identified when they agree on all large enough finite subsets. -/
def cont_con (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω) :
    RingCon (∀ T : cont_J S, cont_K L p S T) where
  r w w' := ∃ T₀ : cont_J S, ∀ T : cont_J S, T₀.1 ⊆ T.1 → w T = w' T
  iseqv := by
    refine ⟨fun w => ⟨cont_bot S, fun _ _ => rfl⟩, ?_, ?_⟩
    · rintro w w' ⟨T₀, h⟩
      exact ⟨T₀, fun T hT => (h T hT).symm⟩
    · rintro w w' w'' ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
      exact ⟨cont_sup T₁ T₂, fun T hT =>
        (h₁ T ((cont_sup_left T₁ T₂).trans hT)).trans (h₂ T ((cont_sup_right T₁ T₂).trans hT))⟩
  mul' := by
    rintro w x y z ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
    refine ⟨cont_sup T₁ T₂, fun T hT => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, h₁ T ((cont_sup_left T₁ T₂).trans hT),
      h₂ T ((cont_sup_right T₁ T₂).trans hT)]
  add' := by
    rintro w x y z ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
    refine ⟨cont_sup T₁ T₂, fun T hT => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, h₁ T ((cont_sup_left T₁ T₂).trans hT),
      h₂ T ((cont_sup_right T₁ T₂).trans hT)]

theorem cont_mk_eq {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {p : ℕ} {S : Set Ω}
    {w w' : ∀ T : cont_J S, cont_K L p S T} :
    RingCon.mk' (cont_con L p S) w = RingCon.mk' (cont_con L p S) w' ↔
      ∃ T₀ : cont_J S, ∀ T : cont_J S, T₀.1 ⊆ T.1 → w T = w' T :=
  RingCon.eq _

/-- A nonzero element of an intermediate field, as a unit of it. -/
def cont_unit {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {F : IntermediateField L Ω}
    (x : Ω) (hx : x ≠ 0) (h : x ∈ F) : (↥F)ˣ :=
  Units.mk0 ⟨x, h⟩ (fun h0 => hx (congrArg Subtype.val h0))

theorem cont_unit_ne {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {F : IntermediateField L Ω}
    (a : (↥F)ˣ) : ((a : ↥F) : Ω) ≠ 0 := by
  intro h
  exact a.ne_zero (Subtype.ext h)

/-- The family attached to a unit of `adjoin L S`: its class over each `adjoin L T` containing it. -/
noncomputable def cont_fam (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ)
    (S : Set Ω) (a : (↥(IntermediateField.adjoin L S))ˣ) : ∀ T : cont_J S, cont_K L p S T :=
  fun T =>
    haveI := Classical.propDecidable (((a : ↥(IntermediateField.adjoin L S)) : Ω) ∈
        IntermediateField.adjoin L (T.1 : Set Ω))
    if h : ((a : ↥(IntermediateField.adjoin L S)) : Ω) ∈
        IntermediateField.adjoin L (T.1 : Set Ω) then
      of p (cont_unit _ (cont_unit_ne a) h)
    else 0

theorem cont_fam_eq {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) {S : Set Ω}
    (a : (↥(IntermediateField.adjoin L S))ˣ) (T : cont_J S) (x : Ω) (hx : x ≠ 0)
    (hxa : ((a : ↥(IntermediateField.adjoin L S)) : Ω) = x)
    (h : x ∈ IntermediateField.adjoin L (T.1 : Set Ω)) :
    cont_fam L p S a T = of p (cont_unit x hx h) := by
  subst hxa
  classical
  simp only [cont_fam, dif_pos h]

theorem cont_exists_T {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {S : Set Ω}
    (a : ↥(IntermediateField.adjoin L S)) :
    ∃ T₀ : cont_J S, ∀ T : cont_J S, T₀.1 ⊆ T.1 →
      (a : Ω) ∈ IntermediateField.adjoin L (T.1 : Set Ω) := by
  obtain ⟨T, hTS, hT⟩ := IntermediateField.exists_finset_of_mem_adjoin a.2
  exact ⟨⟨T, hTS⟩, fun T' hT' =>
    IntermediateField.adjoin.mono L _ _ (Finset.coe_subset.2 hT') hT⟩

/-- The additive map from the units of `adjoin L S` to the reduced product. -/
noncomputable def cont_phi (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ)
    (S : Set Ω) : Additive (↥(IntermediateField.adjoin L S))ˣ →+ (cont_con L p S).Quotient where
  toFun a := RingCon.mk' (cont_con L p S) (cont_fam L p S a.toMul)
  map_zero' := by
    rw [← map_zero (RingCon.mk' (cont_con L p S))]
    refine cont_mk_eq.2 ⟨cont_bot S, fun T _ => ?_⟩
    rw [cont_fam_eq p _ T 1 one_ne_zero rfl (one_mem _), Pi.zero_apply]
    have h1 : cont_unit (1 : Ω) one_ne_zero
        (one_mem (IntermediateField.adjoin L (T.1 : Set Ω))) = 1 := Units.ext rfl
    rw [h1, of_one]
  map_add' a b := by
    rw [← map_add (RingCon.mk' (cont_con L p S))]
    obtain ⟨Ta, hTa⟩ := cont_exists_T (a.toMul : ↥(IntermediateField.adjoin L S))
    obtain ⟨Tb, hTb⟩ := cont_exists_T (b.toMul : ↥(IntermediateField.adjoin L S))
    refine cont_mk_eq.2 ⟨cont_sup Ta Tb, fun T hT => ?_⟩
    have ha := hTa T ((cont_sup_left Ta Tb).trans hT)
    have hb := hTb T ((cont_sup_right Ta Tb).trans hT)
    rw [Pi.add_apply, cont_fam_eq p _ T _ (cont_unit_ne a.toMul) rfl ha,
      cont_fam_eq p _ T _ (cont_unit_ne b.toMul) rfl hb,
      cont_fam_eq p _ T _ (mul_ne_zero (cont_unit_ne a.toMul) (cont_unit_ne b.toMul)) rfl
        (mul_mem ha hb), ← of_mul]
    exact congrArg (of p) (Units.ext (Subtype.ext rfl))

theorem cont_phi_steinberg {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω)
    (a b : (↥(IntermediateField.adjoin L S))ˣ)
    (hab : (a : ↥(IntermediateField.adjoin L S)) + (b : ↥(IntermediateField.adjoin L S)) = 1) :
    cont_phi L p S (Additive.ofMul a) * cont_phi L p S (Additive.ofMul b) = 0 := by
  have hab' : ((a : ↥(IntermediateField.adjoin L S)) : Ω) +
      ((b : ↥(IntermediateField.adjoin L S)) : Ω) = 1 := by
    rw [← IntermediateField.coe_add, hab, IntermediateField.coe_one]
  change RingCon.mk' (cont_con L p S) (cont_fam L p S a) *
    RingCon.mk' (cont_con L p S) (cont_fam L p S b) = 0
  rw [← map_mul, ← map_zero (RingCon.mk' (cont_con L p S))]
  obtain ⟨Ta, hTa⟩ := cont_exists_T (a : ↥(IntermediateField.adjoin L S))
  obtain ⟨Tb, hTb⟩ := cont_exists_T (b : ↥(IntermediateField.adjoin L S))
  refine cont_mk_eq.2 ⟨cont_sup Ta Tb, fun T hT => ?_⟩
  have ha := hTa T ((cont_sup_left Ta Tb).trans hT)
  have hb := hTb T ((cont_sup_right Ta Tb).trans hT)
  rw [Pi.mul_apply, cont_fam_eq p _ T _ (cont_unit_ne a) rfl ha,
    cont_fam_eq p _ T _ (cont_unit_ne b) rfl hb, Pi.zero_apply]
  apply of_mul_of_eq_zero
  apply Subtype.ext
  rw [IntermediateField.coe_add, IntermediateField.coe_one]
  exact hab'


theorem cont_natCast {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω) :
    ((p : ℕ) : (cont_con L p S).Quotient) = 0 := by
  rw [← map_natCast (RingCon.mk' (cont_con L p S)), ← map_zero (RingCon.mk' (cont_con L p S))]
  refine cont_mk_eq.2 ⟨cont_bot S, fun T _ => ?_⟩
  rw [Pi.natCast_apply, Pi.zero_apply, natCast_eq_zero]

theorem milnor_continuity {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω)
    (y : MilnorK L p)
    (hy : mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L S)) y = 0) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ S ∧
      mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L (T : Set Ω))) y = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_lift (R := (cont_con L p S).Quotient) p (cont_phi L p S) (cont_phi_steinberg p S)
    (cont_natCast (L := L) p S)
  have hcomp : Φ.comp (mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L S))) =
      (RingCon.mk' (cont_con L p S)).comp (RingHom.pi fun T : cont_J S =>
        mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L (T.1 : Set Ω)))) := by
    apply milnor_hom_ext
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, mapRingHom_of, hΦ]
    refine cont_mk_eq.2 ⟨cont_bot S, fun T _ => ?_⟩
    have hne : algebraMap L Ω (a : L) ≠ 0 := (map_ne_zero _).2 a.ne_zero
    change cont_fam L p S
        (Units.map (algebraMap L ↥(IntermediateField.adjoin L S)).toMonoidHom a) T =
      mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L (T.1 : Set Ω))) (of p a)
    rw [mapRingHom_of,
      cont_fam_eq p _ T (algebraMap L Ω (a : L)) hne rfl (IntermediateField.algebraMap_mem _ _)]
    exact congrArg (of p) (Units.ext (Subtype.ext rfl))
  have h0 := congrArg (fun f => f y) hcomp
  simp only [RingHom.comp_apply, hy, map_zero] at h0
  obtain ⟨T₀, hT₀⟩ := cont_mk_eq.1 (h0.symm.trans (map_zero (RingCon.mk' (cont_con L p S))).symm)
  exact ⟨T₀.1, T₀.2, hT₀ T₀ subset_rfl⟩

end ZMLCont

section ZMLNormKills

open MilnorK

/-- Vanishing after base change is transported along an algebra isomorphism. -/
theorem nk_transport {p : ℕ} {M A B : Type} [Field M] [Field A] [Field B] [Algebra M A]
    [Algebra M B] (e : A ≃ₐ[M] B) (y : MilnorK M p)
    (h : mapRingHom p (algebraMap M B) y = 0) : mapRingHom p (algebraMap M A) y = 0 := by
  have h2 : (e.symm : B →+* A).comp (algebraMap M B) = algebraMap M A := by
    ext x
    simp
  rw [← h2, ← mapRingHom_comp_apply, h, map_zero]

theorem nk_of_neg_one_pow_mul {F : Type} [Field F] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (d : ℕ) (u : Fˣ) : of p ((-1 : Fˣ) ^ d * u) = of p u := by
  rw [of_mul, of_pow, of_neg_one_odd hp hp2, smul_zero, zero_add]

theorem norm_kills {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (PF0 : ∀ (M : Type) [Field M] (μ : Polynomial M) [Fact (Irreducible μ)] (_ : μ.Monic)
      (y : MilnorK M p), mapRingHom p (algebraMap M (AdjoinRoot μ)) y = 0 →
      ∀ h0 : μ.coeff 0 ≠ 0, y * of p (Units.mk0 _ h0) = 0)
    (INJ : ∀ (M : Type) [Field M] (μ : Polynomial M) [Fact (Irreducible μ)] (_ : μ.Monic)
      (y : MilnorK M p), mapRingHom p (algebraMap M (AdjoinRoot μ)) y = 0 →
      ¬ p ∣ μ.natDegree → y = 0)
    {L E : Type} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E] [CharZero L]
    (y : MilnorK L p) (hy : mapRingHom p (algebraMap L E) y = 0)
    (z : E) (hz : Algebra.norm L z ≠ 0) : y * of p (Units.mk0 _ hz) = 0 := by
  have hzint : IsIntegral L z := IsIntegral.of_finite L z
  have hnorm : Algebra.norm L z =
      Algebra.norm L (IntermediateField.AdjoinSimple.gen L z) ^ Module.finrank ↥(IntermediateField.adjoin L {z}) E :=
    Algebra.norm_eq_norm_adjoin L z
  have hw : Algebra.norm L (IntermediateField.AdjoinSimple.gen L z) ≠ 0 := by
    intro h
    apply hz
    rw [hnorm, h, zero_pow]
    exact (Module.finrank_pos).ne'
  have hunit : Units.mk0 _ hz = (Units.mk0 _ hw) ^ Module.finrank ↥(IntermediateField.adjoin L {z}) E := by
    ext
    simp [hnorm]
  rw [hunit, of_pow]
  by_cases hps : p ∣ Module.finrank ↥(IntermediateField.adjoin L {z}) E
  · obtain ⟨k, hk⟩ := hps
    rw [hk, mul_nsmul, p_nsmul_eq_zero, smul_zero, mul_zero]
  · suffices hsuff : y * of p (Units.mk0 _ hw) = 0 by
      rw [mul_smul_comm, hsuff, smul_zero]
    have : CharZero ↥(IntermediateField.adjoin L {z}) := charZero_of_injective_algebraMap (algebraMap L ↥(IntermediateField.adjoin L {z})).injective
    obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ↥(IntermediateField.adjoin L {z}) E
    have hθint : IsIntegral ↥(IntermediateField.adjoin L {z}) θ := IsIntegral.of_finite _ θ
    have : Fact (Irreducible (minpoly ↥(IntermediateField.adjoin L {z}) θ)) := ⟨minpoly.irreducible hθint⟩
    have hyE : mapRingHom p (algebraMap ↥(IntermediateField.adjoin L {z}) E) (mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L {z})) y) = 0 := by
      rw [mapRingHom_comp_apply, ← IsScalarTower.algebraMap_eq, hy]
    have h1 := nk_transport ((IntermediateField.adjoinRootEquivAdjoin ↥(IntermediateField.adjoin L {z}) hθint).trans
      ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)) _ hyE
    have hdeg : (minpoly ↥(IntermediateField.adjoin L {z}) θ).natDegree = Module.finrank ↥(IntermediateField.adjoin L {z}) E := by
      rw [← IntermediateField.adjoin.finrank hθint, hθ, IntermediateField.finrank_top']
    have hyM : mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L {z})) y = 0 :=
      INJ ↥(IntermediateField.adjoin L {z}) (minpoly ↥(IntermediateField.adjoin L {z}) θ) (minpoly.monic hθint) _ h1 (by rw [hdeg]; exact hps)
    have : Fact (Irreducible (minpoly L z)) := ⟨minpoly.irreducible hzint⟩
    have h2 := nk_transport (IntermediateField.adjoinRootEquivAdjoin L hzint) y hyM
    have hwc : Algebra.norm L (IntermediateField.AdjoinSimple.gen L z) =
        (-1) ^ (IntermediateField.adjoin.powerBasis hzint).dim * (minpoly L z).coeff 0 := by
      have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
        (IntermediateField.adjoin.powerBasis hzint)
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen] at h
      exact h
    have hc0 : (minpoly L z).coeff 0 ≠ 0 := by
      intro h
      apply hw
      rw [hwc, h, mul_zero]
    have h3 := PF0 L (minpoly L z) (minpoly.monic hzint) y h2 hc0
    have hu : Units.mk0 _ hw =
        (-1 : Lˣ) ^ (IntermediateField.adjoin.powerBasis hzint).dim * Units.mk0 _ hc0 := by
      ext
      simp [hwc]
    rw [hu, nk_of_neg_one_pow_mul hp hp2, h3]

end ZMLNormKills

section ZMLTsenPart

/-!
Tsen's theorem in the form needed for the Milnor K-theory vanishing: if `k` is algebraically
closed of characteristic zero, `a₀ ∈ L` is transcendental over `k` and `T` is a finite set of
elements algebraic over `k(a₀)`, then `a₀` is a norm from `L(T)`.

The Tsen-Lang box count (`lang_hom`, `exists_side`, `tsen_lang`) and Lang's norm-form step
(`cmap`, `entry`, `c1_fintype`, `lang_step`) are copied, with the complex numbers replaced by an
algebraically closed field and the rational function field by an abstract field of fractions,
from the merged proof of
`SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt.R1.H1.R1.H1`
(credit to its author). The norm form `exists_normPoly` generalizes `MatzriN.exists_normPoly`
of the reduction `...zero_mem_of_lt.R1.H1.R1`.
-/


namespace Tsen

open MvPolynomial

/-- A field is `C_1`: every form of degree `d ≥ 1` in more than `d` variables has a nontrivial
zero. -/
def IsC1 (F : Type*) [Field F] : Prop :=
  ∀ (d N : ℕ) (Φ : MvPolynomial (Fin N) F), 0 < d → Φ.IsHomogeneous d → d < N →
    ∃ v : Fin N → F, v ≠ 0 ∧ MvPolynomial.eval v Φ = 0

/-- Exponent vector of the monomial `∏ x_i ^ e_i`. -/
noncomputable def expo {m : ℕ} (e : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp] lemma expo_apply {m : ℕ} (e : Fin m → ℕ) (i : Fin m) : expo e i = e i := by
  simp [expo]

lemma expo_injective {m : ℕ} : Function.Injective (expo (m := m)) := by
  intro e e' h; funext i; simpa using congrArg (fun f ↦ f i) h

lemma degreeOf_map_le'' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m : ℕ}
    (n : Fin m) (p : MvPolynomial (Fin m) R) : degreeOf n (map f p) ≤ degreeOf n p := by
  rw [degreeOf_le_iff]
  intro d hd
  exact monomial_le_degreeOf n (support_map_subset f p hd)

/-- Lang's count over `k[x_1, ..., x_m]` for a form of degree `d` given by the coefficients
`p s` on the monomials `s ∈ T`, for a box of side `S`. -/
theorem lang_hom {k : Type*} [Field k] [IsAlgClosed k] {m N : ℕ} (d r S : ℕ) (hd : 0 < d)
    (hS : 0 < S)
    (T : Finset (Fin N →₀ ℕ)) (p : (Fin N →₀ ℕ) → MvPolynomial (Fin m) k)
    (hT : ∀ s ∈ T, ∑ i, s i = d) (hr : ∀ s ∈ T, ∀ n, degreeOf n (p s) ≤ r)
    (hcnt : (r + d * S) ^ m < N * S ^ m) :
    ∃ W : Fin N → MvPolynomial (Fin m) k, W ≠ 0 ∧ ∑ s ∈ T, p s * ∏ i, W i ^ s i = 0 := by
  classical
  set E := r + d * S with hE
  let U := Fin N × (Fin m → Fin S)
  let V : Fin N → MvPolynomial (Fin m) (MvPolynomial U k) := fun j ↦
    ∑ e : Fin m → Fin S, monomial (expo fun i ↦ (e i : ℕ)) (X (j, e))
  let Q : MvPolynomial (Fin m) (MvPolynomial U k) := ∑ s ∈ T, map C (p s) * ∏ i, V i ^ s i
  let eqs : Finset (MvPolynomial U k) :=
    (Finset.univ : Finset (Fin m → Fin E)).image fun e ↦ coeff (expo fun i ↦ (e i : ℕ)) Q
  have hV : ∀ j n, degreeOf n (V j) ≤ S - 1 := by
    intro j n
    rw [degreeOf_le_iff]
    intro c hc
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hc)
    have := support_monomial_subset he
    rw [Finset.mem_singleton] at this
    subst this
    have := (e n).isLt
    simp only [expo_apply]
    omega
  have hQ : ∀ n, degreeOf n Q ≤ r + d * (S - 1) := by
    intro n
    refine (degreeOf_sum_le n _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    refine (degreeOf_mul_le n _ _).trans
      (add_le_add ((degreeOf_map_le'' C n _).trans (hr s hs n)) ?_)
    refine (degreeOf_prod_le n _ _).trans ?_
    calc ∑ i, degreeOf n (V i ^ s i) ≤ ∑ i, s i * (S - 1) :=
          Finset.sum_le_sum fun i _ ↦
            (degreeOf_pow_le n _ _).trans (Nat.mul_le_mul_left _ (hV i n))
      _ = d * (S - 1) := by rw [← Finset.sum_mul, hT s hs]
  have hcoeff : ∀ c : Fin m →₀ ℕ, (∃ n, E ≤ c n) → coeff c Q = 0 := by
    rintro c ⟨n, hn⟩
    by_contra hc
    have := (monomial_le_degreeOf n (mem_support_iff.mpr hc)).trans (hQ n)
    have h1 : d * (S - 1) = d * S - d := Nat.mul_sub_one d S
    have h2 : d ≤ d * S := Nat.le_mul_of_pos_right d hS
    omega
  have hmap0 : map (constantCoeff : MvPolynomial U k →+* k) Q = 0 := by
    have hV0 : ∀ j, map (constantCoeff : MvPolynomial U k →+* k) (V j) = 0 := by
      intro j
      simp [V, map_sum, map_monomial]
    simp only [Q, map_sum, map_mul, map_prod, map_pow, hV0]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs0 : s ≠ 0 := by
      rintro rfl
      have := hT 0 hs
      simp at this
      omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  have hcard : eqs.card < Fintype.card U := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, U]
    simpa using hcnt
  have h0 : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, hmap0, coeff_zero]
  obtain ⟨t, ht0, ht⟩ := OMA.ZL.Artin2.exists_common_zero' (k := k) eqs hcard h0
  let W : Fin N → MvPolynomial (Fin m) k := fun j ↦ map (eval t) (V j)
  have hmapQ : map (eval t) Q = ∑ s ∈ T, p s * ∏ i, W i ^ s i := by
    have hc : (eval t).comp (C : k →+* MvPolynomial U k) = RingHom.id k := by
      ext; simp
    simp only [Q, W, map_sum, map_mul, map_prod, map_pow, map_map, hc, map_id]
  have hQ0 : map (eval t) Q = 0 := by
    ext c
    rw [coeff_map, coeff_zero]
    by_cases hc : ∀ n, c n < E
    · apply ht
      refine Finset.mem_image.mpr ⟨fun n ↦ ⟨c n, hc n⟩, Finset.mem_univ _, ?_⟩
      congr 1
      ext n
      simp
    · push Not at hc
      rw [hcoeff c hc, map_zero]
  refine ⟨W, ?_, hmapQ ▸ hQ0⟩
  obtain ⟨⟨j, e⟩, hu⟩ := Function.ne_iff.mp ht0
  intro hW
  apply hu
  have hWj : W j = 0 := congrFun hW j
  have key : coeff (expo fun i ↦ (e i : ℕ)) (W j) = t (j, e) := by
    simp only [W, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      rw [if_neg]
      intro h
      apply hne
      funext i
      have := congrArg (fun f ↦ f i) (expo_injective h)
      exact Fin.ext (by simpa using this)
    · simp
  rw [← key, hWj, coeff_zero]
  rfl

/-- A box side that makes Lang's count work when there are more than `d ^ m` variables. -/
theorem exists_side (m d r N : ℕ) (hN : d ^ m < N) :
    ∃ S, 0 < S ∧ (r + d * S) ^ m < N * S ^ m := by
  have hlim : Filter.Tendsto (fun S : ℕ ↦ ((r : ℝ) / S + d) ^ m) Filter.atTop
      (nhds ((0 + (d : ℝ)) ^ m)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).add_const (d : ℝ)).pow m
  have hlt : ((0 : ℝ) + d) ^ m < N := by
    rw [zero_add]; exact_mod_cast hN
  obtain ⟨S, hS1, hS⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hlt))).exists
  refine ⟨S, hS1, ?_⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
  have h1 : ((r + d * S : ℕ) : ℝ) ^ m < N * (S : ℝ) ^ m := by
    have : ((r : ℝ) / S + d) ^ m * (S : ℝ) ^ m = ((r + d * S : ℕ) : ℝ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast
      rw [add_mul, div_mul_cancel₀ _ hSpos.ne']
    rw [← this]
    exact mul_lt_mul_of_pos_right hS (pow_pos hSpos m)
  exact_mod_cast h1

/-- Tsen-Lang: a field of fractions of `k[x_1, ..., x_m]`, `k` algebraically closed, is `C_m`. -/
theorem tsen_lang {k F : Type*} [Field k] [IsAlgClosed k] [Field F] {m : ℕ}
    (φ : MvPolynomial (Fin m) k →+* F) (hinj : Function.Injective φ)
    (hfrac : ∀ x : F, ∃ f g : MvPolynomial (Fin m) k, g ≠ 0 ∧ x * φ g = φ f)
    (d N : ℕ) (Φ : MvPolynomial (Fin N) F) (hd : 0 < d) (hΦ : Φ.IsHomogeneous d)
    (hN : d ^ m < N) : ∃ v : Fin N → F, v ≠ 0 ∧ MvPolynomial.eval v Φ = 0 := by
  classical
  choose f g hg hfg using hfrac
  set b : MvPolynomial (Fin m) k := ∏ s ∈ Φ.support, g (coeff s Φ) with hbdef
  have hb0 : φ b ≠ 0 := by
    rw [Ne, map_eq_zero_iff φ hinj, hbdef, Finset.prod_eq_zero_iff]
    rintro ⟨s, -, hs⟩
    exact hg _ hs
  let p : (Fin N →₀ ℕ) → MvPolynomial (Fin m) k := fun s ↦
    if s ∈ Φ.support then f (coeff s Φ) * ∏ t ∈ Φ.support.erase s, g (coeff t Φ) else 0
  have hp : ∀ s, φ (p s) = φ b * coeff s Φ := by
    intro s
    by_cases hs : s ∈ Φ.support
    · simp only [p, if_pos hs]
      rw [hbdef, ← Finset.mul_prod_erase _ _ hs, map_mul, map_mul, ← hfg]
      ring
    · simp only [p, if_neg hs]
      rw [notMem_support_iff.mp hs]
      simp
  set r := ∑ s ∈ Φ.support, ∑ n, degreeOf n (p s)
  have hr : ∀ s ∈ Φ.support, ∀ n, degreeOf n (p s) ≤ r := by
    intro s hs n
    exact (Finset.single_le_sum (f := fun n ↦ degreeOf n (p s)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ n)).trans (Finset.single_le_sum (f := fun s ↦ ∑ n, degreeOf n (p s))
        (fun _ _ ↦ Nat.zero_le _) hs)
  have hT : ∀ s ∈ Φ.support, ∑ i, s i = d := by
    intro s hs
    rw [hΦ.degree_eq_sum_deg_support hs]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simpa using hi
  obtain ⟨S, hS, hcnt⟩ := exists_side m d r N hN
  obtain ⟨W, hW0, hW⟩ := lang_hom d r S hd hS Φ.support p hT hr hcnt
  refine ⟨fun j ↦ φ (W j), ?_, ?_⟩
  · intro h
    apply hW0
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this ⊢
    exact (map_eq_zero_iff φ hinj).mp this
  · have := congrArg φ hW
    simp only [map_sum, map_mul, map_prod, map_pow, map_zero, hp,
      mul_assoc, ← Finset.mul_sum] at this
    rw [eval_eq']
    exact (mul_eq_zero.mp this).resolve_left hb0

section Lang

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Apply an `F`-linear functional `E → F` to every coefficient of a polynomial over `E`. -/
noncomputable def cmap {σ : Type*} (ℓ : E →ₗ[F] F) (P : MvPolynomial σ E) : MvPolynomial σ F :=
  ∑ m ∈ P.support, monomial m (ℓ (coeff m P))

theorem coeff_cmap {σ : Type*} (ℓ : E →ₗ[F] F) (P : MvPolynomial σ E) (m : σ →₀ ℕ) :
    coeff m (cmap ℓ P) = ℓ (coeff m P) := by
  classical
  simp only [cmap, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem cmap_isHomogeneous {σ : Type*} (ℓ : E →ₗ[F] F) {P : MvPolynomial σ E} {n : ℕ}
    (hP : P.IsHomogeneous n) : (cmap ℓ P).IsHomogeneous n := by
  intro m hm
  rw [coeff_cmap] at hm
  exact hP fun h ↦ hm (by rw [h, map_zero])

theorem eval_cmap {σ : Type*} (ℓ : E →ₗ[F] F) (P : MvPolynomial σ E) (x : σ → F) :
    eval x (cmap ℓ P) = ℓ (eval (fun i ↦ algebraMap F E (x i)) P) := by
  conv_rhs => rw [P.as_sum]
  simp only [cmap, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h : (m.prod fun n e ↦ (algebraMap F E (x n)) ^ e) =
      algebraMap F E (m.prod fun n e ↦ x n ^ e) := by
    rw [map_finsuppProd]
    simp only [map_pow]
  rw [h, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entry `(i, k)` of the matrix of left multiplication, as a linear functional. -/
noncomputable def entry (b : Module.Basis ι F E) (i k : ι) : E →ₗ[F] F :=
  b.coord i ∘ₗ LinearMap.mulRight F (b k)

theorem entry_apply (b : Module.Basis ι F E) (i k : ι) (e : E) :
    entry b i k e = Algebra.leftMulMatrix b e i k := by
  simp [entry, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

/-- `C_1` for `F`, transported to any finite type of variables. -/
theorem c1_fintype (hF : IsC1 F)
    {σ : Type*} [Fintype σ] (d : ℕ) (Ψ : MvPolynomial σ F) (hd : 0 < d)
    (hΨ : Ψ.IsHomogeneous d) (hn : d < Fintype.card σ) :
    ∃ x : σ → F, x ≠ 0 ∧ eval x Ψ = 0 := by
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := hF d _ (rename e Ψ) hd hΨ.rename_isHomogeneous hn
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · rwa [eval_rename] at hw

/-- Lang: a finite extension (with a basis) of a `C_1` field is `C_1`. -/
theorem lang_step (b : Module.Basis ι F E) (hF : IsC1 F) : IsC1 E := by
  intro d N Φ hd hΦ hN
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  have : Nonempty ι := b.index_nonempty
  let V : Fin N → MvPolynomial (ι × Fin N) E := fun j ↦ ∑ i, C (b i) * X (i, j)
  let Ψ : MvPolynomial (ι × Fin N) E := bind₁ V Φ
  have hV : ∀ j, (V j).IsHomogeneous 1 := by
    intro j
    apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_C _ (b i)).mul (isHomogeneous_X E (i, j))
  have hΨ : Ψ.IsHomogeneous d := by
    have := hΦ.eval₂ (C : E →+* MvPolynomial (ι × Fin N) E) V (fun r ↦ isHomogeneous_C _ r) hV
    rw [one_mul] at this
    exact this
  let M : Matrix ι ι (MvPolynomial (ι × Fin N) F) := Matrix.of fun i k ↦ cmap (entry b i k) Ψ
  have hM : M.det.IsHomogeneous (Fintype.card ι * d) := by
    rw [Matrix.det_apply']
    apply IsHomogeneous.sum
    intro τ _
    have h0 : IsHomogeneous
        ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial (ι × Fin N) F)) 0 := by
      rw [← map_intCast (C : F →+* MvPolynomial (ι × Fin N) F)]
      exact isHomogeneous_C _ _
    have h1 := IsHomogeneous.prod (s := Finset.univ)
      (φ := fun i : ι ↦ M (τ i) i) (n := fun _ ↦ d) (fun i _ ↦ cmap_isHomogeneous _ hΨ)
    simpa using h0.mul h1
  let v : (ι × Fin N → F) → Fin N → E := fun x j ↦ ∑ i, x (i, j) • b i
  have hev : ∀ x : ι × Fin N → F, eval x M.det = Algebra.norm F (eval (v x) Φ) := by
    intro x
    have hw : eval (fun u ↦ algebraMap F E (x u)) Ψ = eval (v x) Φ := by
      have h1 : eval (fun u ↦ algebraMap F E (x u)) Ψ =
          eval (fun j ↦ eval (fun u ↦ algebraMap F E (x u)) (V j)) Φ :=
        eval₂Hom_bind₁ (RingHom.id E) _ V Φ
      rw [h1]
      refine congrArg (fun g ↦ eval g Φ) (funext fun j ↦ ?_)
      simp only [V, v, map_sum, map_mul, eval_C, eval_X, Algebra.smul_def, mul_comm]
    rw [RingHom.map_det, Algebra.norm_eq_matrix_det b, ← hw]
    congr 1
    ext i k
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_cmap,
      entry_apply]
  obtain ⟨x, hx0, hx⟩ := c1_fintype hF (Fintype.card ι * d) M.det
    (Nat.mul_pos Fintype.card_pos hd) hM (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_lt_mul_of_pos_left hN Fintype.card_pos)
  rw [hev, Algebra.norm_eq_zero_iff] at hx
  refine ⟨v x, ?_, hx⟩
  intro hv
  apply hx0
  funext ⟨i, j⟩
  have hli := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ x (i, j))
    (congrFun hv j) i
  simpa using hli

end Lang

/-- `k(a₀)` is `C_1` when `k` is algebraically closed and `a₀` is transcendental over `k`. -/
theorem isC1_adjoin {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (a₀ : L)
    (ha : Transcendental k a₀) : IsC1 ↥(IntermediateField.adjoin k {a₀}) := by
  classical
  let g₀ : ↥(IntermediateField.adjoin k {a₀}) :=
    ⟨a₀, IntermediateField.mem_adjoin_simple_self k a₀⟩
  let φ : MvPolynomial (Fin 1) k →ₐ[k] ↥(IntermediateField.adjoin k {a₀}) :=
    MvPolynomial.aeval (fun _ ↦ g₀)
  have hval : ∀ q : MvPolynomial (Fin 1) k,
      ((φ q : ↥(IntermediateField.adjoin k {a₀})) : L) =
        MvPolynomial.aeval (fun _ : Fin 1 ↦ a₀) q := by
    intro q
    have h : ((IntermediateField.adjoin k {a₀}).val.comp φ) =
        MvPolynomial.aeval (fun _ : Fin 1 ↦ a₀) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ, g₀]
    exact DFunLike.congr_fun h q
  have hpoly : ∀ r : Polynomial k, MvPolynomial.aeval (fun _ : Fin 1 ↦ a₀)
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) r) =
        Polynomial.aeval a₀ r := by
    intro r
    rw [← Polynomial.aeval_algHom_apply]
    simp
  have hai : AlgebraicIndependent k (fun _ : Fin 1 ↦ a₀) :=
    (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 ↦ a₀)).mpr ha
  intro d N Φ hd hΦ hN
  refine tsen_lang (φ : MvPolynomial (Fin 1) k →+* ↥(IntermediateField.adjoin k {a₀})) ?_ ?_
    d N Φ hd hΦ (by simpa using hN)
  · intro p q hpq
    apply hai
    have h2 : φ p = φ q := hpq
    rw [← hval, ← hval, h2]
  · intro x
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k x.1).mp x.2
    by_cases hs : Polynomial.aeval a₀ s = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      have hx0 : x = 0 := Subtype.ext (by rw [hrs, hs, div_zero]; rfl)
      simp [hx0]
    · refine ⟨Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) r,
        Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) s, ?_, ?_⟩
      · intro h0
        apply hs
        rw [← hpoly, h0, map_zero]
      · apply Subtype.ext
        change (x : L) * ((φ _ : ↥(IntermediateField.adjoin k {a₀})) : L) =
          ((φ _ : ↥(IntermediateField.adjoin k {a₀})) : L)
        rw [hval, hval, hpoly, hpoly, hrs, div_mul_cancel₀ _ hs]

/-- Norms are compatible with a base change that matches two bases. -/
theorem norm_map_of_bases {F L R K ι ι' : Type*} [Field F] [Field L] [Algebra F L]
    [CommRing R] [Algebra F R] [CommRing K] [Algebra L K]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (b₁ : Module.Basis ι F R) (b : Module.Basis ι' L K) (e : ι ≃ ι') (ψ : R →+* K)
    (hψ : ∀ c, ψ (algebraMap F R c) = algebraMap L K (algebraMap F L c))
    (hb : ∀ i, ψ (b₁ i) = b (e i)) (x : R) :
    Algebra.norm L (ψ x) = algebraMap F L (Algebra.norm F x) := by
  rw [Algebra.norm_eq_matrix_det b₁, Algebra.norm_eq_matrix_det (b.reindex e.symm),
    RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  have key : ψ x * (b.reindex e.symm) j =
      ∑ i, algebraMap F L (b₁.repr (x * b₁ j) i) • (b.reindex e.symm) i := by
    have h1 : (b.reindex e.symm) j = ψ (b₁ j) := by simp [hb]
    rw [h1, ← map_mul]
    conv_lhs => rw [← b₁.sum_repr (x * b₁ j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hψ, Algebra.smul_def]
    simp [hb]
  rw [key, Module.Basis.repr_sum_self]

/-- The norm form of `F[θ]/(g)`, `g` monic, in the power coordinates is a homogeneous polynomial
of degree `deg g`. -/
theorem exists_normPoly {F : Type*} [Field F] (g : Polynomial F) (hg : g.Monic) :
    ∃ Φ : MvPolynomial (Fin g.natDegree) F, Φ.IsHomogeneous g.natDegree ∧
      ∀ c : Fin g.natDegree → F, MvPolynomial.eval c Φ = Algebra.norm F
        (∑ l : Fin g.natDegree, c l • (AdjoinRoot.root g) ^ (l : ℕ)) := by
  classical
  set B := AdjoinRoot.powerBasis' hg with hB
  have hdim : B.dim = g.natDegree := by
    rw [hB, AdjoinRoot.powerBasis'_dim]
  set M : Matrix (Fin B.dim) (Fin B.dim) (MvPolynomial (Fin g.natDegree) F) :=
    Matrix.of fun i j ↦
      ∑ l : Fin g.natDegree, MvPolynomial.X l * MvPolynomial.C (Algebra.leftMulMatrix B.basis
        ((AdjoinRoot.root g) ^ (l : ℕ)) i j) with hM
  refine ⟨M.det, ?_, ?_⟩
  · have key : M.det.IsHomogeneous B.dim := by
      rw [Matrix.det_apply']
      apply MvPolynomial.IsHomogeneous.sum
      intro σ _
      have h0 : MvPolynomial.IsHomogeneous
          ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin g.natDegree) F)) 0 := by
        rw [← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin g.natDegree) F)]
        exact MvPolynomial.isHomogeneous_C _ _
      have h1 := MvPolynomial.IsHomogeneous.prod (s := Finset.univ)
        (φ := fun i : Fin B.dim ↦ M (σ i) i) (n := fun _ ↦ 1) (by
        intro i _
        simp only [hM, Matrix.of_apply]
        apply MvPolynomial.IsHomogeneous.sum
        intro l _
        simpa using (MvPolynomial.isHomogeneous_X F l).mul (MvPolynomial.isHomogeneous_C _ _))
      simpa using h0.mul h1
    convert key using 1
    exact hdim.symm
  · intro c
    rw [RingHom.map_det, Algebra.norm_eq_matrix_det B.basis]
    congr 1
    ext i j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]

/-- Over a `C_1` field `E`, every element of `E` is a norm from `L(θ)` over `L`, for any field
`L` containing `E` and any `θ` algebraic over `E`. -/
theorem norm_simple {E L Ω : Type*} [Field E] [Field L] [Algebra E L] [Field Ω] [Algebra L Ω]
    [Algebra E Ω] [IsScalarTower E L Ω] (hE : IsC1 E) (θ : Ω) (hθ : IsIntegral E θ) (a : E) :
    ∃ z : ↥(IntermediateField.adjoin L {θ}), Algebra.norm L z = algebraMap E L a := by
  classical
  have hθL : IsIntegral L θ := hθ.tower_top
  have hdvd : minpoly L θ ∣ (minpoly E θ).map (algebraMap E L) :=
    minpoly.dvd_map_of_isScalarTower E L θ
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map L (minpoly.monic hθ)
    (minpoly.monic hθL) hdvd
  have hcoeff : ∀ n, IsIntegral E ((minpoly L θ).coeff n) := by
    intro n
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hlift n
    rw [← hy]
    exact y.2
  -- the field generated by the coefficients of the minimal polynomial
  let E₁ : IntermediateField E L := IntermediateField.adjoin E ((minpoly L θ).coeffs : Set L)
  have : FiniteDimensional E E₁ := IntermediateField.finiteDimensional_adjoin (fun x hx ↦ by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
    exact hcoeff n)
  have hC1 : IsC1 E₁ := lang_step (Module.finBasis E E₁) hE
  have hl1 : minpoly L θ ∈ Polynomial.lifts (algebraMap E₁ L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases h0 : (minpoly L θ).coeff n = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact ⟨⟨(minpoly L θ).coeff n, IntermediateField.subset_adjoin E _
        (Polynomial.coeff_mem_coeffs h0)⟩, rfl⟩
  obtain ⟨π₁, hmap, hdeg, hmon⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hl1 (minpoly.monic hθL)
  have hdpos : 0 < π₁.natDegree := by
    rw [hdeg]
    exact minpoly.natDegree_pos hθL
  let f : E₁ →+* ↥(IntermediateField.adjoin L {θ}) :=
    (algebraMap L ↥(IntermediateField.adjoin L {θ})).comp (algebraMap E₁ L)
  have hroot : π₁.eval₂ f (IntermediateField.AdjoinSimple.gen L θ) = 0 := by
    rw [← Polynomial.eval₂_map, hmap]
    exact IntermediateField.aeval_gen_minpoly L θ
  let ψ : AdjoinRoot π₁ →+* ↥(IntermediateField.adjoin L {θ}) :=
    AdjoinRoot.lift f (IntermediateField.AdjoinSimple.gen L θ) hroot
  let B₁ := AdjoinRoot.powerBasis' hmon
  let B := IntermediateField.adjoin.powerBasis hθL
  have hBdim : B.dim = π₁.natDegree := by
    rw [hdeg]
    rfl
  have hB₁dim : B₁.dim = π₁.natDegree := rfl
  have hψroot : ψ (AdjoinRoot.root π₁) = IntermediateField.AdjoinSimple.gen L θ :=
    AdjoinRoot.lift_root hroot
  have hψalg : ∀ c : E₁, ψ (algebraMap E₁ (AdjoinRoot π₁) c) =
      algebraMap L ↥(IntermediateField.adjoin L {θ}) (algebraMap E₁ L c) := by
    intro c
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
    rfl
  have hnorm : ∀ x : AdjoinRoot π₁,
      Algebra.norm L (ψ x) = algebraMap E₁ L (Algebra.norm E₁ x) :=
    norm_map_of_bases B₁.basis B.basis (finCongr (hB₁dim.trans hBdim.symm)) ψ hψalg (by
      intro i
      rw [PowerBasis.coe_basis, PowerBasis.coe_basis, map_pow]
      simp only [B₁, B, AdjoinRoot.powerBasis'_gen, IntermediateField.adjoin.powerBasis_gen,
        hψroot, finCongr_apply, Fin.val_cast])
  obtain ⟨Φ, hΦh, hΦe⟩ := exists_normPoly π₁ hmon
  let Φ' : MvPolynomial (Fin (π₁.natDegree + 1)) E₁ :=
    MvPolynomial.rename Fin.castSucc Φ -
      MvPolynomial.C (algebraMap E E₁ a) * MvPolynomial.X (Fin.last π₁.natDegree) ^ π₁.natDegree
  have hΦ' : Φ'.IsHomogeneous π₁.natDegree :=
    (hΦh.rename_isHomogeneous).sub (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _)
  obtain ⟨v, hv0, hv⟩ := hC1 π₁.natDegree (π₁.natDegree + 1) Φ' hdpos hΦ' (Nat.lt_succ_self _)
  have hx : Algebra.norm E₁ (∑ l : Fin π₁.natDegree,
      v (Fin.castSucc l) • AdjoinRoot.root π₁ ^ (l : ℕ)) =
        algebraMap E E₁ a * v (Fin.last π₁.natDegree) ^ π₁.natDegree := by
    have h1 := hv
    simp only [Φ', map_sub, MvPolynomial.eval_rename, map_mul, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_X] at h1
    rw [← hΦe]
    exact sub_eq_zero.mp h1
  have hψx : ψ (∑ l : Fin π₁.natDegree, v (Fin.castSucc l) • AdjoinRoot.root π₁ ^ (l : ℕ)) =
      ∑ l : Fin π₁.natDegree, algebraMap E₁ L (v (Fin.castSucc l)) •
        (IntermediateField.AdjoinSimple.gen L θ) ^ (l : ℕ) := by
    simp only [map_sum, Algebra.smul_def, map_mul, map_pow, hψalg, hψroot]
  have := Module.Free.of_basis B.basis
  have := Module.Finite.of_basis B.basis
  have hw : v (Fin.last π₁.natDegree) ≠ 0 := by
    intro hw0
    have h1 : Algebra.norm L (ψ (∑ l : Fin π₁.natDegree,
        v (Fin.castSucc l) • AdjoinRoot.root π₁ ^ (l : ℕ))) = 0 := by
      rw [hnorm, hx, hw0, zero_pow hdpos.ne', mul_zero, map_zero]
    have h2 := Algebra.norm_eq_zero_iff.mp h1
    apply hv0
    have hli := Fintype.linearIndependent_iff.mp B.basis.linearIndependent
    have hc : ∀ l : Fin π₁.natDegree, v (Fin.castSucc l) = 0 := by
      intro l
      have h3 := hli (fun i ↦ algebraMap E₁ L (v (Fin.castSucc (Fin.cast hBdim i)))) (by
        rw [← h2, hψx]
        refine Fintype.sum_equiv (finCongr hBdim) _ _ fun i ↦ ?_
        rw [PowerBasis.coe_basis]
        simp only [B, IntermediateField.adjoin.powerBasis_gen, finCongr_apply, Fin.val_cast])
        (Fin.cast hBdim.symm l)
      simpa using h3
    funext i
    refine Fin.lastCases ?_ (fun l ↦ hc l) i
    exact hw0
  have hw' : algebraMap E₁ L (v (Fin.last π₁.natDegree)) ≠ 0 := (map_ne_zero _).mpr hw
  have hw'' : algebraMap L ↥(IntermediateField.adjoin L {θ})
      (algebraMap E₁ L (v (Fin.last π₁.natDegree))) ≠ 0 := (map_ne_zero _).mpr hw'
  refine ⟨ψ (∑ l : Fin π₁.natDegree, v (Fin.castSucc l) • AdjoinRoot.root π₁ ^ (l : ℕ)) *
    (algebraMap L ↥(IntermediateField.adjoin L {θ})
      (algebraMap E₁ L (v (Fin.last π₁.natDegree))))⁻¹, ?_⟩
  have h4 := congrArg (Algebra.norm L) (inv_mul_cancel_right₀ hw''
    (ψ (∑ l : Fin π₁.natDegree, v (Fin.castSucc l) • AdjoinRoot.root π₁ ^ (l : ℕ))))
  rw [map_mul, hnorm, hx, Algebra.norm_algebraMap_of_basis B.basis, Fintype.card_fin, hBdim,
    map_mul (algebraMap ↥E₁ L), map_pow (algebraMap ↥E₁ L)] at h4
  have h5 := mul_right_cancel₀ (pow_ne_zero _ hw') h4
  rw [h5]
  rfl

end Tsen

theorem tsen_norm {k L Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L]
    [Field Ω] [Algebra L Ω]
    (a₀ : L) (ha : Transcendental k a₀) (T : Finset Ω)
    (hT : ∀ x ∈ T, IsAlgebraic ↥(IntermediateField.adjoin k {a₀}) x) :
    ∃ z : ↥(IntermediateField.adjoin L (T : Set Ω)), Algebra.norm L z = a₀ := by
  classical
  have hC1 := Tsen.isC1_adjoin a₀ ha
  have : CharZero ↥(IntermediateField.adjoin k {a₀}) :=
    charZero_of_injective_algebraMap (algebraMap k ↥(IntermediateField.adjoin k {a₀})).injective
  have : FiniteDimensional ↥(IntermediateField.adjoin k {a₀})
      ↥(IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀}) (T : Set Ω)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx ↦ (hT x hx).isIntegral)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ↥(IntermediateField.adjoin k {a₀})
    ↥(IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀}) (T : Set Ω))
  have hθ : IsIntegral ↥(IntermediateField.adjoin k {a₀}) (α : Ω) :=
    (Algebra.IsIntegral.isIntegral α).map
      (IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀}) (T : Set Ω)).val
  have h : IntermediateField.adjoin L (T : Set Ω) = IntermediateField.adjoin L {(α : Ω)} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hxM : x ∈ IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀}) (T : Set Ω) :=
        IntermediateField.subset_adjoin _ _ hx
      have hle : IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀}) {α} ≤
          ((IntermediateField.adjoin L {(α : Ω)}).restrictScalars
            ↥(IntermediateField.adjoin k {a₀})).comap
            (IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀}) (T : Set Ω)).val := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.mem_adjoin_simple_self L (α : Ω)
      have hmem : (⟨x, hxM⟩ : ↥(IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀})
          (T : Set Ω))) ∈ IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀}) {α} := by
        rw [hα]
        trivial
      exact hle hmem
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      have hle : IntermediateField.adjoin ↥(IntermediateField.adjoin k {a₀}) (T : Set Ω) ≤
          (IntermediateField.adjoin L (T : Set Ω)).restrictScalars
            ↥(IntermediateField.adjoin k {a₀}) := by
        rw [IntermediateField.adjoin_le_iff]
        exact IntermediateField.subset_adjoin L _
      exact hle α.2
  rw [h]
  exact Tsen.norm_simple hC1 (α : Ω) hθ ⟨a₀, IntermediateField.mem_adjoin_simple_self k a₀⟩

end ZMLTsenPart

section ZMLMainPart

open MilnorK



section Main

/-- `(R[x₁, …, xₙ])[X] → (R[X])[x₁, …, xₙ]`. -/
noncomputable def swapHom (k : Type*) [CommRing k] (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) k) →+* MvPolynomial (Fin n) (Polynomial k) :=
  Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)

noncomputable def swapInv (k : Type*) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin n) (Polynomial k) →+* Polynomial (MvPolynomial (Fin n) k) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

theorem swapInv_comp_swapHom (k : Type*) [CommRing k] (n : ℕ) :
    (swapInv k n).comp (swapHom k n) = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro r; simp [swapHom, swapInv]
    · intro i; simp [swapHom, swapInv]
  · simp [swapHom, swapInv]

theorem swapHom_injective (k : Type*) [CommRing k] (n : ℕ) :
    Function.Injective (swapHom k n) :=
  Function.LeftInverse.injective (g := swapInv k n)
    (fun x => congrArg (fun h => h x) (swapInv_comp_swapHom k n))

/-- A polynomial relation among `a₀, t₁, …, tₙ` over `k`, with `a₀` transcendental, gives a
polynomial relation among `t₁, …, tₙ` over `k(a₀)`. -/
theorem exists_relation_over_adjoin {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    (a₀ : L) (ha : Transcendental k a₀) (t : Fin n → L) (P : MvPolynomial (Fin (n + 1)) k)
    (hP : P ≠ 0) (h : P.eval₂ (algebraMap k L) (Fin.cons a₀ t) = 0) :
    ∃ P' : MvPolynomial (Fin n) ↥(IntermediateField.adjoin k {a₀}),
      P' ≠ 0 ∧ P'.eval₂ (algebraMap ↥(IntermediateField.adjoin k {a₀}) L) t = 0 := by
  let a₀' : ↥(IntermediateField.adjoin k {a₀}) := ⟨a₀, IntermediateField.mem_adjoin_simple_self k a₀⟩
  have ha' : Transcendental k a₀' := by
    intro halg
    exact ha (halg.algHom (IntermediateField.val (IntermediateField.adjoin k {a₀})))
  have hinj : Function.Injective (Polynomial.aeval (R := k) a₀') :=
    transcendental_iff_injective.mp ha'
  let G : Polynomial (MvPolynomial (Fin n) k) →+*
      MvPolynomial (Fin n) ↥(IntermediateField.adjoin k {a₀}) :=
    (MvPolynomial.map (Polynomial.aeval (R := k) a₀').toRingHom).comp (swapHom k n)
  have hG : Function.Injective G :=
    (MvPolynomial.map_injective _ hinj).comp (swapHom_injective k n)
  refine ⟨G (MvPolynomial.finSuccEquiv k n P), ?_, ?_⟩
  · intro h0
    apply hP
    have := hG (h0.trans (map_zero G).symm)
    exact (MvPolynomial.finSuccEquiv k n).injective (this.trans (map_zero _).symm)
  · have hcomp : ((MvPolynomial.eval₂Hom (algebraMap ↥(IntermediateField.adjoin k {a₀}) L) t).comp
        G).comp (MvPolynomial.finSuccEquiv k n : MvPolynomial (Fin (n + 1)) k →+* _) =
        MvPolynomial.eval₂Hom (algebraMap k L) (Fin.cons a₀ t) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [G, swapHom, a₀', MvPolynomial.finSuccEquiv_apply, ← IsScalarTower.algebraMap_apply]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [G, swapHom, a₀', MvPolynomial.finSuccEquiv_X_zero]
        · simp [G, swapHom, a₀', MvPolynomial.finSuccEquiv_X_succ]
    have := congrArg (fun f => f P) hcomp
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom] at this
    rw [h] at this
    exact this

/-- The algebraic closure of `k(a₀)` inside the algebraic closure of `L`. -/
noncomputable abbrev ktil (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (a₀ : L) :
    IntermediateField ↥(IntermediateField.adjoin k {a₀}) (AlgebraicClosure L) :=
  algebraicClosure ↥(IntermediateField.adjoin k {a₀}) (AlgebraicClosure L)

/-- The compositum of `L` and the algebraic closure of `k(a₀)`. -/
noncomputable abbrev Mfld (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (a₀ : L) :
    IntermediateField L (AlgebraicClosure L) :=
  IntermediateField.adjoin L (ktil k a₀ : Set (AlgebraicClosure L))

/-- The inclusion of the algebraic closure of `k(a₀)` into the compositum. -/
noncomputable def ktilToM (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (a₀ : L) :
    ↥(ktil k a₀) →+* ↥(Mfld k a₀) where
  toFun x := ⟨(x : AlgebraicClosure L), IntermediateField.subset_adjoin L _ x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem main_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ)
    (ih : ∀ (k L : Type) [Field k] [Field L] [IsAlgClosed k] [CharZero k] (φ : k →+* L)
      (a : Fin n → Lˣ),
      (∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ P.eval₂ φ (fun i => (a i : L)) = 0) →
      symbol p a = 0)
    (k L : Type) [Field k] [Field L] [IsAlgClosed k] [CharZero k] [Algebra k L]
    (a : Fin (n + 1) → Lˣ)
    (h : ∃ P : MvPolynomial (Fin (n + 1)) k, P ≠ 0 ∧
      P.eval₂ (algebraMap k L) (fun i => (a i : L)) = 0) :
    symbol p a = 0 := by
  obtain ⟨P, hP, h⟩ := h
  rw [symbol_succ]
  by_cases halg : IsAlgebraic k (a 0 : L)
  · -- `a 0` is algebraic over `k`, hence a `p`-th power
    have hdeg : (minpoly k (a 0 : L)).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible halg.isIntegral)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k (a 0 : L) hdeg
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    have hb0 : algebraMap k L b ≠ 0 := by
      intro h0
      apply (a 0).ne_zero
      rw [← hc, ← hb, map_pow, h0, zero_pow hp.pos.ne']
    have hpow : a 0 = (Units.mk0 (algebraMap k L b) hb0) ^ p :=
      Units.ext (by simp [← hc, ← hb])
    rw [hpow, of_pow, p_nsmul_eq_zero, zero_mul]
  · have ha : Transcendental k (a 0 : L) := halg
    have hcons : (fun i => (a i : L)) = Fin.cons (a 0 : L) (fun i => (a i.succ : L)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hcons] at h
    obtain ⟨P', hP', h'⟩ := exists_relation_over_adjoin (a 0 : L) ha _ P hP h
    haveI : IsAlgClosed ↥(ktil k (a 0 : L)) :=
      IsAlgClosure.isAlgClosed ↥(IntermediateField.adjoin k {(a 0 : L)})
    haveI : CharZero ↥(ktil k (a 0 : L)) :=
      charZero_of_injective_ringHom
        ((algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) ↥(ktil k (a 0 : L))).comp
          (algebraMap k ↥(IntermediateField.adjoin k {(a 0 : L)}))).injective
    have hrel : ∃ P'' : MvPolynomial (Fin n) ↥(ktil k (a 0 : L)), P'' ≠ 0 ∧
        P''.eval₂ (ktilToM k (a 0 : L)) (fun i =>
          ((Units.map (algebraMap L ↥(Mfld k (a 0 : L))).toMonoidHom (a i.succ) :
            (↥(Mfld k (a 0 : L)))ˣ) : ↥(Mfld k (a 0 : L)))) = 0 := by
      refine ⟨MvPolynomial.map
        (algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) ↥(ktil k (a 0 : L))) P', ?_, ?_⟩
      · intro h0
        apply hP'
        exact MvPolynomial.map_injective _ (RingHom.injective _) (h0.trans (map_zero _).symm)
      · rw [MvPolynomial.eval₂_map]
        have hcomp : (ktilToM k (a 0 : L)).comp
            (algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) ↥(ktil k (a 0 : L))) =
            (algebraMap L ↥(Mfld k (a 0 : L))).comp
              (algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) L) := by
          ext e
          rfl
        rw [hcomp]
        have := MvPolynomial.eval₂_comp_left (algebraMap L ↥(Mfld k (a 0 : L)))
          (algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) L) (fun i => (a i.succ : L)) P'
        rw [h', map_zero] at this
        exact this.symm
    have hM := ih ↥(ktil k (a 0 : L)) ↥(Mfld k (a 0 : L)) (ktilToM k (a 0 : L)) _ hrel
    have hyM : mapRingHom p (algebraMap L ↥(Mfld k (a 0 : L)))
        (symbol p (fun i => a i.succ)) = 0 := by
      rw [mapRingHom_symbol]; exact hM
    obtain ⟨T, hTS, hyT⟩ := milnor_continuity p _ _ hyM
    have hTalg : ∀ x ∈ T, IsAlgebraic ↥(IntermediateField.adjoin k {(a 0 : L)}) x :=
      fun x hx => mem_algebraicClosure_iff.mp (hTS (Finset.mem_coe.mpr hx))
    obtain ⟨z, hz⟩ := tsen_norm (a 0 : L) ha T hTalg
    haveI : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
    haveI : FiniteDimensional L ↥(IntermediateField.adjoin L (T : Set (AlgebraicClosure L))) :=
      IntermediateField.finiteDimensional_adjoin
        (fun x hx => ((hTalg x (Finset.mem_coe.mp hx)).tower_top L).isIntegral)
    have hnz : Algebra.norm L z ≠ 0 := by rw [hz]; exact (a 0).ne_zero
    have hpar : mapRingHom p
        (algebraMap L ↥(IntermediateField.adjoin L (T : Set (AlgebraicClosure L))))
        (parity L p (symbol p (fun i => a i.succ))) = 0 := by
      rw [← parity_mapRingHom, hyT, map_zero]
    have key := norm_kills hp hp2
      (fun M _ μ _ hμ y hy h0 => pf_zero hp hp2 M μ hμ y hy h0)
      (fun M _ μ _ hμ y hy hd => inj_of_not_dvd hp hp2 M μ hμ y hy hd)
      (parity L p (symbol p (fun i => a i.succ))) hpar z hnz
    have hu : Units.mk0 _ hnz = a 0 := Units.ext hz
    rw [hu] at key
    rw [of_mul_comm hp hp2]
    exact key

/-- **Main theorem.** Over an algebraically closed field `k` of characteristic `0`, the symbol of
`n` units that satisfy a nonzero polynomial relation over `k` vanishes modulo an odd prime. -/
theorem main_vanish {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ (n : ℕ) (k L : Type) [Field k] [Field L] [IsAlgClosed k] [CharZero k] (φ : k →+* L)
      (a : Fin n → Lˣ),
      (∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ P.eval₂ φ (fun i => (a i : L)) = 0) →
      symbol p a = 0 := by
  intro n
  induction n with
  | zero =>
    intro k L _ _ _ _ φ a ⟨P, hP, h⟩
    exfalso
    have hPC : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := MvPolynomial.eq_C_of_isEmpty P
    rw [hPC, MvPolynomial.eval₂_C] at h
    apply hP
    rw [hPC, (map_eq_zero φ).mp h, map_zero]
  | succ n ih =>
    intro k L _ _ _ _ φ a hrel
    letI : Algebra k L := φ.toAlgebra
    exact main_step hp hp2 n ih k L a hrel

/-- Any `m + 1` elements of `ℂ(x₁, …, xₘ)` satisfy a nonzero polynomial relation over `ℂ`. -/
theorem exists_relation_mvRatFunc (m : ℕ) (s : Fin (m + 1) → MvRatFunc (Fin m) ℂ) :
    ∃ P : MvPolynomial (Fin (m + 1)) ℂ, P ≠ 0 ∧
      P.eval₂ (algebraMap ℂ (MvRatFunc (Fin m) ℂ)) s = 0 := by
  by_contra hcon
  have hAI : AlgebraicIndependent ℂ s := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    exact hcon ⟨P, hP0, by rw [← MvPolynomial.aeval_def]; exact hP⟩
  have h1 := hAI.lift_cardinalMk_le_trdeg
  haveI : Algebra.IsAlgebraic (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin m) ℂ))
  have h2 := trdeg_add_eq ℂ (MvPolynomial (Fin m) ℂ) (A := MvRatFunc (Fin m) ℂ)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin m) ℂ) (A := MvRatFunc (Fin m) ℂ), add_zero,
    MvPolynomial.trdeg_of_isDomain] at h2
  rw [← h2] at h1
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_le] at h1
  omega

end Main

end ZMLMainPart

end OMA.ZML


theorem symbolLengthOddPrimeProof : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_zero_mem_of_lt_R1_H2_R1.H2 := by
  intro m p _ hp hp2
  rw [MilnorK.zero_mem_symbolLengthBounds_iff, eq_bot_iff, MilnorK.grade, AddSubgroup.closure_le]
  rintro _ ⟨s, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_bot]
  exact OMA.ZML.main_vanish hp hp2 (m + 1) ℂ (MvRatFunc (Fin m) ℂ)
    (algebraMap ℂ (MvRatFunc (Fin m) ℂ)) s
    (OMA.ZML.exists_relation_mvRatFunc m (fun i => (s i : MvRatFunc (Fin m) ℂ)))


theorem OMA.solution : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_zero_mem_of_lt_R1.H2 :=
  OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_zero_mem_of_lt_R1_H2_R1.main
    symbolLengthEvenPrimeProof symbolLengthOddPrimeProof

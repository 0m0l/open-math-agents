import OMAStatements.S_mo_253803

/-!
# Two triangular recurrences for surface Hilbert scheme intersections

Source: https://mathoverflow.net/questions/253803
Credit: @Cameron-Lyons

The geometric passage to the finite intersection-number presentation is
explained with the statement. Our proof uses no geometric hypotheses on
the four series beyond their specified constant coefficients. In particular
the logarithmic-derivative computation works unchanged if one changes
the equivariant lifts. The last part proves polarization in all degrees,
over an arbitrary commutative ring, by canceling all non-surjective words.

For clarity, here is the resulting prescription in conventional notation.
Write f_j(t)=test(r,j,t) and d_j(k)=constants(f_j,k-1) for k ≥ 1.
Then d_j(k)=k f_j(k) - ∑_{i=1}^{k-1} d_j(i) f_j(k-i).
Put D(k)=∑_j a_j d_j(k) using the four signed coordinates in the statement.
Starting at b(0)=1, compute k b(k)=∑_{i=1}^k D(i)b(k-i).
The answer for (L_n+rE)^(2n) is (2n)! b(n), in particular at r=1.

One can even reuse the same four tables made at r=1 for all mixed products.
Indeed D(k) is linear in (x,y,z,w), since the basis change is linear on
geometric inputs. For an integer t, replacing L by tL and r by t multiplies
the k-th normalized intersection by t^(2k) when starting with r=1.
By the first recurrence this also multiplies D(k) by t^(2k). The four
test rows are linearly independent, so in D(k) at r=t the coefficients
of x,y,z,w scale by t^(2k-2), t^(2k-1), t^(2k), t^(2k) respectively
for every nonzero integer t. This also holds at zero by polynomiality
in r, evident from the localization formula and recurrence. This optional
reuse of tables is separate from the formal algorithm, which works
directly at every r. For example n=2 gives
  3x² - 12xr² - 4yr³ + (w-z)r⁴/2.
-/

open OMA.S_mo_253803 Finset PowerSeries
open scoped Classical

namespace HilbertNumbers
noncomputable section

theorem reconstruct (x y z w : ℤ) (hy : 2 ∣ y + 3*x) (hz : 12 ∣ z+w) :
    invariants (coords x y z w) = (x,y,z,w) := by
  simp [coords, invariants]
  omega

/-- A linear combination of m and 1 cannot vanish if its constant term
is strictly between zero and m in absolute value, or if only the leading
term is nonzero. -/
lemma large (m u v : ℤ) (hm : 0 < m) (ha : -m < v) (hb : v < m)
    (h : u ≠ 0 ∨ v ≠ 0) : u*m + v ≠ 0 := by
  rcases lt_trichotomy u 0 with hu|hu|hu
  · have h' : u ≤ -1 := by omega
    nlinarith
  · subst u
    simpa using h.resolve_left (by simp)
  · have h' : 1 ≤ u := by omega
    nlinarith

lemma euler (j : Axis) (n p : ℕ) (a l : ℤ)
    (ha : 0 ≤ a) (hb : a ≤ n) (hl : 0 ≤ l) (hc : l ≤ n) :
    ((a+1)*(frame j n p).1 - l*(frame j n p).2.1) *
      ((l+1)*(frame j n p).2.1 - a*(frame j n p).1) ≠ 0 := by
  let m : ℤ := n + 2
  have hm : 0 < m := by omega
  have short (u : ℤ) (hu : u = 1 ∨ u = -1) (v : ℤ)
      (hv : v = m ∨ v = -m) : ((a+1)*u - l*v)*((l+1)*v - a*u) ≠ 0 := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      apply mul_ne_zero
    · convert large m (-l) (a+1) hm (by omega) (by omega) (by omega) using 1
      ring
    · convert large m (l+1) (-a) hm (by omega) (by omega) (by omega) using 1
      ring
    · convert large m l (a+1) hm (by omega) (by omega) (by omega) using 1
      ring
    · convert large m (-(l+1)) (-a) hm (by omega) (by omega) (by omega) using 1
      ring
    · convert large m (-l) (-(a+1)) hm (by omega) (by omega) (by omega) using 1
      ring
    · convert large m (l+1) a hm (by omega) (by omega) (by omega) using 1
      ring
    · convert large m l (-(a+1)) hm (by omega) (by omega) (by omega) using 1
      ring
    · convert large m (-(l+1)) a hm (by omega) (by omega) (by omega) using 1
      ring
  by_cases hj : j.val < 2
  · by_cases h0 : p = 0
    · simpa [frame, hj, h0, m] using short 1 (.inl rfl) m (.inl rfl)
    by_cases h1 : p = 1
    · simp only [frame, if_pos hj, if_neg h0, if_pos h1]
      apply mul_ne_zero <;> nlinarith
    · simp only [frame, if_pos hj, if_neg h0, if_neg h1]
      apply mul_ne_zero
      · convert large m (l-a-1) (-l) hm (by omega) (by omega) (by omega) using 1
        dsimp [m]
        ring
      · convert large m (a-l-1) (l+1) hm (by omega) (by omega) (by omega) using 1
        dsimp [m]
        ring
  · simp only [frame, if_neg hj]
    apply short <;> split <;> simp [m]

lemma hooks (n : ℕ) (j : Axis) (p : ℕ) (A : Diagram n) (b : Box n)
    (h : A.card ≤ n) : hook j p A b ≠ 0 := by
  unfold hook
  apply euler
  · positivity
  · exact_mod_cast (card_filter_le _ _).trans h
  · positivity
  · exact_mod_cast (card_filter_le _ _).trans h

abbrev Series := PowerSeries ℚ

lemma coeffProd (f g : ℕ → ℚ) (n : ℕ) :
    coeff n (mk f * mk g) = ∑ i ∈ range (n+1), f i * g (n-i) := by
  rw [coeff_mul]
  simp only [coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f a * g b) n

lemma logDerivative (f : ℕ → ℚ) (h : f 0 = 1) :
    derivative ℚ (mk f) = mk (constants f) * mk f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_mk, coeffProd, sum_range_succ,
    Nat.sub_self, h, mul_one]
  rw [show constants f n = _ from constants.eq_1 f n,
    ← Fin.sum_univ_eq_sum_range (fun i => constants f i * f (n-i))]
  ring

lemma productRule (F G D E : Series)
    (h : derivative ℚ F = D * F) (k : derivative ℚ G = E * G) :
    derivative ℚ (F*G) = (D+E)*(F*G) := by
  rw [Derivation.leibniz, h, k, smul_eq_mul, smul_eq_mul]
  ring

lemma powerRule (F D : Series) (h : derivative ℚ F = D * F) (d : ℕ) :
    derivative ℚ (F^d) = C (d : ℚ) * D * F^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ, map_add, map_one,
      productRule _ _ _ _ ih h]
    ring

def connection (r : ℤ) (a : Axis → ℤ) : Series :=
  ∑ j, C (a j : ℚ) * mk (constants (test r j))

lemma disjointRule (r : ℤ) (d : Axis → ℕ) :
    derivative ℚ (disjoint r d) = connection r (fun i => d i) * disjoint r d := by
  have aux (s : Finset Axis) :
      derivative ℚ (∏ j ∈ s, (mk (test r j)) ^ d j) =
      (∑ j ∈ s, C (d j : ℚ) * mk (constants (test r j))) *
        ∏ j ∈ s, (mk (test r j)) ^ d j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj]
      exact productRule _ _ _ _
        (powerRule _ _ (logDerivative _ (show test r j 0 = 1 by simp [test])) _) ih
  simpa only [disjoint, connection, Int.cast_natCast] using aux univ

lemma disjointZero (r : ℤ) (d : Axis → ℕ) :
    constantCoeff (disjoint r d) = 1 := by
  simp [disjoint, map_prod, constantCoeff_mk, test]

lemma quotientRule (F G D E : Series) (g0 : constantCoeff G = 1)
    (h : derivative ℚ F = D * F) (k : derivative ℚ G = E * G) :
    derivative ℚ (F * G⁻¹) = (D-E) * (F * G⁻¹) := by
  have hG : constantCoeff G ≠ 0 := by rw [g0]; exact one_ne_zero
  let H := F * G⁻¹
  have hH : H * G = F := by
    dsimp only [H]
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hG, mul_one]
  have hd := congrArg (derivative ℚ) hH
  rw [Derivation.leibniz, h, k, smul_eq_mul, smul_eq_mul, ← hH] at hd
  change derivative ℚ H = (D-E) * H
  calc
    _ = (G * derivative ℚ H) * G⁻¹ := by
      rw [mul_comm G, mul_assoc, PowerSeries.mul_inv_cancel _ hG, mul_one]
    _ = (D * (H*G) - H * (E*G)) * G⁻¹ := by rw [← hd, add_sub_cancel_left]
    _ = (D-E) * H * (G*G⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hG, mul_one]

lemma newton (F G : Series) (g0 : constantCoeff G = 1) (n : ℕ) :
    coeff n (F * ∑ k ∈ range (n+1), (1-G)^k) = coeff n (F*G⁻¹) := by
  have hG : constantCoeff G ≠ 0 := by rw [g0]; exact one_ne_zero
  let S := ∑ k ∈ range (n+1), (1-G)^k
  have hS : S*G = 1 - (1-G)^(n+1) := by
    simpa only [sub_sub_cancel] using geom_sum_mul_neg (1-G) (n+1)
  have ht : (X : Series) ∣ 1-G := X_dvd_iff.mpr (by simp [g0])
  have hd : (X : Series)^(n+1) ∣ (F*G⁻¹) - F*S := by
    have he : (F*G⁻¹) - F*S = (1-G)^(n+1) * (F*G⁻¹) := by
      calc
        _ = (1-S*G) * (F*G⁻¹) := by
          rw [sub_mul, one_mul, show S*G*(F*G⁻¹) = F*S*(G*G⁻¹) by ring,
            PowerSeries.mul_inv_cancel _ hG, mul_one]
        _ = _ := by rw [hS, sub_sub_cancel]
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht (n+1)) _
  have hc := X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hc
  exact hc.symm

lemma solveODE (H : Series) (c : ℕ → ℚ) (h0 : constantCoeff H = 1)
    (hd : derivative ℚ H = mk c * H) (n : ℕ) :
    coeff n H = evaluate c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, h0, evaluate]
    | succ n =>
      rw [evaluate, eq_div_iff (by positivity), ← coeff_derivative, hd, mul_comm, coeff_mul]
      simp only [coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => coeff a H * c b) n, sum_range]
      exact sum_congr rfl fun i _ => congrArg (· * c (n-i.val)) (ih _ i.isLt)

lemma subtract (r : ℤ) (a : Axis → ℤ) :
    connection r (fun j => ((a j).toNat : ℤ)) -
      connection r (fun j => ((-(a j)).toNat : ℤ)) = connection r a := by
  unfold connection
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sub_mul, ← map_sub, ← Int.cast_sub, Int.toNat_sub_toNat_neg]

lemma compute (n : ℕ) (r : ℤ) (a : Axis → ℤ) :
    diagonal n r a = algorithm n r a := by
  let U (j : Axis) := (a j).toNat
  let V (j : Axis) := (-(a j)).toNat
  have hd := quotientRule _ _ _ _ (disjointZero r V) (disjointRule r U) (disjointRule r V)
  have he : connection r (fun j => (U j : ℤ)) - connection r (fun j => (V j : ℤ)) =
      mk fun k => ∑ j, (a j : ℚ) * constants (test r j) k := by
    rw [show connection r (fun j => (U j : ℤ)) - connection r (fun j => (V j : ℤ)) =
        connection r a from subtract r a]
    ext k
    simp only [connection, map_sum, coeff_C_mul, coeff_mk]
  rw [he] at hd
  have h0 : constantCoeff (disjoint r U * (disjoint r V)⁻¹) = 1 := by
    rw [map_mul, constantCoeff_inv, disjointZero, disjointZero, inv_one, one_mul]
  exact (newton _ _ (disjointZero r V) n).trans (solveODE _ _ h0 hd n)

section Words
variable {d : ℕ} {R : Type} [CommRing R]

/-- A single word has total weight one if it uses all labels and zero otherwise. -/
lemma cancellation (f : Fin d → Fin d) :
    (∑ s ∈ (univ : Finset (Fin d)).powerset,
        if ∀ i, f i ∈ s then (-1 : R)^(d-s.card) else 0) =
      if Function.Surjective f then (1 : R) else 0 := by
  let g (i : Fin d) : R := if ∃ j, f j = i then 0 else -1
  calc
    _ = ∑ s ∈ (univ : Finset (Fin d)).powerset,
          (∏ _i ∈ s, (1 : R)) * ∏ i ∈ univ \ s, g i := by
      apply sum_congr rfl
      intro s _
      rw [prod_const_one, one_mul]
      by_cases h : ∀ i, f i ∈ s
      · rw [if_pos h]
        have hcard : (univ \ s).card = d - s.card := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        rw [← hcard, ← prod_const]
        apply prod_congr rfl
        intro i hi
        symm
        apply if_neg
        rintro ⟨j,rfl⟩
        exact (mem_sdiff.mp hi).2 (h j)
      · rw [if_neg h]
        obtain ⟨i, hi⟩ := not_forall.mp h
        symm
        apply prod_eq_zero (i := f i) (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
        exact if_pos ⟨i,rfl⟩
    _ = ∏ i, (1 + g i) := (prod_add (fun _ => (1 : R)) g univ).symm
    _ = _ := by
      by_cases h : Function.Surjective f
      · rw [if_pos h]
        apply prod_eq_one
        intro i _
        simp [g, h i]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ i) (by simp [g, hi])

lemma expandWord (v : Fin d → R) (s : Finset (Fin d)) :
    (∑ i ∈ s, v i)^d =
      ∑ f : Fin d → Fin d, if ∀ i, f i ∈ s then ∏ i, v (f i) else 0 := by
  rw [sum_pow', ← sum_filter]
  congr 1
  ext f
  simp [Fintype.mem_piFinset]

lemma permutations (v : Fin d → R) :
    (∑ f : Fin d → Fin d, (if Function.Surjective f then (1:R) else 0) * ∏ i, v (f i)) =
      (Nat.factorial d : R) * ∏ i, v i := by
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  calc
    _ = ∑ _σ : Equiv.Perm (Fin d), ∏ i, v i := by
      symm
      apply sum_bij (fun (σ : Equiv.Perm (Fin d)) _ => (σ : Fin d → Fin d))
      · exact fun σ _ => mem_filter.mpr ⟨mem_univ _, σ.surjective⟩
      · exact fun _ _ _ _ h => Equiv.ext (congrFun h)
      · intro f hf
        have hsurj := (mem_filter.mp hf).2
        have hb : Function.Bijective f :=
          (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj,rfl⟩
        exact ⟨Equiv.ofBijective f hb, mem_univ _, rfl⟩
      · exact fun σ _ => (Equiv.prod_comp σ v).symm
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

theorem polarization (d : ℕ) (R : Type) [CommRing R] (v : Fin d → R) :
    (∑ s ∈ (univ : Finset (Fin d)).powerset, (-1 : R)^(d-s.card) * (∑ i ∈ s, v i)^d) =
        (Nat.factorial d : R) * ∏ i, v i := by
  simp_rw [expandWord, mul_sum]
  rw [sum_comm, ← permutations v]
  apply sum_congr rfl
  intro f _
  rw [← cancellation f, sum_mul]
  apply sum_congr rfl
  intro s _
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]

end Words
end
end HilbertNumbers

theorem OMA.solution : type_of% @OMA.S_mo_253803.main := by
  refine ⟨HilbertNumbers.reconstruct, HilbertNumbers.hooks, ?_,
    HilbertNumbers.polarization, ?_⟩
  · intro n r x y z w
    rw [HilbertNumbers.compute]
  · intro n g h r z w
    have eq : diagonal = algorithm := by
      funext k b a
      exact HilbertNumbers.compute k b a
    rw [eq]

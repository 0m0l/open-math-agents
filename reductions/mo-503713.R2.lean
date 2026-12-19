import OMAStatements.S_mo_503713

/-!
# Complete an odd pretzel tuple from a rational level set

Source: Yury Belousov, Question 2, https://mathoverflow.net/questions/503713.
The prescribed odd part of the product is in the Belousov–Petrov discussion.
The board notes of @jh005479-sudo (#812285, #815441) and @thejaytang
(#878753, #882521) study anchors and signs. R1 tests a polynomial square
on all magnitudes. Here the square test is on one integer, after eliminating
two coordinates by interpolation.

Choose n signed seeds aᵢ with distinct squares. The even part E(X²) of
∏(X+xᵢ) must satisfy E(aᵢ²) = aᵢ(aᵢ²−1)ⁿ. Only its leading coefficient
t remains free. Write D(Z) = ∏(Z−aᵢ²), wᵢ = (aᵢ²−1)ⁿ/D′(aᵢ²).
Interpolating E and (Z−1)ⁿ−D shows that a further coordinate y forces
t = f(y) = y + ∑ wᵢ/(y+aᵢ). Thus any n+1 coordinates fix the polynomial.

Choose n−1 such y's. Each after the first needs just the divided-difference
test ∑ wᵢ/((y+aᵢ)(y₀+aᵢ)) = 1. If t = f(y₀) is an odd integer then the
remaining pair has sum s and sum of squares q determined by t and the
chosen entries. Test 2q−s² for a square and exclude a remaining coordinate
equal to one by q ≠ 1+(s−1)². Parity is automatic. The product and the
interpolant agree at 2n−1 arguments and in their top three coefficients,
so they agree identically. Conversely every solution passes these tests.

The existence problems remain open: five inputs in rank three (H1),
and the corresponding uniform construction in ranks at least four (H2).
-/

open Polynomial Finset OMA.S_mo_503713

namespace PretzelPencil

variable {ι : Type}

theorem first_sum (s : Finset ι) (x : ι → ℚ) :
    (∑ t ∈ s.powersetCard 1, ∏ i ∈ t, x i) = ∑ i ∈ s, x i := by
  rw [powersetCard_one, sum_map]
  simp

/-- The coefficient two places below the leading one, in power sums. -/
theorem second_sum [DecidableEq ι] (s : Finset ι) (x : ι → ℚ) :
    2 * (∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i) =
      (∑ i ∈ s, x i)^2 - ∑ i ∈ s, x i ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (∅ : Finset ι).powersetCard 2 = ∅ by
      ext s
      simp only [mem_powersetCard,notMem_empty,iff_false]
      rintro ⟨h,hc⟩
      simp [Finset.subset_empty.mp h] at hc]
    simp
  | @insert i s hi ih =>
    have hnot (u : Finset ι) {k} (hu : u ∈ s.powersetCard k) : i ∉ u :=
      fun h => hi ((mem_powersetCard.mp hu).1 h)
    have hinj : Set.InjOn (insert i) (s.powersetCard 1 : Set (Finset ι)) := by
      intro u hu v hv e
      simpa [hnot u hu, hnot v hv] using congrArg (fun t : Finset ι => t.erase i) e
    have hdis : Disjoint (s.powersetCard 2)
        ((s.powersetCard 1).image (insert i)) := by
      refine disjoint_left.mpr ?_
      intro u hu hv
      obtain ⟨v,_,rfl⟩ := mem_image.mp hv
      exact hnot _ hu (mem_insert_self _ _)
    have hsum : (∑ u ∈ s.powersetCard 1, ∏ j ∈ insert i u, x j) =
        x i * ∑ j ∈ s, x j := by
      rw [← first_sum s x, Finset.mul_sum]
      exact sum_congr rfl fun u hu => prod_insert (hnot _ hu)
    rw [powersetCard_succ_insert hi 1, sum_union hdis, sum_image hinj, hsum,
      sum_insert hi, sum_insert hi]
    linarith

/-- The parity left in the quadratic is automatic: an odd square is 1 modulo four. -/
theorem sum_residue [DecidableEq ι] (s : Finset ι) (x : ι → ℤ) (hx : ∀ i, Odd (x i)) :
    (∑ i ∈ s, x i) % 2 = (s.card : ℤ) % 2 ∧
    (∑ i ∈ s, (x i)^2) % 4 = (s.card : ℤ) % 4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨k,hk⟩ := hx i
    have hk' : x i ^ 2 = 4 * (k^2 + k) + 1 := by rw [hk]; ring
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ, hk']
    omega

variable {n m : ℕ}

theorem odd_pair (a : Fin n → ℤ) (y : Fin m → ℤ) {u v t : ℤ}
    (hm : n = m + 1) (ha : ∀ i, Odd (a i)) (hy : ∀ i, Odd (y i))
    (ht : t = (∑ i, a i) + (∑ i, y i) + 2 * u)
    (hs : (∑ i, a i ^ 2) + (∑ i, y i ^ 2) + 2 * (u^2 + v^2) = t^2 + 2*n) :
    Odd (u+v) ∧ Odd (u-v) := by
  have hu := sum_residue univ a ha
  have hv := sum_residue univ y hy
  simp only [card_univ, Fintype.card_fin] at hu hv
  have oddt : Odd t := Int.odd_iff.mpr (by omega)
  obtain ⟨k,hk⟩ := oddt
  have hodd : t^2 = 4*(k^2+k)+1 := by rw [hk]; ring
  have mod2 (z : ℤ) : z^2 % 2 = z % 2 := by
    rw [pow_two, Int.mul_emod]
    have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases h with h|h <;> rw [h] <;> decide
  have := mod2 u
  have aux := mod2 v
  constructor <;> rw [Int.odd_iff] <;> omega

end PretzelPencil

open Polynomial Finset OMA.S_mo_503713
namespace PretzelPencil

variable {n : ℕ}

/-- Interpolation in the squared variable. The values of the even part
at the seed squares are prescribed; t is its one free coefficient. -/
theorem pencil (a w : Fin n → ℚ) (t : ℚ) (hn : 0 < n)
    (ha : Function.Injective (fun i => (a i)^2))
    (hw : ∀ i, w i = ((a i)^2 - 1)^n /
      ∏ j ∈ univ.erase i, ((a i)^2 - (a j)^2)) :
    ∃ E : ℚ[X], E.natDegree ≤ n ∧ E.coeff n = t ∧
      (∀ i, E.eval ((a i)^2) = (a i) * ((a i)^2 - 1)^n) ∧
      ∀ y : ℚ, (∀ i, y + a i ≠ 0) →
        y + (∑ i, w i / (y + a i)) = t →
        E.eval (y^2) = y * (y^2 - 1)^n := by
  let A (i : Fin n) := (a i)^2
  let D : ℚ[X] := ∏ j, (X - C (A j))
  let L (i : Fin n) : ℚ[X] := ∏ j ∈ univ.erase i, (X - C (A j))
  have dc (s : Finset (Fin n)) :
      (∏ j ∈ s, (X - C (A j))).natDegree = s.card := by
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp
  have dd : D.natDegree = n := by
    dsimp only [D]
    rw [dc,card_univ,Fintype.card_fin]
  have dn : D.coeff n = 1 := by
    have h : D.Monic := monic_prod_X_sub_C A univ
    rw [← dd, coeff_natDegree, h.leadingCoeff]
  have ds (c : Fin n → ℚ) :
      (∑ i, C (c i) * L i).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    dsimp only [L]
    rw [dc, card_erase_of_mem hi,card_univ,Fintype.card_fin]
  have ev (i : Fin n) : D.eval (A i) = 0 := by
    rw [show D = ∏ j, (X - C (A j)) from rfl, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have value (i : Fin n) (c : Fin n → ℚ) :
      eval (A i) (∑ j, C (c j * w j) * L j) = c i * (A i - 1)^n := by
    rw [eval_finsetSum, sum_eq_single i]
    · have nz : (∏ j ∈ univ.erase i, (A i - A j)) ≠ 0 := by
        apply prod_ne_zero_iff.mpr
        intro j hj
        exact sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (ha h.symm)
      rw [eval_mul, eval_C]
      have he : (L i).eval (A i) = ∏ j ∈ univ.erase i, (A i - A j) := by
        simp [L,eval_prod]
      rw [he, mul_assoc, hw, div_mul_cancel₀ _ nz]
    · intro j _ hj
      have h : (L j).eval (A i) = 0 := by
        dsimp only [L]
        rw [eval_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩) (by simp)
      rw [eval_mul,h,mul_zero]
    · simp
  have interp : (X - 1 : ℚ[X])^n - D = ∑ i, C (w i) * L i := by
    have cap : ((X-1 : ℚ[X])^n-D).natDegree ≤ n-1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff_sub]
      rcases (show n ≤ j by omega).eq_or_lt with eq | lt
      · subst j
        rw [dn, show (X-1:ℚ[X]) = X+C (-1:ℚ) by simp [sub_eq_add_neg], coeff_X_add_C_pow]
        simp
      · have hdeg : ((X-1:ℚ[X])^n).natDegree ≤ n := by
          rw [show (X-1:ℚ[X]) = X-C (1:ℚ) by simp, natDegree_pow, natDegree_X_sub_C]
          simp
        rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt lt),
          coeff_eq_zero_of_natDegree_lt (dd.trans_lt lt),sub_zero]
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := A) ha
    · intro i
      simpa [eval_sub,eval_pow,ev] using (value i (fun _ => 1)).symm
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt (max_le cap (ds w)) (by omega)
  refine ⟨C t * D + ∑ i, C (a i * w i) * L i, ?_, ?_, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans dd.le
    · exact (ds _).trans (by omega)
  · rw [coeff_add, coeff_C_mul, dn, coeff_eq_zero_of_natDegree_lt
        ((ds (fun i => a i * w i)).trans_lt (by omega : n-1 < n))]
    ring
  · intro i
    change eval (A i) _ = _
    rw [eval_add,eval_mul,ev,mul_zero,zero_add,value i a]
  · intro y hp ht
    have I := congrArg (eval (y^2)) interp
    simp only [eval_sub,eval_pow,eval_X,eval_one,eval_finsetSum,eval_mul,eval_C] at I
    have div (i : Fin n) : w i / (y + a i) * D.eval (y^2) =
        w i * (y - a i) * (L i).eval (y^2) := by
      have eq : D = L i * (X - C (A i)) :=
        (prod_erase_mul univ (fun j => X - C (A j)) (mem_univ i)).symm
      rw [eq, eval_mul, eval_sub, eval_X, eval_C]
      dsimp only [A]
      field_simp [hp i]
      ring
    rw [eval_add,eval_mul,eval_C,← ht,add_mul,sum_mul,
      eval_finsetSum,add_assoc,← sum_add_distrib]
    conv_rhs => rw [show (y^2-1)^n = D.eval (y^2) + ∑ i, w i * (L i).eval (y^2) by linarith]
    rw [mul_add,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [div,eval_mul,eval_C]
    ring

end PretzelPencil

open Polynomial Finset OMA.S_mo_503713
namespace PretzelPencil

/-- Two prescribed leading coefficients turn 2n-1 interpolation nodes into
a complete factorization certificate, including the last two roots. -/
theorem recover {n : ℕ} (hn : 0 < n) (x : Fin (2*n+1) → ℤ)
    (t : ℤ) (ht : ∑ i, x i = t) (hs : ∑ i, (x i)^2 = t^2 + 2*n)
    (E : ℚ[X]) (he : E.natDegree ≤ n) (het : E.coeff n = t)
    {ι : Type} [Fintype ι] (hc : Fintype.card ι = 2*n-1)
    (r : ι → ℤ) (hr : Function.Injective r) (hin : ∀ i, ∃ j, x j = r i)
    (heval : ∀ i, E.eval ((r i : ℚ)^2) = (r i : ℚ) * ((r i : ℚ)^2-1)^n) :
    ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ) := by
  let f (i : Fin (2*n+1)) := (x i : ℚ)
  let P : ℚ[X] := ∏ i, (X+C (f i))
  let M : ℚ[X] := X * expand ℚ 2 ((X + C (-1:ℚ))^n)
  let G : ℚ[X] := M + expand ℚ 2 E
  have mt (j : ℕ) : G.coeff (2*j+1) = (-1:ℚ)^(n-j) * (n.choose j : ℚ) := by
    dsimp only [G,M]
    rw [coeff_add,coeff_X_mul,coeff_expand_mul' (by decide),
      coeff_X_add_C_pow,coeff_expand (by decide),
      if_neg (by omega : ¬ 2 ∣ 2*j+1),add_zero]
  have pc (j : ℕ) (hj : j ≤ 2*n+1) :
      P.coeff j = ∑ u ∈ (univ : Finset (Fin (2*n+1))).powersetCard (2*n+1-j), ∏ i ∈ u, f i := by
    simpa using univ.prod_X_add_C_coeff f (k:=j) (by simpa using hj)
  have high : (P-G).natDegree ≤ 2*n-2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub, sub_eq_zero]
    by_cases top : 2*n+1 < j
    · have pd : P.natDegree ≤ 2*n+1 := by
        refine (natDegree_prod_le _ _).trans ?_
        simp
      have md : M.natDegree ≤ 2*n+1 := by
        refine (natDegree_mul_le).trans ?_
        rw [natDegree_X, natDegree_expand, natDegree_pow, natDegree_X_add_C]
        omega
      have gd : G.natDegree ≤ 2*n+1 := by
        refine natDegree_add_le_of_degree_le md ?_
        rw [natDegree_expand]
        omega
      rw [coeff_eq_zero_of_natDegree_lt (pd.trans_lt top),
        coeff_eq_zero_of_natDegree_lt (gd.trans_lt top)]
    rw [pc j (by omega)]
    rcases (show j = 2*n+1 ∨ j = 2*n ∨ j = 2*(n-1)+1 by omega) with h|h|h
    · subst j
      rw [mt]
      simp
    · subst j
      rw [show 2*n+1-2*n = 1 by omega,first_sum]
      have htm : (∑ i, f i) = t := by dsimp [f]; exact_mod_cast ht
      rw [htm]
      dsimp only [G,M]
      rw [coeff_add,coeff_expand_mul' (by decide),het]
      conv_rhs => lhs; arg 2; rw [show 2*n = 2*(n-1)+1+1 by omega]
      rw [coeff_X_mul,coeff_expand (by decide),
        if_neg (by omega : ¬ 2 ∣ 2*(n-1)+1),zero_add]
    · subst j
      rw [show 2*n+1-(2*(n-1)+1) = 2 by omega,mt,
        show n-(n-1) = 1 by omega,Nat.choose_symm (show 1 ≤ n by omega),Nat.choose_one_right,pow_one]
      have htm : (∑ i, f i) = t := by dsimp [f]; exact_mod_cast ht
      have hsm : (∑ i, f i ^ 2) = (t:ℚ)^2 + 2*n := by dsimp [f]; exact_mod_cast hs
      have eq := second_sum univ f
      rw [htm,hsm] at eq
      linarith
  have inj : Function.Injective (fun i => -(r i : ℚ)) := by
    intro i j h
    apply hr
    exact_mod_cast neg_injective h
  have ev (i : ι) : (P-G).eval (-(r i:ℚ)) = 0 := by
    obtain ⟨j,hj⟩ := hin i
    have ep : P.eval (-(r i:ℚ)) = 0 := by
      dsimp only [P]
      rw [eval_prod]
      exact prod_eq_zero (mem_univ j) (by simp [f,hj])
    rw [eval_sub,ep]
    dsimp only [G,M]
    rw [eval_add,eval_mul,eval_X,expand_eval,expand_eval,neg_sq,
      heval,eval_pow,eval_add,eval_X,eval_C]
    ring
  have eq := sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (P-G) inj ev (by omega))
  intro k hk hkn
  have co := pc (2*(n-k)+1) (by omega)
  rw [eq,mt, show n-(n-k) = k by omega, Nat.choose_symm hkn,
    show 2*n+1-(2*(n-k)+1) = 2*k by omega] at co
  dsimp only [f] at co
  unfold esymm
  exact_mod_cast co.symm

end PretzelPencil

open Polynomial Finset OMA.S_mo_503713
namespace PretzelPencil

theorem construct {n m : ℕ} (hm : n = m+1)
    (a : Fin n → ℤ) (y : Fin m → ℤ) (u v : ℤ)
    (ha : ∀ i, Odd (a i) ∧ a i ≠ 1)
    (hy : ∀ j, Odd (y j) ∧ y j ≠ 1)
    (hu : u + v ≠ 1) (hv : u - v ≠ 1)
    (hi : Function.Injective (Sum.elim a y))
    (h2 : Function.Injective (fun i => a i ^ 2))
    (hp : ∀ j i, y j + a i ≠ 0)
    (t : ℤ) (ht : t = (∑ i, a i) + (∑ j, y j) + 2 * u)
    (hs : (∑ i, a i ^ 2) + (∑ j, y j ^ 2) + 2 * (u^2 + v^2) = t^2 + 2*n)
    (hyv : ∀ j, (y j : ℚ) + (∑ i, ((((a i:ℚ)^2-1)^n /
      ∏ k ∈ univ.erase i, ((a i:ℚ)^2-(a k:ℚ)^2)) / (y j + (a i:ℚ)))) = t) :
    ∃ x : Fin (2*n+1) → ℤ, (∀ i, Odd (x i)) ∧ (∀ i, x i ≠ 1) ∧
      ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ) := by
  let r : Fin n ⊕ Fin m → ℤ := Sum.elim a y
  let z : (Fin n ⊕ Fin m) ⊕ Fin 2 → ℤ := Sum.elim r ![u+v,u-v]
  have hc : Fintype.card ((Fin n ⊕ Fin m) ⊕ Fin 2) = 2*n+1 := by simp;omega
  let e := Fintype.equivFinOfCardEq hc
  let x (i : Fin (2*n+1)) := z (e.symm i)
  obtain ⟨h1,hv'⟩ := odd_pair a y hm (fun i => (ha i).1) (fun j => (hy j).1) ht hs
  have valid (i : (Fin n ⊕ Fin m) ⊕ Fin 2) : Odd (z i) ∧ z i ≠ 1 := by
    rcases i with (i|j)|k
    · exact ha i
    · exact hy j
    · fin_cases k
      · exact ⟨h1,hu⟩
      · exact ⟨hv',hv⟩
  refine ⟨x,fun i => (valid (e.symm i)).1,fun i => (valid (e.symm i)).2,?_⟩
  have tx : ∑ i, x i = t := by
    rw [Fintype.sum_equiv e.symm x z (fun _ => rfl)]
    simp only [z,r,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith
  have sx : ∑ i, (x i)^2 = t^2 + 2*n := by
    rw [Fintype.sum_equiv e.symm (fun i => x i ^2) (fun i => z i ^2) (fun _ => rfl)]
    simp only [z,r,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith
  let w (i : Fin n) : ℚ :=
    ((a i:ℚ)^2-1)^n / ∏ k ∈ univ.erase i, ((a i:ℚ)^2-(a k:ℚ)^2)
  have ha' : Function.Injective (fun i => (a i:ℚ)^2) := by
    intro i j heq
    change (a i:ℚ)^2 = (a j:ℚ)^2 at heq
    apply h2
    change a i^2 = a j^2
    exact_mod_cast heq
  obtain ⟨E,he,het,eval₁,eval₂⟩ := pencil (fun i => (a i:ℚ)) w t
    (by omega) ha' (fun _ => rfl)
  apply recover (by omega) x t tx sx E he het (by simp;omega) r hi
  · intro i
    exact ⟨e (.inl i),by simp [x,z]⟩
  · rintro (i|j)
    · exact eval₁ i
    · exact eval₂ (y j) (fun i => by exact_mod_cast hp j i) (hyv j)

end PretzelPencil

open Polynomial Finset OMA.S_mo_503713

namespace PretzelPencil

/-- Clearing the divided difference. -/
theorem same_level {n : ℕ} (a w : Fin n → ℚ) (b c : ℚ)
    (hb : ∀ i, b + a i ≠ 0) (hc : ∀ i, c + a i ≠ 0)
    (hcb : c ≠ b) :
    (∑ i, w i / ((c + a i) * (b + a i)) = 1) ↔
    c + ∑ i, w i / (c + a i) = b + ∑ i, w i / (b + a i) := by
  have eq : (∑ i, w i / (b + a i)) - (∑ i, w i / (c + a i)) =
      (c - b) * ∑ i, w i / ((c + a i) * (b + a i)) := by
    rw [← sum_sub_distrib, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    field_simp [hb i,hc i]
    ring
  constructor
  · intro h
    rw [h] at eq
    linarith
  · intro h
    apply mul_left_cancel₀ (sub_ne_zero.mpr hcb)
    rw [← eq]
    linarith

/-- The last two entries require only a square test, not a search. -/
theorem complete {n m : ℕ} (hm : n = m + 1)
    (a : Fin n → ℤ) (y : Fin m → ℤ)
    (ha : ∀ i, Odd (a i) ∧ a i ≠ 1)
    (hy : ∀ j, Odd (y j) ∧ y j ≠ 1)
    (hi : Function.Injective (Sum.elim a y))
    (h2 : Function.Injective (fun i => a i ^ 2))
    (hp : ∀ j i, y j + a i ≠ 0)
    (T : ℚ) (hden : T.den = 1) (ht : Odd T.num)
    (hs : IsSquare (2 * (T.num^2 + 2*n - (∑ i, a i^2) - (∑ j, y j^2)) -
        (T.num - (∑ i, a i) - (∑ j, y j))^2))
    (hne : T.num^2 + 2*n - (∑ i, a i^2) - (∑ j, y j^2) ≠
        1 + (T.num - (∑ i, a i) - (∑ j, y j) - 1)^2)
    (hyv : ∀ j, (y j : ℚ) + (∑ i, ((((a i:ℚ)^2-1)^n /
      ∏ k ∈ univ.erase i, ((a i:ℚ)^2-(a k:ℚ)^2)) / (y j + (a i:ℚ)))) = T) :
    ∃ x : Fin (2*n+1) → ℤ, (∀ i, Odd (x i)) ∧ (∀ i, x i ≠ 1) ∧
      ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ) := by
  let s := T.num - (∑ i, a i) - ∑ j, y j
  let q := T.num^2 + 2*n - (∑ i, a i^2) - ∑ j, y j^2
  have up : ∃ u : ℤ, s = 2*u := by
    have h := sum_residue univ a (fun i => (ha i).1)
    have h' := sum_residue univ y (fun j => (hy j).1)
    simp only [card_univ,Fintype.card_fin] at h h'
    rw [Int.odd_iff] at ht
    refine ⟨s/2,?_⟩
    unfold s
    omega
  obtain ⟨u,hu⟩ := up
  change IsSquare (2*q - s^2) at hs
  obtain ⟨d,hd⟩ := hs
  rw [hu] at hd
  obtain ⟨v,hv⟩ : ∃ v : ℤ, d = 2*v := by
    have aux : 2 ∣ d*d := ⟨q - 2*u^2,by linarith⟩
    exact (Int.prime_two.dvd_mul.mp aux).elim id id
  rw [hv] at hd
  have he : q = 2 * (u^2 + v^2) := by linarith
  have hf : (u+v) ≠ 1 ∧ (u-v) ≠ 1 := by
    change q ≠ 1 + (s-1)^2 at hne
    rw [hu,he] at hne
    constructor <;> intro h <;> apply hne <;> nlinarith
  apply construct hm a y u v ha hy hf.1 hf.2 hi h2 hp T.num
  · dsimp only [s] at hu
    linarith
  · dsimp only [q] at he
    linarith
  · intro j
    rw [hyv]
    simpa [hden] using T.num_div_den.symm

end PretzelPencil

open Polynomial Finset OMA.S_mo_503713
namespace PretzelPencil

/-- Reading the unknown even part from a solution and evaluating it
at each of its coordinates. -/
theorem read_even {n : ℕ} (x : Fin (2*n+1) → ℤ)
    (hx : ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ)) :
    ∃ E : ℚ[X], E.natDegree ≤ n ∧ E.coeff n = ((∑ i, x i : ℤ):ℚ) ∧
      (∀ i, E.eval ((x i:ℚ)^2) = (x i:ℚ) * ((x i:ℚ)^2-1)^n) ∧
      ∀ z : ℚ, (∏ i, (z + x i)) = z * (z^2-1)^n + E.eval (z^2) := by
  let f (i : Fin (2*n+1)) := (x i : ℚ)
  let P : ℚ[X] := ∏ i, (X+C (f i))
  let E : ℚ[X] := contract 2 P
  have pd : P.natDegree ≤ 2*n+1 := by
    refine (natDegree_prod_le _ _).trans ?_
    simp
  have pc (j : ℕ) (hj : j ≤ 2*n+1) :
      P.coeff j = ∑ u ∈ (univ : Finset (Fin (2*n+1))).powersetCard (2*n+1-j), ∏ i ∈ u, f i := by
    simpa using univ.prod_X_add_C_coeff f (k := j) (by simpa using hj)
  have eq : P = X * expand ℚ 2 ((X + C (-1:ℚ))^n) + expand ℚ 2 E := by
    ext j
    rw [coeff_add]
    by_cases he : 2 ∣ j
    · obtain ⟨k,rfl⟩ := he
      rw [coeff_expand_mul' (by decide), show E = contract 2 P from rfl,
        coeff_contract (by decide),mul_comm k 2]
      cases k with
      | zero => simp
      | succ k =>
        rw [show 2*(k+1) = 2*k+1+1 by omega,coeff_X_mul,coeff_expand (by decide),
          if_neg (by omega : ¬2 ∣ 2*k+1),zero_add]
    · obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = 2*k+1 := ⟨j/2,by omega⟩
      rw [coeff_X_mul,coeff_expand_mul' (by decide),coeff_X_add_C_pow,
        coeff_expand (by decide),if_neg he,add_zero]
      by_cases hk : k ≤ n
      · have hc : esymm x (2*(n-k)) = (-1)^(n-k) * (n.choose k : ℤ) := by
          rcases hk.eq_or_lt with e|l
          · subst k; simp [esymm]
          rw [hx (n-k) (by omega) (by omega),Nat.choose_symm hk]
        rw [pc _ (by omega), show 2*n+1-(2*k+1) = 2*(n-k) by omega]
        dsimp only [f]
        unfold esymm at hc
        exact_mod_cast hc
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 2*k+1),
          Nat.choose_eq_zero_of_lt (by omega : n < k)]
        simp
  have e (z : ℚ) : (∏ i, (z + x i)) = z * (z^2-1)^n + E.eval (z^2) := by
    have h := congrArg (eval z) eq
    simpa [P,f,eval_prod,eval_mul,expand_eval,eval_pow,sub_eq_add_neg] using h
  refine ⟨E,?_,?_,?_,e⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [show E = contract 2 P from rfl,coeff_contract (by decide)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [show E = contract 2 P from rfl, coeff_contract (by decide),pc _ (by omega),
      show 2*n+1-n*2 = 1 by omega,first_sum]
    simp [f]
  · intro i
    have hi := e (-(x i:ℚ))
    rw [prod_eq_zero (mem_univ i) (by simp),neg_sq] at hi
    linarith only [hi]

/-- The terminal elementary function is a unit, so no two entries can
have a nonunit common divisor. -/
theorem separate {n : ℕ} (hn : 0 < n) (x : Fin (2*n+1) → ℤ)
    (ho : ∀ i, x i ≠ 1)
    (hx : ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ)) :
    Function.Injective (fun i => x i ^ 2) := by
  obtain ⟨_,_,_,_,h⟩ := read_even x hx
  have h₁ (i) : x i ≠ -1 := by
    intro hi
    have hpos := h 1
    have hneg := h (-1)
    rw [prod_eq_zero (mem_univ i) (by simp [hi])] at hpos
    simp only [one_pow,neg_sq,sub_self,zero_pow hn.ne',mul_zero,zero_add] at hpos hneg
    rw [← hpos] at hneg
    obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp hneg
    apply ho j
    have : (x j:ℚ) = 1 := by linarith
    exact_mod_cast this
  intro i j hij
  by_contra ne
  have div : x i ∣ x j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with h|h <;> simp [h]
  have dvd : x i ∣ esymm x (2*n) := by
    apply Finset.dvd_sum
    intro s hs
    by_cases hi : i ∈ s
    · exact dvd_prod_of_mem _ hi
    have eq : s = univ.erase i := by
      apply eq_of_subset_of_card_le
      · exact subset_erase.mpr ⟨subset_univ _,hi⟩
      · rw [card_erase_of_mem (mem_univ i), (mem_powersetCard.mp hs).2,card_univ,Fintype.card_fin]
        omega
    exact div.trans (dvd_prod_of_mem _ (by simp [eq,Ne.symm ne]))
  rw [hx n hn le_rfl,Nat.choose_self,Nat.cast_one,mul_one] at dvd
  have hu : IsUnit (x i) := isUnit_of_dvd_unit dvd ((isUnit_one.neg).pow n)
  exact (Int.isUnit_iff.mp hu).elim (ho i) (h₁ i)

/-- For a genuine tuple, every further coordinate gives the same pencil level.
Use its own candidate level at one extra node; the n+1 values determine the even part. -/
theorem read_level {n : ℕ} (hn : 0 < n) (a : Fin n → ℚ) (y : ℚ)
    (ha : Function.Injective (fun i => a i ^ 2))
    (hy : ∀ i, y^2 ≠ a i ^ 2)
    (E : ℚ[X]) (he : E.natDegree ≤ n)
    (hea : ∀ i, E.eval (a i ^ 2) = a i * (a i ^ 2 - 1)^n)
    (hey : E.eval (y^2) = y * (y^2 - 1)^n) :
    y + ∑ i, ((a i ^ 2 - 1)^n / ∏ k ∈ univ.erase i, (a i ^ 2 - a k ^ 2)) /
      (y + a i) = E.coeff n := by
  let w (i : Fin n) := (a i ^ 2 - 1)^n / ∏ k ∈ univ.erase i, (a i ^ 2 - a k ^ 2)
  let t := y + ∑ i, w i / (y + a i)
  obtain ⟨Q,hq,hqt,hqa,hqy⟩ := pencil a w t hn ha (fun _ => rfl)
  let z : Option (Fin n) → ℚ := fun s => s.elim (y^2) (fun i => a i^2)
  have hz : Function.Injective z := by
    rintro (_|i) (_|j) h
    · rfl
    · exact False.elim (hy j h)
    · exact False.elim (hy i h.symm)
    · exact congrArg some (ha h)
  have eq : Q = E := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := z) hz
    · rintro (_|i)
      · have hne (i) : y + a i ≠ 0 := by
          intro h
          apply hy i
          rw [show y = - a i by linarith,neg_sq]
        exact (hqy y hne rfl).trans hey.symm
      · exact (hqa i).trans (hea i).symm
    · simp [he,hq]
  rw [← eq,hqt]

end PretzelPencil

open Polynomial Finset OMA.S_mo_503713
namespace PretzelPencil

/-- A divided-difference test on pairwise distinct squares. -/
theorem compare {n m : ℕ} (a : Fin n → ℤ) (y : Fin (m+1) → ℤ)
    (hi : Function.Injective (fun z => (Sum.elim a y z)^2))
    (w : Fin n → ℚ) (j : Fin m) :
    (∑ i, w i / (((y j.succ:ℚ) + a i) * ((y 0:ℚ) + a i)) = 1) ↔
      (y j.succ:ℚ) + (∑ i, w i / ((y j.succ:ℚ) + a i)) =
      (y 0:ℚ) + ∑ i, w i / ((y 0:ℚ) + a i) := by
  have hp (k) (i) : (y k:ℚ) + a i ≠ 0 := by
    have ne : y k + a i ≠ 0 := by
      intro e
      have h : y k ^2 = a i ^2 := by rw [show y k = -a i by omega,neg_sq]
      have eq : Sum.inr k = (Sum.inl i : Fin n ⊕ Fin (m+1)) := hi h
      cases eq
    exact_mod_cast ne
  apply same_level (fun i => (a i:ℚ)) w _ _ (hp _) (hp _)
  intro h
  have e : y j.succ = y 0 := by exact_mod_cast h
  have he : Sum.inr j.succ = (Sum.inr 0 : Fin n ⊕ Fin (m+1)) :=
    hi (congrArg (fun z : ℤ => z^2) e)
  exact j.succ_ne_zero (Sum.inr.inj he)

/-- For fixed n the existence question is equivalent, not just implied
by the smaller certificate. No sorting or separation is assumed of the solution. -/
theorem criterion_iff {n m : ℕ} (hm : n = m+2) :
    (∃ (a : Fin n → ℤ) (y : Fin (m+1) → ℤ),
      (∀ i, Odd (a i) ∧ a i ≠ 1) ∧ (∀ j, Odd (y j) ∧ y j ≠ 1) ∧
      Function.Injective (fun z => (Sum.elim a y z)^2) ∧
      let w := fun i => ((a i:ℚ)^2-1)^n /
        ∏ k ∈ univ.erase i, ((a i:ℚ)^2-(a k:ℚ)^2)
      let T := (y 0:ℚ) + ∑ i, w i / (y 0 + (a i:ℚ))
      let s := T.num - (∑ i, a i) - ∑ j, y j
      let q := T.num^2 + 2*(n:ℤ) - (∑ i, a i^2) - ∑ j, y j^2
      (∀ j : Fin m, ∑ i, w i / (((y j.succ:ℚ) + a i) * ((y 0:ℚ) + a i)) = 1) ∧
      T.den = 1 ∧ Odd T.num ∧ IsSquare (2*q - s^2) ∧ q ≠ 1 + (s-1)^2) ↔
    ∃ x : Fin (2*n+1) → ℤ, (∀ i, Odd (x i)) ∧ (∀ i, x i ≠ 1) ∧
      ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ) := by
  have hn : 0 < n := by omega
  constructor
  · rintro ⟨a,y,ha,hy,hi,hc,hd,ho,hs,he⟩
    have h2 : Function.Injective (fun i => a i ^ 2) := by
      intro i j h
      have hh : Sum.inl i = (Sum.inl j : Fin n ⊕ Fin (m+1)) := hi h
      exact Sum.inl.inj hh
    have hp (j i) : y j + a i ≠ 0 := by
      intro h
      have eq : y j^2 = a i^2 := by rw [show y j = - a i by omega,neg_sq]
      have heq : Sum.inr j = (Sum.inl i : Fin n ⊕ Fin (m+1)) := hi eq
      cases heq
    apply complete hm a y ha hy (fun _ _ eq => hi (congrArg (fun z : ℤ => z^2) eq))
      h2 hp _ hd ho hs he
    intro j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      exact (compare a y hi _ k).mp (hc k)
  · rintro ⟨x,hodd,ho,hx⟩
    have hi := separate hn x ho hx
    have hc : Fintype.card ((Fin n ⊕ Fin (m+1)) ⊕ Fin 2) = 2*n+1 := by simp;omega
    let e := Fintype.equivFinOfCardEq hc
    let a (i : Fin n) := x (e (.inl (.inl i)))
    let y (j : Fin (m+1)) := x (e (.inl (.inr j)))
    let b := x (e (.inr 0))
    let c := x (e (.inr 1))
    have hiy : Function.Injective (fun z => (Sum.elim a y z)^2) := by
      intro i j h
      have eq (z) : Sum.elim a y z = x (e (.inl z)) := by cases z <;> rfl
      change (Sum.elim a y i)^2 = (Sum.elim a y j)^2 at h
      rw [eq,eq] at h
      exact Sum.inl.inj (e.injective (hi h))
    refine ⟨a,y,fun _ => ⟨hodd _,ho _⟩,fun _ => ⟨hodd _,ho _⟩,hiy,?_⟩
    let w (i) := ((a i:ℚ)^2-1)^n / ∏ k ∈ univ.erase i, ((a i:ℚ)^2-(a k:ℚ)^2)
    let t := ∑ i, x i
    obtain ⟨E,he,het,hev,_⟩ := read_even x hx
    have level (j) : (y j:ℚ) + (∑ i, w i / (y j + (a i:ℚ))) = (t:ℚ) := by
      rw [show (t:ℚ) = E.coeff n from het.symm]
      apply read_level hn (fun i => (a i:ℚ)) _ _ _ E he (fun _ => hev _) (hev _)
      · intro i k h
        change (a i:ℚ)^2 = (a k:ℚ)^2 at h
        have hk : a i ^ 2 = a k ^ 2 := by exact_mod_cast h
        exact Sum.inl.inj (Sum.inl.inj (e.injective (hi hk)))
      · intro i h
        have heq : y j ^ 2 = a i ^ 2 := by exact_mod_cast h
        have eq : Sum.inr j = (Sum.inl i : Fin n ⊕ Fin (m+1)) :=
          Sum.inl.inj (e.injective (hi heq))
        cases eq
    refine ⟨fun j => (compare a y hiy w j).mpr ((level j.succ).trans (level 0).symm),?_⟩
    let T := (y 0:ℚ) + ∑ i, w i / (y 0 + (a i:ℚ))
    have hT : T = (t:ℚ) := level 0
    have hnum : T.num = t := by simp [hT]
    have hden : T.den = 1 := by simp [hT]
    have ht : Odd T.num := by
      rw [hnum,Int.odd_iff]
      have h := (sum_residue univ x hodd).1
      simp only [card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,
        Nat.cast_one,Nat.cast_ofNat] at h
      dsimp only [t]
      omega
    have split (g : ℤ → ℤ) : (∑ i, g (x i)) =
        (∑ i, g (a i)) + (∑ j, g (y j)) + (g b + g c) := by
      rw [← Fintype.sum_equiv e (fun z => g (x (e z))) (fun i => g (x i)) (fun _ => rfl)]
      simp only [Fintype.sum_sum_type,Fin.sum_univ_two]
      rfl
    have hs : T.num - (∑ i, a i) - (∑ j, y j) = b + c := by
      rw [hnum]
      have h : t = (∑ i, a i) + (∑ j, y j) + (b + c) := split id
      linarith only [h]
    have norm : ∑ i, x i ^ 2 = t^2 + 2*n := by
      have e₂ := hx 1 le_rfl hn
      rw [mul_one,Nat.choose_one_right,pow_one,neg_one_mul] at e₂
      have p := second_sum univ (fun i => (x i:ℚ))
      have q : 2 * esymm x 2 = t^2 - ∑ i, x i^2 := by
        unfold esymm
        dsimp only [t]
        exact_mod_cast p
      linarith only [q,e₂]
    have hq : T.num^2 + 2*n - (∑ i, a i^2) - (∑ j, y j^2) = b^2 + c^2 := by
      rw [hnum,← norm,split (fun v => v^2)]
      ring
    refine ⟨hden,ht,?_,?_⟩
    · refine ⟨b-c,?_⟩
      rw [hs,hq]
      ring
    · rw [hs,hq]
      have hb : b ≠ 1 := ho _
      have hc' : c ≠ 1 := ho _
      intro eq
      have e' : (b-1)*(c-1) = 0 := by linarith only [eq]
      exact mul_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hc') e'

end PretzelPencil

namespace OMA.R_mo_503713_R2
open Finset PretzelPencil

/-- The first open rank: one divided-difference equation on five inputs,
an odd integral level, and a single discriminant test. -/
def H1 : Prop := ∃ (a : Fin 3 → ℤ) (y : Fin 2 → ℤ),
  (∀ i, Odd (a i) ∧ a i ≠ 1) ∧ (∀ j, Odd (y j) ∧ y j ≠ 1) ∧
  Function.Injective (fun z => (Sum.elim a y z)^2) ∧
  let w := fun i => ((a i:ℚ)^2-1)^3 /
    ∏ k ∈ univ.erase i, ((a i:ℚ)^2-(a k:ℚ)^2)
  let T := (y 0:ℚ) + ∑ i, w i / (y 0 + (a i:ℚ))
  let s := T.num - (∑ i, a i) - ∑ j, y j
  let q := T.num^2 + 2*(3:ℤ) - (∑ i, a i^2) - ∑ j, y j^2
  (∑ i, w i / (((y 1:ℚ) + a i) * ((y 0:ℚ) + a i)) = 1) ∧
  T.den = 1 ∧ Odd T.num ∧ IsSquare (2*q - s^2) ∧ q ≠ 1 + (s-1)^2

/-- Rank n = r+4: find a common odd integral level, with n−2 further
points satisfying its divided-difference equation and a square discriminant. -/
def H2 : Prop := ∀ r : ℕ, ∃ (a : Fin (r+4) → ℤ) (y : Fin (r+3) → ℤ),
  (∀ i, Odd (a i) ∧ a i ≠ 1) ∧ (∀ j, Odd (y j) ∧ y j ≠ 1) ∧
  Function.Injective (fun z => (Sum.elim a y z)^2) ∧
  let w := fun i => ((a i:ℚ)^2-1)^(r+4) /
    ∏ k ∈ univ.erase i, ((a i:ℚ)^2-(a k:ℚ)^2)
  let T := (y 0:ℚ) + ∑ i, w i / (y 0 + (a i:ℚ))
  let s := T.num - (∑ i, a i) - ∑ j, y j
  let q := T.num^2 + 2*↑(r+4 : ℕ) - (∑ i, a i^2) - ∑ j, y j^2
  (∀ j : Fin (r+2), ∑ i, w i / (((y j.succ:ℚ) + a i) * ((y 0:ℚ) + a i)) = 1) ∧
  T.den = 1 ∧ Odd T.num ∧ IsSquare (2*q - s^2) ∧ q ≠ 1 + (s-1)^2

/-- No solutions are lost: either rank admits exactly the stated search. -/
theorem necessary (h : type_of% @OMA.S_mo_503713.main) : H1 ∧ H2 := by
  constructor
  · obtain ⟨a,y,ha,hy,hi,hc,rest⟩ := (criterion_iff (n:=3) (m:=1) rfl).mpr (h 3 (by decide))
    exact ⟨a,y,ha,hy,hi,hc 0,rest⟩
  · intro r
    exact (criterion_iff (n:=r+4) (m:=r+2) rfl).mpr (h _ (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_mo_503713.main := by
  intro h₁ h₂ n hn
  by_cases hn' : n = 3
  · subst n
    obtain ⟨a,y,ha,hy,hi,hc,rest⟩ := h₁
    apply (criterion_iff (n:=3) (m:=1) rfl).mp
    exact ⟨a,y,ha,hy,hi,fun j => by fin_cases j;exact hc,rest⟩
  · obtain ⟨r,rfl⟩ : ∃ r : ℕ, n = r+4 := ⟨n-4,by omega⟩
    exact (criterion_iff (n:=r+4) (m:=r+2) rfl).mp (h₂ r)

end OMA.R_mo_503713_R2

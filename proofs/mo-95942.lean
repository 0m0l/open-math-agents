import OMAStatements.S_mo_95942
import Mathlib

-- Problem: mo-95942
-- Upstream: https://mathoverflow.net/questions/95942
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_95942
open OMA.S_mo_95942

lemma ft (p : List ℚ) (n : ℕ) :
    intMinusOneOneAux n (derivPoly1Aux (n+1) p) =
    evalPoly1 p 1 + (if n % 2 = 0 then 1 else -1) * evalPoly1 p (-1) := by
  induction p generalizing n with
  | nil => simp [derivPoly1Aux, intMinusOneOneAux, evalPoly1]
  | cons a p ih =>
    rw [derivPoly1Aux, intMinusOneOneAux, ih, evalPoly1, evalPoly1]
    have h : (↑(n+1) : ℚ) ≠ 0 := by positivity
    split_ifs <;> first | omega | (field_simp; ring)

def I (n : ℕ) (p : List ℚ) := intMinusOneOneAux n p

lemma ia (p q : List ℚ) (n : ℕ) :
    I n (polyAdd1 p q) = I n p + I n q := by
  unfold I
  induction p generalizing q n with
  | nil => simp [polyAdd1, intMinusOneOneAux]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd1, intMinusOneOneAux]
    | cons b q =>
      rw [polyAdd1, intMinusOneOneAux, ih, intMinusOneOneAux, intMinusOneOneAux]
      split <;> ring

lemma isc (c : ℚ) (p : List ℚ) (n : ℕ) :
    I n (polyScale1 c p) = c * I n p := by
  unfold I polyScale1
  induction p generalizing n with
  | nil => simp [intMinusOneOneAux]
  | cons a p ih =>
    rw [List.map_cons, intMinusOneOneAux, ih, intMinusOneOneAux]
    split <;> ring

lemma iz (n : ℕ) (p : List ℚ) : I n (0 :: p) = I (n+1) p := by
  simp [I, intMinusOneOneAux]

lemma im (a : ℚ) (p q : List ℚ) (n : ℕ) :
    I n (polyMul1 (a :: p) q) = a * I n q + I (n+1) (polyMul1 p q) := by
  rw [polyMul1, ia, isc, iz]

lemma inn (n : ℕ) (q : List ℚ) : I n (polyMul1 [] q) = 0 := by
  simp [I, polyMul1, intMinusOneOneAux]

lemma leftLin (c : ℚ) (p q : List ℚ) (n : ℕ) :
    I n (polyMul1 (polyMul1 [1,c] p) q) =
      I n (polyMul1 p q) + c * I (n+1) (polyMul1 p q) := by
  have add (r s : List ℚ) (m : ℕ) : I m (polyMul1 (polyAdd1 r s) q) =
      I m (polyMul1 r q) + I m (polyMul1 s q) := by
    induction r generalizing s m with
    | nil => simp only [polyAdd1, inn, zero_add]
    | cons a r ih =>
      cases s with
      | nil => simp only [polyAdd1, inn, add_zero]
      | cons b s => rw [polyAdd1, im, ih, im, im]; ring
  have sc (b : ℚ) (m : ℕ) : I m (polyMul1 (polyScale1 b p) q) =
      b * I m (polyMul1 p q) := by
    unfold polyScale1
    induction p generalizing m with
    | nil => simp only [List.map_nil, inn, mul_zero]
    | cons a p ih => rw [List.map_cons, im, ih, im]; ring
  have he : polyMul1 [1,c] p = polyAdd1 (polyScale1 1 p) (0 :: polyAdd1 (polyScale1 c p) [0]) := by simp only [polyMul1]
  rw [he, add, sc, im, add, sc, im]
  simp only [inn]
  ring

def F (a b n : ℕ) := I n (polyMul1 (polyPow1 [1,-1] a) (polyPow1 [1,1] b))

lemma fl (a b n : ℕ) : F (a+1) b n = F a b n - F a b (n+1) := by
  unfold F
  rw [polyPow1, leftLin]
  ring

lemma fr (a b n : ℕ) : F a (b+1) n = F a b n + F a b (n+1) := by
  induction a generalizing n with
  | zero =>
    simp only [F, polyPow1, im, inn, add_zero, one_mul]
  | succ a ih => rw [fl, ih, ih, fl, fl]; ring

def B (k n : ℕ) := F k k n

lemma bs (k n : ℕ) : B (k+1) n = B k n - B k (n+2) := by
  unfold B
  rw [fl, fr, fr]
  ring

lemma bz (n : ℕ) : B 0 n = if n % 2 = 0 then 2 / ((n:ℚ)+1) else 0 := by
  simp [B, F, polyPow1, I, intMinusOneOneAux, polyMul1, polyScale1, polyAdd1]

lemma bo (k n : ℕ) (h : n % 2 = 1) : B k n = 0 := by
  induction k generalizing n with
  | zero => rw [bz, if_neg (by omega)]
  | succ k ih => rw [bs, ih n h, ih _ (by omega), sub_zero]

lemma br (k n : ℕ) :
    ((n:ℚ)+3+2*k) * B k (n+2) = (n+1 : ℚ) * B k n := by
  induction k generalizing n with
  | zero =>
    rw [bz, bz, show (n+2)%2 = n%2 by omega]
    push_cast
    split <;> field_simp <;> ring
  | succ k ih =>
    rw [bs, bs]
    have h := ih (n+2)
    push_cast at h ⊢
    linear_combination ih n - h

lemma bp (k : ℕ) : 0 < B k 0 := by
  induction k with
  | zero => norm_num [bz]
  | succ k ih =>
    rw [bs]
    have h := br k 0
    norm_num at h
    have hp : 0 < B k (0+2) := by
      apply pos_of_mul_pos_right (h.symm ▸ ih : 0 < (3+2*(k:ℚ))*B k 2) (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) k) hp.le]

lemma prod (p : List ℚ) : listProdRat p = p.prod := by
  induction p <;> simp_all [listProdRat]

lemma ce (k : ℚ) (n : ℕ) (h : n % 2 = 0) :
    dunklCoeff1D k (n+1) = dunklCoeff1D k n * (((n:ℚ)+1)/(n+1+2*k)) := by
  unfold dunklCoeff1D
  rw [show (n+1+1)/2 = ((n+1)/2).succ by omega, List.range_succ,
    List.map_append, prod, List.prod_append, prod, List.map_singleton, List.prod_singleton,
    show 2*((n+1)/2)+1 = n+1 by omega, Nat.cast_add, Nat.cast_one]

lemma co (k : ℚ) (n : ℕ) (h : n % 2 = 1) :
    dunklCoeff1D k (n+1) = dunklCoeff1D k n := by
  unfold dunklCoeff1D
  rw [show (n+1+1)/2 = (n+1)/2 by omega]

lemma cz (k : ℚ) : dunklCoeff1D k 0 = 1 := by
  simp [dunklCoeff1D, listProdRat]

lemma moment (k n : ℕ) :
    I n (dunklWeightPoly (k+1)) = dunklCoeff1D (↑(k+1 : ℕ)) n * B k 0 := by
  change F k (k+1) n = _
  rw [fr]
  change B k n + B k (n+1) = _
  induction n with
  | zero => rw [bo k 1 (by decide), cz, one_mul, add_zero]
  | succ n ih =>
    by_cases h : n % 2 = 0
    · rw [ce _ n h, mul_right_comm, ← ih, bo k (n+1) (by omega), zero_add, add_zero]
      push_cast
      rw [← mul_div_assoc, eq_div_iff (by positivity)]
      linear_combination br k n
    · rw [co _ n (by omega), ← ih, bo k n (by omega), bo k (n+1+1) (by omega),
        zero_add, add_zero]

lemma mass (k : ℕ) : intMinusOneOne (dunklWeightPoly (k+1)) = B k 0 := by
  change I 0 _ = _
  rw [moment, cz, one_mul]

lemma mon (k n m : ℕ) (x : ℚ) :
    I m (polyMul1 (polySubstScale1Aux x m (monomial1 n)) (dunklWeightPoly (k+1))) =
    powRat x (m+n) * (dunklCoeff1D (↑(k+1 : ℕ)) (m+n) * B k 0) := by
  induction n generalizing m with
  | zero =>
    simp only [monomial1, List.replicate_zero, List.nil_append, polySubstScale1Aux,
      im, inn, moment, add_zero, one_mul]
  | succ n ih =>
    rw [show monomial1 (n+1) = 0 :: monomial1 n by simp [monomial1, List.replicate_succ],
      polySubstScale1Aux, im, ih, zero_mul, zero_mul, zero_add,
      show m+1+n = m+(n+1) by omega]

lemma mono (k n : ℕ) (x : ℚ) :
    dunklIntertwining1D (k+1) (monomial1 n) x =
      dunklCoeff1D (↑(k+1 : ℕ)) n * powRat x n := by
  unfold dunklIntertwining1D
  rw [mass, div_eq_iff (bp k).ne']
  change I 0 _ = _
  unfold polySubstScale1
  rw [mon, zero_add]
  ring

lemma allPoly (k m : ℕ) (p : List ℚ) (x : ℚ) :
    I m (polyMul1 (polySubstScale1Aux x m p) (dunklWeightPoly (k+1))) =
    powRat x m * evalPoly1 ((List.range' m p.length).zipWith
      (fun n a => dunklCoeff1D (↑(k+1 : ℕ)) n * a) p) x * B k 0 := by
  induction p generalizing m with
  | nil => simp [polySubstScale1Aux, inn, evalPoly1]
  | cons a p ih =>
    rw [polySubstScale1Aux, im, moment, ih, List.length_cons, List.range'_succ,
      List.zipWith_cons_cons, evalPoly1, powRat]
    ring

lemma evAdd (p q : List ℚ) (x : ℚ) :
    evalPoly1 (polyAdd1 p q) x = evalPoly1 p x + evalPoly1 q x := by
  induction p generalizing q with
  | nil => simp [polyAdd1, evalPoly1]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd1, evalPoly1]
    | cons b q => rw [polyAdd1, evalPoly1, ih, evalPoly1, evalPoly1]; ring

lemma evMul (p q : List ℚ) (x : ℚ) :
    evalPoly1 (polyMul1 p q) x = evalPoly1 p x * evalPoly1 q x := by
  have sc (c : ℚ) : evalPoly1 (polyScale1 c q) x = c * evalPoly1 q x := by
    unfold polyScale1
    induction q with
    | nil => simp [evalPoly1]
    | cons a q ih => rw [List.map_cons, evalPoly1, ih, evalPoly1]; ring
  induction p with
  | nil => simp [polyMul1, evalPoly1]
  | cons a p ih => rw [polyMul1, evAdd, sc, evalPoly1, ih, evalPoly1]; ring

lemma evPow (p : List ℚ) (n : ℕ) (x : ℚ) :
    evalPoly1 (polyPow1 p n) x = evalPoly1 p x ^ n := by
  induction n with
  | zero => simp [polyPow1, evalPoly1]
  | succ n ih => rw [polyPow1, evMul, ih, pow_succ']

variable {d : ℕ}

lemma pr (f : Fin d → ℚ) :
    listProdRat ((List.finRange d).map f) = ∏ i, f i := by
  rw [prod, ← List.prod_toFinset f (List.nodup_finRange d), List.toFinset_finRange]

lemma transfer (f g : Fin d → ℚ) (j : Fin d) (a b : ℚ)
    (hj : a * f j = b * g j) (ho : ∀ i, i ≠ j → f i = g i) :
    a * listProdRat ((List.finRange d).map f) =
    b * listProdRat ((List.finRange d).map g) := by
  rw [pr, pr, ← Finset.mul_prod_erase _ f (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ g (Finset.mem_univ j), ← mul_assoc, ← mul_assoc, hj]
  congr 1
  exact Finset.prod_congr rfl fun i hi => ho i (Finset.mem_erase.mp hi).1

lemma deg (α : Fin d → ℕ) : totalDeg α = ∑ i, α i := by
  have hs (l : List ℕ) : listSumNat l = l.sum := by
    induction l <;> simp_all [listSumNat]
  rw [totalDeg, hs, ← List.sum_toFinset α (List.nodup_finRange d), List.toFinset_finRange]

lemma dz (α : Fin d → ℕ) (h : totalDeg α = 0) : α = fun _ => 0 := by
  rw [deg, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  exact funext fun i => h i (Finset.mem_univ i)

lemma di (α : Fin d → ℕ) (j : Fin d) : totalDeg (incAt α j) = totalDeg α + 1 := by
  rw [deg, deg, ← Finset.add_sum_erase _ (incAt α j) (Finset.mem_univ j),
    ← Finset.add_sum_erase _ α (Finset.mem_univ j)]
  have he : ∑ i ∈ Finset.univ.erase j, incAt α j i = ∑ i ∈ Finset.univ.erase j, α i :=
    Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
  rw [he]
  simp [incAt, add_right_comm]

lemma cp (k : ℚ) (hk : 0 ≤ k) (n : ℕ) : 0 < dunklCoeff1D k n := by
  induction n with
  | zero => rw [cz]; norm_num
  | succ n ih =>
    by_cases h : n%2 = 0
    · rw [ce k n h]; positivity
    · rw [co k n (by omega)]; exact ih

lemma fp (k : ℚ) (hk : 0 ≤ k) (n : ℕ) : 0 < dunklFactor k (n+1) := by
  unfold dunklFactor
  split <;> positivity

lemma cr (k : ℚ) (hk : 0 ≤ k) (n : ℕ) :
    dunklFactor k (n+1) * dunklCoeff1D k (n+1) = ↑(n+1 : ℕ) * dunklCoeff1D k n := by
  unfold dunklFactor
  by_cases h : n%2 = 0
  · rw [if_pos (by omega), ce k n h, Nat.cast_add, Nat.cast_one]
    field_simp
  · rw [if_neg (by omega), co k n (by omega), add_zero]

lemma inter (k : Fin d → ℚ) (hk : ∀ i, 0 ≤ k i) (j : Fin d) (P : (Fin d → ℕ) → ℚ) :
    dunklOpMV k j (dunklVMV k P) = dunklVMV k (pderivMV j P) := by
  funext α
  unfold dunklOpMV dunklVMV pderivMV
  rw [← mul_assoc, ← mul_assoc, mul_comm (dunklCoeffMV k α)]
  congr 1
  unfold dunklCoeffMV
  apply transfer _ _ j
  · simpa only [incAt, if_true] using cr (k j) (hk j) (α j)
  · intro i hi; simp [incAt, hi]

lemma normOne (k : Fin d → ℚ) : dunklVMV k mvOne = mvOne := by
  funext α
  unfold dunklVMV mvOne
  split
  next h => rw [dunklCoeffMV, pr]; simp [dz α h, cz]
  next => rw [mul_zero]

lemma uniq (k : Fin d → ℚ) (hk : ∀ i, 0 ≤ k i)
    (U : ((Fin d → ℕ) → ℚ) → ((Fin d → ℕ) → ℚ))
    (sc : ∀ c P α, U (fun β => c * P β) α = c * U P α)
    (one : U mvOne = mvOne)
    (hom : ∀ m P, IsHomog d m P → IsHomog d m (U P))
    (it : ∀ j P, dunklOpMV k j (U P) = U (pderivMV j P))
    (m : ℕ) (P : (Fin d → ℕ) → ℚ) (hp : IsHomog d m P) :
    U P = dunklVMV k P := by
  induction m generalizing P with
  | zero =>
    let c := P (fun _ => 0)
    have he : P = fun β => c * mvOne β := by
      funext β
      unfold mvOne
      split
      next h => rw [mul_one, dz β h]
      next h => rw [hp β h, mul_zero]
    funext α
    rw [he, sc, one]
    have hn := congrFun (normOne k) α
    unfold dunklVMV at hn ⊢
    rw [mul_left_comm, hn]
  | succ m ih =>
    funext α
    by_cases h : totalDeg α = m+1
    · obtain ⟨j,hj⟩ : ∃ j, α j ≠ 0 := by
        by_contra! hz
        simp [deg, hz] at h
      let β := decAt α j
      have hb : incAt β j = α := by
        funext i
        by_cases hi : i = j
        · subst i; simp [incAt, β, decAt, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        · simp [incAt, β, decAt, hi]
      have hd : IsHomog d m (pderivMV j P) := by
        intro γ hg
        unfold pderivMV
        rw [hp _ (by rw [di]; omega), mul_zero]
      have he := it j P
      rw [ih _ hd, ← inter k hk] at he
      have hh := congrFun he β
      unfold dunklOpMV at hh
      rw [hb] at hh
      exact mul_left_cancel₀ (fp _ (hk j) _).ne' hh
    · rw [hom _ _ hp α h, dunklVMV, hp α h, mul_zero]

lemma reflMon (x : Fin d → ℚ) (β : Fin d → ℕ) (j : Fin d) :
    evalMonomial (flipAt x j) β = (-1 : ℚ) ^ β j * evalMonomial x β := by
  rw [← one_mul (evalMonomial _ _)]
  unfold evalMonomial
  apply transfer _ _ j
  · simp only [one_mul, flipAt, if_true]
    generalize β j = n
    induction n with
    | zero => simp [powRat]
    | succ n ih => rw [powRat, ih, powRat, pow_succ]; ring
  · intro i hi; simp [flipAt, hi]

lemma predMon (x : Fin d → ℚ) (β : Fin d → ℕ) (j : Fin d) (h : 0 < β j) :
    evalMonomial x β = x j * evalMonomial x (decAt β j) := by
  rw [← one_mul (evalMonomial _ _)]
  unfold evalMonomial
  apply transfer _ _ j
  · simp only [one_mul, decAt, if_true]
    generalize β j = n at *
    cases n with
    | zero => omega
    | succ n => rw [powRat, Nat.add_sub_cancel]
  · intro i hi; simp [decAt, hi]

lemma expDer (z : Fin d → ℚ) (j : Fin d) (α : Fin d → ℕ) :
    pderivMV j (expCoeff z) α = z j * expCoeff z α := by
  unfold pderivMV expCoeff
  apply transfer _ _ j
  · simp only [incAt, if_true, powRat, natFact, Nat.cast_mul]
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity), mul_div_assoc]
  · intro i hi; simp [incAt, hi]

end OMA.Aux_mo_95942

open OMA.S_mo_95942 OMA.Aux_mo_95942

theorem OMA.solution : type_of% @OMA.S_mo_95942.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    cases p with
    | nil => simp [intMinusOneOne, derivPoly1, intMinusOneOneAux, evalPoly1]
    | cons a p =>
      simp only [intMinusOneOne, derivPoly1, ft, evalPoly1]
      norm_num
  · rintro (_|k) hk
    · omega
    refine ⟨?_, by rw [mass]; exact bp k, ?_, mono k⟩
    · intro t h₁ h₂
      rw [dunklWeightPoly, evMul, evPow, evPow]
      apply mul_nonneg <;> apply pow_nonneg <;> simp [evalPoly1] <;> linarith
    · intro x
      simpa [monomial1, cz, powRat] using mono k 0 x
  · intro d k j β x hx
    rw [reflMon, dunklFactor]
    by_cases h : β j % 2 = 1
    · have hp : 0 < β j := by omega
      rw [if_pos h, if_pos hp, (Nat.odd_iff.mpr h).neg_one_pow, predMon x β j hp]
      field_simp
      ring
    · rw [if_neg h, (Nat.even_iff.mpr (show β j % 2 = 0 by omega)).neg_one_pow]
      simp
  · intro d k i j P
    by_cases h : i = j
    · subst i; rfl
    have hc (α : Fin d → ℕ) : incAt (incAt α i) j = incAt (incAt α j) i := by
      funext l
      unfold incAt
      split_ifs <;> rfl
    funext α
    unfold dunklOpMV
    rw [hc]
    simp only [incAt, if_neg h, if_neg (Ne.symm h)]
    ring
  · intro d k hk
    have hn (α : Fin d → ℕ) : dunklCoeffMV k α ≠ 0 := by
      rw [dunklCoeffMV, pr]
      exact (Finset.prod_pos fun i _ => cp _ (hk i) _).ne'
    refine ⟨normOne k, ?_, inter k hk, ⟨?_, ?_⟩, ?_⟩
    · intro m P hp α h
      rw [dunklVMV, hp α h, mul_zero]
    · intro P Q h
      exact funext fun α => mul_left_cancel₀ (hn α) (congrFun h α)
    · intro Q
      refine ⟨fun α => Q α / dunklCoeffMV k α, ?_⟩
      funext α
      exact mul_div_cancel₀ _ (hn α)
    · intro U _ sc one hom it
      exact uniq k hk U sc one hom it
  · rintro (_|k) hk p x
    · omega
    unfold dunklIntertwining1D evalDunklV1
    rw [mass, eq_div_iff (bp k).ne', List.range_eq_range']
    simpa only [powRat, one_mul, I, polySubstScale1, intMinusOneOne] using
      (allPoly k 0 p x).symm
  · intro d k hk z j α
    unfold dunklKernel
    rw [inter k hk, dunklVMV, expDer, dunklVMV, mul_left_comm]

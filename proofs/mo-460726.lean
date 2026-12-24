import OMAStatements.S_mo_460726

-- Problem: mo-460726
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_460726
open scoped Classical

private theorem rowSolve (b : ℕ) (hb : 2 ≤ b) (m y A u : ℂ) (hm : m ≠ 0)
    (h : branch b m y = A * u^4) (t : ℂ) :
    ∃ s v : ℂ, m * (((4*b : ℕ) • y^(4*b-1)) * s) - A * ((4 • u^3) * v) = t := by
  by_cases hy : y = 0
  · have hu : A * u^4 ≠ 0 := by
      rw [← h, branch, hy, zero_pow (show 4*b ≠ 0 by omega)]
      simpa using hm
    have hA : A ≠ 0 := left_ne_zero_of_mul hu
    have hu' : u ≠ 0 := fun e => hu (by simp [e])
    have hv : (4 • u^3 : ℂ) ≠ 0 := by
      rw [nsmul_eq_mul]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hu')
    refine ⟨0, (-t / A) / (4 • u^3), ?_⟩
    rw [mul_zero, mul_zero, mul_div_cancel₀ _ hv, mul_div_cancel₀ _ hA, zero_sub, neg_neg]
  · have hs : ((4*b : ℕ) • y^(4*b-1)) ≠ 0 := by
      rw [nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hy)
    refine ⟨(t / m) / ((4*b : ℕ) • y^(4*b-1)), 0, ?_⟩
    rw [mul_zero, mul_zero, sub_zero, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hm]

private theorem smoothChart (a b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (l m n : ℂ) (hm : m ≠ 0) (hn : n ≠ 0) (p : Point)
    (hp : chart a b c l m n p = 0) :
    Function.Surjective (fderiv ℂ (chart a b c l m n) p) := by
  intro t
  obtain ⟨s, v, hsv⟩ := rowSolve b hb m (p 1) (branch a l (p 0)) (p 3) hm
    (sub_eq_zero.mp (congrArg Prod.fst hp)) t.1
  obtain ⟨r, w, hrw⟩ := rowSolve c hc n (p 2) (branch a l (p 0)) (p 4) hn
    (sub_eq_zero.mp (congrArg Prod.snd hp)) t.2
  -- Freeze the shared base coordinate so the two rows vary independently.
  refine ⟨![0,s,r,v,w], ?_⟩
  have D (i : Fin 5) := hasFDerivAt_apply (𝕜 := ℂ) i p
  have Db (i : Fin 5) (k : ℕ) (q : ℂ) :=
    (((D i).pow (4*k)).sub_const 1).const_mul q
  have h₁ := (Db 1 b m).sub ((Db 0 a l).mul ((D 3).pow 4))
  have h₂ := (Db 2 c n).sub ((Db 0 a l).mul ((D 4).pow 4))
  unfold chart branch
  erw [(h₁.prodMk h₂).fderiv]
  apply Prod.ext
  · simpa [branch] using hsv
  · simpa [branch] using hrw

private theorem sections (d : Fin 3 → ℕ) (hd : ∀ i, 2 ≤ d i) :
    (∀ i j, 1 ≤ exponent d j i) ∧ (fun _ => 1) ∈ canonicalSections d ∧
      ∀ j, (fun p => p j) ∈ canonicalSections d := by
  have e : ∀ i j, 1 ≤ exponent d j i := by
    intro i j
    have := hd i
    unfold exponent
    split <;> omega
  have base (j : Fin 3) : (fun p : Point => p j.castSucc.castSucc) ∈ canonicalSections d := by
    refine ⟨0, fun i => if i = j then 1 else 0, fun i => ?_, fun p => ?_⟩
    · dsimp only
      split
      · exact e i 0
      · exact Nat.zero_le _
    · simp
  have fiber (j : Fin 3) : (fun p : Point => ![1,p 3,p 4] j) ∈ canonicalSections d := by
    exact ⟨j, fun _ => 0, fun _ => Nat.zero_le _, fun p => by simp⟩
  refine ⟨e, fiber 0, ?_⟩
  intro j
  fin_cases j
  · exact base 0
  · exact base 1
  · exact base 2
  · exact fiber 1
  · exact fiber 2

private theorem unitCount (k : ℕ) (hk : 0 < k) :
    Nat.card {x : ℂ // x ^ k = 1} = k := by
  calc
    _ = Nat.card ↥(Polynomial.nthRootsFinset k (1 : ℂ)) :=
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl ℂ) fun _ =>
        (Polynomial.mem_nthRootsFinset hk 1).symm)
    _ = k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Complex.isPrimitiveRoot_exp k hk.ne').card_nthRootsFinset

private theorem zeroCount (a : ℕ) (ha : 2 ≤ a) : zeros a = 4*a := by
  simpa [zeros, branch, sub_eq_zero] using unitCount (4*a) (by omega)

private theorem fourthCount (A B : ℂ) (hA : A ≠ 0) :
    Nat.card {x : ℂ // B = A * x^4} = if B = 0 then 1 else 4 := by
  split
  next h =>
    subst B
    simp [eq_comm (a := (0 : ℂ)), hA]
  next h =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (B / A) (show 0 < 4 by decide)
    have hr0 : r ≠ 0 := fun e => div_ne_zero h hA (by rw [← hr, e]; norm_num)
    symm
    refine (unitCount 4 (by decide)).symm.trans ?_
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.mulRight₀ r hr0) ?_
    intro x
    change x^4 = 1 ↔ B = A * (x * r)^4
    rw [mul_pow, hr, show A * (x^4 * (B / A)) = x^4 * B by field_simp]
    exact ⟨fun e => by rw [e, one_mul], fun e => mul_right_cancel₀ h (by rw [one_mul, ← e])⟩

private theorem sheetCount (A B C : ℂ) (hA : A ≠ 0) :
    Nat.card (sheet A B C) =
      (if B = 0 then 1 else 4) * (if C = 0 then 1 else 4) := by
  unfold sheet
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd
    (p := fun x : ℂ => B = A * x^4) (q := fun x : ℂ => C = A * x^4)),
    Nat.card_prod, fourthCount A B hA, fourthCount A C hA]

private theorem stratCount (d : ℕ) (hd : 2 ≤ d) :
    stratified 2 2 d = 512 - 64*(d : ℤ) := by
  unfold stratified
  rw [zeroCount 2 le_rfl, zeroCount d hd]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
private theorem intersection (A : Type) [CommRing A] (x y z h d : A)
    (hx : x^2 = 0) (hy : y^2 = 0) (hz : z^2 = 0)
    (hr : (h+2*x)*(h+2*y)*(h+d*z) = 0) :
    fundamental 2 2 d x y z h * tangentTop 2 2 d x y z h = (512-64*d)*h^2*x*y*z ∧
    fundamental 2 2 d x y z h * canonical 2 2 d x y z h ^ 3 = (4544*d-3072)*h^2*x*y*z := by
  unfold fundamental tangentTop canonical
  dsimp only
  have hx3 : x^3 = 0 := by rw [pow_succ, hx, zero_mul]
  have hy3 : y^3 = 0 := by rw [pow_succ, hy, zero_mul]
  have hz3 : z^3 = 0 := by rw [pow_succ, hz, zero_mul]
  have hx4 : x^4 = 0 := by rw [pow_succ, hx3, zero_mul]
  have hy4 : y^4 = 0 := by rw [pow_succ, hy3, zero_mul]
  have hz4 : z^4 = 0 := by rw [pow_succ, hz3, zero_mul]
  -- Subtract the indicated multiple of the bundle relation. Each remaining
  -- monomial contains a square of one of the three base classes.
  constructor
  · linear_combination (norm := (ring_nf; simp [hx, hy, hz, hx3, hy3, hz3]))
      (448*d*h*z - 64*d*(x+y)*z - 192*h^2 + 608*h*(x+y) - 288*h*z -
        64*x*y + 64*(x+y)*z) * hr
  · linear_combination (norm := (ring_nf; simp [hx, hy, hz, hx3, hy3, hz3, hx4, hy4, hz4]))
      (144*d*h*z + 1152*d*(x+y)*z + 16*h^2 + 192*h*(x+y) - 96*h*z +
        1536*x*y - 768*(x+y)*z) * hr

theorem OMA.solution : type_of% @OMA.S_mo_460726.main := by
  have h2 : stratified 2 2 2 = 384 := by
    rw [stratCount 2 le_rfl]
    norm_num
  refine ⟨fun a b c _ hb hc l m n _ hm hn =>
    smoothChart a b c hb hc l m n hm hn, sections, zeroCount, sheetCount,
    stratCount, intersection, h2, ?_, ?_⟩
  · rw [h2]
    norm_num
  · rw [stratCount 8 (by decide)]
    norm_num


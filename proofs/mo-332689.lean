import OMAStatements.S_mo_332689

open OMA.S_mo_332689 Matrix

namespace OMA.P_mo_332689

variable {K : Type} [Field K] [CharP K 2]

lemma adj_mul (A B : Mat K) : adj (A * B) = adj B * adj A := by
  unfold adj
  rw [Matrix.map_mul, transpose_mul]

lemma adj_one : adj (1 : Mat K) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [adj, Matrix.one_apply, frobenius_def, h, Ne.symm]

lemma adj_diag (d : Fin 3 → K) :
    adj (diagonal d) = diagonal (fun i => d i ^ 2) := by
  ext i j
  by_cases h : i = j <;> simp [adj, diagonal_apply, frobenius_def, h, Ne.symm]

lemma invs (B : Mat K) (h : B.det ≠ 0) :
    B * B⁻¹ = 1 ∧ B⁻¹ * B = 1 :=
  ⟨mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)⟩

lemma conj_mul (B D E : Mat K) (h : B.det ≠ 0) :
    conjugate B (D * E) = conjugate B D * conjugate B E := by
  simp [conjugate, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)]

lemma conj_one (B : Mat K) (h : B.det ≠ 0) : conjugate B 1 = 1 := by
  simp [conjugate, (invs B h).1]

lemma conj_inj (B : Mat K) (h : B.det ≠ 0) : Function.Injective (conjugate B) := by
  intro D E he
  have hh := congrArg (fun X => B⁻¹ * X * B) he
  simpa [conjugate, mul_assoc, (invs B h).2, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)] using hh

lemma conj_surj (B X : Mat K) (h : B.det ≠ 0) :
    conjugate B (B⁻¹ * X * B) = X := by
  simp [conjugate, mul_assoc, (invs B h).1, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)]

lemma conj_det (B D : Mat K) (h : B.det ≠ 0) :
    (conjugate B D).det = D.det := by
  have hh := congrArg Matrix.det (invs B h).1
  simp only [det_mul, det_one] at hh
  simp only [conjugate, det_mul]
  rw [mul_right_comm, hh, one_mul]

lemma adj_conj (B D : Mat K) (h : B.det ≠ 0) :
    adj (conjugate B D) = adj B⁻¹ * adj D * adj B := by
  simp [conjugate, adj_mul, mul_assoc]

lemma sandwich (B D E : Mat K) (h : B.det ≠ 0)
    (he : adj (conjugate B D) * conjugate B E = 1) :
    adj D * (adj B * B) * E = adj B * B := by
  have hi := congrArg adj (invs B h).2
  rw [adj_mul, adj_one] at hi
  have hh := congrArg (fun X => adj B * X * B) he
  rw [adj_conj B D h] at hh
  have hi' (T : Mat K) : adj B * (adj B⁻¹ * T) = T := by rw [← mul_assoc, hi, one_mul]
  simpa [conjugate, mul_assoc, hi', (invs B h).2] using hh

lemma sandwich_rev (B D E : Mat K) (h : B.det ≠ 0)
    (he : adj D * (adj B * B) * E = adj B * B) :
    adj (conjugate B D) * conjugate B E = 1 := by
  have hi := congrArg adj (invs B h).1
  rw [adj_mul, adj_one] at hi
  have hh := congrArg (fun X => adj B⁻¹ * X * B⁻¹) he
  rw [adj_conj B D h]
  simpa [conjugate, mul_assoc, hi, (invs B h).1] using hh

lemma pm_apply (p : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (p.permMatrix K) i j = if p i = j then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

lemma pm_left (p : Equiv.Perm (Fin 3)) (D : Mat K) (i j : Fin 3) :
    (p.permMatrix K * D) i j = D (p i) j := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  rfl

lemma pm_right (p : Equiv.Perm (Fin 3)) (D : Mat K) (i j : Fin 3) :
    (D * p.permMatrix K) i j = D i (p.symm j) := by
  rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  rfl

lemma diag_of_off (D : Mat K) (h : ∀ i j, i ≠ j → D i j = 0) :
    D = diagonal (fun i => D i i) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp
  · simp [diagonal_apply, hij, h i j hij]

lemma nonzero_diag (d : Fin 3 → K) (h : ∏ i, d i = 1) (i : Fin 3) :
    d i ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mp (h ▸ one_ne_zero) i (Finset.mem_univ i)

lemma stab (B : Mat K) (p : Equiv.Perm (Fin 3)) (h : B.det ≠ 0)
    (hp : adj B * B = p.permMatrix K) : stable (torus B) := by
  intro X Y hx hy hxy
  obtain ⟨D,rfl⟩ : ∃ D, X = conjugate B D := ⟨B⁻¹ * X * B, (conj_surj B X h).symm⟩
  obtain ⟨E,rfl⟩ : ∃ E, Y = conjugate B E := ⟨B⁻¹ * Y * B, (conj_surj B Y h).symm⟩
  have hh := sandwich B D E h hxy
  rw [hp] at hh
  constructor
  · rintro ⟨d,hd,he⟩
    have he' := conj_inj B h he
    subst D
    rw [adj_diag, mul_assoc] at hh
    have he0 : ∀ i j, i ≠ j → E i j = 0 := by
      intro i j hij
      have hh' := congrArg (fun M : Mat K => M (p.symm i) j) hh
      simp [diagonal_mul, pm_left, pm_apply, hij] at hh'
      exact hh'.resolve_left (nonzero_diag d hd _)
    refine ⟨fun i => E i i, ?_, congrArg (conjugate B) (diag_of_off E he0)⟩
    rw [conj_det B E h, diag_of_off E he0, det_diagonal] at hy
    exact hy
  · rintro ⟨d,hd,he⟩
    have he' := conj_inj B h he
    subst E
    have he0 : ∀ i j, i ≠ j → D i j = 0 := by
      intro i j hij
      have hh' := congrArg (fun M : Mat K => M j (p i)) hh
      simp [mul_diagonal, pm_right, pm_apply, adj, frobenius_def, hij, Ne.symm hij] at hh'
      exact hh'.resolve_right (nonzero_diag d hd _)
    refine ⟨fun i => D i i, ?_, congrArg (conjugate B) (diag_of_off D he0)⟩
    rw [conj_det B D h, diag_of_off D he0, det_diagonal] at hx
    exact hx

lemma rat_diag (B : Mat K) (p : Equiv.Perm (Fin 3)) (h : B.det ≠ 0)
    (hp : adj B * B = p.permMatrix K) (d : Fin 3 → K)
    (hr : rational (conjugate B (diagonal d))) (i : Fin 3) :
    d i ^ 2 * d (p i) = 1 := by
  have hh := sandwich B _ _ h hr.2
  rw [hp, adj_diag, mul_assoc] at hh
  have he := congrArg (fun M : Mat K => M i (p i)) hh
  simpa [diagonal_mul, pm_left, pm_apply] using he

lemma scalar_conj (B : Mat K) (h : B.det ≠ 0) (a : K) :
    conjugate B (diagonal (fun _ => a)) = diagonal (fun _ => a) := by
  have hh : B * diagonal (fun _ => a) = diagonal (fun _ => a) * B := by
    ext i j
    simp [mul_diagonal, diagonal_mul, mul_comm]
  rw [conjugate, hh, mul_assoc, (invs B h).1, mul_one]

def permB : Equiv.Perm (Fin 3) := Fin.cycleRange 1
def permC : Equiv.Perm (Fin 3) := Fin.cycleRange 2

lemma pB (i : Fin 3) : permB i = ![1,0,2] i := by
  fin_cases i <;> decide

lemma pC (i : Fin 3) : permC i = ![1,2,0] i := by
  fin_cases i <;> decide

lemma const_diag (p : Equiv.Perm (Fin 3)) (hp : p = permB ∨ p = permC)
    (d : Fin 3 → K) (hd : ∏ i, d i = 1) (hr : ∀ i, d i ^ 2 * d (p i) = 1) :
    d = fun _ => d 0 := by
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  simp only [Fin.prod_univ_three] at hd
  rcases hp with rfl | rfl
  · simp [pB] at h0 h1 h2
    have e1 : d 1 = d 0 := by
      apply mul_right_cancel₀ (mul_ne_zero (nonzero_diag d (by simpa [Fin.prod_univ_three] using hd) 0) (nonzero_diag d (by simpa [Fin.prod_univ_three] using hd) 1))
      linear_combination h1 - h0
    have e2 : d 2 = d 0 := by
      rw [e1] at hd h0
      apply mul_right_cancel₀ (pow_ne_zero 2 (nonzero_diag d (by simpa [Fin.prod_univ_three, e1] using hd) 0))
      linear_combination hd - h0
    funext i; fin_cases i <;> simp_all
  · simp [pC] at h0 h1 h2
    have e2 : d 2 = d 0 := by
      apply mul_right_cancel₀ (mul_ne_zero (nonzero_diag d (by simpa [Fin.prod_univ_three] using hd) 0) (nonzero_diag d (by simpa [Fin.prod_univ_three] using hd) 1))
      linear_combination hd - h0
    have e1 : d 1 = d 0 := by
      apply mul_right_cancel₀ (mul_ne_zero (nonzero_diag d (by simpa [Fin.prod_univ_three] using hd) 1) (nonzero_diag d (by simpa [Fin.prod_univ_three] using hd) 2))
      linear_combination h1 - hd
    funext i; fin_cases i <;> simp_all

lemma same_rat (B C : Mat K) (hb : B.det ≠ 0) (hc : C.det ≠ 0)
    (hB : adj B * B = permB.permMatrix K) (hC : adj C * C = permC.permMatrix K) :
    {X | X ∈ torus B ∧ rational X} = {X | X ∈ torus C ∧ rational X} := by
  ext X
  change (X ∈ torus B ∧ rational X) ↔ (X ∈ torus C ∧ rational X)
  constructor
  · rintro ⟨⟨d,hd,rfl⟩,hr⟩
    have he := const_diag permB (Or.inl rfl) d hd (rat_diag B permB hb hB d hr)
    exact ⟨⟨d,hd, by rw [he, scalar_conj B hb, scalar_conj C hc]⟩,hr⟩
  · rintro ⟨⟨d,hd,rfl⟩,hr⟩
    have he := const_diag permC (Or.inr rfl) d hd (rat_diag C permC hc hC d hr)
    exact ⟨⟨d,hd, by rw [he, scalar_conj B hb, scalar_conj C hc]⟩,hr⟩

end OMA.P_mo_332689

open OMA.P_mo_332689

namespace OMA.P_mo_332689

variable {K : Type} [Field K] [CharP K 2]

lemma special (B C : Mat K) (hb : B.det ≠ 0) (hc : C.det ≠ 0)
    (hB : adj B * B = permB.permMatrix K) (hC : adj C * C = permC.permMatrix K)
    (w : K) (hw : w ^ 3 = 1) (hn : w ≠ 1) :
    ¬ ∃ g : Mat K, rational g ∧ ∀ X : Mat K,
          X ∈ torus B ↔ conjugate g X ∈ torus C := by
  intro ⟨g,hg,hgc⟩
  let d : Fin 3 → K := ![w,w^2,1]
  let X := conjugate B (diagonal d)
  have hd : ∏ i, d i = 1 := by
    simp [Fin.prod_univ_three, d, ← pow_succ', hw, pow_succ]
    linear_combination hw
  have hX : X ∈ torus B := ⟨d,hd,rfl⟩
  have hXX : adj X * (X * X) = 1 := by
    change adj (conjugate B (diagonal d)) * (conjugate B (diagonal d) * conjugate B (diagonal d)) = 1
    rw [← conj_mul B _ _ hb, diagonal_mul_diagonal]
    apply sandwich_rev B _ _ hb
    rw [hB, adj_diag, mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal_mul, pm_apply, pm_left, pB, d, diagonal_apply] <;> ring_nf <;> linear_combination (w^3+1) * hw
  have hg0 : g.det ≠ 0 := by simp [hg.1]
  have hginv : adj g = g⁻¹ := by
    have h := congrArg (fun M => M * g⁻¹) hg.2
    simpa [mul_assoc, (invs g hg0).1] using h
  have hginv' : adj g⁻¹ = g := by
    have h := congrArg adj (invs g hg0).2
    rw [adj_mul, adj_one, hginv] at h
    have h' := congrArg (fun M => g * M) h
    simpa [← mul_assoc, (invs g hg0).1] using h'
  obtain ⟨e,he,heq⟩ := (hgc X).mp hX
  have hY : adj (conjugate g X) * (conjugate g X * conjugate g X) = 1 := by
    rw [adj_conj g X hg0, hginv, hginv', ← conj_mul g _ _ hg0]
    change conjugate g (adj X) * conjugate g (X * X) = 1
    rw [← conj_mul g _ _ hg0, hXX, conj_one g hg0]
  rw [heq, ← conj_mul C _ _ hc, diagonal_mul_diagonal] at hY
  have hh := sandwich C _ _ hc hY
  rw [hC, adj_diag, mul_assoc] at hh
  have hrel (i : Fin 3) : (e i * e (permC i)) ^ 2 = 1 := by
    have h := congrArg (fun M : Mat K => M i (permC i)) hh
    rw [mul_pow]
    simpa [diagonal_mul, pm_apply, pm_left, pow_two] using h
  have hrel' (i : Fin 3) : e i * e (permC i) = 1 := by
    apply (frobenius K 2).injective
    simpa [frobenius_def] using hrel i
  have hz0 := hrel' 0
  have hz1 := hrel' 1
  have hz2 := hrel' 2
  simp [pC] at hz0 hz1 hz2
  simp only [Fin.prod_univ_three] at he
  have e2 : e 2 = 1 := by rw [hz0, one_mul] at he; exact he
  have e1 : e 1 = 1 := by simpa [e2] using hz1
  have e0 : e 0 = 1 := by simpa [e1] using hz0
  have ee : e = fun _ => 1 := by funext i; fin_cases i <;> assumption
  have heg : conjugate g X = 1 := by rw [heq, ee, diagonal_one, conj_one C hc]
  have hX1 := conj_inj g hg0 (heg.trans (conj_one g hg0).symm)
  change conjugate B (diagonal d) = 1 at hX1
  have hh' := conj_inj B hb (hX1.trans (conj_one B hb).symm)
  exact hn (by simpa [d, Matrix.one_apply] using congrArg (fun M : Mat K => M 0 0) hh')

lemma root_sum (w : K) (hw : w ^ 3 = 1) (hn : w ≠ 1) : 1 + w + w ^ 2 = 0 := by
  apply (mul_eq_zero.mp (show (w-1)*(1+w+w^2)=0 by linear_combination hw)).resolve_left
  exact sub_ne_zero.mpr hn

lemma gramB (w : K) (hw : w ^ 3 = 1) (hn : w ≠ 1) :
    adj (!![1,w,0;1,w^2,0;0,0,1] : Mat K) * !![1,w,0;1,w^2,0;0,0,1] = permB.permMatrix K := by
  have hsum := root_sum w hw hn
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h4 : w ^ 4 = w := by linear_combination w * hw
  have h6 : w ^ 6 = 1 := by rw [show (6 : ℕ) = 3*2 by decide, pow_mul, hw, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, frobenius_def, Matrix.mul_apply, Fin.sum_univ_three, pm_apply, pB] <;>
    ring_nf <;> simp_all [h2, h4, h6] <;> first | linear_combination hsum | linear_combination hsum - h2 | linear_combination -hsum + h2 | linear_combination -hsum | linear_combination h2 | linear_combination -h2

lemma gramC (t : K) (ht : t ^ 9 = 1) (hn : t ^ 3 ≠ 1) :
    adj (!![1,1,1;t,t^7,t^4;t^2,t^14,t^8] : Mat K) * !![1,1,1;t,t^7,t^4;t^2,t^14,t^8] = permC.permMatrix K := by
  have hsum : 1 + t ^ 3 + t ^ 6 = 0 := by
    simpa [← pow_mul] using root_sum (t^3) (by rw [← pow_mul]; exact ht) hn
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : K) = 1 := by linear_combination h2
  have hp (n m k : ℕ) (h : n = m + 9*k) : t ^ n = t ^ m := by
    rw [h, pow_add, pow_mul, ht, one_pow, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, frobenius_def, Matrix.mul_apply, Fin.sum_univ_three, pm_apply, pC] <;>
    ring_nf <;> simp_all [hp 9 0 1 rfl, hp 18 0 2 rfl, hp 27 0 3 rfl, hp 36 0 4 rfl,
      hp 15 6 1 rfl, hp 30 3 3 rfl, hp 21 3 2 rfl, hp 42 6 4 rfl,
      hp 12 3 1 rfl, hp 24 6 2 rfl, hp 6 6 0 rfl, hp 3 3 0 rfl] <;>
    first | linear_combination hsum | linear_combination hsum - h2 | linear_combination -hsum + h2 | linear_combination -hsum | linear_combination h2 | linear_combination -h2

lemma gram_det (B : Mat K) (p : Equiv.Perm (Fin 3)) (h : adj B * B = p.permMatrix K) :
    B.det ≠ 0 := by
  intro hz
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_permutation] at he
  rcases Int.units_eq_one_or p.sign with hs | hs <;> simp [hs] at he

end OMA.P_mo_332689

theorem OMA.solution : type_of% @OMA.S_mo_332689.main := by
  intro K _ _ _
  letI : NeZero (9 : K) := ⟨by
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    have h9 : (9 : K) = 1 := by linear_combination 4*h2
    rw [h9]; exact one_ne_zero⟩
  obtain ⟨t,ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 9
  let w := t ^ 3
  have hw : w ^ 3 = 1 := by change (t^3)^3=1; rw [← pow_mul]; exact ht.pow_eq_one
  have hn : w ≠ 1 := ht.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  let B : Mat K := !![1,w,0;1,w^2,0;0,0,1]
  let C : Mat K := !![1,1,1;t,t^7,t^4;t^2,t^14,t^8]
  have hB := gramB w hw hn
  have hC := gramC t ht.pow_eq_one hn
  have hb := gram_det B permB hB
  have hc := gram_det C permC hC
  exact ⟨B,C,hb,hc,stab B permB hb hB,stab C permC hc hC,same_rat B C hb hc hB hC,special B C hb hc hB hC w hw hn⟩

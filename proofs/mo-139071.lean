import OMAStatements.S_mo_139071
import Mathlib

open MvPolynomial Finset Equiv

theorem OMA.solution : type_of% @OMA.S_mo_139071.main := by
  classical
  intro R _ _ h₂ n p hp
  let col (i j k : Fin n) : Fin n := if k = j then i else k
  have hfd : ∀ (i j : Fin n) (q : MvPolynomial (Fin n) R), X j - X i ∣ q - rename (col i j) q := fun i j q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, add_sub_add_comm]; exact dvd_add ha hb
    | mul_X a k ha =>
      rw [map_mul, rename_X]
      exact dvd_mul_sub_mul ha (by by_cases hk : k = j <;> simp [col, hk])
  have hcz : ∀ {i j : Fin n}, i < j → rename (col i j) p = 0 := fun {i j} hij => by
    have he : col i j ∘ swap i j = col i j := funext (apply_swap_eq_self (by simp [col]))
    have hh := congrArg (rename (col i j) (R := R)) (by simpa [Perm.sign_swap hij.ne] using hp (swap i j))
    rw [rename_rename, he, map_neg] at hh
    exact (mul_eq_zero.1 (show (2 : MvPolynomial (Fin n) R) * rename (col i j) p = 0 by linear_combination hh)).resolve_left
      (by simpa only [map_ofNat] using (C_ne_zero (σ := Fin n)).2 h₂)
  have hpd : ∀ s : Finset (Fin n × Fin n), (∀ b ∈ s, b.1 < b.2) →
      (∏ b ∈ s, (X b.2 - X b.1 : MvPolynomial (Fin n) R)) ∣ p := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rcases b with ⟨i, j⟩; intro hs
      have hrest : ∀ c ∈ s, c.1 < c.2 := fun c hc => hs c (mem_insert_of_mem hc)
      have hij : i < j := hs (i, j) (mem_insert_self ..)
      obtain ⟨q, hq⟩ := ih hrest
      have hh := hcz hij; rw [hq, map_mul, map_prod] at hh
      have hn : (∏ b ∈ s, rename (col i j) (X b.2 - X b.1 : MvPolynomial (Fin n) R)) ≠ 0 :=
        prod_ne_zero_iff.2 fun ⟨u, v⟩ hbs => by
          rw [map_sub, rename_X, rename_X]; refine sub_ne_zero.2 (X_injective.ne ?_)
          have huv : u < v := hrest (u, v) hbs; have hne : (u, v) ≠ (i, j) := fun h => hb (h ▸ hbs)
          by_cases hv : v = j <;> by_cases hu : u = j <;> simp [col, hv, hu]
          · exact huv.ne (hu.trans hv.symm)
          · exact fun h => hne (Prod.ext h.symm hv)
          · exact (hij.trans (hu ▸ huv)).ne'
          · exact huv.ne'
      obtain ⟨t, ht⟩ : X j - X i ∣ q := by simpa [(mul_eq_zero.1 hh).resolve_left hn] using hfd i j q
      exact ⟨t, by rw [prod_insert hb, hq, ht]; ring⟩
  let s := (univ : Finset (Fin n × Fin n)).filter fun b => b.1 < b.2
  have hprod := prod_finset_product' (β := MvPolynomial (Fin n) R) s univ Ioi
    (fun b => by simp [s]) (f := fun i j => X j - X i)
  obtain ⟨q, hq⟩ := hpd s (fun b hb => (mem_filter.1 hb).2)
  rw [hprod] at hq
  refine ⟨q, fun σ => ?_, hq⟩
  rw [← Matrix.det_vandermonde] at hq
  set D := (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) R)).det
  have hD : rename σ D = σ.sign • D := by
    change (rename σ (R := R)).toRingHom _ = _; rw [RingHom.map_det]
    have : (rename σ (R := R)).toRingHom.mapMatrix (Matrix.vandermonde X) =
        (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) R)).submatrix σ id := by
      ext i j; simp [Matrix.vandermonde_apply]
    rw [this, Matrix.det_permute]; simp [Units.smul_def, D]
  have hh := hp σ; rw [hq, map_mul, hD] at hh
  change (σ.sign • D) * rename σ q = σ.sign • (D * q) at hh
  rw [smul_mul_assoc] at hh
  exact mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.2 X_injective) (MulAction.injective σ.sign hh)

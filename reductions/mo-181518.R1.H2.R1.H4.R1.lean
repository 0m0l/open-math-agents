import OMAReductions.R_mo_181518_R1_H2_R1

open MvPolynomial Finset Function Equiv Matrix

namespace OMA.R_mo_181518_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
  let A := MvPolynomial (Fin m) ℂ; let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
  let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
  | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
  (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
  let cR (v : Fin (K + 1)) : R := ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1
  let SymP {S : Type} [CommRing S] (u : I → S) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
  let SL (S : Type) [CommRing S] (p : ℤ) : Set (I → S) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ (-p).toNat → u f = 0) ∧ SymP u} else {0}
  let HomL (S : Type) [CommRing S] (c : Fin (K + 1) → S) (q : ℤ) : Set (Matrix I I S) := {α |
  (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - q → α f' f = 0) ∧
  (∀ f, SymP (α · f)) ∧ (∀ f', SymP (α f')) ∧ ∀ f g, ∑ v, c v * α (Fin.cons (.inr v) g) f = 0}
  let dH (S : Type) [CommRing S] (MS : Matrix I I S) (q : ℤ) (α : Matrix I I S) := MS * α - (-1 : S) ^ q.natAbs • (α * MS)
  ∃ Φ : ∀ _ : ℤ, (I → R) →ₗ[R] Matrix I I R,
  (∀ p f f' g, (Φ p (Pi.single f 1) f' g).IsHomogeneous ((b + 1) * a)) ∧
  (∀ p u, u ∈ SL R p → Φ p u ∈ HomL R cR p ∧ dH R M p (Φ p u) = Φ (p + 1) (mulVecLin M u)) ∧
  ∀ k : Fin (m + 1), let ρ : R →ₐ[ℂ] A := aeval (k.insertNth (α := fun _ => A) 1 X)
  let MA := M.map ρ; let cA := ρ ∘ cR; let ΦA q (u : I → A) : Matrix I I A := ∑ f, u f • (Φ q (Pi.single f 1)).map ρ
  ∀ p ≤ -2, (∀ u β, u ∈ SL A (p + 1) → β ∈ HomL A cA p → mulVecLin MA u = 0 → ΦA (p + 1) u = dH A MA p β → ∃ w ∈ SL A p, u = mulVecLin MA w) ∧
  (∀ γ ∈ HomL A cA (p + 1), dH A MA (p + 1) γ = 0 → ∃ u ∈ SL A (p + 1), ∃ β ∈ HomL A cA p, mulVecLin MA u = 0 ∧ γ = ΦA (p + 1) u + dH A MA p β)

def H2 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
  let A := MvPolynomial (Fin m) ℂ; let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
  let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
  | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
  (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
  let cR (v : Fin (K + 1)) : R := ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1
  let SymP {S : Type} [CommRing S] (u : I → S) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
  let WL (S : Type) [CommRing S] (p : ℤ) : Set (I → S) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-p).toNat → u f = 0) ∧ SymP u} else {0}
  let HomL (S : Type) [CommRing S] (c : Fin (K + 1) → S) (q : ℤ) : Set (Matrix I I S) := {α |
  (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - q → α f' f = 0) ∧
  (∀ f, SymP (α · f)) ∧ (∀ f', SymP (α f')) ∧ ∀ f g, ∑ v, c v * α (Fin.cons (.inr v) g) f = 0}
  let dH (S : Type) [CommRing S] (MS : Matrix I I S) (q : ℤ) (α : Matrix I I S) := MS * α - (-1 : S) ^ q.natAbs • (α * MS)
  ∃ Φ : ∀ _ : ℤ, (I → R) →ₗ[R] Matrix I I R,
  (∀ p f f' g, (Φ p (Pi.single f 1) f' g).IsHomogeneous ((b + 1) * a)) ∧
  (∀ p u, u ∈ WL R p → Φ p u ∈ HomL R cR p ∧ dH R M p (Φ p u) = Φ (p + 1) (mulVecLin Mᵀ u)) ∧
  ∀ k : Fin (m + 1), let ρ : R →ₐ[ℂ] A := aeval (k.insertNth (α := fun _ => A) 1 X)
  let MA := M.map ρ; let cA := ρ ∘ cR; let ΦA q (u : I → A) : Matrix I I A := ∑ f, u f • (Φ q (Pi.single f 1)).map ρ
  ∀ p ≤ -2, (∀ u β, u ∈ WL A (p + 1) → β ∈ HomL A cA p → mulVecLin MAᵀ u = 0 → ΦA (p + 1) u = dH A MA p β → ∃ w ∈ WL A p, u = mulVecLin MAᵀ w) ∧
  (∀ γ ∈ HomL A cA (p + 1), dH A MA (p + 1) γ = 0 → ∃ u ∈ WL A (p + 1), ∃ β ∈ HomL A cA p, mulVecLin MAᵀ u = 0 ∧ γ = ΦA (p + 1) u + dH A MA p β)

lemma dehom_inj_homog {m : ℕ} (k : Fin (m + 1)) (d : ℕ)
    (q : MvPolynomial (Fin (m + 1)) ℂ) (hq : q.IsHomogeneous d)
    (h0 : aeval (k.insertNth (α := fun _ => MvPolynomial (Fin m) ℂ) 1 X) q = 0) : q = 0 := by
  let ρ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    aeval (k.insertNth (α := fun _ => MvPolynomial (Fin m) ℂ) 1 X)
  have hρ_mon : ∀ s : Fin (m + 1) →₀ ℕ,
      ρ (monomial s (coeff s q)) =
        monomial (Finsupp.equivFunOnFinite.symm fun j : Fin m => s (k.succAbove j)) (coeff s q) := by
    intro s
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succAbove _ k]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ext s
  rw [coeff_zero]
  by_contra hne
  have hs_mem : s ∈ q.support := mem_support_iff.mpr hne
  have hs_sum : ∑ i : Fin (m + 1), s i = d := by
    have := hq hne
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  let u : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin m => s (k.succAbove j)
  have hc0 := congrArg (coeff u) h0
  change coeff u (ρ q) = 0 at hc0
  rw [q.as_sum, map_sum, coeff_sum] at hc0
  rw [Finset.sum_eq_single s] at hc0
  · rw [hρ_mon s, coeff_monomial, if_pos rfl] at hc0
    exact hne hc0
  · intro s' hs' hne'
    rw [hρ_mon s', coeff_monomial, if_neg]
    intro heq
    apply hne'
    have hs'_sum : ∑ i : Fin (m + 1), s' i = d := by
      have := hq (mem_support_iff.mp hs')
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsucc : ∀ j : Fin m, s' (k.succAbove j) = s (k.succAbove j) := fun j => by
      have := DFunLike.congr_fun heq j
      simpa [u] using this
    ext i
    refine Fin.succAboveCases k ?_ (fun j => hsucc j) i
    have h1 := Fin.sum_univ_succAbove s' k
    have h2 := Fin.sum_univ_succAbove s k
    have hsum_eq : ∑ j : Fin m, s' (k.succAbove j) = ∑ j : Fin m, s (k.succAbove j) :=
      Finset.sum_congr rfl fun j _ => hsucc j
    omega
  · intro hnot; exact absurd hs_mem hnot

lemma exists_homog_lift {m : ℕ} (k : Fin (m + 1)) (d : ℕ) :
    ∃ Hlin : MvPolynomial (Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ,
      (∀ p, p.totalDegree ≤ d → (Hlin p).IsHomogeneous d) ∧
      (∀ p, aeval (k.insertNth (α := fun _ => MvPolynomial (Fin m) ℂ) 1 X) (Hlin p) = p) := by
  let emb : (Fin m →₀ ℕ) → (Fin (m + 1) →₀ ℕ) := fun s =>
    Finsupp.equivFunOnFinite.symm (k.insertNth (α := fun _ => ℕ) (d - ∑ j : Fin m, s j) (fun j => s j))
  have hemb_apply : ∀ s i, emb s i = k.insertNth (α := fun _ => ℕ) (d - ∑ j : Fin m, s j) (fun j => s j) i :=
    fun s i => by simp [emb]
  let Hlin : MvPolynomial (Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
    { toFun := fun p => ∑ s ∈ p.support, monomial (emb s) (coeff s p)
      map_add' := fun p q => by
        let U := p.support ∪ q.support
        have hp : ∑ s ∈ p.support, monomial (emb s) (coeff s p) = ∑ s ∈ U, monomial (emb s) (coeff s p) :=
          Finset.sum_subset Finset.subset_union_left fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero]
        have hq : ∑ s ∈ q.support, monomial (emb s) (coeff s q) = ∑ s ∈ U, monomial (emb s) (coeff s q) :=
          Finset.sum_subset Finset.subset_union_right fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero]
        have hpq : ∑ s ∈ (p + q).support, monomial (emb s) (coeff s (p + q)) = ∑ s ∈ U, monomial (emb s) (coeff s (p + q)) :=
          Finset.sum_subset MvPolynomial.support_add fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero]
        rw [hp, hq, hpq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by rw [coeff_add, map_add]
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, smul_eq_C_mul]
        have hsp : ∑ s ∈ (C r * p).support, monomial (emb s) (coeff s (C r * p)) =
            ∑ s ∈ p.support, monomial (emb s) (coeff s (C r * p)) := by
          refine Finset.sum_subset (fun s hs => ?_) (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
          have hc := mem_support_iff.mp hs; rw [coeff_C_mul] at hc
          exact mem_support_iff.mpr (right_ne_zero_of_mul hc)
        rw [hsp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [coeff_C_mul, C_mul_monomial] }
  refine ⟨Hlin, ?_, ?_⟩
  · intro p hp
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hle : ∑ j : Fin m, s j ≤ d := by
      have h1 : (s.sum fun _ e => e) ≤ p.totalDegree := Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hs
      have h2 : ∑ j : Fin m, s j = s.sum fun _ e => e := by simp [Finsupp.sum_fintype]
      omega
    refine isHomogeneous_monomial (coeff s p) ?_
    have hsum : ∑ i : Fin (m + 1), emb s i = d := by
      rw [Fin.sum_univ_succAbove _ k]
      simp only [hemb_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      omega
    have hdeg : (emb s).degree = d := by
      change ∑ i ∈ (emb s).support, emb s i = d
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi).trans hsum
    exact hdeg
  · intro p
    dsimp only [Hlin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    conv_rhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succAbove _ k]
    simp only [hemb_apply, Fin.insertNth_apply_same, one_pow, one_mul, Fin.insertNth_apply_succAbove]

lemma coeff_deriv_monom_mul_loc {S : Type*} [CommRing S] (c d : S) (r j k : ℕ) :
    (Polynomial.derivative (Polynomial.C c * Polynomial.X ^ r) * (Polynomial.C d * Polynomial.X ^ j)).coeff k =
      if r + j = k + 1 then (r : S) * c * d else 0 := by
  cases r with
  | zero => simp
  | succ r =>
    have hder : Polynomial.derivative (Polynomial.C c * Polynomial.X ^ (r + 1)) =
        Polynomial.C (c * ((r + 1 : ℕ) : S)) * Polynomial.X ^ r := by
      rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, Polynomial.C_mul]
    rw [hder]
    have hmul : Polynomial.C (c * ((r + 1 : ℕ) : S)) * Polynomial.X ^ r * (Polynomial.C d * Polynomial.X ^ j) =
        Polynomial.C (((r + 1 : ℕ) : S) * c * d) * Polynomial.X ^ (r + j) := by
      rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul, pow_add]; ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | rfl | omega

lemma wm_mul_cR_eq_zero (a b : ℕ) (e : Fin ((b + 2) * a + b + 1)) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    let cR (v : Fin (K + 1)) : R := ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1
    ∑ v : Fin (K + 1), cR v * (let q := e.1 + 1 - v.1; if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then
      ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0) = 0 := by
  intro m K R cR
  let G : Polynomial R := ∑ j : Fin (m + 1), Polynomial.C (X j : R) * Polynomial.X ^ j.1
  have hG_gt : ∀ (n k : ℕ), m * n < k → (G ^ n).coeff k = 0 := by
    intro n; induction n with
    | zero => intro k hk; rw [pow_zero, Polynomial.coeff_one, if_neg (by omega)]
    | succ n ih =>
      intro k hk
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = k := by simpa using hx
      by_cases h1 : m * n < x.1
      · rw [ih x.1 h1, zero_mul]
      · have h2 : m < x.2 := by have : m * (n + 1) = m * n + m := Nat.mul_succ m n; omega
        have hG0 : G.coeff x.2 = 0 := by
          dsimp [G]; rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := j.2; omega)]
        rw [hG0, mul_zero]
  have hF : (∑ v : Fin (K + 1), Polynomial.C (cR v) * Polynomial.X ^ v.1) = G ^ a := by
    apply Polynomial.ext; intro k; rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < K + 1
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (K + 1))]
      · simp [cR, G]
      · intro v _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hne (Fin.ext h.symm))]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [hG_gt a k (by omega)]
      refine Finset.sum_eq_zero fun v _ => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := v.2; omega)]
  have hW0 : Polynomial.C (m : R) * Polynomial.derivative (G ^ a) * G -
      Polynomial.C (K : R) * (G ^ a) * Polynomial.derivative G = 0 := by
    cases a with
    | zero => simp [K]
    | succ a' =>
      rw [Polynomial.derivative_pow]
      have hK : (K : R) = (m : R) * ((a' + 1 : ℕ) : R) := by dsimp [K]; push_cast; ring
      rw [hK, Polynomial.C_mul, pow_succ, Nat.add_sub_cancel]
      simp only [Polynomial.C_eq_natCast]
      ring
  have hcoeff := congrArg (fun P : Polynomial R => P.coeff e.1) hW0
  rw [Polynomial.coeff_zero, ← hF, Polynomial.coeff_sub] at hcoeff
  have h1 : (Polynomial.C (m : R) * Polynomial.derivative (∑ v : Fin (K + 1), Polynomial.C (cR v) * Polynomial.X ^ v.1) * G).coeff e.1 =
      ∑ v : Fin (K + 1), ∑ j : Fin (m + 1), if v.1 + j.1 = e.1 + 1 then (m : R) * ((v.1 : R) * cR v * X j) else 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [G]; rw [Finset.mul_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_deriv_monom_mul_loc]; split_ifs <;> simp
  have h2 : (Polynomial.C (K : R) * (∑ v : Fin (K + 1), Polynomial.C (cR v) * Polynomial.X ^ v.1) * Polynomial.derivative G).coeff e.1 =
      ∑ v : Fin (K + 1), ∑ j : Fin (m + 1), if v.1 + j.1 = e.1 + 1 then (K : R) * ((j.1 : R) * X j * cR v) else 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [G]; rw [map_sum, Finset.mul_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (Polynomial.C (cR v) * Polynomial.X ^ v.1), coeff_deriv_monom_mul_loc]
    by_cases h : v.1 + j.1 = e.1 + 1
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [h1, h2, ← Finset.sum_sub_distrib] at hcoeff
  have heq_sum : (∑ v : Fin (K + 1), cR v * (let q := e.1 + 1 - v.1; if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then
      ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0)) =
      ∑ v : Fin (K + 1), ((∑ j : Fin (m + 1), if v.1 + j.1 = e.1 + 1 then (m : R) * ((v.1 : R) * cR v * X j) else 0) -
        ∑ j : Fin (m + 1), if v.1 + j.1 = e.1 + 1 then (K : R) * ((j.1 : R) * X j * cR v) else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_sub_distrib]; dsimp only
    by_cases h : v.1 ≤ e.1 + 1 ∧ e.1 + 1 - v.1 ≤ m
    · rw [dif_pos h, Finset.sum_eq_single (⟨e.1 + 1 - v.1, by omega⟩ : Fin (m + 1))]
      · rw [if_pos (by dsimp; omega), if_pos (by dsimp; omega)]; dsimp; ring
      · intro j _ hne; rw [if_neg (fun heq => hne (Fin.ext (by dsimp; omega))), if_neg (fun heq => hne (Fin.ext (by dsimp; omega))), sub_self]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dif_neg h, mul_zero]
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      have hne : ¬ (v.1 + j.1 = e.1 + 1) := fun heq => h ⟨by omega, by have := j.2; omega⟩
      rw [if_neg hne, if_neg hne, sub_self]
  rw [heq_sum, hcoeff]

lemma cR_isHomogeneous (a b : ℕ) (v : Fin ((b + 2) * a + 1)) :
    let m := b + 2; let R := MvPolynomial (Fin (m + 1)) ℂ
    (((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1).IsHomogeneous a := by
  intro m R
  let G : Polynomial R := ∑ j : Fin (m + 1), Polynomial.C (X j : R) * Polynomial.X ^ j.1
  have hG : ∀ k, (G.coeff k).IsHomogeneous 1 := by
    intro k; dsimp [G]; rw [Polynomial.finsetSum_coeff]
    refine IsHomogeneous.sum (Finset.univ : Finset (Fin (m + 1))) _ 1 fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
    · exact isHomogeneous_X ℂ j
    · exact isHomogeneous_zero (Fin (m + 1)) ℂ 1
  have hpow : ∀ n k, ((G ^ n).coeff k).IsHomogeneous n := by
    intro n; induction n with
    | zero =>
      intro k; rw [pow_zero, Polynomial.coeff_one]; split_ifs
      · exact isHomogeneous_one (Fin (m + 1)) ℂ
      · exact isHomogeneous_zero (Fin (m + 1)) ℂ 0
    | succ n ih =>
      intro k; rw [pow_succ, Polynomial.coeff_mul]
      refine IsHomogeneous.sum _ _ _ fun x _ => (ih x.1).mul (hG x.2)
  exact hpow a v.1

lemma leftCard_update_inl {E V : Type} {n : ℕ} (f : Fin n → E ⊕ V) (t : Fin n)
    (v : V) (hft : f t = .inr v) (e : E) :
    #{s | (update f t (.inl e) s).isLeft} = #{s | (f s).isLeft} + 1 := by
  have hmem : t ∉ univ.filter (fun s => (f s).isLeft) := by simp [hft]
  have heq : univ.filter (fun s => (update f t (.inl e) s).isLeft) =
      insert t (univ.filter (fun s => (f s).isLeft)) := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst]
  rw [heq, card_insert_of_notMem hmem]

lemma M_mulVec_formulas (a b : ℕ) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
    let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
      | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
        (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
    let wm (e : Fin (K + b + 1)) (v : Fin (K + 1)) : R :=
      let q := e.1 + 1 - v.1; if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0
    (∀ (u : I → R) (f : I), mulVecLin M u f =
      ∑ t : Fin (b + 1), match f t with
        | .inl _ => 0
        | .inr v => (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * ∑ e : Fin (K + b + 1), wm e v * u (update f t (.inl e))) ∧
    (∀ (u : I → R) (f : I), mulVecLin Mᵀ u f =
      ∑ t : Fin (b + 1), match f t with
        | .inr _ => 0
        | .inl e => (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * ∑ v : Fin (K + 1), wm e v * u (update f t (.inr v))) := by
  intro m K R I M wm
  constructor
  · intro u f
    change ∑ f' : I, M f f' * u f' = _
    have hexp : ∀ f' : I, M f f' * u f' = ∑ t : Fin (b + 1), (match f t, f' t with
        | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
          (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * u f' :=
      fun f' => Finset.sum_mul _ _ _
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases hft : f t with
    | inl e0 => simp
    | inr v =>
      dsimp only
      have hterm : ∀ f' : I, (match (Sum.inr v : Fin (K + b + 1) ⊕ Fin (K + 1)), f' t with
          | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
              (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0
          | _, _ => 0) * u f' =
          ∑ e : Fin (K + b + 1), if f' = update f t (.inl e) then
            (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (wm e v * u (update f t (.inl e))) else 0 := by
        intro f'
        cases hf't : f' t with
        | inr v' =>
          dsimp only; rw [zero_mul]; symm; refine Finset.sum_eq_zero fun e _ => ?_
          rw [if_neg]; intro heq; have h0 := congrFun heq t; rw [hf't, update_self] at h0; cases h0
        | inl e0 =>
          dsimp only; rw [Finset.sum_eq_single e0]
          · by_cases hupd : f' = update f t (.inl e0)
            · rw [if_pos hupd]
              by_cases hbd : v.1 ≤ e0.1 + 1 ∧ e0.1 + 1 - v.1 ≤ m
              · rw [dif_pos ⟨hupd, hbd.1, hbd.2⟩]; dsimp [wm]; rw [dif_pos hbd]; subst hupd; ring
              · rw [dif_neg (fun h => hbd ⟨h.2.1, h.2.2⟩), zero_mul]; dsimp [wm]; rw [dif_neg hbd, zero_mul, mul_zero]
            · rw [if_neg hupd, dif_neg (fun h => hupd h.1), zero_mul]
          · intro e _ hne; rw [if_neg]; intro heq; have := congrFun heq t; rw [hf't, update_self] at this; exact hne (Sum.inl.inj this).symm
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun f' _ => hterm f').trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => by
        rw [Finset.sum_eq_single (update f t (.inl e))]
        · rw [if_pos rfl]
        · intro f' _ hne; exact if_neg hne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro u f
    change ∑ f' : I, M f' f * u f' = _
    have hexp : ∀ f' : I, M f' f * u f' = ∑ t : Fin (b + 1), (match f' t, f t with
        | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f = update f' t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
          (-1 : R) ^ #{s | s < t ∧ (f' s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * u f' :=
      fun f' => Finset.sum_mul _ _ _
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases hft : f t with
    | inr v0 => refine Finset.sum_eq_zero fun f' _ => by cases f' t <;> simp
    | inl e =>
      dsimp only
      have hterm : ∀ f' : I, (match f' t, (Sum.inl e : Fin (K + b + 1) ⊕ Fin (K + 1)) with
          | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f = update f' t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
              (-1 : R) ^ #{s | s < t ∧ (f' s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0
          | _, _ => 0) * u f' =
          ∑ v : Fin (K + 1), if f' = update f t (.inr v) then
            (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (wm e v * u (update f t (.inr v))) else 0 := by
        intro f'
        cases hf't : f' t with
        | inl e' =>
          dsimp only; rw [zero_mul]; symm; refine Finset.sum_eq_zero fun v _ => ?_
          rw [if_neg]; intro heq; have h0 := congrFun heq t; rw [hf't, update_self] at h0; cases h0
        | inr v0 =>
          dsimp only; rw [Finset.sum_eq_single v0]
          · have hiff : f = update f' t (.inl e) ↔ f' = update f t (.inr v0) := by
              constructor
              · intro hf; ext s; by_cases hs : s = t
                · subst hs; rw [update_self, hf't]
                · rw [update_of_ne hs, hf, update_of_ne hs]
              · intro hf'; ext s; by_cases hs : s = t
                · subst hs; rw [update_self, hft]
                · rw [update_of_ne hs, hf', update_of_ne hs]
            by_cases hupd : f' = update f t (.inr v0)
            · rw [if_pos hupd]
              have hcard : #{s | s < t ∧ (f' s).isLeft} = #{s | s < t ∧ (f s).isLeft} := by
                congr 1; ext s; simp only [mem_filter, mem_univ, true_and]
                constructor <;> rintro ⟨hlt, hl⟩ <;> exact ⟨hlt, by rw [hupd, update_of_ne (ne_of_lt hlt)] at *; exact hl⟩
              by_cases hbd : v0.1 ≤ e.1 + 1 ∧ e.1 + 1 - v0.1 ≤ m
              · rw [dif_pos ⟨hiff.mpr hupd, hbd.1, hbd.2⟩, hcard]; dsimp [wm]; rw [dif_pos hbd]; subst hupd; ring
              · rw [dif_neg (fun h => hbd ⟨h.2.1, h.2.2⟩), zero_mul]; dsimp [wm]; rw [dif_neg hbd, zero_mul, mul_zero]
            · rw [if_neg hupd, dif_neg (fun h => hupd (hiff.mp h.1)), zero_mul]
          · intro v _ hne; rw [if_neg]; intro heq; have := congrFun heq t; rw [hf't, update_self] at this; exact hne (Sum.inr.inj this).symm
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun f' _ => hterm f').trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by
        rw [Finset.sum_eq_single (update f t (.inr v))]
        · rw [if_pos rfl]
        · intro f' _ hne; exact if_neg hne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma sq_zero_of_mulVec {R E V : Type} [CommRing R] [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) {b : ℕ}
    (wm : E → V → R) [Fintype E] [Fintype V] (dM : ((Fin (b + 1) → E ⊕ V) → R) →ₗ[R] (Fin (b + 1) → E ⊕ V) → R)
    (hM_mv : ∀ u f, dM u f = ∑ t : Fin (b + 1), match f t with
      | .inl _ => 0
      | .inr v => (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * ∑ e : E, wm e v * u (update f t (.inl e))) :
    ∀ u, dM (dM u) = 0 := by
  intro u; funext f
  rw [hM_mv]
  have hsplit : ∀ t : Fin (b + 1), (match f t with
      | .inl _ => (0 : R)
      | .inr v => (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * ∑ e : E, wm e v * dM u (update f t (.inl e))) =
      ∑ t' : Fin (b + 1), if t = t' then 0 else match f t, f t' with
        | .inr v, .inr v' =>
          (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (-1 : R) ^ (#{s | s < t' ∧ (f s).isLeft} + if t < t' then 1 else 0) *
            ∑ e : E, ∑ e' : E, wm e v * wm e' v' * u (update (update f t (.inl e)) t' (.inl e'))
        | _, _ => 0 := by
    intro t
    cases hft : f t with
    | inl _ => symm; refine Finset.sum_eq_zero fun t' _ => by split_ifs <;> rfl
    | inr v =>
      have hin : ∀ e : E, dM u (update f t (.inl e)) = ∑ t' : Fin (b + 1), match update f t (.inl e) t' with
          | .inl _ => 0
          | .inr v' => (-1 : R) ^ #{s | s < t' ∧ (update f t (.inl e) s).isLeft} *
              ∑ e' : E, wm e' v' * u (update (update f t (.inl e)) t' (.inl e')) := fun e => hM_mv u _
      simp_rw [hin, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ => ?_
      by_cases hteq : t = t'
      · subst hteq; rw [if_pos rfl]; refine Finset.sum_eq_zero fun e _ => by simp [update_self]
      · rw [if_neg hteq]
        cases hft' : f t' with
        | inl _ => refine Finset.sum_eq_zero fun e _ => by simp [update_of_ne (Ne.symm hteq), hft']
        | inr v' =>
          dsimp only; refine Finset.sum_congr rfl fun e _ => ?_
          rw [update_of_ne (Ne.symm hteq), hft']
          have hcard : #{s | s < t' ∧ (update f t (.inl e) s).isLeft} = #{s | s < t' ∧ (f s).isLeft} + if t < t' then 1 else 0 := by
            by_cases hlt : t < t'
            · rw [if_pos hlt]
              have hnot : t ∉ univ.filter (fun s => s < t' ∧ (f s).isLeft) := by simp [hft]
              have heq : univ.filter (fun s => s < t' ∧ (update f t (.inl e) s).isLeft) =
                  insert t (univ.filter (fun s => s < t' ∧ (f s).isLeft)) := by
                ext s; simp only [mem_filter, mem_univ, true_and, mem_insert]
                by_cases hs : s = t
                · subst hs; simp [hlt]
                · simp [hs]
              rw [heq, card_insert_of_notMem hnot]
            · rw [if_neg hlt, add_zero]; congr 1; ext s; simp only [mem_filter, mem_univ, true_and]
              by_cases hs : s = t
              · subst hs; simp [hlt, hft]
              · simp [update_of_ne hs]
          rw [hcard, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => by ring
  let g : Fin (b + 1) × Fin (b + 1) → R := fun p =>
    if p.1 = p.2 then 0 else match f p.1, f p.2 with
      | .inr v, .inr v' =>
        (-1 : R) ^ #{s | s < p.1 ∧ (f s).isLeft} * (-1 : R) ^ (#{s | s < p.2 ∧ (f s).isLeft} + if p.1 < p.2 then 1 else 0) *
          ∑ e : E, ∑ e' : E, wm e v * wm e' v' * u (update (update f p.1 (.inl e)) p.2 (.inl e'))
      | _, _ => 0
  have h1 : (∑ t, match f t with
      | .inl _ => (0 : R)
      | .inr v => (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * ∑ e : E, wm e v * dM u (update f t (.inl e))) =
      ∑ p : Fin (b + 1) × Fin (b + 1), g p :=
    (Finset.sum_congr rfl fun t _ => hsplit t).trans (Fintype.sum_prod_type g).symm
  rw [h1]
  have hskew : ∀ p : Fin (b + 1) × Fin (b + 1), g (p.2, p.1) = -g p := by
    rintro ⟨t, t'⟩; dsimp [g]
    by_cases hteq : t = t'
    · subst hteq; simp
    · rw [if_neg (Ne.symm hteq), if_neg hteq]
      cases hft : f t <;> cases hft' : f t' <;> try simp
      rename_i v v'
      have hpow : (-1 : R) ^ #{s | s < t' ∧ (f s).isLeft} * (-1 : R) ^ (#{s | s < t ∧ (f s).isLeft} + if t' < t then 1 else 0) =
          -((-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (-1 : R) ^ (#{s | s < t' ∧ (f s).isLeft} + if t < t' then 1 else 0)) := by
        rcases lt_or_gt_of_ne hteq with h | h
        · rw [if_pos h, if_neg (not_lt.mpr (le_of_lt h)), pow_succ]; ring
        · rw [if_neg (not_lt.mpr (le_of_lt h)), if_pos h, pow_succ]; ring
      have hsw : ∑ e : E, ∑ e' : E, wm e v' * wm e' v * u (update (update f t' (.inl e)) t (.inl e')) =
          ∑ e : E, ∑ e' : E, wm e v * wm e' v' * u (update (update f t (.inl e)) t' (.inl e')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [update_comm hteq]; ring
      rw [hsw, hpow, neg_mul]
  have h2sum : (2 : R) * ∑ p : Fin (b + 1) × Fin (b + 1), g p = 0 := by
    have hflip : ∑ p : Fin (b + 1) × Fin (b + 1), g p = ∑ p : Fin (b + 1) × Fin (b + 1), g (p.2, p.1) :=
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
    calc (2 : R) * ∑ p : Fin (b + 1) × Fin (b + 1), g p
        = (∑ p : Fin (b + 1) × Fin (b + 1), g p) + ∑ p : Fin (b + 1) × Fin (b + 1), g (p.2, p.1) := by rw [← hflip, two_mul]
      _ = ∑ p : Fin (b + 1) × Fin (b + 1), (g p + g (p.2, p.1)) := (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun p _ => by rw [hskew p, add_neg_cancel]
  exact (mul_eq_zero.mp h2sum).resolve_left h2

lemma M_basic_props (a b : ℕ) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
    let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
      | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
        (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
    (∀ f f', (M f f').IsHomogeneous 1) ∧
    (∀ f f', M f f' ≠ 0 → #{t | (f' t).isLeft} = #{t | (f t).isLeft} + 1) ∧
    (M * M = 0) := by
  intro m K R I M
  let wm (e : Fin (K + b + 1)) (v : Fin (K + 1)) : R :=
    let q := e.1 + 1 - v.1; if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0
  have ⟨hM_mulVec, _⟩ := M_mulVec_formulas a b
  refine ⟨?_, ?_, ?_⟩
  · intro f f'
    refine IsHomogeneous.sum (Finset.univ : Finset (Fin (b + 1))) _ 1 fun t _ => ?_
    cases f t <;> cases f' t <;> dsimp only
    · exact isHomogeneous_zero (Fin (m + 1)) ℂ 1
    · exact isHomogeneous_zero (Fin (m + 1)) ℂ 1
    · rename_i v e
      split_ifs with h
      · have hc : ∀ n : ℕ, ((n : R)).IsHomogeneous 0 := fun n => by
          rw [← map_natCast (C : ℂ →+* R)]; exact isHomogeneous_C (Fin (m + 1)) _
        have h1 : ((-1 : R) ^ #{s | s < t ∧ (f s).isLeft}).IsHomogeneous 0 := by
          rw [show (-1 : R) = C (-1 : ℂ) by simp, ← map_pow]; exact isHomogeneous_C (Fin (m + 1)) _
        have h0 : ((-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * ((m : R) * (v.1 : R) - (K : R) * ((e.1 + 1 - v.1 : ℕ) : R))).IsHomogeneous 0 :=
          h1.mul (((hc m).mul (hc v.1)).sub ((hc K).mul (hc (e.1 + 1 - v.1))))
        have hmul : ((-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * ((e.1 + 1 - v.1 : ℕ) : R)) * (X ⟨e.1 + 1 - v.1, by omega⟩ : R))) =
            ((-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * ((m : R) * (v.1 : R) - (K : R) * ((e.1 + 1 - v.1 : ℕ) : R))) * (X ⟨e.1 + 1 - v.1, by omega⟩ : R) := by
          ring
        rw [hmul]; exact h0.mul (isHomogeneous_X ℂ (⟨e.1 + 1 - v.1, by omega⟩ : Fin (m + 1)))
      · exact isHomogeneous_zero (Fin (m + 1)) ℂ 1
    · exact isHomogeneous_zero (Fin (m + 1)) ℂ 1
  · intro f f' hne
    by_contra hcard; apply hne
    refine Finset.sum_eq_zero fun t _ => ?_
    cases hft : f t <;> cases hf't : f' t <;> dsimp only <;> try rfl
    rename_i v e
    rw [dif_neg]; rintro ⟨heq, _, _⟩
    rw [heq] at hcard
    exact hcard (leftCard_update_inl f t v hft e)
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, map_zero]
    apply LinearMap.ext; intro u
    have h2ne : (2 : R) ≠ 0 := by rw [show (2 : R) = C (2 : ℂ) from (map_ofNat C 2).symm]; exact C_ne_zero.mpr two_ne_zero
    have hM_mv : ∀ (v0 : I → R) (g0 : I), mulVecLin M v0 g0 =
        ∑ t : Fin (b + 1), match g0 t with
          | .inl _ => 0
          | .inr v => (-1 : R) ^ #{s | s < t ∧ (g0 s).isLeft} * ∑ e : Fin (K + b + 1), wm e v * v0 (update g0 t (.inl e)) := hM_mulVec
    exact sq_zero_of_mulVec h2ne wm (mulVecLin M) (fun v0 g0 => (hM_mv v0 g0).trans (Finset.sum_congr rfl fun t _ => by cases g0 t <;> rfl)) u

lemma M_sym_props (a b : ℕ) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
    let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
      | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
        (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
    ∀ u : I → R, (∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f) →
      (∀ f (s : Fin b), (mulVecLin M u) (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -(mulVecLin M u) f else (mulVecLin M u) f) ∧
      (∀ f (s : Fin b), (mulVecLin Mᵀ u) (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -(mulVecLin Mᵀ u) f else (mulVecLin Mᵀ u) f) := by
  intro m K R I M u hu
  let wm (e : Fin (K + b + 1)) (v : Fin (K + 1)) : R :=
    let q := e.1 + 1 - v.1; if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0
  have ⟨hM_mulVec, hMT_mulVec⟩ := M_mulVec_formulas a b
  have hM_mv : ∀ (v0 : I → R) (g0 : I), mulVecLin M v0 g0 =
      ∑ t : Fin (b + 1), match g0 t with
        | .inl _ => 0
        | .inr v => (-1 : R) ^ #{s | s < t ∧ (g0 s).isLeft} * ∑ e : Fin (K + b + 1), wm e v * v0 (update g0 t (.inl e)) := hM_mulVec
  have hMT_mv : ∀ (v0 : I → R) (g0 : I), mulVecLin Mᵀ v0 g0 =
      ∑ t : Fin (b + 1), match g0 t with
        | .inr _ => 0
        | .inl e => (-1 : R) ^ #{s | s < t ∧ (g0 s).isLeft} * ∑ v : Fin (K + 1), wm e v * v0 (update g0 t (.inr v)) := hMT_mulVec
  have hswap_card : ∀ (f : I) (s : Fin b) (t : Fin (b + 1)),
      let σ := swap s.castSucc s.succ
      t ≠ s.castSucc → t ≠ s.succ → #{r | r < t ∧ (f (σ r)).isLeft} = #{r | r < t ∧ (f r).isLeft} := by
    intro f s t σ h1 h2
    have hne1 : t.1 ≠ s.1 := fun heq => h1 (Fin.ext heq)
    have hne2 : t.1 ≠ s.1 + 1 := fun heq => h2 (Fin.ext heq)
    have hiff : ∀ r : Fin (b + 1), r < t ↔ σ r < t := by
      intro r
      by_cases hr1 : r = s.castSucc
      · subst hr1; simp only [σ, swap_apply_left, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      · by_cases hr2 : r = s.succ
        · subst hr2; simp only [σ, swap_apply_right, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
        · rw [swap_apply_of_ne_of_ne hr1 hr2]
    refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
    · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact ⟨(hiff r).mp hr.1, hr.2⟩
    · intro _ _ _ _ h; exact σ.injective h
    · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr
      exact ⟨σ r, by simp only [mem_filter, mem_univ, true_and]; exact ⟨(hiff (σ r)).mpr (by simpa [σ] using hr.1), by simpa [σ] using hr.2⟩, by simp [σ]⟩
  have hswap_upd : ∀ (f : I) (s : Fin b) (t : Fin (b + 1)) (x : Fin (K + b + 1) ⊕ Fin (K + 1)),
      update (f ∘ swap s.castSucc s.succ) (swap s.castSucc s.succ t) x = update f t x ∘ swap s.castSucc s.succ := by
    intro f s t x; funext r
    by_cases hr : r = swap s.castSucc s.succ t
    · subst hr; simp [update_self]
    · have hne : swap s.castSucc s.succ r ≠ t := fun h => hr (by rw [← h, swap_apply_self])
      simp [update_of_ne hr, update_of_ne hne]
  have hswap_upd_l : ∀ (f : I) (s : Fin b) (x : Fin (K + b + 1) ⊕ Fin (K + 1)),
      update (f ∘ swap s.castSucc s.succ) s.succ x = update f s.castSucc x ∘ swap s.castSucc s.succ := by
    intro f s x; have := hswap_upd f s s.castSucc x; rwa [swap_apply_left] at this
  have hswap_upd_r : ∀ (f : I) (s : Fin b) (x : Fin (K + b + 1) ⊕ Fin (K + 1)),
      update (f ∘ swap s.castSucc s.succ) s.castSucc x = update f s.succ x ∘ swap s.castSucc s.succ := by
    intro f s x; have := hswap_upd f s s.succ x; rwa [swap_apply_right] at this
  have hcard_succ_left : ∀ (f : I) (s : Fin b),
      #{r | r < s.succ ∧ (f (swap s.castSucc s.succ r)).isLeft} = #{r | r < s.castSucc ∧ (f r).isLeft} + if (f s.succ).isLeft then 1 else 0 := by
    intro f s
    have hsub : univ.filter (fun r => r < s.succ ∧ (f (swap s.castSucc s.succ r)).isLeft) =
        (if (f s.succ).isLeft then insert s.castSucc (univ.filter (fun r => r < s.castSucc ∧ (f r).isLeft))
         else univ.filter (fun r => r < s.castSucc ∧ (f r).isLeft)) := by
      split_ifs with hsr <;> (ext r; simp only [mem_filter, mem_univ, true_and, mem_insert])
      · by_cases hr : r = s.castSucc
        · subst hr; simp [Fin.castSucc_lt_succ, hsr]
        · by_cases hr2 : r = s.succ
          · subst hr2; simp [hr, lt_irrefl, not_lt.mpr (le_of_lt Fin.castSucc_lt_succ)]
          · rw [swap_apply_of_ne_of_ne hr hr2]
            have hlt_iff : r < s.succ ↔ r < s.castSucc := by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; have : r.1 ≠ s.1 := fun h => hr (Fin.ext h); omega
            simp [hr, hlt_iff]
      · by_cases hr : r = s.castSucc
        · subst hr; simp [Fin.castSucc_lt_succ, hsr, lt_irrefl]
        · by_cases hr2 : r = s.succ
          · subst hr2; simp [lt_irrefl, not_lt.mpr (le_of_lt Fin.castSucc_lt_succ)]
          · rw [swap_apply_of_ne_of_ne hr hr2]
            have hlt_iff : r < s.succ ↔ r < s.castSucc := by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; have : r.1 ≠ s.1 := fun h => hr (Fin.ext h); omega
            rw [hlt_iff]
    rw [hsub]; split_ifs with hsr
    · rw [card_insert_of_notMem (by simp)]
    · simp
  have hcard_succ_right : ∀ (f : I) (s : Fin b),
      #{r | r < s.castSucc ∧ (f (swap s.castSucc s.succ r)).isLeft} + (if (f s.castSucc).isLeft then 1 else 0) =
        #{r | r < s.succ ∧ (f r).isLeft} := by
    intro f s
    have heq : univ.filter (fun r => r < s.succ ∧ (f r).isLeft) =
        if (f s.castSucc).isLeft then insert s.castSucc (univ.filter (fun r => r < s.castSucc ∧ (f (swap s.castSucc s.succ r)).isLeft))
        else univ.filter (fun r => r < s.castSucc ∧ (f (swap s.castSucc s.succ r)).isLeft) := by
      split_ifs with hsl <;> (ext r; simp only [mem_filter, mem_univ, true_and, mem_insert])
      · by_cases hr : r = s.castSucc
        · subst hr; simp [Fin.castSucc_lt_succ, hsl]
        · by_cases hr2 : r = s.succ
          · subst hr2; simp [hr, lt_irrefl, not_lt.mpr (le_of_lt Fin.castSucc_lt_succ)]
          · rw [swap_apply_of_ne_of_ne hr hr2]
            have hlt_iff : r < s.succ ↔ r < s.castSucc := by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; have : r.1 ≠ s.1 := fun h => hr (Fin.ext h); omega
            simp [hr, hlt_iff]
      · by_cases hr : r = s.castSucc
        · subst hr; simp [Fin.castSucc_lt_succ, hsl, lt_irrefl]
        · by_cases hr2 : r = s.succ
          · subst hr2; simp [lt_irrefl, not_lt.mpr (le_of_lt Fin.castSucc_lt_succ)]
          · rw [swap_apply_of_ne_of_ne hr hr2]
            have hlt_iff : r < s.succ ↔ r < s.castSucc := by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; have : r.1 ≠ s.1 := fun h => hr (Fin.ext h); omega
            rw [hlt_iff]
    rw [heq]; split_ifs with hsl
    · rw [card_insert_of_notMem (by simp)]
    · simp
  constructor
  · intro f s
    let σ := swap s.castSucc s.succ
    rw [hM_mv, hM_mv, ← Equiv.sum_comp σ]
    have hterm : ∀ t : Fin (b + 1), (match (f ∘ σ) (σ t) with
        | .inl _ => (0 : R)
        | .inr v => (-1 : R) ^ #{r | r < σ t ∧ ((f ∘ σ) r).isLeft} * ∑ e, wm e v * u (update (f ∘ σ) (σ t) (.inl e))) =
        (if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -1 else 1) *
        (match f t with
        | .inl _ => (0 : R)
        | .inr v => (-1 : R) ^ #{r | r < t ∧ (f r).isLeft} * ∑ e, wm e v * u (update f t (.inl e))) := by
      intro t
      simp only [Function.comp_apply, Equiv.swap_apply_self, σ]
      cases hft : f t with
      | inl _ => simp
      | inr v =>
        dsimp only
        by_cases ht1 : t = s.castSucc
        · subst ht1
          have hfl : ¬ (f s.castSucc).isLeft := by simp [hft]
          rw [if_neg (fun h => hfl h.1), one_mul]
          simp only [swap_apply_left]
          rw [hcard_succ_left f s]
          simp_rw [hswap_upd_l, hu]
          have hupd : ∀ e : Fin (K + b + 1), (update f s.castSucc (.inl e) s.castSucc).isLeft ∧ (update f s.castSucc (.inl e) s.succ).isLeft ↔ (f s.succ).isLeft := fun e => by
            simp [update_self, update_of_ne (ne_of_gt Fin.castSucc_lt_succ)]
          by_cases hsr : (f s.succ).isLeft
          · rw [if_pos hsr, pow_succ, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by rw [if_pos ((hupd e).mpr hsr)]; ring
          · rw [if_neg hsr, add_zero, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by rw [if_neg (mt (hupd e).mp hsr)]
        · by_cases ht2 : t = s.succ
          · subst ht2
            have hfr : ¬ (f s.succ).isLeft := by simp [hft]
            rw [if_neg (fun h => hfr h.2), one_mul]
            simp only [swap_apply_right]
            have hcard := hcard_succ_right f s
            simp_rw [hswap_upd_r, hu]
            have hupd : ∀ e : Fin (K + b + 1), (update f s.succ (.inl e) s.castSucc).isLeft ∧ (update f s.succ (.inl e) s.succ).isLeft ↔ (f s.castSucc).isLeft := fun e => by
              simp [update_self, update_of_ne (ne_of_lt Fin.castSucc_lt_succ)]
            by_cases hsl : (f s.castSucc).isLeft
            · rw [if_pos hsl] at hcard; rw [← hcard, pow_succ, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by rw [if_pos ((hupd e).mpr hsl)]; ring
            · rw [if_neg hsl, add_zero] at hcard; rw [← hcard, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by rw [if_neg (mt (hupd e).mp hsl)]
          · rw [swap_apply_of_ne_of_ne ht1 ht2, hswap_card f s t ht1 ht2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            have hsw_t : update (f ∘ swap s.castSucc s.succ) t (.inl e) = update f t (.inl e) ∘ swap s.castSucc s.succ := by
              have := hswap_upd f s t (.inl e); rwa [swap_apply_of_ne_of_ne ht1 ht2] at this
            rw [hsw_t, hu, update_of_ne (Ne.symm ht1), update_of_ne (Ne.symm ht2)]
            split_ifs <;> ring
    calc _ = ∑ t, (if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then (-1 : R) else 1) *
          (match f t with | .inl _ => (0 : R) | .inr v => (-1 : R) ^ #{r | r < t ∧ (f r).isLeft} * ∑ e, wm e v * u (update f t (.inl e))) :=
        Finset.sum_congr rfl fun t _ => hterm t
      _ = _ := by rw [← Finset.mul_sum]; split_ifs <;> ring
  · intro f s
    let σ := swap s.castSucc s.succ
    rw [hMT_mv, hMT_mv, ← Equiv.sum_comp σ]
    have hterm : ∀ t : Fin (b + 1), (match (f ∘ σ) (σ t) with
        | .inr _ => (0 : R)
        | .inl e => (-1 : R) ^ #{r | r < σ t ∧ ((f ∘ σ) r).isLeft} * ∑ v, wm e v * u (update (f ∘ σ) (σ t) (.inr v))) =
        (if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -1 else 1) *
        (match f t with
        | .inr _ => (0 : R)
        | .inl e => (-1 : R) ^ #{r | r < t ∧ (f r).isLeft} * ∑ v, wm e v * u (update f t (.inr v))) := by
      intro t
      simp only [Function.comp_apply, Equiv.swap_apply_self, σ]
      cases hft : f t with
      | inr _ => simp
      | inl e =>
        dsimp only
        by_cases ht1 : t = s.castSucc
        · subst ht1
          simp only [swap_apply_left]
          rw [hcard_succ_left f s]
          simp_rw [hswap_upd_l, hu]
          have hupd : ∀ v : Fin (K + 1), ¬ ((update f s.castSucc (.inr v) s.castSucc).isLeft ∧ (update f s.castSucc (.inr v) s.succ).isLeft) :=
            fun v => by simp [update_self]
          by_cases hsr : (f s.succ).isLeft
          · rw [if_pos hsr, if_pos ⟨by simp [hft], hsr⟩, pow_succ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by rw [if_neg (hupd v)]; ring
          · rw [if_neg hsr, if_neg (fun h => hsr h.2), add_zero, one_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by rw [if_neg (hupd v)]
        · by_cases ht2 : t = s.succ
          · subst ht2
            simp only [swap_apply_right]
            have hcard := hcard_succ_right f s
            simp_rw [hswap_upd_r, hu]
            have hupd : ∀ v : Fin (K + 1), ¬ ((update f s.succ (.inr v) s.castSucc).isLeft ∧ (update f s.succ (.inr v) s.succ).isLeft) :=
              fun v => by simp [update_self]
            by_cases hsl : (f s.castSucc).isLeft
            · rw [if_pos ⟨hsl, by simp [hft]⟩]; rw [if_pos hsl] at hcard; rw [← hcard, pow_succ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by rw [if_neg (hupd v)]; ring
            · rw [if_neg (fun h => hsl h.1)]; rw [if_neg hsl, add_zero] at hcard; rw [← hcard, one_mul, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by rw [if_neg (hupd v)]
          · rw [swap_apply_of_ne_of_ne ht1 ht2, hswap_card f s t ht1 ht2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hsw_t : update (f ∘ swap s.castSucc s.succ) t (.inr v) = update f t (.inr v) ∘ swap s.castSucc s.succ := by
              have := hswap_upd f s t (.inr v); rwa [swap_apply_of_ne_of_ne ht1 ht2] at this
            rw [hsw_t, hu, update_of_ne (Ne.symm ht1), update_of_ne (Ne.symm ht2)]
            split_ifs <;> ring
    calc _ = ∑ t, (if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then (-1 : R) else 1) *
          (match f t with | .inr _ => (0 : R) | .inl e => (-1 : R) ^ #{r | r < t ∧ (f r).isLeft} * ∑ v, wm e v * u (update f t (.inr v))) :=
        Finset.sum_congr rfl fun t _ => hterm t
      _ = _ := by rw [← Finset.mul_sum]; split_ifs <;> ring

lemma hom_H_props {m : ℕ} :
    let R := MvPolynomial (Fin (m + 1)) ℂ
    let H (n : ℤ) (q : R) := q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat
    (∀ n, H n 0) ∧
    (∀ {n p q}, H n p → H n q → H n (p + q)) ∧
    (∀ {n p}, H n p → H n (-p)) ∧
    (∀ {n p q}, H n p → H n q → H n (p - q)) ∧
    (∀ {n p} (c : ℂ), H n p → H n ((C c : R) * p)) ∧
    (∀ {n p} (k : Fin (m + 1)), H n p → H (n + 1) ((X k : R) * p)) ∧
    (∀ {n p q}, p.IsHomogeneous 1 → H n q → H (n + 1) (p * q)) ∧
    (∀ {ι : Type} (s : Finset ι) {n : ℤ} {F : ι → R}, (∀ i ∈ s, H n (F i)) → H n (∑ i ∈ s, F i)) := by
  intro R H
  have h0 : ∀ n, H n 0 := fun _ => Or.inl rfl
  have hadd : ∀ {n p q}, H n p → H n q → H n (p + q) := by
    intro n p q hp hq
    rcases hp with rfl | ⟨hn, hp⟩
    · simpa using hq
    · rcases hq with rfl | ⟨_, hq⟩
      · simpa using Or.inr ⟨hn, hp⟩
      · exact Or.inr ⟨hn, hp.add hq⟩
  have hneg : ∀ {n p}, H n p → H n (-p) := by
    intro n p hp; rcases hp with rfl | ⟨hn, hp⟩
    · exact Or.inl neg_zero
    · exact Or.inr ⟨hn, hp.neg⟩
  have hsub : ∀ {n p q}, H n p → H n q → H n (p - q) :=
    fun hp hq => by rw [sub_eq_add_neg]; exact hadd hp (hneg hq)
  have hC : ∀ {n p} (c : ℂ), H n p → H n ((C c : R) * p) := by
    intro n p c hp; rcases hp with rfl | ⟨hn, hp⟩
    · exact Or.inl (mul_zero _)
    · exact Or.inr ⟨hn, by simpa using (isHomogeneous_C (Fin (m + 1)) c).mul hp⟩
  have hmul1 : ∀ {n p q}, p.IsHomogeneous 1 → H n q → H (n + 1) (p * q) := by
    intro n p q hp hq; rcases hq with rfl | ⟨hn, hq⟩
    · exact Or.inl (mul_zero _)
    · refine Or.inr ⟨by omega, ?_⟩
      have hto : (n + 1).toNat = 1 + n.toNat := by omega
      rw [hto]; exact hp.mul hq
  have hX : ∀ {n p} (k : Fin (m + 1)), H n p → H (n + 1) ((X k : R) * p) :=
    fun k hp => hmul1 (isHomogeneous_X ℂ k) hp
  have hsum : ∀ {ι : Type} (s : Finset ι) {n : ℤ} {F : ι → R}, (∀ i ∈ s, H n (F i)) → H n (∑ i ∈ s, F i) := by
    intro ι s n F hF; classical induction s using Finset.induction_on with
    | empty => exact h0 n
    | insert x s hx ih => rw [Finset.sum_insert hx]; exact hadd (hF x (mem_insert_self x s)) (ih fun y hy => hF y (mem_insert_of_mem hy))
  exact ⟨h0, hadd, hneg, hsub, hC, hX, hmul1, hsum⟩

lemma dH_preserves_HomL (a b : ℕ) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
    let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
      | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
        (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
    let cR (v : Fin (K + 1)) : R := ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1
    let SymP (u : I → R) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
    let HomL (q : ℤ) : Set (Matrix I I R) := {α |
      (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - q → α f' f = 0) ∧
      (∀ f, SymP (α · f)) ∧ (∀ f', SymP (α f')) ∧ ∀ f g, ∑ v, cR v * α (Fin.cons (.inr v) g) f = 0}
    let dH (q : ℤ) (α : Matrix I I R) := M * α - (-1 : R) ^ q.natAbs • (α * M)
    (∀ p α, dH (p + 1) (dH p α) = 0) ∧ (∀ p α, α ∈ HomL p → dH p α ∈ HomL (p + 1)) := by
  intro m K R I M cR SymP HomL dH
  have ⟨_, hM_card, hM_sq⟩ := M_basic_props a b
  have hM_sym := M_sym_props a b
  constructor
  · intro p α; dsimp [dH]
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hM_sq, zero_mul,
      mul_assoc α M M, hM_sq, mul_zero, smul_zero, zero_sub, sub_zero, mul_assoc]
    have hsign2 : (-1 : R) ^ (p + 1).natAbs = -((-1 : R) ^ p.natAbs) := by
      rcases Nat.even_or_odd p.natAbs with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [Even.neg_one_pow ⟨r, hr⟩, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
      · rw [Odd.neg_one_pow ⟨r, hr⟩, Even.neg_one_pow (Nat.even_iff.mpr (by omega))]; ring
    rw [hsign2, neg_smul, sub_neg_eq_add, neg_add_cancel]
  · intro p α hα
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f' f hne; dsimp [dH]; simp only [Matrix.sub_apply, Matrix.smul_apply, mul_apply, smul_eq_mul]
      have h1 : ∑ f'', M f' f'' * α f'' f = 0 := Finset.sum_eq_zero fun f'' _ => by
        by_cases hM0 : M f' f'' = 0
        · rw [hM0, zero_mul]
        · have hc := hM_card f' f'' hM0; rw [hα.1 f'' f (by omega), mul_zero]
      have h2 : ∑ f'', α f' f'' * M f'' f = 0 := Finset.sum_eq_zero fun f'' _ => by
        by_cases hM0 : M f'' f = 0
        · rw [hM0, mul_zero]
        · have hc := hM_card f'' f hM0; rw [hα.1 f' f'' (by omega), zero_mul]
      rw [h1, h2, mul_zero, sub_self]
    · intro f f' s; dsimp [dH]
      have h1 := (hM_sym (α · f) (hα.2.1 f)).1 f' s
      have h2 : (α * M) (f' ∘ swap s.castSucc s.succ) f =
          if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -(α * M) f' f else (α * M) f' f := by
        simp only [mul_apply]
        have hsum : ∀ f'', α (f' ∘ swap s.castSucc s.succ) f'' = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f'' else α f' f'' :=
          fun f'' => hα.2.1 f'' f' s
        calc ∑ f'', α (f' ∘ swap s.castSucc s.succ) f'' * M f'' f
            = ∑ f'', (if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f'' else α f' f'') * M f'' f :=
              Finset.sum_congr rfl fun f'' _ => by rw [hsum f'']
          _ = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -(∑ f'', α f' f'' * M f'' f) else ∑ f'', α f' f'' * M f'' f := by
              split_ifs
              · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => neg_mul _ _
              · rfl
      change (mulVecLin M (α · f)) (f' ∘ swap s.castSucc s.succ) - (-1 : R) ^ p.natAbs * (α * M) (f' ∘ swap s.castSucc s.succ) f = _
      rw [h1, h2]; change _ = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -((mulVecLin M (α · f)) f' - (-1 : R) ^ p.natAbs * (α * M) f' f) else ((mulVecLin M (α · f)) f' - (-1 : R) ^ p.natAbs * (α * M) f' f)
      split_ifs <;> ring
    · intro f' f s; dsimp [dH]
      have h1 : (M * α) f' (f ∘ swap s.castSucc s.succ) =
          if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -(M * α) f' f else (M * α) f' f := by
        simp only [mul_apply]
        calc ∑ f'', M f' f'' * α f'' (f ∘ swap s.castSucc s.succ)
            = ∑ f'', M f' f'' * (if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f'' f else α f'' f) :=
              Finset.sum_congr rfl fun f'' _ => by rw [hα.2.2.1 f'' f s]
          _ = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -(∑ f'', M f' f'' * α f'' f) else ∑ f'', M f' f'' * α f'' f := by
              split_ifs
              · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => mul_neg _ _
              · rfl
      have h2 := (hM_sym (α f') (hα.2.2.1 f')).2 f s
      have hαM : ∀ g, (α * M) f' g = mulVecLin Mᵀ (α f') g := fun g => by
        simp only [mul_apply, mulVecLin_apply, mulVec, dotProduct, transpose_apply]; refine Finset.sum_congr rfl fun f'' _ => mul_comm _ _
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hαM]
      rw [h1, h2]; split_ifs <;> ring
    · intro f g; dsimp [dH]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have h2 : ∑ v, cR v * ((-1 : R) ^ p.natAbs * (α * M) (Fin.cons (Sum.inr v) g) f) = 0 := by
        have hstep : ∀ v : Fin (K + 1), cR v * ((-1 : R) ^ p.natAbs * (α * M) (Fin.cons (Sum.inr v) g) f) =
            ∑ f'' : I, cR v * ((-1 : R) ^ p.natAbs * (α (Fin.cons (Sum.inr v) g) f'' * M f'' f)) := fun v => by
          rw [mul_apply, Finset.mul_sum, Finset.mul_sum]
        simp_rw [hstep]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun f'' _ => ?_
        have hpull : ∑ v : Fin (K + 1), cR v * ((-1 : R) ^ p.natAbs * (α (Fin.cons (Sum.inr v) g) f'' * M f'' f)) =
            ((-1 : R) ^ p.natAbs * M f'' f) * ∑ v : Fin (K + 1), cR v * α (Fin.cons (Sum.inr v) g) f'' := by
          symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [hpull, hα.2.2.2 f'' g, mul_zero]
      have h1 : ∑ v, cR v * (M * α) (Fin.cons (Sum.inr v) g) f = 0 := by
        let fg (v : Fin (K + 1)) : I := Fin.cons (Sum.inr v) g
        have hstep1 : ∑ v : Fin (K + 1), cR v * (M * α) (fg v) f =
            ∑ t : Fin (b + 1), ∑ v : Fin (K + 1), ∑ x : I, cR v * ((match (fg v) t, x t with
              | .inr v0, .inl e => let q := e.1 + 1 - v0.1; if h : x = update (fg v) t (Sum.inl e) ∧ v0.1 ≤ e.1 + 1 ∧ q ≤ m then
                (-1 : R) ^ #{s | s < t ∧ ((fg v) s).isLeft} * (((m * v0.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * α x f) := by
          have ha1 : ∀ v : Fin (K + 1), cR v * (M * α) (fg v) f =
              ∑ t : Fin (b + 1), ∑ x : I, cR v * ((match (fg v) t, x t with
                | .inr v0, .inl e => let q := e.1 + 1 - v0.1; if h : x = update (fg v) t (Sum.inl e) ∧ v0.1 ≤ e.1 + 1 ∧ q ≤ m then
                  (-1 : R) ^ #{s | s < t ∧ ((fg v) s).isLeft} * (((m * v0.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * α x f) := by
            intro v
            have ha0 : cR v * (M * α) (fg v) f = ∑ x : I, ∑ t : Fin (b + 1), cR v * ((match (fg v) t, x t with
                | .inr v0, .inl e => let q := e.1 + 1 - v0.1; if h : x = update (fg v) t (Sum.inl e) ∧ v0.1 ≤ e.1 + 1 ∧ q ≤ m then
                  (-1 : R) ^ #{s | s < t ∧ ((fg v) s).isLeft} * (((m * v0.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * α x f) := by
              rw [mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [M]; rw [Finset.sum_mul, Finset.mul_sum]
            rw [ha0, Finset.sum_comm]
          simp_rw [ha1]; exact Finset.sum_comm
        change ∑ v : Fin (K + 1), cR v * (M * α) (fg v) f = 0
        rw [hstep1, Fin.sum_univ_succ]
        have ht0 : ∑ v : Fin (K + 1), ∑ x : I, cR v * ((match (fg v) 0, x 0 with
            | .inr v0, .inl e => let q := e.1 + 1 - v0.1; if h : x = update (fg v) 0 (Sum.inl e) ∧ v0.1 ≤ e.1 + 1 ∧ q ≤ m then
              (-1 : R) ^ #{s | s < 0 ∧ ((fg v) s).isLeft} * (((m * v0.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * α x f) = 0 := by
          have hupd0 : ∀ v e, update (fg v) 0 (Sum.inl e) = Fin.cons (Sum.inl e) g := fun v e => by
            ext s; refine Fin.cases (by simp [fg]) (fun j => by simp [fg]) s
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun x _ => ?_
          cases hx0 : x 0 with
          | inr _ => refine Finset.sum_eq_zero fun v _ => by simp [fg]
          | inl e =>
            have hfg0 : ∀ v, fg v 0 = Sum.inr v := fun _ => Fin.cons_zero _ _
            by_cases hxeq : x = Fin.cons (Sum.inl e) g
            · have hterm : ∀ v : Fin (K + 1), cR v * ((match (fg v) 0, (Sum.inl e : Fin (K + b + 1) ⊕ Fin (K + 1)) with
                  | .inr v0, .inl e0 => let q := e0.1 + 1 - v0.1; if h : x = update (fg v) 0 (Sum.inl e0) ∧ v0.1 ≤ e0.1 + 1 ∧ q ≤ m then
                      (-1 : R) ^ #{s | s < 0 ∧ ((fg v) s).isLeft} * (((m * v0.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * α x f) =
                  (cR v * (let q := e.1 + 1 - v.1; if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0)) * α x f := by
                intro v; rw [hfg0]; dsimp only
                by_cases hbd : v.1 ≤ e.1 + 1 ∧ e.1 + 1 - v.1 ≤ m
                · rw [dif_pos ⟨hxeq.trans (hupd0 v e).symm, hbd.1, hbd.2⟩, dif_pos hbd]
                  have hlt0 : #{s : Fin (b + 1) | s < 0 ∧ ((fg v) s).isLeft} = 0 := by
                    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _; exact fun h => not_lt_zero' h.1
                  rw [hlt0, pow_zero, one_mul]; ring
                · rw [dif_neg (fun h => hbd ⟨h.2.1, h.2.2⟩), dif_neg hbd]; ring
              calc _ = ∑ v : Fin (K + 1), (cR v * (let q := e.1 + 1 - v.1; if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0)) * α x f :=
                  Finset.sum_congr rfl fun v _ => hterm v
                _ = (∑ v : Fin (K + 1), cR v * (let q := e.1 + 1 - v.1; if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0)) * α x f :=
                  (Finset.sum_mul _ _ _).symm
                _ = 0 := by rw [wm_mul_cR_eq_zero a b e, zero_mul]
            · refine Finset.sum_eq_zero fun v _ => ?_
              rw [hfg0]; dsimp only
              rw [dif_neg (fun h => hxeq (h.1.trans (hupd0 v e)))]; ring
        have hts : ∀ j : Fin b, ∑ v : Fin (K + 1), ∑ x : I, cR v * ((match (fg v) j.succ, x j.succ with
            | .inr v0, .inl e => let q := e.1 + 1 - v0.1; if h : x = update (fg v) j.succ (Sum.inl e) ∧ v0.1 ≤ e.1 + 1 ∧ q ≤ m then
              (-1 : R) ^ #{s | s < j.succ ∧ ((fg v) s).isLeft} * (((m * v0.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * α x f) = 0 := by
          intro j
          cases hgj : g j with
          | inl _ => refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x _ => by simp [fg, Fin.cons_succ, hgj]
          | inr v0 =>
            have hupdS : ∀ v e, update (fg v) j.succ (Sum.inl e) = Fin.cons (Sum.inr v) (update g j (Sum.inl e)) := fun v e => by
              ext s; refine Fin.cases (by simp [fg, update_of_ne (Fin.succ_ne_zero j).symm]) (fun i => by by_cases hi : i = j <;> simp [fg, hi, Fin.succ_inj]) s
            have hcardS : ∀ v, #{s | s < j.succ ∧ ((fg v) s).isLeft} = #{s : Fin b | s < j ∧ (g s).isLeft} := fun v => by
              refine Finset.card_bij (fun s hs => s.pred (by intro h0; subst h0; simp [fg] at hs)) ?_ ?_ ?_
              · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
                have hne0 : s ≠ 0 := by intro h0; subst h0; simp [fg] at hs
                have hs0 : 0 < s.1 := Fin.pos_of_ne_zero hne0
                refine ⟨Fin.lt_def.mpr (by have := Fin.lt_def.mp hs.1; simp at this ⊢; omega), ?_⟩
                obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hne0; simpa [fg] using hs.2
              · intro s₁ h₁ s₂ h₂ heq
                have h1 : s₁ ≠ 0 := by intro h0; subst h0; simp [fg] at h₁
                have h2 : s₂ ≠ 0 := by intro h0; subst h0; simp [fg] at h₂
                obtain ⟨i₁, rfl⟩ := Fin.exists_succ_eq.mpr h1; obtain ⟨i₂, rfl⟩ := Fin.exists_succ_eq.mpr h2
                simpa using congrArg Fin.succ heq
              · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
                exact ⟨i.succ, by simp [fg, Fin.succ_lt_succ_iff, hi.1, hi.2], by simp⟩
            have hsum_x : ∀ v : Fin (K + 1), (∑ x : I, cR v * ((match (fg v) j.succ, x j.succ with
                | .inr v0', .inl e => let q := e.1 + 1 - v0'.1; if h : x = update (fg v) j.succ (Sum.inl e) ∧ v0'.1 ≤ e.1 + 1 ∧ q ≤ m then
                  (-1 : R) ^ #{s | s < j.succ ∧ ((fg v) s).isLeft} * (((m * v0'.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * α x f)) =
                ∑ e : Fin (K + b + 1), ((let q := e.1 + 1 - v0.1; if h : v0.1 ≤ e.1 + 1 ∧ q ≤ m then
                  (-1 : R) ^ #{s : Fin b | s < j ∧ (g s).isLeft} * (((m * v0.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0) *
                  (cR v * α (Fin.cons (Sum.inr v) (update g j (Sum.inl e))) f)) := by
              intro v
              have hsplit_e : ∀ x : I, cR v * ((match (fg v) j.succ, x j.succ with
                  | .inr v0', .inl e => let q := e.1 + 1 - v0'.1; if h : x = update (fg v) j.succ (Sum.inl e) ∧ v0'.1 ≤ e.1 + 1 ∧ q ≤ m then
                    (-1 : R) ^ #{s | s < j.succ ∧ ((fg v) s).isLeft} * (((m * v0'.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0) * α x f) =
                  ∑ e : Fin (K + b + 1), if x = Fin.cons (Sum.inr v) (update g j (Sum.inl e)) then
                    (let q := e.1 + 1 - v0.1; if h : v0.1 ≤ e.1 + 1 ∧ q ≤ m then
                      (-1 : R) ^ #{s : Fin b | s < j ∧ (g s).isLeft} * (((m * v0.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0) *
                      (cR v * α (Fin.cons (Sum.inr v) (update g j (Sum.inl e))) f) else 0 := by
                intro x
                have hfgj : fg v j.succ = Sum.inr v0 := by simp [fg, hgj]
                rw [hfgj]
                cases hxj : x j.succ with
                | inr _ =>
                  dsimp only; rw [zero_mul, mul_zero]; symm; refine Finset.sum_eq_zero fun e _ => ?_
                  rw [if_neg]; intro heq; have := congrFun heq j.succ; simp [hxj] at this
                | inl e0 =>
                  dsimp only; rw [Finset.sum_eq_single e0]
                  · by_cases hxeq : x = Fin.cons (Sum.inr v) (update g j (Sum.inl e0))
                    · rw [if_pos hxeq]
                      by_cases hbd : v0.1 ≤ e0.1 + 1 ∧ e0.1 + 1 - v0.1 ≤ m
                      · rw [dif_pos ⟨hxeq.trans (hupdS v e0).symm, hbd.1, hbd.2⟩, dif_pos hbd, hcardS v]; subst hxeq; ring
                      · rw [dif_neg (fun h => hbd ⟨h.2.1, h.2.2⟩), dif_neg hbd]; ring
                    · rw [if_neg hxeq, dif_neg (fun h => hxeq (h.1.trans (hupdS v e0)))]; ring
                  · intro e _ hne; rw [if_neg]; intro heq; have := congrFun heq j.succ; simp [hxj] at this; exact hne this.symm
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
              simp_rw [hsplit_e]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => by simp
            simp_rw [hsum_x]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun e _ => by rw [← Finset.mul_sum, hα.2.2.2 f (update g j (Sum.inl e)), mul_zero]
        rw [ht0, zero_add]; exact Finset.sum_eq_zero fun j _ => hts j
      rw [h1, h2, sub_self]

lemma valid_S_and_Z (a b : ℕ) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    let H (n : ℤ) (q : R) := q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat
    let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
    let SymP (u : I → R) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
    let gS p n : Set (I → R) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u |
      (∀ f, #{t | (f t).isLeft} ≠ (-p).toNat → u f = 0) ∧ (∀ f, H (n + p) (u f)) ∧ SymP u} else {0}
    let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
      | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
        (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
    let cR (v : Fin (K + 1)) : R := ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1
    let HomL (q : ℤ) : Set (Matrix I I R) := {α |
      (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - q → α f' f = 0) ∧
      (∀ f, SymP (α · f)) ∧ (∀ f', SymP (α f')) ∧ ∀ f g, ∑ v, cR v * α (Fin.cons (.inr v) g) f = 0}
    let dH (q : ℤ) (α : Matrix I I R) := M * α - (-1 : R) ^ q.natAbs • (α * M)
    let gZ p n : Set (Matrix I I R) := if p < 0 then {α ∈ HomL p | ∀ f' f, H (n + p + (b + 1) * a) (α f' f)}
      else if p = 0 then {α ∈ HomL 0 | dH 0 α = 0 ∧ ∀ f' f, H (n + (b + 1) * a) (α f' f)} else {0}
    let dZ p : Matrix I I R →ₗ[R] Matrix I I R := if p < 0 then
      { toFun := dH p
        map_add' := fun _ _ => by dsimp [dH]; rw [mul_add, add_mul, smul_add, sub_add_sub_comm]
        map_smul' := fun r _ => by dsimp [dH]; simp only [mul_smul_comm, smul_mul_assoc, smul_comm _ r, smul_sub] }
      else 0
    (∀ p n, (0 : I → R) ∈ gS p n ∧ ∀ x ∈ gS p n, (∀ c y, y ∈ gS p n → (C c : R) • x + y ∈ gS p n) ∧
      (∀ k, (X k : R) • x ∈ gS p (n + 1)) ∧ mulVecLin M x ∈ gS (p + 1) n ∧ mulVecLin M (mulVecLin M x) = 0 ∧ (0 < p → x = 0)) ∧
    (∀ p n, (0 : Matrix I I R) ∈ gZ p n ∧ ∀ α ∈ gZ p n, (∀ c β, β ∈ gZ p n → (C c : R) • α + β ∈ gZ p n) ∧
      (∀ k, (X k : R) • α ∈ gZ p (n + 1)) ∧ dZ p α ∈ gZ (p + 1) n ∧ dZ (p + 1) (dZ p α) = 0 ∧ (0 < p → α = 0)) := by
  intro m K R H I SymP gS M cR HomL dH gZ dZ
  have ⟨hH_zero, hH_add, _, hH_sub, hH_C, hH_X, hH_mul1, hH_sum⟩ := hom_H_props (m := m)
  have ⟨hM_hom, hM_card, hM_sq⟩ := M_basic_props a b
  have hM_sym := M_sym_props a b
  have ⟨hdH_sq, hdH_mem⟩ := dH_preserves_HomL a b
  have hM_sq_vec : ∀ u : I → R, mulVecLin M (mulVecLin M u) = 0 := fun u => by
    change (M.toLin' ∘ₗ M.toLin') u = 0
    rw [← Matrix.toLin'_mul, hM_sq, map_zero, LinearMap.zero_apply]
  constructor
  · intro p n; refine ⟨?_, ?_⟩
    · dsimp only [gS]; split_ifs
      · exact ⟨fun _ _ => rfl, fun _ => hH_zero _, fun _ _ => by simp⟩
      · rfl
    · intro x hx; refine ⟨?_, ?_, ?_, hM_sq_vec x, ?_⟩
      · intro c y hy; dsimp only [gS] at hx hy ⊢
        by_cases hp : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0
        · rw [if_pos hp] at hx hy ⊢
          refine ⟨fun f hf => by simp [hx.1 f hf, hy.1 f hf], fun f => hH_add (hH_C c (hx.2.1 f)) (hy.2.1 f), fun f s => ?_⟩
          have h1 := hx.2.2 f s; have h2 := hy.2.2 f s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2]; split_ifs <;> ring
        · rw [if_neg hp] at hx hy ⊢; simp [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
      · intro k; dsimp only [gS] at hx ⊢
        by_cases hp : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0
        · rw [if_pos hp] at hx ⊢
          refine ⟨fun f hf => by simp [hx.1 f hf], fun f => by rw [show n + 1 + p = n + p + 1 by omega]; exact hH_X k (hx.2.1 f), fun f s => ?_⟩
          have h1 := hx.2.2 f s; simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢; rw [h1]; split_ifs <;> ring
        · rw [if_neg hp] at hx ⊢; simp [Set.mem_singleton_iff.mp hx]
      · dsimp only [gS] at hx ⊢
        by_cases hp : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0
        · rw [if_pos hp] at hx
          by_cases hp1 : -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0
          · rw [if_pos hp1]; refine ⟨?_, ?_, (hM_sym x hx.2.2).1⟩
            · intro f hf; change ∑ f', M f f' * x f' = 0; refine Finset.sum_eq_zero fun f' _ => ?_
              by_cases hMf : M f f' = 0
              · rw [hMf, zero_mul]
              · have hc := hM_card f f' hMf; rw [hx.1 f' (by omega), mul_zero]
            · intro f; change H (n + (p + 1)) (∑ f', M f f' * x f')
              rw [show n + (p + 1) = n + p + 1 by omega]
              exact hH_sum univ fun f' _ => hH_mul1 (hM_hom f f') (hx.2.1 f')
          · rw [if_neg hp1]; show mulVecLin M x = 0; funext f; change ∑ f', M f f' * x f' = 0
            have hp0 : p = 0 := by omega
            subst hp0; refine Finset.sum_eq_zero fun f' _ => ?_
            by_cases hMf : M f f' = 0
            · rw [hMf, zero_mul]
            · have hc := hM_card f f' hMf; rw [hx.1 f' (by omega), mul_zero]
        · rw [if_neg hp] at hx; rw [Set.mem_singleton_iff.mp hx, map_zero]; split_ifs
          · exact ⟨fun _ _ => rfl, fun _ => hH_zero _, fun _ _ => by simp⟩
          · rfl
      · intro hp; dsimp only [gS] at hx; rw [if_neg (by omega)] at hx; exact Set.mem_singleton_iff.mp hx
  · have hHom_zero : ∀ p, (0 : Matrix I I R) ∈ HomL p := fun p =>
      ⟨fun _ _ _ => rfl, fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ => by simp⟩
    have hHom_lin : ∀ {p α β} (c : ℂ), α ∈ HomL p → β ∈ HomL p → (C c : R) • α + β ∈ HomL p := by
      intro p α β c hα hβ
      refine ⟨fun f' f hne => by simp [hα.1 f' f hne, hβ.1 f' f hne],
        fun f f' s => by have h1 := hα.2.1 f f' s; have h2 := hβ.2.1 f f' s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at *; rw [h1, h2]; split_ifs <;> ring,
        fun f' f s => by have h1 := hα.2.2.1 f' f s; have h2 := hβ.2.2.1 f' f s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at *; rw [h1, h2]; split_ifs <;> ring,
        fun f g => by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]; rw [hβ.2.2.2 f g, add_zero]; calc ∑ v, cR v * (C c * α (Fin.cons (.inr v) g) f) = C c * ∑ v, cR v * α (Fin.cons (.inr v) g) f := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
          _ = 0 := by rw [hα.2.2.2 f g, mul_zero]⟩
    have hHom_X : ∀ {p α} (k : Fin (m + 1)), α ∈ HomL p → (X k : R) • α ∈ HomL p := by
      intro p α k hα
      refine ⟨fun f' f hne => by simp [hα.1 f' f hne],
        fun f f' s => by have h1 := hα.2.1 f f' s; simp only [Matrix.smul_apply, smul_eq_mul] at *; rw [h1]; split_ifs <;> ring,
        fun f' f s => by have h1 := hα.2.2.1 f' f s; simp only [Matrix.smul_apply, smul_eq_mul] at *; rw [h1]; split_ifs <;> ring,
        fun f g => by simp only [Matrix.smul_apply, smul_eq_mul]; calc ∑ v, cR v * (X k * α (Fin.cons (.inr v) g) f) = X k * ∑ v, cR v * α (Fin.cons (.inr v) g) f := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
          _ = 0 := by rw [hα.2.2.2 f g, mul_zero]⟩
    have hdH_homog : ∀ {p n α}, (∀ f' f, H (n + p + (b + 1) * a) (α f' f)) → ∀ f' f, H (n + (p + 1) + (b + 1) * a) (dH p α f' f) := by
      intro p n α hα f' f; dsimp [dH]; simp only [mul_apply]
      rw [show n + (p + 1) + (b + 1) * a = n + p + (b + 1) * a + 1 by omega]
      refine hH_sub (hH_sum univ fun f'' _ => hH_mul1 (show (M f' f'').IsHomogeneous 1 from hM_hom f' f'') (hα f'' f)) ?_
      rw [show (-1 : R) ^ p.natAbs = C ((-1 : ℂ) ^ p.natAbs) by simp]
      exact hH_C _ (hH_sum univ fun f'' _ => by rw [mul_comm (α f' f'')]; exact hH_mul1 (show (M f'' f).IsHomogeneous 1 from hM_hom f'' f) (hα f' f''))
    intro p n; refine ⟨?_, ?_⟩
    · dsimp only [gZ]; split_ifs
      · exact ⟨hHom_zero p, fun _ _ => hH_zero _⟩
      · exact ⟨hHom_zero 0, by simp [dH], fun _ _ => hH_zero _⟩
      · rfl
    · intro α hα; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c β hβ; dsimp only [gZ] at hα hβ ⊢
        by_cases h1 : p < 0
        · rw [if_pos h1] at hα hβ ⊢; exact ⟨hHom_lin c hα.1 hβ.1, fun f' f => hH_add (hH_C c (hα.2 f' f)) (hβ.2 f' f)⟩
        · by_cases h2 : p = 0
          · rw [if_neg h1, if_pos h2] at hα hβ ⊢
            refine ⟨hHom_lin c hα.1 hβ.1, ?_, fun f' f => hH_add (hH_C c (hα.2.2 f' f)) (hβ.2.2 f' f)⟩
            dsimp [dH]; rw [mul_add, add_mul, smul_add, ← sub_add_sub_comm, mul_smul_comm, smul_mul_assoc, smul_comm _ (C c : R), ← smul_sub]
            change (C c : R) • dH 0 α + dH 0 β = 0; rw [hα.2.1, hβ.2.1, smul_zero, add_zero]
          · rw [if_neg h1, if_neg h2] at hα hβ ⊢; rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ]; simp
      · intro k; dsimp only [gZ] at hα ⊢
        by_cases h1 : p < 0
        · rw [if_pos h1] at hα ⊢
          exact ⟨hHom_X k hα.1, fun f' f => by rw [show n + 1 + p + (b + 1) * a = n + p + (b + 1) * a + 1 by omega]; exact hH_X k (hα.2 f' f)⟩
        · by_cases h2 : p = 0
          · rw [if_neg h1, if_pos h2] at hα ⊢
            refine ⟨hHom_X k hα.1, ?_, fun f' f => by rw [show n + 1 + (b + 1) * a = n + (b + 1) * a + 1 by omega]; exact hH_X k (hα.2.2 f' f)⟩
            dsimp [dH]; rw [mul_smul_comm, smul_mul_assoc, smul_comm _ (X k : R), ← smul_sub]
            change (X k : R) • dH 0 α = 0; rw [hα.2.1, smul_zero]
          · rw [if_neg h1, if_neg h2] at hα ⊢; rw [Set.mem_singleton_iff.mp hα]; simp
      · dsimp only [dZ, gZ] at hα ⊢
        by_cases hp1 : p < -1
        · rw [if_pos (by omega : p < 0)] at hα; rw [if_pos (by omega : p < 0), if_pos (by omega : p + 1 < 0)]
          exact ⟨hdH_mem p α hα.1, hdH_homog hα.2⟩
        · by_cases hpm1 : p = -1
          · subst hpm1; rw [if_pos (by omega : (-1 : ℤ) < 0)] at hα
            rw [if_pos (by omega : (-1 : ℤ) < 0), if_neg (by omega), if_pos (by omega)]
            have hm1 : (-1 : ℤ) + 1 = 0 := rfl
            have hd1 : dH (-1) α ∈ HomL 0 := hm1 ▸ hdH_mem (-1) α hα.1
            have hd2 : dH 0 (dH (-1) α) = 0 := by have hsq := hdH_sq (-1) α; rwa [hm1] at hsq
            have hd3 : ∀ f' f, H (n + (b + 1) * a) (dH (-1) α f' f) := fun f' f => by
              have hh := hdH_homog hα.2 f' f
              rwa [show n + (-1 + 1) + (b + 1) * a = n + (b + 1) * a by omega] at hh
            exact ⟨hd1, hd2, hd3⟩
          · rw [if_neg (by omega : ¬ p < 0), LinearMap.zero_apply]
            split_ifs
            · exact ⟨hHom_zero _, fun _ _ => hH_zero _⟩
            · exact ⟨hHom_zero 0, by simp [dH], fun _ _ => hH_zero _⟩
            · rfl
      · dsimp only [dZ]
        by_cases hp1 : p < -1
        · rw [if_pos (by omega : p < 0), if_pos (by omega : p + 1 < 0)]; exact hdH_sq p α
        · by_cases hp0 : p < 0
          · rw [if_pos hp0, if_neg (by omega : ¬ p + 1 < 0), LinearMap.zero_apply]
          · rw [if_neg hp0, LinearMap.zero_apply, map_zero]
      · intro hp; dsimp only [gZ] at hα; rw [if_neg (by omega), if_neg (by omega)] at hα; exact Set.mem_singleton_iff.mp hα

lemma lift_affine_qis (a b : ℕ) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    let A := MvPolynomial (Fin m) ℂ
    let H (n : ℤ) (q : R) := q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat
    let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
    let SymP {S : Type} [CommRing S] (u : I → S) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
    let Sym l p n : Set (I → R) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u |
      (∀ f, #{t | (f t).isLeft} ≠ l → u f = 0) ∧ (∀ f, H (n + p) (u f)) ∧ SymP u} else {0}
    let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
      | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
        (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
    let cR (v : Fin (K + 1)) : R := ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1
    let HomL (S : Type) [CommRing S] (c : Fin (K + 1) → S) (q : ℤ) : Set (Matrix I I S) := {α |
      (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - q → α f' f = 0) ∧
      (∀ f, SymP (α · f)) ∧ (∀ f', SymP (α f')) ∧ ∀ f g, ∑ v, c v * α (Fin.cons (.inr v) g) f = 0}
    let dH (S : Type) [CommRing S] (MS : Matrix I I S) (q : ℤ) (α : Matrix I I S) := MS * α - (-1 : S) ^ q.natAbs • (α * MS)
    let gZ p n : Set (Matrix I I R) := if p < 0 then {α ∈ HomL R cR p | ∀ f' f, H (n + p + (b + 1) * a) (α f' f)}
      else if p = 0 then {α ∈ HomL R cR 0 | dH R M 0 α = 0 ∧ ∀ f' f, H (n + (b + 1) * a) (α f' f)} else {0}
    let dZ p : Matrix I I R →ₗ[R] Matrix I I R := if p < 0 then
      { toFun := dH R M p
        map_add' := fun _ _ => by dsimp [dH]; rw [mul_add, add_mul, smul_add, sub_add_sub_comm]
        map_smul' := fun r _ => by dsimp [dH]; simp only [mul_smul_comm, smul_mul_assoc, smul_comm _ r, smul_sub] }
      else 0
    ∀ (L : ℤ → ℕ) (D : Matrix I I R), (∀ f f', (D f f').IsHomogeneous 1) →
      ∀ Φ : ∀ _ : ℤ, (I → R) →ₗ[R] Matrix I I R,
      (∀ p f f' g, (Φ p (Pi.single f 1) f' g).IsHomogeneous ((b + 1) * a)) →
      (∀ p u, u ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ L p → u f = 0) ∧ SymP u} else {0}) →
        Φ p u ∈ HomL R cR p ∧ dH R M p (Φ p u) = Φ (p + 1) (mulVecLin D u)) →
      (∀ k : Fin (m + 1), let ρ : R →ₐ[ℂ] A := aeval (k.insertNth (α := fun _ => A) 1 X)
        let MA := M.map ρ; let DA := D.map ρ; let cA := ρ ∘ cR; let ΦA q (u : I → A) : Matrix I I A := ∑ f, u f • (Φ q (Pi.single f 1)).map ρ
        let S0 p : Set (I → A) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ L p → u f = 0) ∧ SymP u} else {0}
        ∀ p ≤ -2,
          (∀ u β, u ∈ S0 (p + 1) → β ∈ HomL A cA p → mulVecLin DA u = 0 → ΦA (p + 1) u = dH A MA p β → ∃ w ∈ S0 p, u = mulVecLin DA w) ∧
          (∀ γ ∈ HomL A cA (p + 1), dH A MA (p + 1) γ = 0 → ∃ u ∈ S0 (p + 1), ∃ β ∈ HomL A cA p, mulVecLin DA u = 0 ∧ γ = ΦA (p + 1) u + dH A MA p β)) →
      (∀ p u, u ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ L p → u f = 0) ∧ SymP u} else {0}) →
        p = 0 → mulVecLin D u = 0) →
      ∃ f : ∀ _ : ℤ, (I → R) →ₗ[R] Matrix I I R,
        (∀ p n x, x ∈ Sym (L p) p n → f p x ∈ gZ p n ∧ dZ p (f p x) = f (p + 1) (mulVecLin D x)) ∧
        ∀ k p, p ≤ -2 → let z : R := X k
        (∀ s : ℕ, ∀ n x y, z ^ s • mulVecLin D x = 0 → z ^ s • f (p + 1) x = dZ p y → x ∈ Sym (L (p + 1)) (p + 1) n → y ∈ gZ p (n + s) →
          ∃ s' : ℕ, ∃ w, z ^ s' • x = mulVecLin D w ∧ w ∈ Sym (L p) p (n + s')) ∧
        (∀ s : ℕ, ∀ n y, z ^ s • dZ (p + 1) y = 0 → y ∈ gZ (p + 1) n →
          ∃ s' : ℕ, ∃ x w, z ^ s' • mulVecLin D x = 0 ∧ z ^ s' • y = f (p + 1) x + dZ p w ∧ x ∈ Sym (L (p + 1)) (p + 1) (n + s') ∧ w ∈ gZ p (n + s')) := by
  intro m K R A H I SymP Sym M cR HomL dH gZ dZ L D hD_hom Φ hΦ_hom hΦ_cpx hΦ_aff hD_zero0
  have ⟨hH_zero, hH_add, _, hH_sub, hH_C, hH_X, hH_mul1, hH_sum⟩ := hom_H_props (m := m)
  have ⟨hM_hom, _, _⟩ := M_basic_props a b
  have hvec_exp : ∀ (u : I → R), u = ∑ f : I, u f • Pi.single f 1 := fun u => by
    funext f0; rw [Finset.sum_apply, Finset.sum_eq_single f0]
    · simp
    · intro f _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact absurd (mem_univ f0) hnot
  have hba_nn : (0 : ℤ) ≤ ((b : ℤ) + 1) * (a : ℤ) := by positivity
  have hba_cast : (((b + 1) * a : ℕ) : ℤ) = ((b : ℤ) + 1) * (a : ℤ) := by push_cast; rfl
  have hΦ_deg : ∀ q n' (u : I → R), (∀ f, H (n' + q) (u f)) → ∀ f' g, H (n' + q + (b + 1) * a) (Φ q u f' g) := by
    intro q n' u hu f' g
    rw [hvec_exp u, map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    refine hH_sum univ fun f _ => ?_
    rcases hu f with h0 | ⟨hn, hh⟩
    · rw [h0, zero_mul]; exact hH_zero _
    · refine Or.inr ⟨by omega, ?_⟩
      have hto : (n' + q + ((b : ℤ) + 1) * (a : ℤ)).toNat = (n' + q).toNat + (b + 1) * a := by omega
      rw [hto]; exact hh.mul (hΦ_hom q f f' g)
  refine ⟨fun p => if p ≤ 0 then Φ p else 0, ?_, ?_⟩
  · intro p n x hx
    have hx_in : x ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ L p → u f = 0) ∧ SymP u} else {0}) := by
      dsimp only [Sym] at hx; split_ifs at hx ⊢
      · exact ⟨hx.1, hx.2.2⟩
      · exact hx
    have hx_deg : ∀ f, H (n + p) (x f) := by
      dsimp only [Sym] at hx; split_ifs at hx
      · exact hx.2.1
      · rw [Set.mem_singleton_iff.mp hx]; intro _; exact hH_zero _
    have ⟨hΦm, hΦd⟩ := hΦ_cpx p x hx_in
    dsimp only
    by_cases hp1 : p < -1
    · rw [if_pos (by omega : p ≤ 0), if_pos (by omega : p + 1 ≤ 0)]
      dsimp only [gZ, dZ]; rw [if_pos (by omega : p < 0), if_pos (by omega : p < 0)]
      exact ⟨⟨hΦm, hΦ_deg p n x hx_deg⟩, hΦd⟩
    · by_cases hpm1 : p = -1
      · subst hpm1; rw [if_pos (by omega : (-1 : ℤ) ≤ 0), if_pos (by omega : (-1 : ℤ) + 1 ≤ 0)]
        dsimp only [gZ, dZ]; rw [if_pos (by omega : (-1 : ℤ) < 0), if_pos (by omega : (-1 : ℤ) < 0)]
        exact ⟨⟨hΦm, hΦ_deg (-1) n x hx_deg⟩, hΦd⟩
      · by_cases hp0 : p = 0
        · subst hp0; rw [if_pos (le_refl 0), if_neg (by omega : ¬ (0 : ℤ) + 1 ≤ 0)]
          dsimp only [gZ, dZ]; rw [if_neg (by omega : ¬ (0 : ℤ) < 0), if_pos rfl, if_neg (by omega : ¬ (0 : ℤ) < 0)]
          have hDx0 : mulVecLin D x = 0 := hD_zero0 0 x hx_in rfl
          have hd0 : dH R M 0 (Φ 0 x) = 0 := by rw [hΦd, hDx0, map_zero]
          exact ⟨⟨hΦm, hd0, fun f' f => by simpa using hΦ_deg 0 n x hx_deg f' f⟩, rfl⟩
        · rw [if_neg (by omega : ¬ p ≤ 0), if_neg (by omega : ¬ p + 1 ≤ 0)]
          dsimp only [gZ, dZ]; rw [if_neg (by omega : ¬ p < 0), if_neg (by omega : ¬ p = 0), if_neg (by omega : ¬ p < 0)]
          exact ⟨rfl, rfl⟩
  · intro k p hp z
    let ρ : R →ₐ[ℂ] A := aeval (k.insertNth (α := fun _ => A) 1 X)
    have hρz : ρ z = 1 := by dsimp [ρ, z]; rw [MvPolynomial.aeval_X, Fin.insertNth_apply_same]
    let MA := M.map ρ; let DA := D.map ρ; let cA := ρ ∘ cR
    let ΦA q (u : I → A) : Matrix I I A := ∑ f, u f • (Φ q (Pi.single f 1)).map ρ
    have hΦ_map : ∀ q (u : I → R), (Φ q u).map ρ = ΦA q (ρ ∘ u) := by
      intro q u
      conv_lhs => rw [hvec_exp u, map_sum]
      ext f' g
      simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, ΦA, Function.comp_apply]
    have hD_map : ∀ (u : I → R), ρ ∘ (mulVecLin D u) = mulVecLin DA (ρ ∘ u) := by
      intro u; funext f; simp only [Function.comp_apply, mulVecLin_apply, mulVec, dotProduct, map_sum, map_mul, DA, Matrix.map_apply]
    have hdH_map : ∀ q (α : Matrix I I R), (dH R M q α).map ρ = dH A MA q (α.map ρ) := by
      intro q α; ext f' f
      simp only [dH, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, mul_apply, smul_eq_mul, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, MA]
    have hρ_vec_hom : ∀ (n' : ℤ) (u v : I → R), (∀ f, H n' (u f)) → (∀ f, H n' (v f)) → ρ ∘ u = ρ ∘ v → u = v := by
      intro n' u v hu hv heq; funext f
      have hdiff : H n' (u f - v f) := hH_sub (hu f) (hv f)
      have h0 : ρ (u f - v f) = 0 := by rw [map_sub, sub_eq_zero]; exact congrFun heq f
      rcases hdiff with hzero | ⟨_, hh⟩
      · exact sub_eq_zero.mp hzero
      · exact sub_eq_zero.mp (dehom_inj_homog k n'.toNat (u f - v f) hh h0)
    have hρ_mat_hom : ∀ (n' : ℤ) (α β : Matrix I I R), (∀ f' f, H n' (α f' f)) → (∀ f' f, H n' (β f' f)) → α.map ρ = β.map ρ → α = β := by
      intro n' α β hα hβ heq; refine Matrix.ext fun f' f => ?_
      have hdiff : H n' (α f' f - β f' f) := hH_sub (hα f' f) (hβ f' f)
      have h0 : ρ (α f' f - β f' f) = 0 := by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun heq f') f
      rcases hdiff with hzero | ⟨_, hh⟩
      · exact sub_eq_zero.mp hzero
      · exact sub_eq_zero.mp (dehom_inj_homog k n'.toNat (α f' f - β f' f) hh h0)
    have hS_to_A : ∀ q n' (u : I → R), u ∈ Sym (L q) q n' →
        (ρ ∘ u) ∈ (if -(b + 1 : ℤ) ≤ q ∧ q ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ L q → u f = 0) ∧ SymP u} else {0}) := by
      intro q n' u hu; dsimp only [Sym] at hu; split_ifs at hu ⊢
      · refine ⟨fun f hf => by simp [hu.1 f hf], fun f s => ?_⟩
        have h1 := hu.2.2 f s; simp only [Function.comp_apply] at h1 ⊢
        rw [h1]; split_ifs <;> simp
      · rw [Set.mem_singleton_iff.mp hu]; funext f; simp
    have hHom_to_A : ∀ q (α : Matrix I I R), α ∈ HomL R cR q → α.map ρ ∈ HomL A cA q := by
      intro q α hα
      refine ⟨fun f' f hne => by simp [hα.1 f' f hne],
        fun f f' s => by have h1 := hα.2.1 f f' s; dsimp only at h1; simp only [Matrix.map_apply]; rw [h1]; split_ifs <;> simp,
        fun f' f s => by have h1 := hα.2.2.1 f' f s; simp only [Matrix.map_apply]; rw [h1]; split_ifs <;> simp,
        fun f g => by have := congrArg ρ (hα.2.2.2 f g); simpa [cA, map_sum, map_mul] using this⟩
    have hpow_z : ∀ (s' : ℕ) (n' : ℤ) (q : R), H n' q → H (n' + s') (z ^ s' * q) := by
      intro s'; induction s' with
      | zero => intro n' q hq; simpa using hq
      | succ s' ih =>
        intro n' q hq; rw [pow_succ', mul_assoc, show n' + ((s' + 1 : ℕ) : ℤ) = (n' + (s' : ℤ)) + 1 by omega]
        exact hH_X k (ih n' q hq)
    have hD_deg : ∀ (n' : ℤ) (u : I → R), (∀ f, H n' (u f)) → ∀ f, H (n' + 1) (mulVecLin D u f) :=
      fun n' u hu f => hH_sum univ fun f' _ => hH_mul1 (hD_hom f f') (hu f')
    have hdH_deg : ∀ q (n' : ℤ) (α : Matrix I I R), (∀ f' f, H n' (α f' f)) → ∀ f' f, H (n' + 1) (dH R M q α f' f) := by
      intro q n' α hα f' f; dsimp [dH]; simp only [mul_apply]
      refine hH_sub (hH_sum univ fun f'' _ => hH_mul1 (show (M f' f'').IsHomogeneous 1 from hM_hom f' f'') (hα f'' f)) ?_
      rw [show (-1 : R) ^ q.natAbs = C ((-1 : ℂ) ^ q.natAbs) by simp]
      exact hH_C _ (hH_sum univ fun f'' _ => by rw [mul_comm]; exact hH_mul1 (show (M f'' f).IsHomogeneous 1 from hM_hom f'' f) (hα f' f''))
    obtain ⟨hAffInj, hAffSurj⟩ := hΦ_aff k p hp
    constructor
    · intro s n x y hDx hEq hx hy
      dsimp only at hEq; rw [if_pos (by omega : p + 1 ≤ 0)] at hEq
      dsimp only [dZ, gZ] at hEq hy; rw [if_pos (by omega : p < 0)] at hEq hy
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hEq
      have hDxA : mulVecLin DA (ρ ∘ x) = 0 := by
        have := congrArg (fun v : I → R => ρ ∘ v) hDx
        have hl : ρ ∘ (z ^ s • mulVecLin D x) = mulVecLin DA (ρ ∘ x) := by
          funext f; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hρz, one_pow, one_mul]
          exact congrFun (hD_map x) f
        rw [hl] at this; exact this
      have hEqA : ΦA (p + 1) (ρ ∘ x) = dH A MA p (y.map ρ) := by
        have := congrArg (Matrix.map · ρ) hEq
        have hl : (z ^ s • Φ (p + 1) x).map ρ = ΦA (p + 1) (ρ ∘ x) := by
          rw [← hΦ_map]; ext f' f; simp [hρz]
        rw [hl, hdH_map] at this; exact this
      obtain ⟨wA, hwA, hxwA⟩ := hAffInj (ρ ∘ x) (y.map ρ) (hS_to_A (p + 1) n x hx) (hHom_to_A p y hy.1) hDxA hEqA
      let s' : ℕ := (univ.sup fun f => (wA f).totalDegree) + (-(n + p)).toNat
      have hd_ge : ∀ f, (wA f).totalDegree ≤ (n + s' + p).toNat := fun f => by
        have h1 : (wA f).totalDegree ≤ univ.sup fun f => (wA f).totalDegree := Finset.le_sup (f := fun f => (wA f).totalDegree) (mem_univ f)
        omega
      obtain ⟨Hlin, hHlin_hom, hHlin_ρ⟩ := exists_homog_lift k (n + s' + p).toNat
      let w : I → R := fun f => Hlin (wA f)
      have hw_ρ : ρ ∘ w = wA := funext fun f => hHlin_ρ (wA f)
      have hw_mem : w ∈ Sym (L p) p (n + s') := by
        dsimp only [Sym]; dsimp only at hwA; split_ifs with hpr
        · rw [if_pos hpr] at hwA
          refine ⟨fun f hf => by dsimp [w]; rw [hwA.1 f hf, map_zero],
            fun f => Or.inr ⟨by omega, hHlin_hom (wA f) (hd_ge f)⟩,
            fun f s0 => by dsimp [w]; have h1 := hwA.2 f s0; rw [h1]; split_ifs <;> simp⟩
        · rw [if_neg hpr] at hwA; change w = 0; funext f; dsimp [w]; rw [Set.mem_singleton_iff.mp hwA]; simp
      have hx_deg : ∀ f, H (n + (p + 1)) (x f) := by dsimp only [Sym] at hx; split_ifs at hx; exact hx.2.1; rw [Set.mem_singleton_iff.mp hx]; intro _; exact hH_zero _
      have hw_deg : ∀ f, H (n + s' + p) (w f) := by dsimp only [Sym] at hw_mem; split_ifs at hw_mem; exact hw_mem.2.1; rw [Set.mem_singleton_iff.mp hw_mem]; intro _; exact hH_zero _
      refine ⟨s', w, ?_, hw_mem⟩
      refine hρ_vec_hom (n + s' + p + 1) (z ^ s' • x) (mulVecLin D w)
        (fun f => by rw [show n + s' + p + 1 = n + (p + 1) + s' by omega]; exact hpow_z s' (n + (p + 1)) (x f) (hx_deg f))
        (hD_deg (n + s' + p) w hw_deg) ?_
      rw [hD_map, hw_ρ, ← hxwA]
      funext f; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hρz, one_pow, one_mul]
    · intro s n y hDy hy
      dsimp only; rw [if_pos (by omega : p + 1 ≤ 0)]
      dsimp only [dZ, gZ] at hDy hy ⊢
      rw [if_pos (by omega : p + 1 < 0)] at hDy hy
      simp_rw [if_pos (by omega : p < 0)]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hDy ⊢
      have hDyA : dH A MA (p + 1) (y.map ρ) = 0 := by
        have := congrArg (Matrix.map · ρ) hDy
        have hl : (z ^ s • dH R M (p + 1) y).map ρ = dH A MA (p + 1) (y.map ρ) := by
          rw [← hdH_map]; ext f' f; simp [hρz]
        rw [hl] at this; simpa using this
      obtain ⟨uA, huA, wA, hwA, hDuA, hyA⟩ := hAffSurj (y.map ρ) (hHom_to_A (p + 1) y hy.1) hDyA
      let s' : ℕ := (univ.sup fun f => (uA f).totalDegree) + (univ.sup fun q : I × I => (wA q.1 q.2).totalDegree) + (-(n + p)).toNat + 1
      have hdu_ge : ∀ f, (uA f).totalDegree ≤ (n + s' + (p + 1)).toNat := fun f => by
        have h1 : (uA f).totalDegree ≤ univ.sup fun f => (uA f).totalDegree := Finset.le_sup (f := fun f => (uA f).totalDegree) (mem_univ f)
        omega
      have hdw_ge : ∀ f' f, (wA f' f).totalDegree ≤ (n + s' + p + (b + 1) * a).toNat := fun f' f => by
        have h1 : (wA f' f).totalDegree ≤ univ.sup fun q : I × I => (wA q.1 q.2).totalDegree := Finset.le_sup (f := fun q : I × I => (wA q.1 q.2).totalDegree) (mem_univ (f', f))
        omega
      obtain ⟨Hu, hHu_hom, hHu_ρ⟩ := exists_homog_lift k (n + s' + (p + 1)).toNat
      obtain ⟨Hw, hHw_hom, hHw_ρ⟩ := exists_homog_lift k (n + s' + p + (b + 1) * a).toNat
      let x : I → R := fun f => Hu (uA f)
      let w : Matrix I I R := fun f' f => Hw (wA f' f)
      have hx_ρ : ρ ∘ x = uA := funext fun f => hHu_ρ (uA f)
      have hw_ρ : w.map ρ = wA := Matrix.ext fun f' f => hHw_ρ (wA f' f)
      have hx_mem : x ∈ Sym (L (p + 1)) (p + 1) (n + s') := by
        dsimp only [Sym]; dsimp only at huA; split_ifs with hpr
        · rw [if_pos hpr] at huA
          refine ⟨fun f hf => by dsimp [x]; rw [huA.1 f hf, map_zero],
            fun f => Or.inr ⟨by omega, hHu_hom (uA f) (hdu_ge f)⟩,
            fun f s0 => by dsimp [x]; have h1 := huA.2 f s0; rw [h1]; split_ifs <;> simp⟩
        · rw [if_neg hpr] at huA; change x = 0; funext f; dsimp [x]; rw [Set.mem_singleton_iff.mp huA]; simp
      have hx_deg : ∀ f, H (n + s' + (p + 1)) (x f) := by dsimp only [Sym] at hx_mem; split_ifs at hx_mem; exact hx_mem.2.1; rw [Set.mem_singleton_iff.mp hx_mem]; intro _; exact hH_zero _
      have hw_deg : ∀ f' f, H (n + s' + p + (b + 1) * a) (w f' f) := fun f' f => Or.inr ⟨by omega, hHw_hom (wA f' f) (hdw_ge f' f)⟩
      have hw_mem : w ∈ HomL R cR p := by
        refine ⟨fun f' f hne => by dsimp [w]; rw [hwA.1 f' f hne, map_zero],
          fun f f' s0 => by dsimp [w]; have h1 := hwA.2.1 f f' s0; dsimp only at h1; rw [h1]; split_ifs <;> simp,
          fun f' f s0 => by dsimp [w]; have h1 := hwA.2.2.1 f' f s0; rw [h1]; split_ifs <;> simp,
          fun f g => ?_⟩
        have hsum_hom : (∑ v, cR v * w (Fin.cons (.inr v) g) f).IsHomogeneous (a + (n + s' + p + (b + 1) * a).toNat) :=
          IsHomogeneous.sum _ _ _ fun v _ => (cR_isHomogeneous a b v).mul (hHw_hom _ (hdw_ge _ _))
        have hsum_ρ : ρ (∑ v, cR v * w (Fin.cons (.inr v) g) f) = 0 := by
          rw [map_sum]; simp_rw [map_mul, show ∀ v, ρ (w (Fin.cons (.inr v) g) f) = wA (Fin.cons (.inr v) g) f from fun v => hHw_ρ _]
          exact hwA.2.2.2 f g
        exact dehom_inj_homog k _ _ hsum_hom hsum_ρ
      have hDx0 : mulVecLin D x = 0 := by
        refine hρ_vec_hom (n + s' + (p + 1) + 1) (mulVecLin D x) 0 (hD_deg _ x hx_deg) (fun _ => hH_zero _) ?_
        rw [hD_map, hx_ρ, hDuA]; funext f; simp
      refine ⟨s', x, w, by rw [hDx0, smul_zero], ?_, hx_mem, ⟨hw_mem, hw_deg⟩⟩
      refine hρ_mat_hom (n + s' + (p + 1) + (b + 1) * a) (z ^ s' • y) (Φ (p + 1) x + dH R M p w)
        (fun f' f => by rw [show n + s' + (p + 1) + (b + 1) * a = n + (p + 1) + (b + 1) * a + s' by omega]; exact hpow_z s' _ (y f' f) (hy.2 f' f))
        (fun f' f => hH_add (hΦ_deg (p + 1) (n + s') x hx_deg f' f) (by rw [show n + s' + (p + 1) + (b + 1) * a = n + s' + p + (b + 1) * a + 1 by omega]; exact hdH_deg p _ w hw_deg f' f)) ?_
      have hl : (z ^ s' • y).map ρ = y.map ρ := Matrix.ext fun f' f => by simp [hρz]
      have hr : (Φ (p + 1) x + dH R M p w).map ρ = ΦA (p + 1) uA + dH A MA p wA := by
        rw [show (Φ (p + 1) x + dH R M p w).map ρ = (Φ (p + 1) x).map ρ + (dH R M p w).map ρ from Matrix.ext fun _ _ => map_add ρ _ _,
          hΦ_map, hx_ρ, hdH_map, hw_ρ]
      rw [hl, hr, hyA]

theorem main : H1 → H2 → OMA.R_mo_181518_R1_H2_R1.H4 := by
  intro h1 h2 a b ha
  let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
  let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
  let SymP (u : I → R) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
  let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
    | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
      (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
  have ⟨hM_hom, hM_card, _⟩ := M_basic_props a b
  have ⟨hVS, hVZ⟩ := valid_S_and_Z a b
  obtain ⟨ΦS, hΦS_hom, hΦS_cpx, hΦS_aff⟩ := h1 a b ha
  obtain ⟨ΦW, hΦW_hom, hΦW_cpx, hΦW_aff⟩ := h2 a b ha
  have hM_zero0 : ∀ p u, u ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ (-p).toNat → u f = 0) ∧ SymP u} else {0}) → p = 0 → mulVecLin M u = 0 := by
    intro p u hu hp0; subst hp0; rw [if_pos (by omega)] at hu; funext f; change ∑ f', M f f' * u f' = 0
    refine Finset.sum_eq_zero fun f' _ => ?_
    by_cases hM0 : M f f' = 0
    · rw [hM0, zero_mul]
    · have hc := hM_card f f' hM0; rw [hu.1 f' (by omega), mul_zero]
  have hMT_zero0 : ∀ p u, u ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-p).toNat → u f = 0) ∧ SymP u} else {0}) → p = 0 → mulVecLin Mᵀ u = 0 := by
    intro p u hu hp0; subst hp0; rw [if_pos (by omega)] at hu; funext f; change ∑ f', M f' f * u f' = 0
    refine Finset.sum_eq_zero fun f' _ => ?_
    by_cases hM0 : M f' f = 0
    · rw [hM0, zero_mul]
    · have hc := hM_card f' f hM0
      have hle : #{t | (f t).isLeft} ≤ b + 1 := by simpa using Finset.card_le_univ (univ.filter fun t => (f t).isLeft)
      rw [hu.1 f' (by omega), mul_zero]
  have hLiftW := lift_affine_qis a b (fun p => b + 1 - (-p).toNat) Mᵀ (fun f f' => hM_hom f' f) ΦW hΦW_hom hΦW_cpx hΦW_aff hMT_zero0
  have hLiftS := lift_affine_qis a b (fun p => (-p).toNat) M hM_hom ΦS hΦS_hom hΦS_cpx hΦS_aff hM_zero0
  exact ⟨hVS, fun _ => ModuleCat.of R (Matrix I I R), _, _, hVZ, hLiftW, hLiftS⟩

end OMA.R_mo_181518_R1_H2_R1_H4_R1

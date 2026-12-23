import OMAStatements.S_mo_487893
import Mathlib

namespace OMA.W264
open OMA.S_mo_487893 MvPolynomial

theorem prod_map_X (R : Type) [CommRing R] (n : ℕ) (s : Multiset (Fin n)) :
    (s.map (X : Fin n → MvPolynomial (Fin n) R)).prod = monomial (Multiset.toFinsupp s) 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    change monomial (Finsupp.single a 1) 1 * _ = _
    rw [monomial_mul, one_mul]

theorem coeff_hsymm (R : Type) [CommRing R] (n a : ℕ) (d : Fin n →₀ ℕ) :
    coeff d (hsymm (Fin n) R a) = if d.degree = a then 1 else 0 := by
  classical
  unfold hsymm
  rw [coeff_sum]
  simp only [prod_map_X, coeff_monomial]
  have hcard : ∀ s : Multiset (Fin n), (Multiset.toFinsupp s).degree = Multiset.card s := by
    intro s
    have := Finsupp.card_toMultiset (Multiset.toFinsupp s)
    rw [Multiset.toFinsupp_toMultiset] at this
    rw [this]; rfl
  split_ifs with h
  · have hc : Multiset.card (Finsupp.toMultiset d) = a := by
      rw [← hcard, Finsupp.toMultiset_toFinsupp]; exact h
    rw [Finset.sum_eq_single (Sym.mk (Finsupp.toMultiset d) hc)]
    · simp
    · intro s _ hs
      rw [if_neg]
      intro h2
      apply hs
      apply Sym.coe_injective
      rw [Sym.coe_mk, ← h2, Multiset.toFinsupp_toMultiset]
      rfl
    · intro h2; exact absurd (Finset.mem_univ _) h2
  · apply Finset.sum_eq_zero
    intro s _
    rw [if_neg]
    intro h2
    apply h
    rw [← h2, hcard]; exact s.2

noncomputable def Dop {R : Type} [CommRing R] {n : ℕ} (m : Fin n)
    (f : ℤ → MvPolynomial (Fin n) R) : ℤ → MvPolynomial (Fin n) R :=
  fun a => f a - X m * f (a - 1)

noncomputable def Dlist {R : Type} [CommRing R] {n : ℕ} :
    List (Fin n) → (ℤ → MvPolynomial (Fin n) R) → (ℤ → MvPolynomial (Fin n) R)
  | [], f => f
  | m :: ms, f => Dop m (Dlist ms f)

theorem coeff_hsymmInt (R : Type) [CommRing R] (n : ℕ) (a : ℤ) (d : Fin n →₀ ℕ) :
    coeff d (hsymmInt R n a) = if (d.degree : ℤ) = a then 1 else 0 := by
  unfold hsymmInt
  split_ifs with h1 h2 h2
  · omega
  · simp
  · rw [coeff_hsymm, if_pos]; omega
  · rw [coeff_hsymm, if_neg]; omega

theorem coeff_Dlist (R : Type) [CommRing R] (n : ℕ) (ms : List (Fin n)) (hnd : ms.Nodup) :
    ∀ (a : ℤ) (d : Fin n →₀ ℕ), coeff d (Dlist ms (hsymmInt R n) a) =
      if (d.degree : ℤ) = a ∧ ∀ m ∈ ms, d m = 0 then 1 else 0 := by
  classical
  induction ms with
  | nil =>
    intro a d
    simp [Dlist, coeff_hsymmInt]
  | cons m ms ih =>
    intro a d
    have hm : m ∉ ms := (List.nodup_cons.mp hnd).1
    have ih' := ih (List.nodup_cons.mp hnd).2
    change coeff d (Dlist ms (hsymmInt R n) a - X m * Dlist ms (hsymmInt R n) (a - 1)) = _
    rw [coeff_sub, coeff_X_mul', ih']
    by_cases hd : d m = 0
    · have : m ∉ d.support := by simp [hd]
      rw [if_neg this, sub_zero]
      congr 1
      simp [hd]
    · have hsup : m ∈ d.support := by simp [hd]
      rw [if_pos hsup, ih']
      have hdec : d = (d - Finsupp.single m 1) + Finsupp.single m 1 := by
        ext i
        by_cases him : i = m
        · subst him; simp; omega
        · simp [Finsupp.single_apply, Ne.symm him]
      have hdeg : d.degree = (d - Finsupp.single m 1).degree + 1 := by
        conv_lhs => rw [hdec]
        rw [map_add, Finsupp.degree_single]
      have hk : ∀ k ∈ ms, ((d - Finsupp.single m 1 : Fin n →₀ ℕ) k) = d k := by
        intro k hk
        have : k ≠ m := fun h => hm (h ▸ hk)
        simp [Finsupp.single_apply, Ne.symm this]
      have e1 : (((d - Finsupp.single m 1).degree : ℤ) = a - 1 ∧
          ∀ k ∈ ms, ((d - Finsupp.single m 1 : Fin n →₀ ℕ) k) = 0) ↔
          ((d.degree : ℤ) = a ∧ ∀ k ∈ ms, d k = 0) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [hdeg]; push_cast; omega, fun k hk' => by rw [← hk k hk']; exact h2 k hk'⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [hdeg] at h1; push_cast at h1; omega, fun k hk' => by rw [hk k hk']; exact h2 k hk'⟩
      rw [if_congr e1 rfl rfl, sub_self, if_neg]
      rintro ⟨-, h2⟩
      exact hd (h2 m (List.mem_cons_self))

theorem Dlist_lin (R : Type) [CommRing R] (n : ℕ) (ms : List (Fin n)) :
    ∃ c : ℕ → MvPolynomial (Fin n) R, ∀ (f : ℤ → MvPolynomial (Fin n) R) (a : ℤ),
      Dlist ms f a = ∑ k ∈ Finset.range (ms.length + 1), c k * f (a - k) := by
  induction ms with
  | nil => exact ⟨fun _ => 1, fun f a => by simp [Dlist]⟩
  | cons m ms ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun k => (if k < ms.length + 1 then c k else 0) -
      (if 1 ≤ k then X m * c (k - 1) else 0), fun f a => ?_⟩
    change Dlist ms f a - X m * Dlist ms f (a - 1) = _
    rw [hc, hc, List.length_cons]
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_range_succ (n := ms.length + 1)]
      simp only [lt_irrefl, if_false, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_pos (Finset.mem_range.mp hk)]
    · rw [Finset.sum_range_succ' (n := ms.length + 1), Finset.mul_sum]
      simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel, Nat.lt_irrefl, le_refl]
      simp only [show ¬ (1 ≤ 0) from by norm_num, if_false, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc]
      congr 3
      push_cast; ring

theorem key (R : Type) [CommRing R] (n : ℕ) (l : Fin n) :
    ∃ c : ℕ → MvPolynomial (Fin n) R, ∀ a : ℕ,
      ∑ k ∈ Finset.range n, c k * hsymmInt R n ((a : ℤ) - k) = X l ^ a := by
  classical
  set ms := (Finset.univ.erase l).toList with hms
  have hnd : ms.Nodup := Finset.nodup_toList _
  have hlen : ms.length + 1 = n := by
    rw [hms, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
      Fintype.card_fin]
    have := l.2
    omega
  obtain ⟨c, hc⟩ := Dlist_lin R n ms
  refine ⟨c, fun a => ?_⟩
  have hc' := hc (hsymmInt R n) a
  rw [hlen] at hc'
  rw [← hc']
  ext d
  rw [coeff_Dlist R n ms hnd, coeff_X_pow]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    ext i
    by_cases hi : i = l
    · subst hi
      rw [Finsupp.single_eq_same]
      have : d.degree = d i := by
        rw [Finsupp.degree_eq_sum]
        apply Finset.sum_eq_single i
        · intro b _ hb
          exact h2 b (by rw [hms, Finset.mem_toList]; exact Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← this]; exact_mod_cast h1.symm
    · rw [Finsupp.single_eq_of_ne hi]
      exact (h2 i (by rw [hms, Finset.mem_toList]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)).symm
  · intro h
    subst h
    refine ⟨by rw [Finsupp.degree_single], fun m hm => ?_⟩
    rw [hms, Finset.mem_toList] at hm
    exact Finsupp.single_eq_of_ne (Finset.mem_erase.mp hm).1

end OMA.W264

namespace OMA.W264
open OMA.S_mo_487893 MvPolynomial

noncomputable def Hmat (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun i j => hsymmInt R n ((α i : ℤ) - (i : ℤ) + (j : ℤ))

noncomputable def Mmat (R : Type) [CommRing R] {n : ℕ} (γ : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun i l => X l ^ γ i

noncomputable def Emat (R : Type) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun j l => Classical.choose (key R n l) (n - 1 - (j : ℕ))

theorem jt_det (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    jacobiTrudi R α = (Hmat R α).det := rfl

theorem HE (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    Hmat R α * Emat R n = Mmat R (fun i => α i + delta n i) := by
  apply Matrix.ext
  intro i l
  rw [Matrix.mul_apply]
  have h := Classical.choose_spec (key R n l) (α i + delta n i)
  change _ = X l ^ (α i + delta n i)
  rw [← h]
  rw [← Finset.sum_range_reflect (fun k : ℕ => Classical.choose (key R n l) k *
    hsymmInt R n (((α i + delta n i : ℕ) : ℤ) - (k : ℤ))) n]
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => Classical.choose (key R n l) (n - 1 - j) *
    hsymmInt R n (((α i + delta n i : ℕ) : ℤ) - ((n - 1 - j : ℕ) : ℤ))) n]
  apply Finset.sum_congr rfl
  intro j _
  change hsymmInt R n ((α i : ℤ) - (i : ℤ) + (j : ℤ)) * Classical.choose (key R n l) (n - 1 - (j : ℕ)) = _
  rw [mul_comm]
  congr 2
  have hi := i.2
  have hj := j.2
  simp only [delta]
  omega

theorem det_H0 (R : Type) [CommRing R] (n : ℕ) : (Hmat R (fun _ : Fin n => 0)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    have : ((0 : ℕ) : ℤ) - (i : ℤ) + (i : ℤ) = 0 := by simp
    simp [Hmat, hsymmInt, this]
  · intro i j hij
    have hij' : (j : ℕ) < (i : ℕ) := hij
    change hsymmInt R n (((0 : ℕ) : ℤ) - (i : ℤ) + (j : ℤ)) = 0
    unfold hsymmInt
    rw [if_pos (by push_cast; omega)]

theorem alt_eq (R : Type) [CommRing R] {n : ℕ} (γ : Fin n → ℕ) :
    alternant R γ = (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤˣ) : ℤ) :
      MvPolynomial (Fin n) R) * (Mmat R γ).det := by
  have : alternant R γ =
      (((Mmat R γ).transpose).submatrix id (Fin.revPerm : Equiv.Perm (Fin n))).det := rfl
  rw [this, Matrix.det_permute', Matrix.det_transpose]

theorem part1 (R : Type) [CommRing R] (n : ℕ) (α : Fin n → ℕ) :
    jacobiTrudi R α * alternant R (delta n) = alternant R (fun i => α i + delta n i) := by
  rw [alt_eq, alt_eq, jt_det]
  have h1 := congrArg Matrix.det (HE R α)
  rw [Matrix.det_mul] at h1
  have h0 := congrArg Matrix.det (HE R (fun _ : Fin n => 0))
  rw [Matrix.det_mul, det_H0, one_mul] at h0
  have hδ : (fun i : Fin n => 0 + delta n i) = delta n := by funext i; simp
  rw [hδ] at h0
  rw [← h1, ← h0]; ring

theorem alt_apply (R : Type) [CommRing R] {n : ℕ} (γ : Fin n → ℕ) :
    alternant R γ = ∑ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin n) R) *
        ∏ i, (X (σ i) : MvPolynomial (Fin n) R) ^ γ (Fin.rev i) := by
  unfold alternant
  exact Matrix.det_apply' _

theorem sum_rearr {M : Type} [AddCommMonoid M] {n : ℕ} (lam : Fin n → ℕ)
    (τ : Equiv.Perm (Fin n)) (G : (Fin n → ℕ) → M) :
    ∑ α ∈ rearrangements lam, G (α ∘ τ) = ∑ α ∈ rearrangements lam, G α := by
  apply Finset.sum_nbij' (fun α => α ∘ τ) (fun α => α ∘ τ.symm)
  · intro α hα
    simp only [rearrangements, Finset.mem_image, Finset.mem_univ, true_and] at hα ⊢
    obtain ⟨ρ, rfl⟩ := hα
    exact ⟨τ.trans ρ, by ext i; simp⟩
  · intro α hα
    simp only [rearrangements, Finset.mem_image, Finset.mem_univ, true_and] at hα ⊢
    obtain ⟨ρ, rfl⟩ := hα
    exact ⟨τ.symm.trans ρ, by ext i; simp⟩
  · intro α _; ext i; simp
  · intro α _; ext i; simp
  · intro α _; rfl

theorem mul_alt (R : Type) [CommRing R] (n : ℕ) (lam : Fin n → ℕ) :
    monomialSymm R lam * alternant R (delta n) =
      ∑ α ∈ rearrangements lam, alternant R (fun i => α i + delta n i) := by
  unfold monomialSymm
  rw [alt_apply, Finset.sum_mul]
  simp only [alt_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  let G : (Fin n → ℕ) → MvPolynomial (Fin n) R := fun θ =>
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin n) R) *
      ∏ i, (X (σ i) : MvPolynomial (Fin n) R) ^ (θ i + delta n (Fin.rev i))
  calc _ = ∑ α ∈ rearrangements lam, G (α ∘ σ) := by
        apply Finset.sum_congr rfl
        intro α _
        simp only [G, Function.comp]
        rw [← Equiv.prod_comp σ (fun k => (X k : MvPolynomial (Fin n) R) ^ α k)]
        simp only [pow_add, Finset.prod_mul_distrib]
        ring
    _ = ∑ α ∈ rearrangements lam, G α := sum_rearr lam σ G
    _ = ∑ α ∈ rearrangements lam, G (α ∘ (Fin.revPerm : Equiv.Perm (Fin n))) :=
        (sum_rearr lam _ G).symm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro α _
        simp only [G, Function.comp, Fin.revPerm_apply]

theorem map_jt (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    map (Int.castRingHom R) (jacobiTrudi ℤ α) = jacobiTrudi R α := by
  rw [jt_det, jt_det, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change map (Int.castRingHom R) (hsymmInt ℤ n _) = hsymmInt R n _
  unfold hsymmInt
  split_ifs
  · simp
  · rw [map_hsymm]

theorem map_ms (R : Type) [CommRing R] {n : ℕ} (lam : Fin n → ℕ) :
    map (Int.castRingHom R) (monomialSymm ℤ lam) = monomialSymm R lam := by
  unfold monomialSymm
  simp [map_sum, map_prod]

theorem alt_delta_ne (n : ℕ) : alternant ℤ (delta n) ≠ 0 := by
  have : alternant ℤ (delta n) =
      (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).det := by
    unfold alternant
    congr 1
    apply Matrix.ext
    intro i j
    rw [Matrix.vandermonde_apply]
    have hj := j.2
    have e : n - 1 - (n - ((j : ℕ) + 1)) = (j : ℕ) := by omega
    simp only [delta, Fin.val_rev, e]
  rw [this, Matrix.det_vandermonde_ne_zero_iff]
  exact X_injective

theorem part2 (R : Type) [CommRing R] (n : ℕ) (lam : Fin n → ℕ) :
    monomialSymm R lam = ∑ α ∈ rearrangements lam, jacobiTrudi R α := by
  have hZ : monomialSymm ℤ lam = ∑ α ∈ rearrangements lam, jacobiTrudi ℤ α := by
    apply mul_right_cancel₀ (alt_delta_ne n)
    rw [mul_alt, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α _
    exact (part1 ℤ n α).symm
  rw [← map_ms, hZ, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  exact map_jt R α

theorem row_eq (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) (i i' : Fin n) (hne : i ≠ i')
    (h : (α i : ℤ) - (i : ℤ) = (α i' : ℤ) - (i' : ℤ)) : jacobiTrudi R α = 0 := by
  rw [jt_det]
  apply Matrix.det_zero_of_row_eq hne
  funext j
  change hsymmInt R n _ = hsymmInt R n _
  rw [h]

theorem row_perm (R : Type) [CommRing R] {n : ℕ} (α β : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, (β i : ℤ) - (i : ℤ) = (α (σ i) : ℤ) - ((σ i : Fin n) : ℤ)) :
    jacobiTrudi R β = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin n) R) *
      jacobiTrudi R α := by
  rw [jt_det, jt_det, ← Matrix.det_permute]
  congr 1
  apply Matrix.ext
  intro i j
  change hsymmInt R n _ = hsymmInt R n _
  rw [h i]
  rfl

theorem rearr210 : rearrangements ![2, 1, 0] =
    {![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]} := by
  decide +kernel

theorem part3 (R : Type) [CommRing R] :
    jacobiTrudi R (![1, 2, 0]) = 0 ∧
    jacobiTrudi R (![2, 0, 1]) = 0 ∧
    jacobiTrudi R (![0, 1, 2]) = 0 ∧
    jacobiTrudi R (![1, 0, 2]) = -jacobiTrudi R (![1, 1, 1]) ∧
    jacobiTrudi R (![0, 2, 1]) = -jacobiTrudi R (![1, 1, 1]) ∧
    monomialSymm R (![2, 1, 0]) =
      jacobiTrudi R (![2, 1, 0]) - 2 * jacobiTrudi R (![1, 1, 1]) := by
  have h1 : jacobiTrudi R (![1, 2, 0]) = 0 := row_eq R _ 0 1 (by decide) (by decide)
  have h2 : jacobiTrudi R (![2, 0, 1]) = 0 := row_eq R _ 1 2 (by decide) (by decide)
  have h3 : jacobiTrudi R (![0, 1, 2]) = 0 := row_eq R _ 0 1 (by decide) (by decide)
  have h4 : jacobiTrudi R (![1, 0, 2]) = -jacobiTrudi R (![1, 1, 1]) := by
    rw [row_perm R ![1, 1, 1] ![1, 0, 2] (Equiv.swap 1 2) (by decide),
      Equiv.Perm.sign_swap (by decide)]
    simp
  have h5 : jacobiTrudi R (![0, 2, 1]) = -jacobiTrudi R (![1, 1, 1]) := by
    rw [row_perm R ![1, 1, 1] ![0, 2, 1] (Equiv.swap 0 1) (by decide),
      Equiv.Perm.sign_swap (by decide)]
    simp
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [part2, rearr210, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h1, h2, h3, h4, h5]
  ring

end OMA.W264

theorem OMA.solution : type_of% @OMA.S_mo_487893.main :=
  ⟨OMA.W264.part1, OMA.W264.part2, OMA.W264.part3⟩

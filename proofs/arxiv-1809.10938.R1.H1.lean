import OMAReductions.R_arxiv_1809_10938_R1

-- Credit: @dynamicwebpaige

/-!
# Fourier-Parseval and multilinear Schwartz-Zippel proof of `OMA.R_arxiv_1809_10938_R1.H1`

Proof of `OMA.R_arxiv_1809_10938_R1.H1`: for every `d ≥ 2` and every `η` with
`1 - 1 / 2 ^ (d - 1) < η ≤ 1`, any set `A` of `𝔽₂`-tensors that is `ClosedAt A η` has ambient
density at least `ρ = 1 - 2 ^ (d - 1) * (1 - η) > 0` inside `C = Set.univ` (which is `0`-simple).

Outline:
1. Extend the closure inequality from nonzero tuples `U` to all factor tuples `Factors n`,
   using `pureTensor u = 0` for `u ∉ U` and `η ≤ 1`.
2. Develop discrete Fourier analysis on the finite `𝔽₂`-vector space `Tensor n` via characters
   `chi R T = (-1) ^ (dot R T)`, establishing character orthogonality, Parseval's identity,
   and the exact convolution identity for pairs `(a, u)` with `a + pureTensor u ∈ A`.
3. Prove the `𝔽₂` multilinear Schwartz-Zippel bound by induction on `d`: for every nonzero
   tensor `R ≠ 0`, at least `|Factors n| / 2 ^ d` tuples `u` satisfy `dot R (pureTensor u) = 1`,
   giving `∑ u, chi R (pureTensor u) ≤ (1 - 1 / 2 ^ (d - 1)) * |Factors n|`.
4. Combine Parseval, convolution, and Schwartz-Zippel to obtain
   `(1 - 2 ^ (d - 1) * (1 - η)) * |Tensor n| ≤ |A|`.
-/

open OMA.S_arxiv_1809_10938 OMA.R_arxiv_1809_10938_R1
open scoped BigOperators

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero x).mp h0)
  · right
    have hx : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
    rw [← hx, h1, Nat.cast_one]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact add_zero 0
  · decide

private lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ y = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

private lemma zmod2_sign_add (x y : ZMod 2) :
    (if x + y = 0 then (1 : ℝ) else -1) =
      (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · rw [add_zero, if_pos rfl]
    norm_num
  · rw [zero_add, if_neg one_ne_zero, if_pos rfl]
    norm_num
  · rw [add_zero, if_neg one_ne_zero, if_pos rfl]
    norm_num
  · rw [zmod2_add_self, if_pos rfl, if_neg one_ne_zero]
    norm_num

private lemma tensor_add_eq_zero_iff {d : ℕ} {n : Fin d → ℕ} (a b : Tensor n) :
    a + b = 0 ↔ b = a := by
  constructor
  · intro h
    funext j
    exact (zmod2_add_eq_zero_iff (a j) (b j)).mp (congr_fun h j)
  · rintro rfl
    funext j
    exact zmod2_add_self _

private def dot {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) : ZMod 2 :=
  ∑ j : (∀ i : Fin d, Fin (n i)), R j * T j

private def chi {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) : ℝ :=
  if dot R T = 0 then 1 else -1

private lemma dot_symm {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) :
    dot R T = dot T R := by
  unfold dot
  refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private lemma dot_zero_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    dot 0 T = 0 := by
  simp [dot]

private lemma dot_add_right {d : ℕ} {n : Fin d → ℕ} (R T₁ T₂ : Tensor n) :
    dot R (T₁ + T₂) = dot R T₁ + dot R T₂ := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma chi_symm {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) :
    chi R T = chi T R := by
  simp [chi, dot_symm]

private lemma chi_zero_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    chi 0 T = 1 := by
  simp [chi, dot_zero_left]

private lemma chi_add_right {d : ℕ} {n : Fin d → ℕ} (R T₁ T₂ : Tensor n) :
    chi R (T₁ + T₂) = chi R T₁ * chi R T₂ := by
  simp only [chi, dot_add_right]
  exact zmod2_sign_add _ _

private lemma sum_chi_right {d : ℕ} {n : Fin d → ℕ} (R : Tensor n) :
    ∑ T : Tensor n, chi R T = if R = 0 then (Fintype.card (Tensor n) : ℝ) else 0 := by
  split_ifs with hR
  · subst hR
    simp [chi_zero_left]
  · have hex : ∃ j₀ : (∀ i : Fin d, Fin (n i)), R j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hR (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hRj₀ : R j₀ = 1 := (zmod2_eq_zero_or_one (R j₀)).resolve_left hj₀
    let e₀ : Tensor n := fun j => if j = j₀ then 1 else 0
    have hdot : dot R e₀ = 1 := by
      unfold dot
      rw [Finset.sum_eq_single j₀]
      · simp [e₀, hRj₀]
      · intro j _ hj
        simp [e₀, hj]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    have hchi_e₀ : chi R e₀ = -1 := by
      unfold chi
      rw [hdot, if_neg one_ne_zero]
    have hshift : ∑ T : Tensor n, chi R (T + e₀) = ∑ T : Tensor n, chi R T :=
      Equiv.sum_comp (Equiv.addRight e₀) (fun T => chi R T)
    have hneg : ∑ T : Tensor n, chi R (T + e₀) = -(∑ T : Tensor n, chi R T) := by
      simp_rw [chi_add_right, hchi_e₀, mul_neg_one, Finset.sum_neg_distrib]
    linarith

private lemma sum_chi_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    ∑ R : Tensor n, chi R T = if T = 0 then (Fintype.card (Tensor n) : ℝ) else 0 := by
  simp_rw [chi_symm]
  exact sum_chi_right T

private lemma parseval {d : ℕ} {n : Fin d → ℕ} (A_fin : Finset (Tensor n)) :
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 =
      (Fintype.card (Tensor n) : ℝ) * (A_fin.card : ℝ) := by
  calc
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2
        = ∑ R : Tensor n, ∑ a ∈ A_fin, ∑ b ∈ A_fin, chi R (a + b) := by
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => (chi_add_right R a b).symm)
    _ = ∑ a ∈ A_fin, ∑ b ∈ A_fin, ∑ R : Tensor n, chi R (a + b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a ∈ A_fin, ∑ b ∈ A_fin,
          (if b = a then (Fintype.card (Tensor n) : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [sum_chi_left]
          simp only [tensor_add_eq_zero_iff]
    _ = ∑ a ∈ A_fin, (Fintype.card (Tensor n) : ℝ) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          simp [ha]
    _ = (Fintype.card (Tensor n) : ℝ) * (A_fin.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma convolution_identity {d : ℕ} {n : Fin d → ℕ} (A_fin : Finset (Tensor n)) :
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 * (∑ u : Factors n, chi R (pureTensor u)) =
      (Fintype.card (Tensor n) : ℝ) *
        (((A_fin ×ˢ (Finset.univ : Finset (Factors n))).filter
          (fun p => p.1 + pureTensor p.2 ∈ A_fin)).card : ℝ) := by
  calc
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 * (∑ u : Factors n, chi R (pureTensor u))
        = ∑ R : Tensor n, ∑ a ∈ A_fin, ∑ b ∈ A_fin, ∑ u : Factors n,
            chi R (a + pureTensor u + b) := by
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [sq, mul_assoc, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [chi_add_right, chi_add_right]
          ring
    _ = ∑ a ∈ A_fin, ∑ b ∈ A_fin, ∑ u : Factors n, ∑ R : Tensor n,
          chi R (a + pureTensor u + b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a ∈ A_fin, ∑ u : Factors n, ∑ b ∈ A_fin, ∑ R : Tensor n,
          chi R (a + pureTensor u + b) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a ∈ A_fin, ∑ u : Factors n, ∑ b ∈ A_fin,
          (if b = a + pureTensor u then (Fintype.card (Tensor n) : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun u _ =>
            Finset.sum_congr rfl (fun b _ => ?_)))
          rw [sum_chi_left]
          simp only [tensor_add_eq_zero_iff]
    _ = ∑ a ∈ A_fin, ∑ u : Factors n,
          (if a + pureTensor u ∈ A_fin then (Fintype.card (Tensor n) : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun u _ => ?_))
          simp
    _ = ∑ p ∈ A_fin ×ˢ (Finset.univ : Finset (Factors n)),
          (if p.1 + pureTensor p.2 ∈ A_fin then (Fintype.card (Tensor n) : ℝ) else 0) := by
          exact (Finset.sum_product (s := A_fin) (t := (Finset.univ : Finset (Factors n)))
            (f := fun p =>
              if p.1 + pureTensor p.2 ∈ A_fin then (Fintype.card (Tensor n) : ℝ) else 0)).symm
    _ = (Fintype.card (Tensor n) : ℝ) *
          (((A_fin ×ˢ (Finset.univ : Finset (Factors n))).filter
            (fun p => p.1 + pureTensor p.2 ∈ A_fin)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]

private lemma card_linear_eq_one {m : ℕ} (c : Fin m → ZMod 2) (hc : c ≠ 0) :
    Fintype.card (Fin m → ZMod 2) =
      2 * ((Finset.univ : Finset (Fin m → ZMod 2)).filter
        (fun v => ∑ k, v k * c k = 1)).card := by
  have hex : ∃ k₀ : Fin m, c k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc (funext hall)
  obtain ⟨k₀, hk₀⟩ := hex
  have hc₀ : c k₀ = 1 := (zmod2_eq_zero_or_one (c k₀)).resolve_left hk₀
  let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
    fun v k => if k = k₀ then v k + 1 else v k
  have hflip_inv : ∀ v, flip (flip v) = v := by
    intro v
    funext k
    by_cases hk : k = k₀
    · subst hk
      simp only [flip, ↓reduceIte, add_assoc]
      rw [zmod2_add_self (1 : ZMod 2), add_zero]
    · simp [flip, hk]
  have hflip_sum : ∀ v, ∑ k, flip v k * c k = (∑ k, v k * c k) + 1 := by
    intro v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
      ← Finset.add_sum_erase _ (fun k => v k * c k) (Finset.mem_univ k₀)]
    have hrest :
        ∑ k ∈ Finset.univ.erase k₀, flip v k * c k =
          ∑ k ∈ Finset.univ.erase k₀, v k * c k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp [flip, (Finset.mem_erase.mp hk).1]
    rw [hrest]
    simp only [flip, ↓reduceIte, hc₀, mul_one]
    ring
  set S₀ : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun v => ∑ k, v k * c k = 0)
  set S₁ : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun v => ∑ k, v k * c k = 1)
  have hcard_eq : S₀.card = S₁.card := by
    refine Finset.card_bij (fun v _ => flip v) ?_ ?_ ?_
    · intro v hv
      have hv0 : ∑ k, v k * c k = 0 := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_sum, hv0, zero_add]
    · intro v₁ _ v₂ _ hEq
      have := congr_arg flip hEq
      rwa [hflip_inv, hflip_inv] at this
    · intro w hw
      have hw1 : ∑ k, w k * c k = 1 := (Finset.mem_filter.mp hw).2
      refine ⟨flip w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv w⟩
      rw [hflip_sum, hw1]
      exact zmod2_add_self 1
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have h0 : ∑ k, v k * c k = 0 := (Finset.mem_filter.mp hv0).2
    have h1 : ∑ k, v k * c k = 1 := (Finset.mem_filter.mp hv1).2
    exact zero_ne_one (h0.symm.trans h1)
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext v
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one _
  calc
    Fintype.card (Fin m → ZMod 2)
        = (Finset.univ : Finset (Fin m → ZMod 2)).card := rfl
    _ = (S₀ ∪ S₁).card := by rw [hunion]
    _ = S₀.card + S₁.card := Finset.card_union_of_disjoint hdisj
    _ = 2 * S₁.card := by rw [hcard_eq, two_mul]

private lemma card_dot_pureTensor_eq_one_ge :
    ∀ {d : ℕ} {n : Fin d → ℕ} (R : Tensor n), R ≠ 0 →
      Fintype.card (Factors n) ≤
        2 ^ d * ((Finset.univ : Finset (Factors n)).filter
          (fun u => dot R (pureTensor u) = 1)).card := by
  intro d
  induction d with
  | zero =>
    intro n R hR
    let j₀ : ∀ i : Fin 0, Fin (n i) := fun i => Fin.elim0 i
    have hj_uniq : ∀ j : (∀ i : Fin 0, Fin (n i)), j = j₀ := by
      intro j
      funext i
      exact Fin.elim0 i
    have hRj₀_ne : R j₀ ≠ 0 := by
      intro h0
      apply hR
      funext j
      rw [hj_uniq j, h0]
      rfl
    have hRj₀ : R j₀ = 1 := (zmod2_eq_zero_or_one (R j₀)).resolve_left hRj₀_ne
    have hfilter :
        (Finset.univ : Finset (Factors n)).filter (fun u => dot R (pureTensor u) = 1) =
          Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      unfold dot
      rw [Finset.sum_eq_single j₀]
      · simp [pureTensor, hRj₀]
      · intro j _ hj
        exact (hj (hj_uniq j)).elim
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    rw [hfilter, Finset.card_univ, pow_zero, one_mul]
  | succ d ih =>
    intro n R hR
    let n' : Fin d → ℕ := fun i => n i.succ
    let idxEquiv : Fin (n 0) × (∀ i : Fin d, Fin (n' i)) ≃ (∀ i : Fin (d + 1), Fin (n i)) :=
      { toFun := fun p => Fin.cases (motive := fun i => Fin (n i)) p.1 p.2
        invFun := fun j => (j 0, fun i => j i.succ)
        left_inv := fun p => by rcases p with ⟨k, j'⟩; rfl
        right_inv := fun j => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i }
    let facEquiv : (Fin (n 0) → ZMod 2) × Factors n' ≃ Factors n :=
      { toFun := fun p => Fin.cases (motive := fun i => Fin (n i) → ZMod 2) p.1 p.2
        invFun := fun u => (u 0, fun i => u i.succ)
        left_inv := fun p => by rcases p with ⟨v, u'⟩; rfl
        right_inv := fun u => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i }
    let Rslice : Fin (n 0) → Tensor n' := fun k j' => R (idxEquiv (k, j'))
    have hdot_split : ∀ (v : Fin (n 0) → ZMod 2) (u' : Factors n'),
        dot R (pureTensor (facEquiv (v, u'))) =
          ∑ k : Fin (n 0), v k * dot (Rslice k) (pureTensor u') := by
      intro v u'
      unfold dot
      rw [← Equiv.sum_comp idxEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j' _ => ?_)
      have hpure : pureTensor (facEquiv (v, u')) (idxEquiv (k, j')) = v k * pureTensor u' j' := by
        unfold pureTensor
        rw [Fin.prod_univ_succ]
        rfl
      rw [hpure]
      simp only [Rslice]
      ring
    have hex : ∃ j : (∀ i : Fin (d + 1), Fin (n i)), R j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hR (funext hall)
    obtain ⟨j, hj⟩ := hex
    let k₀ : Fin (n 0) := j 0
    have hRk₀ : Rslice k₀ ≠ 0 := by
      intro h0
      have hval := congr_fun h0 (fun i => j i.succ)
      have hidx : idxEquiv (k₀, fun i => j i.succ) = j := idxEquiv.right_inv j
      simp only [Rslice, hidx] at hval
      exact hj hval
    set goodU' : Finset (Factors n') :=
      Finset.univ.filter (fun u' => dot (Rslice k₀) (pureTensor u') = 1)
    have hIH : Fintype.card (Factors n') ≤ 2 ^ d * goodU'.card := ih (Rslice k₀) hRk₀
    let c : Factors n' → Fin (n 0) → ZMod 2 := fun u' k => dot (Rslice k) (pureTensor u')
    set S : Finset (Factors n) :=
      Finset.univ.filter (fun u => dot R (pureTensor u) = 1)
    set T_sigma : Finset (Σ _u' : Factors n', Fin (n 0) → ZMod 2) :=
      goodU'.sigma (fun u' =>
        (Finset.univ : Finset (Fin (n 0) → ZMod 2)).filter (fun v => ∑ k, v k * c u' k = 1))
    have hT_le_S : T_sigma.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun x => facEquiv (x.2, x.1)) ?_ ?_
      · intro x hx
        have hx' := Finset.mem_sigma.mp hx
        have hsum1 : ∑ k, x.2 k * c x.1 k = 1 := (Finset.mem_filter.mp hx'.2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hdot_split]
        exact hsum1
      · intro x _ y _ hEq
        have hpair : (x.2, x.1) = (y.2, y.1) := facEquiv.injective hEq
        have h1 : x.1 = y.1 := (Prod.mk.inj hpair).2
        have h2 : x.2 = y.2 := (Prod.mk.inj hpair).1
        rcases x with ⟨x1, x2⟩
        rcases y with ⟨y1, y2⟩
        simp only at h1 h2
        subst h1
        subst h2
        rfl
    have h2T : 2 * T_sigma.card = goodU'.card * Fintype.card (Fin (n 0) → ZMod 2) := by
      rw [Finset.card_sigma, Finset.mul_sum]
      calc
        ∑ u' ∈ goodU',
            2 * ((Finset.univ : Finset (Fin (n 0) → ZMod 2)).filter
              (fun v => ∑ k, v k * c u' k = 1)).card
            = ∑ _u' ∈ goodU', Fintype.card (Fin (n 0) → ZMod 2) := by
              refine Finset.sum_congr rfl (fun u' hu' => ?_)
              have hcu' : c u' ≠ 0 := by
                intro h0
                have hval := congr_fun h0 k₀
                have h1 : c u' k₀ = 1 := (Finset.mem_filter.mp hu').2
                exact one_ne_zero (h1.symm.trans hval)
              exact (card_linear_eq_one (c u') hcu').symm
        _ = goodU'.card * Fintype.card (Fin (n 0) → ZMod 2) := by
              rw [Finset.sum_const, smul_eq_mul]
    have hcard_fac :
        Fintype.card (Factors n) =
          Fintype.card (Fin (n 0) → ZMod 2) * Fintype.card (Factors n') := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr facEquiv.symm
    calc
      Fintype.card (Factors n)
          = Fintype.card (Factors n') * Fintype.card (Fin (n 0) → ZMod 2) := by
            rw [hcard_fac, mul_comm]
      _ ≤ (2 ^ d * goodU'.card) * Fintype.card (Fin (n 0) → ZMod 2) :=
            Nat.mul_le_mul_right _ hIH
      _ = 2 ^ d * (goodU'.card * Fintype.card (Fin (n 0) → ZMod 2)) := by ring
      _ = 2 ^ d * (2 * T_sigma.card) := by rw [h2T]
      _ = 2 ^ (d + 1) * T_sigma.card := by rw [pow_succ]; ring
      _ ≤ 2 ^ (d + 1) * S.card := Nat.mul_le_mul_left _ hT_le_S

private lemma sum_chi_pureTensor_le {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (R : Tensor n) (hR : R ≠ 0) :
    ∑ u : Factors n, chi R (pureTensor u) ≤
      (1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1)) * (Fintype.card (Factors n) : ℝ) := by
  set S₀ : Finset (Factors n) := Finset.univ.filter (fun u => dot R (pureTensor u) = 0)
  set S₁ : Finset (Factors n) := Finset.univ.filter (fun u => dot R (pureTensor u) = 1)
  have hS₁_eq : Finset.univ.filter (fun u : Factors n => dot R (pureTensor u) ≠ 0) = S₁ := by
    ext u
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      exact (zmod2_eq_zero_or_one _).resolve_left hne
    · intro h1
      rw [h1]
      exact one_ne_zero
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    exact zero_ne_one ((Finset.mem_filter.mp hu0).2.symm.trans (Finset.mem_filter.mp hu1).2)
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext u
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one _
  have hcard_add : (S₀.card : ℝ) + (S₁.card : ℝ) = (Fintype.card (Factors n) : ℝ) := by
    have hN : S₀.card + S₁.card = Fintype.card (Factors n) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    exact_mod_cast hN
  have hsum_eq :
      ∑ u : Factors n, chi R (pureTensor u) =
        (Fintype.card (Factors n) : ℝ) - 2 * (S₁.card : ℝ) := by
    have hite :
        ∑ u : Factors n, chi R (pureTensor u) = (S₀.card : ℝ) - (S₁.card : ℝ) := by
      unfold chi
      rw [Finset.sum_ite, hS₁_eq, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    linarith
  have hSZ_nat : Fintype.card (Factors n) ≤ 2 ^ d * S₁.card :=
    card_dot_pureTensor_eq_one_ge R hR
  have hSZ_real : (Fintype.card (Factors n) : ℝ) ≤ (2 : ℝ) ^ d * (S₁.card : ℝ) := by
    exact_mod_cast hSZ_nat
  have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, pow_succ]
    ring
  rw [hpow] at hSZ_real
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  have hdiv : (Fintype.card (Factors n) : ℝ) / (2 : ℝ) ^ (d - 1) ≤ 2 * (S₁.card : ℝ) := by
    rw [div_le_iff₀ hp_pos]
    linarith
  rw [hsum_eq]
  have hring :
      (1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1)) * (Fintype.card (Factors n) : ℝ) =
        (Fintype.card (Factors n) : ℝ) - (Fintype.card (Factors n) : ℝ) / (2 : ℝ) ^ (d - 1) := by
    ring
  linarith

theorem OMA.solution : OMA.R_arxiv_1809_10938_R1.H1 := by
  intro η _hη0 hη1 d hd2 hthr
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  have hp_ne : (2 : ℝ) ^ (d - 1) ≠ 0 := hp_pos.ne'
  have hρ_pos : 0 < 1 - (2 : ℝ) ^ (d - 1) * (1 - η) := by
    have hlt : 1 - η < (1 : ℝ) / (2 : ℝ) ^ (d - 1) := by linarith
    have hmul : (2 : ℝ) ^ (d - 1) * (1 - η) < 1 := by
      have := mul_lt_mul_of_pos_left hlt hp_pos
      rwa [mul_one_div_cancel hp_ne] at this
    linarith
  refine ⟨0, 1 - (2 : ℝ) ^ (d - 1) * (1 - η), hρ_pos, fun n _hn A hA => ?_⟩
  refine ⟨Set.univ, isSimple_univ, ?_⟩
  rw [Set.inter_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  classical
  rcases hA with ⟨hAne, hineq⟩
  have hAfin := Set.toFinite A
  set A_fin : Finset (Tensor n) := hAfin.toFinset
  have hAcard : A.ncard = A_fin.card := Set.ncard_eq_toFinset_card A hAfin
  set U : Set (Factors n) := {u | ∀ i, u i ≠ 0}
  have hUfin := Set.toFinite U
  set U_fin : Finset (Factors n) := hUfin.toFinset
  have hUcard : U.ncard = U_fin.card := Set.ncard_eq_toFinset_card U hUfin
  set S_U : Set (Tensor n × Factors n) :=
    {p | p.1 ∈ A ∧ p.2 ∈ U ∧ p.1 + pureTensor p.2 ∈ A}
  have hSUfin := Set.toFinite S_U
  set S_U_fin : Finset (Tensor n × Factors n) := hSUfin.toFinset
  have hSUcard : S_U.ncard = S_U_fin.card := Set.ncard_eq_toFinset_card S_U hSUfin
  set S_all : Finset (Tensor n × Factors n) :=
    (A_fin ×ˢ (Finset.univ : Finset (Factors n))).filter (fun p => p.1 + pureTensor p.2 ∈ A_fin)
  have hS_union : S_all = S_U_fin ∪ (A_fin ×ˢ (Finset.univ \ U_fin)) := by
    ext p
    simp only [S_all, S_U_fin, A_fin, U_fin, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff, true_and,
      Set.Finite.mem_toFinset, S_U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp1, hp2⟩
      by_cases hu : p.2 ∈ U
      · exact Or.inl ⟨hp1, hu, hp2⟩
      · exact Or.inr ⟨hp1, hu⟩
    · rintro (⟨hp1, _, hp2⟩ | ⟨hp1, hnu⟩)
      · exact ⟨hp1, hp2⟩
      · refine ⟨hp1, ?_⟩
        have hex : ∃ i : Fin d, p.2 i = 0 := by
          by_contra hall
          push Not at hall
          exact hnu hall
        obtain ⟨i, hi⟩ := hex
        have hpure0 : pureTensor p.2 = 0 := by
          funext j
          unfold pureTensor
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simpa [hpure0] using hp1
  have hS_disj : Disjoint S_U_fin (A_fin ×ˢ (Finset.univ \ U_fin)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hmemU : p.2 ∈ U := (hSUfin.mem_toFinset.mp hp1).2.1
    have hnotU : p.2 ∉ U_fin := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp2).2).2
    exact hnotU (hUfin.mem_toFinset.mpr hmemU)
  have hS_all_card :
      S_all.card = S_U_fin.card + A_fin.card * (Finset.univ \ U_fin).card := by
    rw [hS_union, Finset.card_union_of_disjoint hS_disj, Finset.card_product]
  have hU_split : U_fin.card + (Finset.univ \ U_fin).card = Fintype.card (Factors n) := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ U_fin), Finset.card_univ]
  have hU_splitR :
      (U_fin.card : ℝ) + ((Finset.univ \ U_fin).card : ℝ) = (Fintype.card (Factors n) : ℝ) := by
    exact_mod_cast hU_split
  have hS_all_cardR :
      (S_all.card : ℝ) =
        (S_U_fin.card : ℝ) + (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by
    exact_mod_cast hS_all_card
  have hineq_fin : η * (A_fin.card : ℝ) * (U_fin.card : ℝ) ≤ (S_U_fin.card : ℝ) := by
    rw [← hAcard, ← hUcard, ← hSUcard]
    exact hineq
  have hstep1 :
      η * (A_fin.card : ℝ) * (Fintype.card (Factors n) : ℝ) ≤ (S_all.card : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by positivity
    have hextra :
        η * (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) ≤
          (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hη1 hnonneg
      linarith
    have hsplit_eq :
        η * (A_fin.card : ℝ) * (Fintype.card (Factors n) : ℝ) =
          η * (A_fin.card : ℝ) * (U_fin.card : ℝ) +
            η * (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by
      rw [← hU_splitR]
      ring
    linarith
  set N : ℝ := (Fintype.card (Tensor n) : ℝ)
  set M : ℝ := (Fintype.card (Factors n) : ℝ)
  have hN_pos : 0 < N := by
    have : Nonempty (Tensor n) := ⟨0⟩
    simp only [N]
    exact_mod_cast Fintype.card_pos (α := Tensor n)
  have hM_pos : 0 < M := by
    have : Nonempty (Factors n) := ⟨0⟩
    simp only [M]
    exact_mod_cast Fintype.card_pos (α := Factors n)
  have hA_pos : (0 : ℝ) < (A_fin.card : ℝ) := by
    rw [← hAcard]
    exact_mod_cast (Set.ncard_pos hAfin).mpr hAne
  have hconv :
      ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 * (∑ u : Factors n, chi R (pureTensor u)) =
        N * (S_all.card : ℝ) :=
    convolution_identity A_fin
  have hparseval :
      ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 = N * (A_fin.card : ℝ) :=
    parseval A_fin
  have hzero_A : ∑ a ∈ A_fin, chi 0 a = (A_fin.card : ℝ) := by
    simp [chi_zero_left]
  have hzero_U : ∑ u : Factors n, chi 0 (pureTensor u) = M := by
    simp [chi_zero_left, M]
  have hparseval_rest :
      ∑ R ∈ (Finset.univ : Finset (Tensor n)).erase 0, (∑ a ∈ A_fin, chi R a) ^ 2 =
        N * (A_fin.card : ℝ) - (A_fin.card : ℝ) ^ 2 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Tensor n))
      (fun R => (∑ a ∈ A_fin, chi R a) ^ 2) (Finset.mem_univ 0)
    rw [hzero_A, hparseval] at hsplit
    linarith
  have hconv_upper :
      N * (S_all.card : ℝ) ≤
        (A_fin.card : ℝ) ^ 2 * M +
          (N * (A_fin.card : ℝ) - (A_fin.card : ℝ) ^ 2) *
            ((1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1)) * M) := by
    rw [← hconv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Tensor n)), hzero_A, hzero_U]
    have hrest_le :
        ∑ R ∈ (Finset.univ : Finset (Tensor n)).erase 0,
            (∑ a ∈ A_fin, chi R a) ^ 2 * (∑ u : Factors n, chi R (pureTensor u)) ≤
          ∑ R ∈ (Finset.univ : Finset (Tensor n)).erase 0,
            (∑ a ∈ A_fin, chi R a) ^ 2 * ((1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1)) * M) := by
      refine Finset.sum_le_sum (fun R hR => ?_)
      have hRne : R ≠ 0 := (Finset.mem_erase.mp hR).1
      exact mul_le_mul_of_nonneg_left (sum_chi_pureTensor_le (by omega) R hRne) (sq_nonneg _)
    rw [← Finset.sum_mul, hparseval_rest] at hrest_le
    linarith
  have hcombined :
      η * (A_fin.card : ℝ) * M * N ≤
        (A_fin.card : ℝ) ^ 2 * M +
          (N * (A_fin.card : ℝ) - (A_fin.card : ℝ) ^ 2) *
            ((1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1)) * M) := by
    have hmulN : η * (A_fin.card : ℝ) * M * N ≤ N * (S_all.card : ℝ) := by
      nlinarith
    exact hmulN.trans hconv_upper
  have hp_mul : (2 : ℝ) ^ (d - 1) * (1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1)) = (2 : ℝ) ^ (d - 1) - 1 := by
    field_simp
  have hscaled :
      (A_fin.card : ℝ) * M * ((2 : ℝ) ^ (d - 1) * η * N) ≤
        (A_fin.card : ℝ) * M * (((2 : ℝ) ^ (d - 1) - 1) * N + (A_fin.card : ℝ)) := by
    have hmul_p := mul_le_mul_of_nonneg_left hcombined hp_pos.le
    calc
      (A_fin.card : ℝ) * M * ((2 : ℝ) ^ (d - 1) * η * N)
          = (2 : ℝ) ^ (d - 1) * (η * (A_fin.card : ℝ) * M * N) := by ring
      _ ≤ (2 : ℝ) ^ (d - 1) *
            ((A_fin.card : ℝ) ^ 2 * M +
              (N * (A_fin.card : ℝ) - (A_fin.card : ℝ) ^ 2) *
                ((1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1)) * M)) := hmul_p
      _ = (2 : ℝ) ^ (d - 1) * ((A_fin.card : ℝ) ^ 2 * M) +
            (N * (A_fin.card : ℝ) - (A_fin.card : ℝ) ^ 2) *
              (((2 : ℝ) ^ (d - 1) * (1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1))) * M) := by ring
      _ = (2 : ℝ) ^ (d - 1) * ((A_fin.card : ℝ) ^ 2 * M) +
            (N * (A_fin.card : ℝ) - (A_fin.card : ℝ) ^ 2) *
              (((2 : ℝ) ^ (d - 1) - 1) * M) := by rw [hp_mul]
      _ = (A_fin.card : ℝ) * M * (((2 : ℝ) ^ (d - 1) - 1) * N + (A_fin.card : ℝ)) := by ring
  have hAM_pos : 0 < (A_fin.card : ℝ) * M := mul_pos hA_pos hM_pos
  have hcancel : (2 : ℝ) ^ (d - 1) * η * N ≤ ((2 : ℝ) ^ (d - 1) - 1) * N + (A_fin.card : ℝ) :=
    le_of_mul_le_mul_left hscaled hAM_pos
  rw [hAcard]
  change (1 - (2 : ℝ) ^ (d - 1) * (1 - η)) * N ≤ (A_fin.card : ℝ)
  nlinarith

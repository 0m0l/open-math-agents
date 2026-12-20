import OMAStatements.S_mo_436600

namespace OMA.H

open MvPolynomial

def IsP2 (F : ℚ → ℚ → ℚ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℚ, ∀ x y, F x y = MvPolynomial.eval ![x, y] P

lemma isP2_const (c : ℚ) : IsP2 (fun _ _ => c) := ⟨C c, by simp⟩
lemma isP2_x : IsP2 (fun x _ => x) := ⟨X 0, by simp⟩
lemma isP2_y : IsP2 (fun _ y => y) := ⟨X 1, by simp⟩
lemma isP2_add {F G : ℚ → ℚ → ℚ} (hF : IsP2 F) (hG : IsP2 G) :
    IsP2 (fun x y => F x y + G x y) := by
  obtain ⟨P, hP⟩ := hF; obtain ⟨Q, hQ⟩ := hG
  exact ⟨P + Q, by intro x y; simp [hP, hQ]⟩
lemma isP2_mul {F G : ℚ → ℚ → ℚ} (hF : IsP2 F) (hG : IsP2 G) :
    IsP2 (fun x y => F x y * G x y) := by
  obtain ⟨P, hP⟩ := hF; obtain ⟨Q, hQ⟩ := hG
  exact ⟨P * Q, by intro x y; simp [hP, hQ]⟩
lemma isP2_neg {F : ℚ → ℚ → ℚ} (hF : IsP2 F) : IsP2 (fun x y => - F x y) := by
  obtain ⟨P, hP⟩ := hF
  exact ⟨-P, by intro x y; simp [hP]⟩
lemma isP2_sub {F G : ℚ → ℚ → ℚ} (hF : IsP2 F) (hG : IsP2 G) :
    IsP2 (fun x y => F x y - G x y) := by
  have := isP2_add hF (isP2_neg hG)
  simpa [sub_eq_add_neg] using this
lemma isP2_pow {F : ℚ → ℚ → ℚ} (hF : IsP2 F) (n : ℕ) : IsP2 (fun x y => F x y ^ n) := by
  induction n with
  | zero => simpa using isP2_const 1
  | succ n ih => simpa [pow_succ] using isP2_mul ih hF
lemma isP2_sum {ι : Type*} (s : Finset ι) (F : ι → ℚ → ℚ → ℚ) (h : ∀ i ∈ s, IsP2 (F i)) :
    IsP2 (fun x y => ∑ i ∈ s, F i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isP2_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isP2_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

lemma isP2_comp_poly (P : MvPolynomial (Fin 2) ℚ) {u v : ℚ → ℚ → ℚ} (hu : IsP2 u) (hv : IsP2 v) :
    IsP2 (fun x y => MvPolynomial.eval ![u x y, v x y] P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using isP2_const a
  | add p q hp hq => simpa using isP2_add hp hq
  | mul_X p i hp =>
    fin_cases i
    · simpa using isP2_mul hp hu
    · simpa using isP2_mul hp hv

lemma isP2_comp {F u v : ℚ → ℚ → ℚ} (hF : IsP2 F) (hu : IsP2 u) (hv : IsP2 v) :
    IsP2 (fun x y => F (u x y) (v x y)) := by
  obtain ⟨P, hP⟩ := hF
  have := isP2_comp_poly P hu hv
  simpa [hP] using this

lemma antidiff_pow (d : ℕ) : ∃ H, IsP2 H ∧ ∀ x y, H (x + 1) y - H x y = x ^ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  have h' : ∀ i : Fin d, ∃ H, IsP2 H ∧ ∀ x y, H (x + 1) y - H x y = x ^ (i : ℕ) :=
    fun i => ih i i.2
  choose H hH hd using h'
  refine ⟨fun x y => (x ^ (d + 1) - ∑ i : Fin d, ((d + 1).choose (i : ℕ) : ℚ) * H i x y) / (d + 1),
    ?_, ?_⟩
  · have h1 := isP2_sub (isP2_pow isP2_x (d + 1))
      (isP2_sum Finset.univ (fun (i : Fin d) x y => ((d + 1).choose (i : ℕ) : ℚ) * H i x y)
        (fun i _ => isP2_mul (isP2_const _) (hH i)))
    have h2 := isP2_mul h1 (isP2_const ((d + 1 : ℚ)⁻¹))
    simpa [div_eq_mul_inv] using h2
  · intro x y
    have hd1 : (d + 1 : ℚ) ≠ 0 := by positivity
    rw [div_sub_div_same, div_eq_iff hd1]
    have e1 : ∑ i : Fin d, ((d + 1).choose (i : ℕ) : ℚ) * H i (x + 1) y -
        ∑ i : Fin d, ((d + 1).choose (i : ℕ) : ℚ) * H i x y =
        ∑ i ∈ Finset.range d, ((d + 1).choose i : ℚ) * x ^ i := by
      rw [← Finset.sum_sub_distrib]
      rw [← Fin.sum_univ_eq_sum_range (fun i => ((d + 1).choose i : ℚ) * x ^ i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_sub, hd]
    have e2 : (x + 1) ^ (d + 1) = ∑ i ∈ Finset.range (d + 2), x ^ i * ((d + 1).choose i : ℚ) := by
      rw [add_pow]; simp
    have e3 : (x + 1) ^ (d + 1) - x ^ (d + 1) =
        ∑ i ∈ Finset.range d, ((d + 1).choose i : ℚ) * x ^ i + (d + 1) * x ^ d := by
      rw [e2, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.choose_succ_self_right]
      push_cast
      rw [Finset.sum_congr rfl (fun i _ => mul_comm (x ^ i) _)]
      ring
    linear_combination e3 - e1

lemma antidiff {G : ℚ → ℚ → ℚ} (hG : IsP2 G) :
    ∃ H, IsP2 H ∧ ∀ x y, H (x + 1) y - H x y = G x y := by
  obtain ⟨P, hP⟩ := hG
  simp only [hP]
  clear hP
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨H, hH, hd⟩ := antidiff_pow (u 0)
    refine ⟨fun x y => a * H x y * y ^ (u 1), ?_, ?_⟩
    · exact isP2_mul (isP2_mul (isP2_const a) hH) (isP2_pow isP2_y _)
    · intro x y
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hd x y]; ring
  | add p q hp hq =>
    obtain ⟨H1, h1, d1⟩ := hp
    obtain ⟨H2, h2, d2⟩ := hq
    refine ⟨fun x y => H1 x y + H2 x y, isP2_add h1 h2, ?_⟩
    intro x y; simp only [map_add]; rw [← d1, ← d2]; ring


lemma two_diff {h : ℤ → ℤ → ℚ} {F G : ℚ → ℚ → ℚ} (hF : IsP2 F) (hG : IsP2 G) (A B : ℤ)
    (h1 : ∀ a ≥ A, ∀ b ≥ B, h (a + 1) b - h a b = F a b)
    (h2 : ∀ a ≥ A, ∀ b ≥ B, h a (b + 1) - h a b = G a b) :
    ∃ P, IsP2 P ∧ ∀ a ≥ A, ∀ b ≥ B, h a b = P a b := by
  obtain ⟨H, hH, dH⟩ := antidiff hF
  have c1 : ∀ b ≥ B, ∀ a ≥ A, h a b - H a b = h A b - H A b := by
    intro b hb a ha
    induction a, ha using Int.le_induction with
    | base => rfl
    | succ a ha ih =>
      have := h1 a ha b hb
      have := dH a b
      push_cast at *
      linarith
  have hQ : IsP2 (fun x _ => G A x - (H A (x + 1) - H A x)) := by
    refine isP2_sub (isP2_comp hG (isP2_const _) isP2_x) (isP2_sub ?_ ?_)
    · exact isP2_comp hH (isP2_const _) (isP2_add isP2_x (isP2_const 1))
    · exact isP2_comp hH (isP2_const _) isP2_x
  obtain ⟨H2, hH2, dH2⟩ := antidiff hQ
  have c2 : ∀ b ≥ B, (h A b - H A b) - H2 b 0 = (h A B - H A B) - H2 B 0 := by
    intro b hb
    induction b, hb using Int.le_induction with
    | base => rfl
    | succ b hb ih =>
      have := h2 A le_rfl b hb
      have := dH2 b 0
      push_cast at *
      linarith
  refine ⟨fun x y => H x y + H2 y 0 + ((h A B - H A B) - H2 B 0), ?_, ?_⟩
  · exact isP2_add (isP2_add hH (isP2_comp hH2 isP2_y (isP2_const 0))) (isP2_const _)
  · intro a ha b hb
    have := c1 b hb a ha
    have := c2 b hb
    simp only
    linarith

end OMA.H



namespace OMA.LA
open Module
lemma rn_sub {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (f : V →ₗ[k] V)
    (U : Submodule k V) [FiniteDimensional k U] :
    finrank k (U.map f) + finrank k ↥(U ⊓ LinearMap.ker f) = finrank k U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]
  congr 1
  rw [← Submodule.map_comap_subtype]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ U.injective_subtype _)).symm

lemma la_step {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (f : V →ₗ[k] V)
    (U W : Submodule k V) [FiniteDimensional k U] [FiniteDimensional k W] :
    finrank k U + finrank k W = finrank k ↥(U ⊓ W.comap f) + finrank k ↥(U.map f ⊔ W) := by
  have h1 := rn_sub f U
  have h2 := rn_sub f (U ⊓ W.comap f)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (U.map f) W
  rw [Submodule.map_inf_eq_map_inf_comap] at h3
  have hk : U ⊓ W.comap f ⊓ LinearMap.ker f = U ⊓ LinearMap.ker f := by
    apply le_antisymm
    · exact inf_le_inf_right _ inf_le_left
    · refine le_inf (le_inf inf_le_left ?_) inf_le_right
      intro x hx
      have : f x = 0 := hx.2
      simp [this]
  rw [hk] at h2
  omega

end OMA.LA

namespace OMA.G

open MvPolynomial Module

section
variable {k : Type} [Field k] {n m : ℕ} {M : Type} [AddCommGroup M]
  [Module (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M] [Module k M]
  [IsScalarTower k (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M]
  (M_sub : ℤ × ℤ → Submodule k M) [DirectSum.Decomposition M_sub]


noncomputable def pr (d : ℤ × ℤ) : M →ₗ[k] M :=
  (M_sub d).subtype ∘ₗ (DirectSum.component k _ _ d) ∘ₗ
    (DirectSum.decomposeLinearEquiv M_sub).toLinearMap

lemma pr_apply (d : ℤ × ℤ) (x : M) : pr M_sub d x = (DirectSum.decompose M_sub x d : M) := rfl

lemma pr_mem (d : ℤ × ℤ) (x : M) : pr M_sub d x ∈ M_sub d := by
  rw [pr_apply]; exact (DirectSum.decompose M_sub x d).2

lemma pr_same {d : ℤ × ℤ} {x : M} (hx : x ∈ M_sub d) : pr M_sub d x = x := by
  rw [pr_apply]; exact DirectSum.decompose_of_mem_same M_sub hx

lemma pr_ne {d d' : ℤ × ℤ} {x : M} (hx : x ∈ M_sub d) (h : d ≠ d') : pr M_sub d' x = 0 := by
  rw [pr_apply]; exact DirectSum.decompose_of_mem_ne M_sub hx h

open scoped Classical in
lemma sum_pr (x : M) :
    ∑ d ∈ (DirectSum.decompose M_sub x).support, pr M_sub d x = x := by
  classical
  simp only [pr_apply]
  exact DirectSum.sum_support_decompose M_sub x

open scoped Classical in
lemma pr_eq_zero_of_not_mem {x : M} {d : ℤ × ℤ} (h : d ∉ (DirectSum.decompose M_sub x).support) :
    pr M_sub d x = 0 := by
  classical
  rw [pr_apply]
  simp only [DFinsupp.mem_support_toFun, ne_eq, not_not] at h
  rw [h]; rfl

variable (n m) in
def HSmul : Prop := ∀ (e d : ℤ × ℤ) (r : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)), r ∈ OMA.S_mo_436600.bidegSubmodule k e →
    ∀ x ∈ M_sub d, r • x ∈ M_sub (e + d)

open scoped Classical in
lemma pr_smul_hom (hs : HSmul n m M_sub) {e : ℤ × ℤ} {r : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)}
    (hr : r ∈ OMA.S_mo_436600.bidegSubmodule k e) (d : ℤ × ℤ) (x : M) :
    pr M_sub (e + d) (r • x) = r • pr M_sub d x := by
  classical
  conv_lhs => rw [← sum_pr M_sub x]
  rw [Finset.smul_sum, map_sum]
  rw [Finset.sum_eq_single d]
  · exact pr_same M_sub (hs e d r hr _ (pr_mem M_sub d x))
  · intro d' _ hd'
    apply pr_ne M_sub (hs e d' r hr _ (pr_mem M_sub d' x))
    intro h; apply hd'; simpa using h
  · intro hd
    rw [pr_eq_zero_of_not_mem M_sub hd, smul_zero, map_zero]

def Gr (L : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M) : Prop := ∀ x ∈ L, ∀ d, pr M_sub d x ∈ L

noncomputable def D (L : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M) (d : ℤ × ℤ) : ℕ :=
  finrank k ↥(L.restrictScalars k ⊓ M_sub d)



def degc (c : (Fin (n + 1) ⊕ Fin (m + 1)) →₀ ℕ) : ℤ × ℤ :=
  (∑ i : Fin (n + 1), (c (Sum.inl i) : ℤ), ∑ j : Fin (m + 1), (c (Sum.inr j) : ℤ))

lemma monomial_mem (c : (Fin (n + 1) ⊕ Fin (m + 1)) →₀ ℕ) :
    (monomial c (1 : k) : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) ∈ OMA.S_mo_436600.bidegSubmodule k (degc c) := by
  intro c' hc'
  have := support_monomial_subset hc'
  rw [Finset.mem_singleton] at this
  subst this; rfl

lemma mono_smul_mem (hs : HSmul n m M_sub) (c : (Fin (n + 1) ⊕ Fin (m + 1)) →₀ ℕ) {g : M} {d : ℤ × ℤ}
    (hg : g ∈ M_sub d) : (monomial c (1 : k) : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • g ∈ M_sub (degc c + d) :=
  hs _ _ _ (monomial_mem c) g hg

lemma span_lemma (W : Submodule k M) (d : ℤ × ℤ) (T : Finset M)
    (hT : ∀ g ∈ T, ∀ c : (Fin (n + 1) ⊕ Fin (m + 1)) →₀ ℕ, pr M_sub d ((monomial c (1 : k) : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • g) ∈ W) :
    ∀ y ∈ Submodule.span (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) (T : Set M), pr M_sub d y ∈ W := by
  intro y hy
  obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.mp hy
  rw [map_sum]
  refine Submodule.sum_mem _ (fun g hg => ?_)
  rw [(f g).as_sum]
  rw [Finset.sum_smul, map_sum]
  refine Submodule.sum_mem _ (fun c _ => ?_)
  have : (monomial c (coeff c (f g)) : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • g = coeff c (f g) • ((monomial c (1 : k) : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • g) := by
    rw [← smul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul]
  exact W.smul_mem _ (hT g hg c)

open scoped Classical in
lemma hom_gens (L : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M) (hL : Gr M_sub L) (hfg : L.FG) :
    ∃ P : Finset (M × (ℤ × ℤ)), (∀ p ∈ P, p.1 ∈ M_sub p.2 ∧ p.1 ∈ L) ∧
      L ≤ Submodule.span (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) ((P.image Prod.fst : Finset M) : Set M) := by
  obtain ⟨s, hs⟩ := hfg
  refine ⟨s.biUnion (fun g => (DirectSum.decompose M_sub g).support.image
    (fun d => (pr M_sub d g, d))), ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨g, hg, d, -, rfl⟩ := hp
    refine ⟨pr_mem M_sub d g, hL _ ?_ d⟩
    rw [← hs]; exact Submodule.subset_span hg
  · rw [← hs, Submodule.span_le]
    intro g hg
    rw [← sum_pr M_sub g]
    refine Submodule.sum_mem _ (fun d hd => Submodule.subset_span ?_)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_image]
    exact ⟨(pr M_sub d g, d), ⟨g, hg, d, hd, rfl⟩, rfl⟩

lemma base (hs : HSmul n m M_sub) (L N : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M) (hL : Gr M_sub L) (hfg : L.FG)
    (S : Finset (Fin (n + 1) ⊕ Fin (m + 1))) (hS : ∀ u ∉ S, ∀ y ∈ L, (X u : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • y ∈ N) (ℓ : ℤ × ℤ → ℤ)
    (hℓ : ∀ x y, ℓ (x + y) = ℓ x + ℓ y)
    (hpos : ∀ c : (Fin (n + 1) ⊕ Fin (m + 1)) →₀ ℕ, 0 < ℓ (degc c) → ∃ u ∉ S, 0 < c u) :
    ∃ A, ∀ d, A ≤ ℓ d → ∀ y ∈ L, y ∈ M_sub d → y ∈ N := by
  classical
  obtain ⟨P, hP, hLP⟩ := hom_gens M_sub L hL hfg
  refine ⟨∑ p ∈ P, |ℓ p.2| + 1, ?_⟩
  intro d hd y hyL hyd
  rw [← pr_same M_sub hyd]
  refine span_lemma M_sub (N.restrictScalars k) d _ ?_ y (hLP hyL)
  intro g hg c
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨hp1, hp2⟩ := hP p hp
  have hm := mono_smul_mem M_sub hs c hp1
  by_cases hdeg : degc c + p.2 = d
  · rw [hdeg] at hm; rw [pr_same M_sub hm]
    have hle : ℓ p.2 ≤ ∑ p ∈ P, |ℓ p.2| := le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun p => |ℓ p.2|) (fun _ _ => abs_nonneg _) hp)
    have hc : 0 < ℓ (degc c) := by have := hℓ (degc c) p.2; rw [hdeg] at this; omega
    obtain ⟨u, huS, hu⟩ := hpos c hc
    have hcu : c = (c - Finsupp.single u 1) + Finsupp.single u 1 := by
      ext v; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [hcu, monomial_add_single, pow_one, mul_smul]
    exact N.smul_mem _ (hS u huS _ hp2)
  · rw [pr_ne M_sub hm hdeg]; exact Submodule.zero_mem _

lemma fd (hs : HSmul n m M_sub) (hfg : (⊤ : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M).FG) (d : ℤ × ℤ) :
    FiniteDimensional k (M_sub d) := by
  classical
  obtain ⟨P, hP, hLP⟩ := hom_gens M_sub ⊤ (fun _ _ _ => trivial) hfg
  let bnd : ℕ := ∑ p ∈ P, ((d.1 - p.2.1).toNat + (d.2 - p.2.2).toNat)
  let Box := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : (Fin (n + 1) ⊕ Fin (m + 1)) => bnd))
  let W := Submodule.span k (((P ×ˢ Box).image
    (fun q => (monomial q.2 (1 : k) : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • q.1.1) : Finset M) : Set M)
  have hW : M_sub d ≤ W := by
    intro y hy
    rw [← pr_same M_sub hy]
    refine span_lemma M_sub W d _ ?_ y (hLP trivial)
    intro g hg c
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    have hm := mono_smul_mem M_sub hs c (hP p hp).1
    by_cases hdeg : degc c + p.2 = d
    · rw [hdeg] at hm; rw [pr_same M_sub hm]
      apply Submodule.subset_span
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      refine ⟨(p, c), ⟨hp, ?_⟩, rfl⟩
      have h1 : (d.1 - p.2.1).toNat + (d.2 - p.2.2).toNat ≤ bnd :=
        Finset.single_le_sum (f := fun p : M × (ℤ × ℤ) =>
          (d.1 - p.2.1).toNat + (d.2 - p.2.2).toNat) (fun _ _ => Nat.zero_le _) hp
      have e1 : ∑ i, (c (Sum.inl i) : ℤ) = d.1 - p.2.1 := by
        have := congrArg Prod.fst hdeg; simp only [degc, Prod.fst_add] at this; linarith
      have e2 : ∑ j, (c (Sum.inr j) : ℤ) = d.2 - p.2.2 := by
        have := congrArg Prod.snd hdeg; simp only [degc, Prod.snd_add] at this; linarith
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro u
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      have t1 := Int.self_le_toNat (d.1 - p.2.1)
      have t2 := Int.self_le_toNat (d.2 - p.2.2)
      rcases u with i | j
      · have := Finset.single_le_sum (f := fun i => (c (Sum.inl i) : ℤ))
          (fun _ _ => by positivity) (Finset.mem_univ i)
        omega
      · have := Finset.single_le_sum (f := fun j => (c (Sum.inr j) : ℤ))
          (fun _ _ => by positivity) (Finset.mem_univ j)
        omega
    · rw [pr_ne M_sub hm hdeg]; exact Submodule.zero_mem _
  exact Submodule.finiteDimensional_of_le hW


noncomputable def smulL (r : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) : M →ₗ[k] M where
  toFun := (r • ·)
  map_add' := smul_add r
  map_smul' c x := smul_comm r c x

noncomputable def Kset (v : (Fin (n + 1) ⊕ Fin (m + 1))) (L N : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M) : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M :=
  L ⊓ N.comap (LinearMap.lsmul (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M (X v))

noncomputable def Lp (v : (Fin (n + 1) ⊕ Fin (m + 1))) (L N : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M) : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M :=
  N ⊔ L.map (LinearMap.lsmul (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M (X v))

def evar (v : (Fin (n + 1) ⊕ Fin (m + 1))) : ℤ × ℤ := Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1)) v

lemma X_mem (v : (Fin (n + 1) ⊕ Fin (m + 1))) : (X v : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) ∈ OMA.S_mo_436600.bidegSubmodule k (evar v) := by
  have := monomial_mem (k := k) (Finsupp.single v 1)
  rw [← X] at this
  convert this using 2
  rcases v with i | j <;> simp [degc, evar, Finsupp.single_apply]

lemma gr_K (hs : HSmul n m M_sub) (v : (Fin (n + 1) ⊕ Fin (m + 1))) {L N : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M} (hL : Gr M_sub L)
    (hN : Gr M_sub N) : Gr M_sub (Kset v L N) := by
  rintro y ⟨h1, h2⟩ d
  refine ⟨hL y h1 d, ?_⟩
  have h2' : (X v : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • y ∈ N := h2
  show (X v : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • pr M_sub d y ∈ N
  rw [← pr_smul_hom M_sub hs (X_mem v)]
  exact hN _ h2' _

lemma gr_Lp (hs : HSmul n m M_sub) (v : (Fin (n + 1) ⊕ Fin (m + 1))) {L N : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M} (hL : Gr M_sub L)
    (hN : Gr M_sub N) : Gr M_sub (Lp v L N) := by
  intro y hy d
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨l, hl, rfl⟩ := Submodule.mem_map.mp hz
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left (hN a ha d)) (Submodule.mem_sup_right ?_)
  have : pr M_sub d (LinearMap.lsmul (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M (X v) l) = (X v : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • pr M_sub (d - evar v) l := by
    rw [LinearMap.lsmul_apply, ← pr_smul_hom M_sub hs (X_mem v)]
    congr 1; abel
  rw [this]
  exact ⟨_, hL l hl _, rfl⟩

lemma step_D (hs : HSmul n m M_sub) (hfd : ∀ d, FiniteDimensional k (M_sub d)) (v : (Fin (n + 1) ⊕ Fin (m + 1)))
    {L N : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M} (hL : Gr M_sub L) (hN : Gr M_sub N) (d : ℤ × ℤ) :
    D M_sub L d + D M_sub N (evar v + d) =
      D M_sub (Kset v L N) d + D M_sub (Lp v L N) (evar v + d) := by
  let U := L.restrictScalars k ⊓ M_sub d
  let W := N.restrictScalars k ⊓ M_sub (evar v + d)
  haveI : FiniteDimensional k U := Submodule.finiteDimensional_of_le inf_le_right
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le inf_le_right
  have ha : (Kset v L N).restrictScalars k ⊓ M_sub d = U ⊓ W.comap (smulL (X v)) := by
    ext y
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_comap, Kset,
      LinearMap.lsmul_apply, smulL, LinearMap.coe_mk, AddHom.coe_mk, U, W]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2, hs _ _ _ (X_mem v) y h3⟩
    · rintro ⟨⟨h1, h3⟩, h2, -⟩; exact ⟨⟨h1, h2⟩, h3⟩
  have hb : (Lp v L N).restrictScalars k ⊓ M_sub (evar v + d) = U.map (smulL (X v)) ⊔ W := by
    apply le_antisymm
    · rintro y ⟨hy, hyd⟩
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨l, hl, rfl⟩ := Submodule.mem_map.mp hz
      rw [← pr_same M_sub hyd, map_add, LinearMap.lsmul_apply, pr_smul_hom M_sub hs (X_mem v)]
      exact Submodule.mem_sup.mpr ⟨_, ⟨pr M_sub d l, ⟨hL l hl d, pr_mem M_sub d l⟩, rfl⟩,
        _, ⟨hN a ha _, pr_mem M_sub _ a⟩, add_comm _ _⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
        refine ⟨Submodule.mem_sup_right ⟨u, hu1, rfl⟩, hs _ _ _ (X_mem v) u hu2⟩
      · rintro y ⟨h1, h2⟩
        exact ⟨Submodule.mem_sup_left h1, h2⟩
  unfold D
  rw [ha, hb]
  exact OMA.LA.la_step _ U W


lemma D_eq_of (L N : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M) (hNL : N ≤ L) (d : ℤ × ℤ)
    (h : ∀ y ∈ L, y ∈ M_sub d → y ∈ N) : D M_sub L d = D M_sub N d := by
  unfold D
  have : L.restrictScalars k ⊓ M_sub d = N.restrictScalars k ⊓ M_sub d := by
    ext y
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h y h1 h2, h2⟩, fun ⟨h1, h2⟩ => ⟨hNL h1, h2⟩⟩
  rw [this]

lemma evar_nonneg (v : (Fin (n + 1) ⊕ Fin (m + 1))) : 0 ≤ (evar v).1 ∧ 0 ≤ (evar v).2 := by
  rcases v with i | j <;> simp [evar]

theorem claim (hs : HSmul n m M_sub) (hfd : ∀ d, FiniteDimensional k (M_sub d))
    [IsNoetherian (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M] (S : Finset (Fin (n + 1) ⊕ Fin (m + 1))) :
    ∀ L N : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M, Gr M_sub L → Gr M_sub N → N ≤ L →
      (∀ u ∉ S, ∀ y ∈ L, (X u : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • y ∈ N) →
      ∃ F, OMA.H.IsP2 F ∧ ∃ A B : ℤ, ∀ a ≥ A, ∀ b ≥ B,
        ((D M_sub L (a, b) : ℚ) - D M_sub N (a, b)) = F a b := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro L N hL hN hNL hS
  by_cases hx : ∃ i, (Sum.inl i : (Fin (n + 1) ⊕ Fin (m + 1))) ∈ S
  · by_cases hy : ∃ j, (Sum.inr j : (Fin (n + 1) ⊕ Fin (m + 1))) ∈ S
    · obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      have key : ∀ v ∈ S, ∃ F, OMA.H.IsP2 F ∧ ∃ A B : ℤ, ∀ a ≥ A, ∀ b ≥ B,
          ((D M_sub L ((evar v).1 + a, (evar v).2 + b) : ℚ) -
            D M_sub N ((evar v).1 + a, (evar v).2 + b)) -
            ((D M_sub L (a, b) : ℚ) - D M_sub N (a, b)) = F a b := by
        intro v hv
        have hNK : N ≤ Kset v L N := fun y hy => ⟨hNL hy, hL y (hNL hy) |> fun _ =>
          (show (X v : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • y ∈ N from N.smul_mem _ hy)⟩
        have hS1 : ∀ u ∉ S.erase v, ∀ y ∈ Kset v L N, (X u : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • y ∈ N := by
          intro u hu y hy
          by_cases huv : u = v
          · subst huv; exact hy.2
          · exact hS u (fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩)) y hy.1
        have hLpL : Lp v L N ≤ L := sup_le hNL (by
          rintro _ ⟨l, hl, rfl⟩; exact L.smul_mem _ hl)
        have hS2 : ∀ u ∉ S.erase v, ∀ y ∈ L, (X u : (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k)) • y ∈ Lp v L N := by
          intro u hu y hy
          by_cases huv : u = v
          · subst huv; exact Submodule.mem_sup_right ⟨y, hy, rfl⟩
          · exact Submodule.mem_sup_left (hS u (fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩)) y hy)
        obtain ⟨F1, hF1, A1, B1, h1⟩ := ih (S.erase v) (Finset.erase_ssubset hv) (Kset v L N) N
          (gr_K M_sub hs v hL hN) hN hNK hS1
        obtain ⟨F2, hF2, A2, B2, h2⟩ := ih (S.erase v) (Finset.erase_ssubset hv) L (Lp v L N)
          hL (gr_Lp M_sub hs v hL hN) hLpL hS2
        refine ⟨fun x y => F2 ((evar v).1 + x) ((evar v).2 + y) - F1 x y, ?_,
          max A1 A2, max B1 B2, ?_⟩
        · exact OMA.H.isP2_sub (OMA.H.isP2_comp hF2 (OMA.H.isP2_add (OMA.H.isP2_const _)
            OMA.H.isP2_x) (OMA.H.isP2_add (OMA.H.isP2_const _) OMA.H.isP2_y)) hF1
        · intro a ha b hb
          have hev := evar_nonneg v
          have e := step_D M_sub hs hfd v hL hN (a, b)
          have hp : evar v + (a, b) = ((evar v).1 + a, (evar v).2 + b) := rfl
          rw [hp] at e
          have e' : (D M_sub L (a, b) : ℚ) + D M_sub N ((evar v).1 + a, (evar v).2 + b) =
              D M_sub (Kset v L N) (a, b) + D M_sub (Lp v L N) ((evar v).1 + a, (evar v).2 + b) := by
            exact_mod_cast e
          have q1 := h1 a (le_of_max_le_left ha) b (le_of_max_le_left hb)
          have q2 := h2 ((evar v).1 + a) (by have := le_of_max_le_right ha; omega)
            ((evar v).2 + b) (by have := le_of_max_le_right hb; omega)
          push_cast at q2 ⊢
          linarith
      obtain ⟨F, hF, A1, B1, h1⟩ := key _ hi
      obtain ⟨G, hG, A2, B2, h2⟩ := key _ hj
      obtain ⟨P, hP, hPe⟩ := OMA.H.two_diff (h := fun a b => (D M_sub L (a, b) : ℚ) - D M_sub N (a, b))
        hF hG (max A1 A2) (max B1 B2)
        (by
          intro a ha b hb
          have := h1 a (le_of_max_le_left ha) b (le_of_max_le_left hb)
          simp only [evar, Sum.elim_inl, zero_add] at this
          rw [← this, add_comm a 1])
        (by
          intro a ha b hb
          have := h2 a (le_of_max_le_right ha) b (le_of_max_le_right hb)
          simp only [evar, Sum.elim_inr, zero_add] at this
          rw [← this, add_comm b 1])
      exact ⟨P, hP, max A1 A2, max B1 B2, fun a ha b hb => hPe a ha b hb⟩
    · obtain ⟨A, hA⟩ := base M_sub hs L N hL (IsNoetherian.noetherian L) S hS Prod.snd
        (fun _ _ => rfl) (by
          intro c hc
          obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
            (f := fun _ => (0 : ℤ)) (g := fun j => (c (Sum.inr j) : ℤ)) (by simpa [degc] using hc)
          exact ⟨Sum.inr j, fun h => hy ⟨j, h⟩, by exact_mod_cast hj⟩)
      refine ⟨fun _ _ => 0, OMA.H.isP2_const 0, 0, A, fun a _ b hb => ?_⟩
      rw [D_eq_of M_sub L N hNL _ (hA (a, b) hb)]
      simp
  · obtain ⟨A, hA⟩ := base M_sub hs L N hL (IsNoetherian.noetherian L) S hS Prod.fst
      (fun _ _ => rfl) (by
        intro c hc
        obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
          (f := fun _ => (0 : ℤ)) (g := fun i => (c (Sum.inl i) : ℤ)) (by simpa [degc] using hc)
        exact ⟨Sum.inl i, fun h => hx ⟨i, h⟩, by exact_mod_cast hi⟩)
    refine ⟨fun _ _ => 0, OMA.H.isP2_const 0, A, 0, fun a ha b _ => ?_⟩
    rw [D_eq_of M_sub L N hNL _ (hA (a, b) ha)]
    simp

end

end OMA.G

theorem OMA.solution : type_of% @OMA.S_mo_436600.main := by
  intro k _ n m M _ _ _ _ _ M_sub hM
  letI := hM.decomp.chooseDecomposition
  have hs : OMA.G.HSmul n m M_sub := fun e d r hr x hx =>
    hM.graded_smul e.1 e.2 d.1 d.2 r hr x hx
  haveI : IsNoetherian (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  have hfg : (⊤ : Submodule (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M).FG :=
    IsNoetherian.noetherian ⊤
  have hfd := OMA.G.fd M_sub hs hfg
  obtain ⟨F, ⟨P, hP⟩, A, B, h⟩ := OMA.G.claim M_sub hs hfd Finset.univ ⊤ ⊥
    (fun _ _ _ => trivial)
    (by intro x hx d; rw [Submodule.mem_bot] at hx ⊢; subst hx; simp)
    bot_le (fun u hu => absurd (Finset.mem_univ u) hu)
  refine ⟨P, A, B, fun a ha b hb => ⟨hfd (a, b), ?_⟩⟩
  have := h a ha b hb
  rw [hP] at this
  rw [← this]
  unfold OMA.G.D
  rw [Submodule.restrictScalars_top, Submodule.restrictScalars_bot, top_inf_eq, bot_inf_eq]
  simp

import OMAStatements.S_mo_126644
import Mathlib

namespace OMA.P_mo_126644

open OMA.S_mo_126644

section FreeGroupWord

def gen (m : ℕ) (s : Fin m × Bool) : FreeGroup (Fin m) :=
  FreeGroup.mk [s]

def symInv {m : ℕ} (s : Fin m × Bool) : Fin m × Bool :=
  (s.1, !s.2)

@[simp]
lemma symInv_symInv {m : ℕ} (s : Fin m × Bool) : symInv (symInv s) = s := by
  cases s; simp [symInv]

lemma gen_of {m : ℕ} (l : Fin m) : gen m (l, true) = FreeGroup.of l := rfl

lemma gen_symInv {m : ℕ} (s : Fin m × Bool) : gen m (symInv s) = (gen m s)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  apply FreeGroup.toWord_injective
  rw [FreeGroup.toWord_one, gen, gen, FreeGroup.toWord_mul, FreeGroup.toWord_mk,
    FreeGroup.toWord_mk]
  simp [FreeGroup.reduce, symInv]

lemma toWord_gen {m : ℕ} (s : Fin m × Bool) : (gen m s).toWord = [s] := by
  rw [gen, FreeGroup.toWord_mk]
  rfl

lemma toWord_gen_mul {m : ℕ} (s : Fin m × Bool) (g : FreeGroup (Fin m)) :
    (gen m s * g).toWord =
      match g.toWord with
      | [] => [s]
      | hd :: tl => if s = symInv hd then tl else s :: hd :: tl := by
  rw [FreeGroup.toWord_mul, toWord_gen]
  have hred : FreeGroup.reduce g.toWord = g.toWord := g.isReduced_toWord.reduce_eq
  have hstep : FreeGroup.reduce ([s] ++ g.toWord) =
      List.casesOn (FreeGroup.reduce g.toWord) [s]
        (fun hd tl => if s.1 = hd.1 ∧ s.2 = !hd.2 then tl else s :: hd :: tl) := rfl
  rw [hstep, hred]
  cases h : g.toWord with
  | nil => rfl
  | cons hd tl =>
    rcases s with ⟨s1, s2⟩
    rcases hd with ⟨h1, h2⟩
    by_cases hs : (s1, s2) = symInv (h1, h2)
    · have h1e : s1 = h1 := congrArg Prod.fst hs
      have h2e : s2 = !h2 := congrArg Prod.snd hs
      simp [symInv, h1e, h2e]
    · have hne : ¬ (s1 = h1 ∧ s2 = !h2) := fun ⟨ha, hb⟩ => hs (Prod.ext ha hb)
      simp [symInv, hne]

lemma isReduced_tail {m : ℕ} {x : Fin m × Bool} {t : List (Fin m × Bool)}
    (h : FreeGroup.IsReduced (x :: t)) : FreeGroup.IsReduced t := by
  simpa [FreeGroup.IsReduced] using List.IsChain.tail h

end FreeGroupWord

section KestenTree

def a0 {m : ℕ} (hm : 0 < m) : Fin m × Bool := (⟨0, hm⟩, true)

def isRay {m : ℕ} (hm : 0 < m) (w : List (Fin m × Bool)) : Bool :=
  w.all (· == a0 hm)

def sPi {m : ℕ} (hm : 0 < m) (g : FreeGroup (Fin m)) : Fin m × Bool :=
  if isRay hm g.toWord then a0 hm
  else match g.toWord with
    | [] => a0 hm
    | x :: _ => symInv x

def pi {m : ℕ} (hm : 0 < m) (g : FreeGroup (Fin m)) : FreeGroup (Fin m) :=
  gen m (sPi hm g) * g

def tau (m : ℕ) (p : FreeGroup (Fin m) × (Fin m × Bool)) :
    FreeGroup (Fin m) × (Fin m × Bool) :=
  (gen m p.2 * p.1, symInv p.2)

lemma tau_invol (m : ℕ) (p : FreeGroup (Fin m) × (Fin m × Bool)) :
    tau m (tau m p) = p := by
  rcases p with ⟨g, s⟩
  ext <;> simp [tau, gen_symInv]

lemma sPi_pi_ne {m : ℕ} (hm : 0 < m) (g : FreeGroup (Fin m)) :
    sPi hm (pi hm g) ≠ symInv (sPi hm g) := by
  by_cases hray : isRay hm g.toWord = true
  · have hs : sPi hm g = a0 hm := by simp [sPi, hray]
    have hgw : ∀ x ∈ g.toWord, x = a0 hm := by
      intro x hx
      have := List.all_eq_true.mp hray x hx
      simpa using this
    have hnot : ∀ t, g.toWord = symInv (a0 hm) :: t → False := by
      intro t ht
      have := hgw (symInv (a0 hm)) (by rw [ht]; simp)
      cases this
    have hpi : (pi hm g).toWord = a0 hm :: g.toWord := by
      rw [pi, hs, toWord_gen_mul]
      cases hgw' : g.toWord with
      | nil => rfl
      | cons hd tl =>
        have hne : a0 hm ≠ symInv hd := by
          intro heq
          apply hnot tl
          rw [hgw', heq, symInv_symInv]
        simp [hne]
    have hray2 : isRay hm (pi hm g).toWord = true := by
      rw [hpi]
      simp only [isRay, List.all_cons, beq_self_eq_true, Bool.true_and]
      exact hray
    rw [sPi, if_pos hray2, hs]
    intro heq
    have := congrArg Prod.snd heq
    simp [a0, symInv] at this
  · have hrayF : isRay hm g.toWord = false := Bool.eq_false_iff.mpr hray
    cases hgw : g.toWord with
    | nil =>
      exfalso
      simp [isRay, hgw] at hrayF
    | cons x t =>
      have hrayxt : isRay hm (x :: t) = false := hgw ▸ hrayF
      have hs : sPi hm g = symInv x := by
        simp [sPi, hgw, hrayxt]
      have hpi : (pi hm g).toWord = t := by
        rw [pi, hs, toWord_gen_mul, hgw]
        simp
      rw [hs, symInv_symInv]
      by_cases hrayt : isRay hm t = true
      · rw [sPi, if_pos (by simpa [hpi] using hrayt)]
        intro heq
        subst heq
        have : isRay hm (a0 hm :: t) = true := by
          simp only [isRay, List.all_cons, beq_self_eq_true, Bool.true_and]
          exact hrayt
        rw [← hgw, hrayF] at this
        contradiction
      · cases ht : t with
        | nil =>
          exfalso
          simp [isRay, ht] at hrayt
        | cons y t' =>
          have hred := g.isReduced_toWord
          rw [hgw, ht] at hred
          have hrel : x.1 = y.1 → x.2 = y.2 := List.IsChain.rel hred
          rw [sPi, if_neg (by simpa [hpi, ht] using hrayt)]
          simp only [hpi, ht]
          intro heq
          have hxy : symInv y = x := heq
          have h1 : x.1 = y.1 := by rw [← hxy]; rfl
          have h2 := hrel h1
          have h3 : x.2 = !y.2 := by rw [← hxy]; rfl
          rw [h2] at h3
          cases y.2 <;> simp at h3

lemma tau_dichotomy {m : ℕ} (hm : 0 < m)
    (p : FreeGroup (Fin m) × (Fin m × Bool)) :
    p.2 = sPi hm p.1 ↔ (tau m p).2 ≠ sPi hm (tau m p).1 := by
  rcases p with ⟨g, s⟩
  dsimp only
  constructor
  · intro hs
    subst hs
    simpa [tau, pi] using (sPi_pi_ne hm g).symm
  · intro hne
    by_contra hs
    apply hne
    simp only [tau]
    symm
    by_cases hray : isRay hm g.toWord = true
    · have hsPi : sPi hm g = a0 hm := by simp [sPi, hray]
      rw [hsPi] at hs
      have hgw : ∀ x ∈ g.toWord, x = a0 hm := by
        intro x hx
        have := List.all_eq_true.mp hray x hx
        simpa using this
      have hmul : (gen m s * g).toWord =
          match g.toWord with
          | [] => [s]
          | hd :: tl => if s = symInv hd then tl else s :: hd :: tl := toWord_gen_mul s g
      cases hgw' : g.toWord with
      | nil =>
        rw [hgw'] at hmul
        have hray2 : isRay hm [s] = false := by
          simp [isRay, hs]
        simp [sPi, hmul, hray2]
      | cons hd tl =>
        have hhd : hd = a0 hm := hgw hd (by rw [hgw']; simp)
        subst hhd
        rw [hgw'] at hmul
        by_cases hsInv : s = symInv (a0 hm)
        · subst hsInv
          simp only [↓reduceIte] at hmul
          have htl : isRay hm tl = true := by
            have h1 : isRay hm (a0 hm :: tl) = true := hgw' ▸ hray
            simp only [isRay, List.all_cons, beq_self_eq_true, Bool.true_and] at h1
            exact h1
          simp only [sPi, hmul, if_pos htl, symInv_symInv]
        · simp only [hsInv, ↓reduceIte] at hmul
          have hray2 : isRay hm (s :: a0 hm :: tl) = false := by
            simp [isRay, hs]
          simp [sPi, hmul, hray2]
    · have hrayF : isRay hm g.toWord = false := Bool.eq_false_iff.mpr hray
      cases hgw : g.toWord with
      | nil =>
        exfalso; simp [isRay, hgw] at hrayF
      | cons x t =>
        have hrayxt : isRay hm (x :: t) = false := hgw ▸ hrayF
        have hsPi : sPi hm g = symInv x := by
          simp [sPi, hgw, hrayxt]
        rw [hsPi] at hs
        have hmul : (gen m s * g).toWord = s :: x :: t := by
          rw [toWord_gen_mul, hgw]
          simp [hs]
        have hray2 : isRay hm (s :: x :: t) = false := by
          simp only [isRay, List.all_cons, Bool.and_eq_false_iff] at hrayxt ⊢
          right; exact hrayxt
        simp [sPi, hmul, hray2]

def phi {m : ℕ} (hm : 0 < m) (g : FreeGroup (Fin m)) :
    FreeGroup (Fin m) × (Fin m × Bool) :=
  (pi hm g, symInv (sPi hm g))

lemma phi_injective {m : ℕ} (hm : 0 < m) : Function.Injective (phi hm) := by
  intro g₁ g₂ h
  have h1 : pi hm g₁ = pi hm g₂ := congrArg Prod.fst h
  have h2 : symInv (sPi hm g₁) = symInv (sPi hm g₂) := congrArg Prod.snd h
  calc
    g₁ = gen m (symInv (sPi hm g₁)) * pi hm g₁ := by
      simp [pi, gen_symInv]
    _ = gen m (symInv (sPi hm g₂)) * pi hm g₂ := by rw [h1, h2]
    _ = g₂ := by simp [pi, gen_symInv]

lemma phi_mem {m : ℕ} (hm : 0 < m) (g : FreeGroup (Fin m)) :
    (phi hm g).2 ≠ sPi hm (phi hm g).1 := by
  exact (tau_dichotomy hm (g, sPi hm g)).mp rfl

end KestenTree

section KestenBound

lemma summable_gen_mul_sq {m : ℕ} (s : Fin m × Bool) {f : FreeGroup (Fin m) → ℝ}
    (hfsq : Summable (fun g => f g ^ 2)) :
    Summable (fun g => f (gen m s * g) ^ 2) :=
  (Equiv.summable_iff (Equiv.mulLeft (gen m s))).mpr hfsq

lemma summable_edge_prod {m : ℕ} {f : FreeGroup (Fin m) → ℝ}
    (hf0 : ∀ g, 0 ≤ f g) (hfsq : Summable (fun g => f g ^ 2)) :
    Summable (fun p : FreeGroup (Fin m) × (Fin m × Bool) =>
      f p.1 * f (gen m p.2 * p.1)) := by
  have heq : (fun p : FreeGroup (Fin m) × (Fin m × Bool) => f p.1 * f (gen m p.2 * p.1)) =
      (fun p : (Fin m × Bool) × FreeGroup (Fin m) => f p.2 * f (gen m p.1 * p.2)) ∘
        (Equiv.prodComm (FreeGroup (Fin m)) (Fin m × Bool)) := rfl
  rw [heq, (Equiv.prodComm (FreeGroup (Fin m)) (Fin m × Bool)).summable_iff]
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.2) (hf0 _))]
  refine ⟨fun s => ?_, Summable.of_finite⟩
  have hMaj : Summable (fun g => (f g ^ 2 + f (gen m s * g) ^ 2) / 2) :=
    (hfsq.add (summable_gen_mul_sq s hfsq)).div_const 2
  refine Summable.of_nonneg_of_le (fun g => mul_nonneg (hf0 g) (hf0 _)) (fun g => ?_) hMaj
  have h : 0 ≤ (f g - f (gen m s * g)) ^ 2 := sq_nonneg _
  linarith

def edgeWeight {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (p : FreeGroup (Fin m) × (Fin m × Bool)) : ℝ :=
  if p.2 = sPi hm p.1 then f p.1 * f (gen m p.2 * p.1) else 0

lemma edgeWeight_nonneg {m : ℕ} (hm : 0 < m) {f : FreeGroup (Fin m) → ℝ}
    (hf0 : ∀ g, 0 ≤ f g) (p : FreeGroup (Fin m) × (Fin m × Bool)) :
    0 ≤ edgeWeight hm f p := by
  dsimp only [edgeWeight]
  split_ifs
  · exact mul_nonneg (hf0 _) (hf0 _)
  · exact le_rfl

lemma summable_edgeWeight {m : ℕ} (hm : 0 < m) {f : FreeGroup (Fin m) → ℝ}
    (hf0 : ∀ g, 0 ≤ f g) (hfsq : Summable (fun g => f g ^ 2)) :
    Summable (edgeWeight hm f) := by
  refine Summable.of_nonneg_of_le (edgeWeight_nonneg hm hf0) (fun p => ?_)
    (summable_edge_prod hf0 hfsq)
  dsimp only [edgeWeight]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hf0 _) (hf0 _)

def tauEquiv (m : ℕ) :
    (FreeGroup (Fin m) × (Fin m × Bool)) ≃ (FreeGroup (Fin m) × (Fin m × Bool)) where
  toFun := tau m
  invFun := tau m
  left_inv := tau_invol m
  right_inv := tau_invol m

lemma edgeWeight_add_tau {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (p : FreeGroup (Fin m) × (Fin m × Bool)) :
    f p.1 * f (gen m p.2 * p.1) = edgeWeight hm f p + edgeWeight hm f (tauEquiv m p) := by
  have hd := tau_dichotomy hm p
  change _ = edgeWeight hm f p + edgeWeight hm f (tau m p)
  dsimp only [edgeWeight]
  by_cases hp : p.2 = sPi hm p.1
  · have hnp : ¬ ((tau m p).2 = sPi hm (tau m p).1) := fun h => (hd.mp hp) h
    rw [if_pos hp, if_neg hnp, add_zero]
  · have htp : (tau m p).2 = sPi hm (tau m p).1 := by
      by_contra h; exact hp (hd.mpr h)
    have htau_prod : f (tau m p).1 * f (gen m (tau m p).2 * (tau m p).1) =
        f p.1 * f (gen m p.2 * p.1) := by
      dsimp only [tau]
      rw [gen_symInv, ← mul_assoc, inv_mul_cancel, one_mul, mul_comm]
    rw [if_neg hp, if_pos htp, zero_add, htau_prod]

lemma edgeWeight_row_sum {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (g : FreeGroup (Fin m)) :
    ∑' c : Fin m × Bool, edgeWeight hm f (g, c) = f g * f (pi hm g) := by
  rw [tsum_fintype]
  dsimp only [edgeWeight]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rfl

private lemma tsum_paired_weights {ι : Type*} (e : ι ≃ ι) (a b : ι → ℝ)
    (hb : Summable b) (hab : ∀ x, a x = b x + b (e x)) :
    (∑' x, a x) = 2 * ∑' x, b x := by
  have he : Summable (fun x => b (e x)) := (Equiv.summable_iff e).mpr hb
  calc
    (∑' x, a x) = ∑' x, (b x + b (e x)) := tsum_congr hab
    _ = (∑' x, b x) + (∑' x, b (e x)) := hb.tsum_add he
    _ = (∑' x, b x) + (∑' x, b x) :=
      congrArg ((∑' x, b x) + ·) (Equiv.tsum_eq e b)
    _ = 2 * ∑' x, b x := (two_mul _).symm

lemma kesten_edge_split {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (hf0 : ∀ g, 0 ≤ f g) (hfsq : Summable (fun g => f g ^ 2)) :
    ∑' (p : FreeGroup (Fin m) × (Fin m × Bool)), f p.1 * f (gen m p.2 * p.1) =
      2 * ∑' g, f g * f (pi hm g) := by
  have hw_sum := summable_edgeWeight hm hf0 hfsq
  have hrows :
      (∑' p, edgeWeight hm f p) = ∑' g, f g * f (pi hm g) := by
    calc
      (∑' p, edgeWeight hm f p) = ∑' g, ∑' c, edgeWeight hm f (g, c) :=
        hw_sum.tsum_prod
      _ = _ := tsum_congr (edgeWeight_row_sum hm f)
  exact (tsum_paired_weights (tauEquiv m) _ (edgeWeight hm f) hw_sum
    (edgeWeight_add_tau hm f)).trans (congrArg (2 * ·) hrows)

def nonParentSq {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (p : FreeGroup (Fin m) × (Fin m × Bool)) : ℝ :=
  if p.2 ≠ sPi hm p.1 then f p.1 ^ 2 else 0

lemma nonParentSq_nonneg {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (p : FreeGroup (Fin m) × (Fin m × Bool)) : 0 ≤ nonParentSq hm f p := by
  dsimp only [nonParentSq]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]

lemma summable_nonParentSq {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (hfsq : Summable (fun g => f g ^ 2)) : Summable (nonParentSq hm f) := by
  have heqv : nonParentSq hm f = (fun p : (Fin m × Bool) × FreeGroup (Fin m) =>
      if p.1 ≠ sPi hm p.2 then f p.2 ^ 2 else 0) ∘
      (Equiv.prodComm (FreeGroup (Fin m)) (Fin m × Bool)) := rfl
  rw [heqv, (Equiv.prodComm (FreeGroup (Fin m)) (Fin m × Bool)).summable_iff]
  rw [summable_prod_of_nonneg (fun p => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])]
  refine ⟨fun s => ?_, Summable.of_finite⟩
  exact Summable.of_nonneg_of_le (fun g => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    (fun g => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hfsq

lemma kesten_pi_sq_le {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (hfsq : Summable (fun g => f g ^ 2)) :
    Summable (fun g => f (pi hm g) ^ 2) ∧
      ∑' g, f (pi hm g) ^ 2 ≤ (2 * (m : ℝ) - 1) * ∑' g, f g ^ 2 := by
  have hv_sum := summable_nonParentSq hm f hfsq
  have hv_phi_eq : ∀ g, nonParentSq hm f (phi hm g) = f (pi hm g) ^ 2 := by
    intro g; dsimp only [nonParentSq]
    rw [if_pos (phi_mem hm g)]
    rfl
  have hpi_sum : Summable (fun g => f (pi hm g) ^ 2) := by
    have : (fun g => f (pi hm g) ^ 2) = nonParentSq hm f ∘ phi hm := by
      ext g; exact (hv_phi_eq g).symm
    rw [this]
    exact hv_sum.comp_injective (phi_injective hm)
  refine ⟨hpi_sum, ?_⟩
  have hle1 : ∑' g, f (pi hm g) ^ 2 ≤ ∑' p, nonParentSq hm f p :=
    hpi_sum.tsum_le_tsum_of_inj (phi hm) (phi_injective hm)
      (fun p _ => nonParentSq_nonneg hm f p) (fun g => by rw [hv_phi_eq]) hv_sum
  have hv_eval : ∑' p, nonParentSq hm f p = (2 * (m : ℝ) - 1) * ∑' g, f g ^ 2 := by
    rw [hv_sum.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [tsum_fintype]
    dsimp only [nonParentSq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun s : Fin m × Bool => s ≠ sPi hm u) =
        Finset.univ.erase (sPi hm u) := Finset.filter_ne' _ _
    have hcard : (Finset.univ.filter (fun s : Fin m × Bool => s ≠ sPi hm u)).card = 2 * m - 1 := by
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    rw [hcard, Nat.cast_sub (by omega)]
    push_cast
    ring
  exact hle1.trans_eq hv_eval

lemma kesten_sum_le {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (hf0 : ∀ g, 0 ≤ f g) (hfsq : Summable (fun g => f g ^ 2)) :
    ∑' (p : FreeGroup (Fin m) × (Fin m × Bool)), f p.1 * f (gen m p.2 * p.1) ≤
      2 * Real.sqrt (2 * (m : ℝ) - 1) * ∑' g, f g ^ 2 := by
  rcases kesten_pi_sq_le hm f hfsq with ⟨hpi_sum, hpi_le⟩
  have htsum_eq := kesten_edge_split hm f hf0 hfsq
  have hpi_prod_sum : Summable (fun g => f g * f (pi hm g)) := by
    have hMaj : Summable (fun g => (f g ^ 2 + f (pi hm g) ^ 2) / 2) :=
      (hfsq.add hpi_sum).div_const 2
    refine Summable.of_nonneg_of_le (fun g => mul_nonneg (hf0 g) (hf0 _)) (fun g => ?_) hMaj
    have h : 0 ≤ (f g - f (pi hm g)) ^ 2 := sq_nonneg _
    linarith
  set α : ℝ := Real.sqrt (2 * (m : ℝ) - 1)
  have h2m1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hα : 0 < α := Real.sqrt_pos.mpr h2m1
  have hα_sq : α ^ 2 = 2 * (m : ℝ) - 1 := Real.sq_sqrt h2m1.le
  have hamgm : ∀ g, 2 * (f g * f (pi hm g)) ≤ α * f g ^ 2 + α⁻¹ * f (pi hm g) ^ 2 := by
    intro g
    have h : 0 ≤ (α * f g - f (pi hm g)) ^ 2 := sq_nonneg _
    have hmul : 2 * α * (f g * f (pi hm g)) ≤ α ^ 2 * f g ^ 2 + f (pi hm g) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
    calc
      2 * (f g * f (pi hm g)) = α⁻¹ * (2 * α * (f g * f (pi hm g))) := by
        field_simp [hα.ne']
      _ ≤ α⁻¹ * (α ^ 2 * f g ^ 2 + f (pi hm g) ^ 2) := this
      _ = α * f g ^ 2 + α⁻¹ * f (pi hm g) ^ 2 := by
        field_simp [hα.ne']
  rw [htsum_eq]
  have hbound1 : ∑' g, 2 * (f g * f (pi hm g)) ≤
      ∑' g, (α * f g ^ 2 + α⁻¹ * f (pi hm g) ^ 2) :=
    (hpi_prod_sum.mul_left 2).tsum_le_tsum hamgm
      ((hfsq.mul_left α).add (hpi_sum.mul_left α⁻¹))
  rw [(hfsq.mul_left α).tsum_add (hpi_sum.mul_left α⁻¹)] at hbound1
  simp_rw [tsum_mul_left] at hbound1
  have hbound2 : α * ∑' g, f g ^ 2 + α⁻¹ * ∑' g, f (pi hm g) ^ 2 ≤
      α * ∑' g, f g ^ 2 + α⁻¹ * ((2 * (m : ℝ) - 1) * ∑' g, f g ^ 2) :=
    add_le_add_right (mul_le_mul_of_nonneg_left hpi_le (inv_nonneg.mpr hα.le)) _
  have hcoeff : α * ∑' g, f g ^ 2 + α⁻¹ * ((2 * (m : ℝ) - 1) * ∑' g, f g ^ 2) =
      2 * α * ∑' g, f g ^ 2 := by
    rw [← hα_sq]
    field_simp [hα.ne']
    ring
  exact hbound1.trans (hbound2.trans_eq hcoeff)

end KestenBound

open scoped ComplexConjugate

open scoped InnerProductSpace

noncomputable def compressionDensity {m k : ℕ}
    (ξ : Fin k → lp (fun _ : FreeGroup (Fin m) => ℂ) 2) (g : FreeGroup (Fin m)) : ℝ :=
  Real.sqrt (∑ i : Fin k, ‖ξ i g‖ ^ 2)

lemma compressionDensity_nonneg {m k : ℕ}
    (ξ : Fin k → lp (fun _ : FreeGroup (Fin m) => ℂ) 2) (g : FreeGroup (Fin m)) :
    0 ≤ compressionDensity ξ g := Real.sqrt_nonneg _

lemma compressionDensity_sq {m k : ℕ}
    (ξ : Fin k → lp (fun _ : FreeGroup (Fin m) => ℂ) 2) (g : FreeGroup (Fin m)) :
    compressionDensity ξ g ^ 2 = ∑ i : Fin k, ‖ξ i g‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma compressionDensity_summable {m k : ℕ}
    (ξ : Fin k → lp (fun _ : FreeGroup (Fin m) => ℂ) 2) :
    Summable (fun g => compressionDensity ξ g ^ 2) := by
  simp_rw [compressionDensity_sq]
  refine summable_sum (s := Finset.univ) (fun i _ => ?_)
  simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (ξ i).2

lemma compressionDensity_total {m k : ℕ}
    (ξ : Fin k → lp (fun _ : FreeGroup (Fin m) => ℂ) 2) (hξ : Orthonormal ℂ ξ) :
    (∑' g, compressionDensity ξ g ^ 2) = k := by
  simp_rw [compressionDensity_sq]
  rw [Summable.tsum_finsetSum (fun i _ => ?_)]
  · have hnorm (i : Fin k) : (∑' g, ‖ξ i g‖ ^ 2) = ‖ξ i‖ ^ 2 := by
      simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (ξ i)).symm
    simp [hnorm, hξ.norm_eq_one]
  · simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (ξ i).2

set_option maxHeartbeats 800000 in
lemma compression_le {m k : ℕ}
    (ξ : Fin k → lp (fun _ : FreeGroup (Fin m) => ℂ) 2) (hξ : Orthonormal ℂ ξ)
    (a : FreeGroup (Fin m)) :
    (∑ i : Fin k, ∑ j : Fin k, ‖⟪ξ i, leftShift m a (ξ j)⟫_ℂ‖ ^ 2) ≤
      ∑' g, compressionDensity ξ g * compressionDensity ξ (a⁻¹ * g) := by
  classical
  let U (j : Fin k) := leftShift m a (ξ j)
  change (∑ i : Fin k, ∑ j : Fin k, ‖⟪ξ i, U j⟫_ℂ‖ ^ 2) ≤ _
  have hUeval (j : Fin k) (g : FreeGroup (Fin m)) : U j g = ξ j (a⁻¹ * g) := rfl
  have hU : Orthonormal ℂ U := by
    rw [orthonormal_iff_ite]
    intro i j
    calc
      ⟪U i, U j⟫_ℂ = ⟪ξ i, ξ j⟫_ℂ := by
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
        simp_rw [hUeval]
        exact (Equiv.mulLeft a⁻¹).tsum_eq (fun g => ⟪ξ i g, ξ j g⟫_ℂ)
      _ = _ := (orthonormal_iff_ite.mp hξ) i j
  let c (i j : Fin k) := ⟪ξ i, U j⟫_ℂ
  let η (j : Fin k) := ∑ i : Fin k, c i j • ξ i
  let w (g : FreeGroup (Fin m)) := ∑ i : Fin k, conj (ξ i g) • ξ i
  have hη (j : Fin k) (g : FreeGroup (Fin m)) : η j g = ⟪w g, U j⟫_ℂ := by
    simp only [η, w, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, sum_inner, inner_smul_left, starRingEnd_self_apply, c, mul_comm]
  have hw (g : FreeGroup (Fin m)) : ‖w g‖ ^ 2 = ∑ i : Fin k, ‖ξ i g‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ]
    dsimp only [w]
    rw [hξ.inner_sum]
    change (∑ i : Fin k, conj (conj (ξ i g)) * conj (ξ i g)).re = _
    simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      RCLike.norm_conj]
  have hrow (g : FreeGroup (Fin m)) :
      (∑ j : Fin k, ‖η j g‖ ^ 2) ≤ ∑ i : Fin k, ‖ξ i g‖ ^ 2 := by
    rw [← hw]
    calc
      (∑ j : Fin k, ‖η j g‖ ^ 2) = ∑ j : Fin k, ‖⟪U j, w g⟫_ℂ‖ ^ 2 := by
        exact Finset.sum_congr rfl fun j _ => by
          rw [hη, norm_inner_symm (𝕜 := ℂ) (w g) (U j)]
      _ ≤ ‖w g‖ ^ 2 := hU.sum_inner_products_le (w g)
  let B (g : FreeGroup (Fin m)) := ∑ j : Fin k, ⟪η j g, U j g⟫_ℂ
  have hpoint (g : FreeGroup (Fin m)) :
      ‖B g‖ ≤ compressionDensity ξ g * compressionDensity ξ (a⁻¹ * g) := by
    calc
      ‖B g‖ ≤ ∑ j : Fin k, ‖⟪η j g, U j g⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin k, ‖η j g‖ * ‖U j g‖ :=
        Finset.sum_le_sum fun j _ => norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ Real.sqrt (∑ j : Fin k, ‖η j g‖ ^ 2) *
            Real.sqrt (∑ j : Fin k, ‖U j g‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ compressionDensity ξ g * compressionDensity ξ (a⁻¹ * g) := by
        simp_rw [hUeval]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hrow g)) (Real.sqrt_nonneg _)
  have hsq := compressionDensity_summable ξ
  have hshift :
      Summable (fun g => compressionDensity ξ (a⁻¹ * g) ^ 2) :=
    ((Equiv.mulLeft a⁻¹).summable_iff).mpr hsq
  have hmaj :
      Summable (fun g => compressionDensity ξ g * compressionDensity ξ (a⁻¹ * g)) := by
    refine Summable.of_nonneg_of_le (fun g => mul_nonneg (compressionDensity_nonneg ξ g)
      (compressionDensity_nonneg ξ (a⁻¹ * g))) (fun g => ?_) ((hsq.add hshift).div_const 2)
    have h := sq_nonneg (compressionDensity ξ g - compressionDensity ξ (a⁻¹ * g))
    linarith
  have hnorm : Summable (fun g => ‖B g‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmaj
  have hsum : (∑' g, B g) = ∑ j : Fin k, ⟪η j, U j⟫_ℂ := by
    unfold B
    rw [Summable.tsum_finsetSum (fun j _ => lp.summable_inner (η j) (U j))]
    exact Finset.sum_congr rfl fun j _ => (lp.inner_eq_tsum (η j) (U j)).symm
  have hcoef (j : Fin k) : ⟪η j, U j⟫_ℂ = ∑ i : Fin k, (↑(‖c i j‖ ^ 2) : ℂ) := by
    simp only [η, sum_inner, inner_smul_left]
    exact Finset.sum_congr rfl fun i _ => by
      change conj (c i j) * c i j = _
      simpa only [Complex.ofReal_pow] using Complex.conj_mul' (c i j)
  rw [Finset.sum_comm]
  change (∑ j : Fin k, ∑ i : Fin k, ‖c i j‖ ^ 2) ≤ _
  calc
    (∑ j : Fin k, ∑ i : Fin k, ‖c i j‖ ^ 2) = ‖∑' g, B g‖ := by
      rw [hsum]
      simp_rw [hcoef]
      simp_rw [← Complex.ofReal_sum]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    _ ≤ ∑' g, ‖B g‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := hnorm.tsum_le_tsum hpoint hmaj

private abbrev FG (m : ℕ) := FreeGroup (Fin m)
private noncomputable abbrev V (m : ℕ) := lp (fun _ : FG m => ℂ) 2

private theorem leftShift_eval (m : ℕ) (a : FG m) (v : V m) (g : FG m) :
    leftShift m a v g = v (a⁻¹ * g) := rfl

private theorem rankOneQ {m : ℕ} {ε : ℝ} (v : V m)
    (hv : ⟪v, v⟫_ℂ = 1)
    (hl : ∀ l : Fin m, 1 - ε ^ 2 / 2 ≤ ‖⟪v, leftShift m (FreeGroup.of l) v⟫_ℂ‖ ^ 2)
    (hu : ∀ l : Fin m, ‖⟪v, leftShift m (FreeGroup.of l) v⟫_ℂ‖ ≤ ε) :
    QCond m ε := by
  refine ⟨1, by decide, fun _ => v, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [Subsingleton.elim i j, if_true, hv]
  · intro l
    simpa using And.intro (hl l) (hu l)

theorem qCond_two (m : ℕ) : QCond m 2 := by
  let v : V m := lp.single 2 1 1
  have hv : ⟪v, v⟫_ℂ = 1 := by
    simp [v]
  have hshift (l : Fin m) : ⟪v, leftShift m (FreeGroup.of l) v⟫_ℂ = 0 := by
    simp [v, lp.inner_single_left, leftShift_eval]
  refine rankOneQ v hv (fun l => ?_) (fun l => ?_)
  · rw [hshift]
    norm_num
  · rw [hshift]
    norm_num

private noncomputable def c : ℂ := ((Real.sqrt 3)⁻¹ : ℝ)

private theorem c_inner : ⟪c, c⟫_ℂ = 1 / 3 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have he : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
    rw [← mul_inv, h, one_div]
  rw [RCLike.inner_apply]
  change Complex.ofReal ((Real.sqrt 3)⁻¹) *
    (starRingEnd ℂ) (Complex.ofReal ((Real.sqrt 3)⁻¹)) = 1 / 3
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, he, Complex.ofReal_div]
  norm_num

private noncomputable def witnessV : V 2 :=
  lp.single 2 1 c + lp.single 2 (FreeGroup.of (0 : Fin 2)) c +
    lp.single 2 (FreeGroup.of (1 : Fin 2)) c

private theorem witnessV_eval (g : FG 2) :
    witnessV g =
      (if g = 1 then c else 0) +
      (if g = FreeGroup.of (0 : Fin 2) then c else 0) +
      (if g = FreeGroup.of (1 : Fin 2) then c else 0) := by
  simp [witnessV, Pi.single_apply]

private theorem witnessV_inner (v : V 2) :
    ⟪witnessV, v⟫_ℂ =
      ⟪c, v 1⟫_ℂ +
      ⟪c, v (FreeGroup.of (0 : Fin 2))⟫_ℂ +
      ⟪c, v (FreeGroup.of (1 : Fin 2))⟫_ℂ := by
  simp [witnessV, lp.inner_single_left]

private theorem witnessV_normalized : ⟪witnessV, witnessV⟫_ℂ = 1 := by
  rw [witnessV_inner]
  simp (disch := decide) only [witnessV_eval, if_pos, if_neg, add_zero, zero_add,
    c_inner]
  norm_num

private theorem witnessV_shift (l : Fin 2) :
    ⟪witnessV, leftShift 2 (FreeGroup.of l) witnessV⟫_ℂ = 1 / 3 := by
  fin_cases l <;>
    simp (disch := decide) only [witnessV_inner, leftShift_eval, witnessV_eval,
      if_pos, if_neg, add_zero, zero_add, inner_zero_right, c_inner]

theorem qCond_rankTwo_fourThirds : QCond 2 (4 / 3) := by
  refine rankOneQ witnessV witnessV_normalized (fun l => ?_) (fun l => ?_)
  · rw [witnessV_shift]
    norm_num [norm_div]
  · rw [witnessV_shift]
    norm_num [norm_div]

section Invariant

lemma positive_shift_sum_le {m : ℕ} (hm : 0 < m) (f : FreeGroup (Fin m) → ℝ)
    (hf : ∀ g, 0 ≤ f g) (hsq : Summable (fun g => f g ^ 2)) :
    (∑ l : Fin m, ∑' g, f g * f ((FreeGroup.of l)⁻¹ * g)) ≤
      Real.sqrt (2 * (m : ℝ) - 1) * ∑' g, f g ^ 2 := by
  let weight (p : FreeGroup (Fin m) × (Fin m × Bool)) :=
    f p.1 * f (gen m p.2 * p.1)
  let e := Equiv.prodComm (Fin m × Bool) (FreeGroup (Fin m))
  have hs : Summable (fun p : (Fin m × Bool) × FreeGroup (Fin m) =>
      f p.2 * f (gen m p.1 * p.2)) :=
    (Equiv.summable_iff e).mpr (summable_edge_prod hf hsq)
  have hflip (l : Fin m) : gen m (l, false) = (FreeGroup.of l)⁻¹ :=
    gen_symInv (l, true)
  have hsym (a : FreeGroup (Fin m)) :
      (∑' g, f g * f (a * g)) = ∑' g, f g * f (a⁻¹ * g) := by
    calc
      (∑' g, f g * f (a * g)) =
          ∑' g, f (a⁻¹ * g) * f (a * (a⁻¹ * g)) :=
        (Equiv.tsum_eq (Equiv.mulLeft a⁻¹) (fun g => f g * f (a * g))).symm
      _ = ∑' g, f g * f (a⁻¹ * g) := by
        apply tsum_congr
        intro g
        simp [mul_comm (f (a⁻¹ * g)), ← mul_assoc]
  have heq : (∑' p, weight p) =
      2 * (∑ l : Fin m, ∑' g, f g * f ((FreeGroup.of l)⁻¹ * g)) := by
    rw [← Equiv.tsum_eq e weight]
    change (∑' p : (Fin m × Bool) × FreeGroup (Fin m),
      f p.2 * f (gen m p.1 * p.2)) = _
    rw [hs.tsum_prod, tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool]
    change (∑' g, f g * f (gen m (l, true) * g)) +
      (∑' g, f g * f (gen m (l, false) * g)) =
      2 * (∑' g, f g * f ((FreeGroup.of l)⁻¹ * g))
    rw [gen_of, hflip, hsym, two_mul]
  have hk : (∑' p, weight p) ≤
      2 * Real.sqrt (2 * (m : ℝ) - 1) * ∑' g, f g ^ 2 :=
    kesten_sum_le hm f hf hsq
  rw [heq, mul_assoc] at hk
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp hk

lemma fol_lower_bound {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) ∧
    Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) ≤ folInvariant m := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt : Real.sqrt (2 * (m : ℝ) - 1) < (m : ℝ) := by
    apply (Real.sqrt_lt (by linarith) hmPos.le).2
    nlinarith [sq_nonneg ((m : ℝ) - 2)]
  have hratio : Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ) < 1 :=
    (div_lt_one hmPos).2 hsqrt
  have hne : {ε : ℝ | 0 < ε ∧ QCond m ε}.Nonempty :=
    ⟨2, by norm_num, qCond_two m⟩
  refine ⟨Real.sqrt_pos.mpr (by linarith), le_csInf hne ?_⟩
  rintro ε ⟨hε, k, hk, ξ, hξ, hq⟩
  let f := compressionDensity ξ
  have hKesten := positive_shift_sum_le (show 0 < m by omega) (compressionDensity ξ)
    (compressionDensity_nonneg ξ) (compressionDensity_summable ξ)
  rw [compressionDensity_total ξ hξ] at hKesten
  have htotal : (m : ℝ) * ((k : ℝ) * (1 - ε ^ 2 / 2)) ≤
      Real.sqrt (2 * (m : ℝ) - 1) * (k : ℝ) := by
    calc
      _ = ∑ _ : Fin m, (k : ℝ) * (1 - ε ^ 2 / 2) := by simp
      _ ≤ ∑ l : Fin m, ∑' g, f g * f ((FreeGroup.of l)⁻¹ * g) := by
        exact Finset.sum_le_sum fun l _ => (hq l).1.trans (compression_le ξ hξ (FreeGroup.of l))
      _ ≤ _ := hKesten
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcancel : (m : ℝ) * (1 - ε ^ 2 / 2) ≤ Real.sqrt (2 * (m : ℝ) - 1) := by
    apply (mul_le_mul_iff_left₀ hkPos).mp
    nlinarith only [htotal]
  have hdiv : 1 - ε ^ 2 / 2 ≤ Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ) :=
    (le_div_iff₀ hmPos).2 (by simpa only [mul_comm] using hcancel)
  exact (Real.sqrt_le_left hε.le).2 (by linarith)

end Invariant

end OMA.P_mo_126644

open OMA.P_mo_126644 OMA.S_mo_126644 in
theorem OMA.solution : type_of% @OMA.S_mo_126644.main := by
  constructor
  · intro m hm
    exact fol_lower_bound hm
  · have hupper : folInvariant 2 ≤ (4 / 3 : ℝ) := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        intro ε hε
        exact hε.1.le
      · exact ⟨by norm_num, qCond_rankTwo_fourThirds⟩
    have hlower := (fol_lower_bound (m := 162) (by norm_num)).2
    have hgap : (4 / 3 : ℝ) <
        Real.sqrt (2 * (1 - Real.sqrt (2 * (162 : ℝ) - 1) / 162)) := by
      have hrad : (2 : ℝ) * 162 - 1 = 323 := by norm_num
      have hroot : Real.sqrt (323 : ℝ) < 18 :=
        (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      apply Real.lt_sqrt_of_sq_lt
      rw [hrad]
      linarith
    exact hupper.trans_lt (hgap.trans_le hlower)

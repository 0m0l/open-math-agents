import OMAStatements.S_mo_44627
import Mathlib

-- Problem: mo-44627
-- Upstream: https://mathoverflow.net/questions/44627
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_44627
open OMA.S_mo_44627
variable {n m p q : ℕ}

lemma fs (f : Fin m → ℂ) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_succ]

lemma c0 (x : Fin n) (J : Fin q → Fin n) : consIdx x J 0 = x := rfl
lemma cs (x : Fin n) (J : Fin q → Fin n) (i : Fin q) :
    consIdx x J i.succ = J i := rfl

lemma wc (a : Fin n → ℂ) (w : (Fin (q+1) → Fin n) → ℂ)
    (x : Fin n) (J : Fin (q+1) → Fin n) :
    wedge01 a w (consIdx x J) = a x * w J - wedge01 a (fun K => w (consIdx x K)) J := by
  have z : (fun s => consIdx x J (skipIdx 0 s)) = J := by
    funext s
    simp [skipIdx, consIdx]
  have t (r : Fin (q+1)) :
      (fun s => consIdx x J (skipIdx r.succ s)) =
      consIdx x (fun s => J (skipIdx r s)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [skipIdx, c0]
    | succ i =>
      rw [cs]
      simp only [skipIdx, Fin.val_succ, Nat.succ_lt_succ_iff]
      split <;> rfl
  unfold wedge01
  rw [finSum, z, c0]
  simp only [Fin.val_zero, pow_zero, one_mul, sub_eq_add_neg, fs, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [t, cs, Fin.val_succ, pow_succ]
  ring

lemma wz (a : Fin n → ℂ) (w : (Fin 0 → Fin n) → ℂ)
    (x : Fin n) (J : Fin 0 → Fin n) :
    wedge01 a w (consIdx x J) = a x * w J := by
  simp [wedge01, finSum, c0, Subsingleton.elim (fun s : Fin 0 => consIdx x J (skipIdx 0 s)) J]

lemma decomp (J : Fin (q+1) → Fin n) :
    ∃ x K, J = consIdx x K := by
  refine ⟨J 0, fun i => J i.succ, ?_⟩
  funext i
  cases i using Fin.cases <;> rfl

lemma mkAlt {w : (Fin m → Fin n) → ℂ}
    (h : ∀ J a b, a ≠ b → w (fun i => J (swapFin a b i)) = -w J) :
    IsAlt n m w := by
  refine ⟨?_, h⟩
  intro J a b hab he
  have e : (fun i => J (swapFin a b i)) = J := by
    funext i
    unfold swapFin
    split_ifs <;> grind
  have hh := h J a b hab
  rw [e] at hh
  linear_combination hh / 2

lemma tailSwap (x : Fin n) (J : Fin m → Fin n) (a b : Fin m) :
    (fun i => consIdx x J (swapFin a.succ b.succ i)) =
    consIdx x (fun i => J (swapFin a b i)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [swapFin, Ne.symm (Fin.succ_ne_zero a), Ne.symm (Fin.succ_ne_zero b), c0]
  | succ i =>
    simp only [swapFin, Fin.succ_inj, cs]
    split_ifs <;> rfl

lemma tailAlt {w : (Fin (m+1) → Fin n) → ℂ} (h : IsAlt n (m+1) w) (x : Fin n) :
    IsAlt n m (fun J => w (consIdx x J)) := by
  apply mkAlt
  intro J a b hab
  rw [← tailSwap]
  exact h.2 _ _ _ (by simpa)

lemma buildAlt {w : (Fin (m+2) → Fin n) → ℂ}
    (ht : ∀ x, IsAlt n (m+1) (fun J => w (consIdx x J)))
    (hf : ∀ x y J, w (consIdx x (consIdx y J)) = -w (consIdx y (consIdx x J))) :
    IsAlt n (m+2) w := by
  have tail (J : Fin (m+2) → Fin n) (a b : Fin (m+1)) (h : a ≠ b) :
      w (fun i => J (swapFin a.succ b.succ i)) = -w J := by
    obtain ⟨x,K,rfl⟩ := decomp J
    rw [tailSwap]
    exact (ht x).2 K a b h
  have first (J : Fin (m+2) → Fin n) :
      w (fun i => J (swapFin 0 (Fin.succ 0) i)) = -w J := by
    obtain ⟨x,K,rfl⟩ := decomp J
    obtain ⟨y,L,rfl⟩ := decomp K
    rw [← hf y x L]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp only [swapFin, Ne.symm (Fin.succ_ne_zero _), if_true, if_false, cs, c0]
    | succ i =>
      cases i using Fin.cases <;> simp only [swapFin, Fin.succ_inj, Fin.succ_ne_zero, if_true, if_false, cs, c0]
  have front (J : Fin (m+2) → Fin n) (b : Fin (m+1)) :
      w (fun i => J (swapFin 0 b.succ i)) = -w J := by
    by_cases hb : b = 0
    · subst b
      exact first J
    have e : (fun i => J (swapFin 0 b.succ i)) =
        (fun i => J (swapFin (Fin.succ 0) b.succ
          (swapFin 0 (Fin.succ 0) (swapFin (Fin.succ 0) b.succ i)))) := by
      funext i
      have h : b.succ ≠ Fin.succ 0 := fun he => hb (Fin.succ_inj.mp he)
      have h1 := Fin.succ_ne_zero b
      have h2 := Fin.succ_ne_zero (0 : Fin (m+1))
      unfold swapFin
      grind
    let K := fun i => J (swapFin (Fin.succ 0) b.succ i)
    rw [e, tail (fun i => K (swapFin 0 (Fin.succ 0) i)) 0 b (Ne.symm hb), first K]
    simp only [K, neg_neg, tail J 0 b (Ne.symm hb)]
  apply mkAlt
  intro J a b hab
  cases a using Fin.cases <;> cases b using Fin.cases
  · contradiction
  · exact front _ _
  · rename_i a
    have e : swapFin a.succ 0 = swapFin 0 a.succ := by
      funext i
      unfold swapFin
      grind
    rw [e]
    exact front _ _
  · exact tail _ _ _ (by simpa using hab)

lemma flipTwo {w : (Fin (m+2) → Fin n) → ℂ} (h : IsAlt n (m+2) w)
    (x y : Fin n) (J : Fin m → Fin n) :
    w (consIdx x (consIdx y J)) = -w (consIdx y (consIdx x J)) := by
  rw [← h.2 _ 0 (Fin.succ 0) (Ne.symm (Fin.succ_ne_zero _))]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases <;>
      simp only [swapFin, Fin.succ_inj, Fin.succ_ne_zero,
        if_true, if_false, cs, c0]

lemma wa (a : Fin n → ℂ) {w : (Fin q → Fin n) → ℂ} (h : IsAlt n q w) :
    IsAlt n (q+1) (wedge01 a w) := by
  induction q with
  | zero =>
    apply mkAlt
    intro J i j hij
    exact (hij (by omega)).elim
  | succ q ih =>
    apply buildAlt
    · intro x
      apply mkAlt
      intro J i j hij
      rw [wc, wc, h.2 J i j hij, (ih (tailAlt h x)).2 J i j hij]
      ring
    · intro x y J
      rw [wc, wc a w y]
      cases q with
      | zero => rw [wz, wz]; ring
      | succ q =>
        rw [wc, wc]
        have e : (fun K => w (consIdx x (consIdx y K))) =
            fun K => -w (consIdx y (consIdx x K)) := funext (flipTwo h x y)
        rw [e]
        simp only [wedge01, fs, mul_neg, Finset.sum_neg_distrib]
        ring

lemma square (a : Fin n → ℂ) (w : (Fin q → Fin n) → ℂ)
    (J : Fin (q+2) → Fin n) : wedge01 a (wedge01 a w) J = 0 := by
  induction q with
  | zero =>
    obtain ⟨x,K,rfl⟩ := decomp J
    obtain ⟨y,L,rfl⟩ := decomp K
    rw [wc, wz, wz, wz]
    ring
  | succ q ih =>
    obtain ⟨x,K,rfl⟩ := decomp J
    rw [wc]
    have e (u v : (Fin (q+1) → Fin n) → ℂ) :
        wedge01 a (fun L => a x * u L - v L) K =
          a x * wedge01 a u K - wedge01 a v K := by
      simp only [wedge01, fs, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [wc, e, ih, sub_zero, sub_self]

lemma ca (v : Fin n → ℂ) {w : (Fin p → Fin n) → (Fin (q+1) → Fin n) → ℂ}
    (h : IsBidegreeAlt n p (q+1) w) : IsBidegreeAlt n p q (contractForm v w) := by
  constructor
  · intro J
    apply mkAlt
    intro I i j hij
    simp only [contractForm, contract01, fs, (h.1 _).2 I i j hij, mul_neg,
      Finset.sum_neg_distrib]
  · intro I
    apply mkAlt
    intro J i j hij
    simp only [contractForm, contract01, fs, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← mul_neg]
    exact congrArg (v x * ·) ((tailAlt (h.2 I) x).2 J i j hij)

lemma cart (a v : Fin n → ℂ) (w : (Fin (q+1) → Fin n) → ℂ)
    (J : Fin (q+1) → Fin n) :
    wedge01 a (contract01 v w) J + contract01 v (wedge01 a w) J =
      finSum (fun j => a j * v j) * w J := by
  have e : wedge01 a (contract01 v w) J =
      ∑ x, v x * wedge01 a (fun K => w (consIdx x K)) J := by
    simp only [wedge01, contract01, fs, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  simp only [contract01, fs, wc, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {Γ : Type} {z : Γ} {lam : Γ → Fin n → ℂ}

lemma van (h : IsNondegSpectrum Γ z n lam)
    {w : Γ → (Fin p → Fin n) → (Fin 0 → Fin n) → ℂ}
    (hw : dbar lam w = (fun _ _ _ => 0)) {k : Γ} (hk : k ≠ z)
    (I : Fin p → Fin n) (J : Fin 0 → Fin n) : w k I J = 0 := by
  obtain ⟨x,hx⟩ := h.2 k hk
  have e := congrFun (congrFun (congrFun hw k) I) (consIdx x J)
  change wedge01 (lam k) (w k I) (consIdx x J) = 0 at e
  rw [wz] at e
  exact (mul_eq_zero.mp e).resolve_left hx

lemma primitive (h : IsNondegSpectrum Γ z n lam)
    (w : Γ → (Fin p → Fin n) → (Fin (q+1) → Fin n) → ℂ)
    (hw : IsPeriodicForm Γ n p (q+1) w)
    (hc : dbar lam w = (fun _ _ _ => 0))
    (d : Γ → ℂ) (hd : d z = 0) :
    ∃ η : Γ → (Fin p → Fin n) → (Fin q → Fin n) → ℂ,
      IsPeriodicForm Γ n p q η ∧ dbar lam η = fun k I J => d k * w k I J := by
  have ex (k : Γ) : ∃ v : Fin n → ℂ, finSum (fun j => lam k j * v j) = d k := by
    by_cases hk : k = z
    · subst k
      exact ⟨fun _ => 0, by simp [fs, hd]⟩
    obtain ⟨x,hx⟩ := h.2 k hk
    refine ⟨fun j => if j = x then d k / lam k x else 0, ?_⟩
    simp [fs, mul_ite]
    field_simp
  choose v hv using ex
  refine ⟨fun k => contractForm (v k) (w k), fun k => ca _ (hw k), ?_⟩
  funext k I J
  have e := cart (lam k) (v k) (w k I) J
  have hz : wedge01 (lam k) (w k I) = fun _ => 0 :=
    congrFun (congrFun hc k) I
  rw [hv, hz] at e
  simpa [contract01, fs] using! e

end OMA.Aux_mo_44627

open OMA.S_mo_44627 OMA.Aux_mo_44627

theorem OMA.solution : type_of% @OMA.S_mo_44627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p q a w h
    refine ⟨⟨?_, fun I => wa a (h.2 I)⟩, ?_⟩
    · intro J
      apply mkAlt
      intro I i j hij
      simp only [wedgeForm, wedge01, fs, (h.1 _).2 I i j hij, mul_neg,
        Finset.sum_neg_distrib]
    · funext I J
      exact square a (w I) J
  · intro n p a v w I J
    simp only [contractForm, contract01, wedgeForm, wz, fs, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro n p q a v w h
    exact ⟨ca v h, fun I J => cart a v (w I) J⟩
  · intro Γ inst z n p lam h
    constructor
    · intro w _ hc
      funext k I J
      by_cases hk : k = z
      · subst k
        simp [avgForm, constForm]
      · simp [avgForm, constForm, hk, van h hc hk I J]
    · intro q w hw hc
      obtain ⟨η,hη,e⟩ := primitive h w hw hc (fun k => if k = z then 0 else 1) (by simp)
      refine ⟨η,hη,?_⟩
      rw [e]
      funext k I J
      by_cases hk : k = z <;> simp [subForm, avgForm, constForm, hk]
  · intro Γ inst z n p lam phase h hp
    constructor
    · intro w _ hc
      funext k I J
      by_cases hk : k = z
      · simp [subForm, translateForm, hk, hp]
      · simp [subForm, translateForm, van h hc hk I J]
    · intro q w hw hc
      obtain ⟨η,hη,e⟩ := primitive h w hw hc (fun k => phase k - 1) (by simp [hp])
      refine ⟨η,hη,?_⟩
      rw [e]
      funext k I J
      simp [subForm, translateForm, sub_mul]
  · intro Γ inst z n p q lam h
    constructor
    · intro c₁ c₂ η he
      funext I J
      have e := congrFun (congrFun (congrFun he z) I) J
      simpa [dbar, wedgeForm, wedge01, fs, h.1, subForm, constForm, eq_comm,
        sub_eq_zero] using e
    · constructor
      · funext j
        simp [stdSpectrum]
      · rintro ⟨a,b⟩ hk
        by_contra! hz
        apply hk
        apply Prod.ext
        · funext j
          simpa [stdSpectrum] using congrArg Complex.im (hz j)
        · funext j
          simpa [stdSpectrum] using congrArg Complex.re (hz j)

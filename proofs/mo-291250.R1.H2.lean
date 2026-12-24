import OMAReductions.R_mo_291250_R1
import Mathlib

-- Step mo-291250.R1.H2: hypothesis H2 of reduction mo-291250.R1
-- (smooth implies Nash diffeomorphic for open semialgebraic sets in dimension at most one)

/-!
Dimension 0 is trivial (the space is a point). In dimension 1 every open semialgebraic set
has finitely many connected components, each an open interval; a homeomorphism carries each
component onto an open interval, and any two nonempty open intervals are Nash diffeomorphic
through explicit rational/square-root maps onto the real line. Gluing over the finitely many
components gives the Nash diffeomorphism.
-/

namespace OMA.P_mo_291250
open OMA.S_mo_291250 Set

lemma sa_pull {ι κ : Type} (σ : κ → ι) {S : Set (κ → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic {z : ι → ℝ | (fun k => z (σ k)) ∈ S} := by
  induction hS with
  | zero p =>
    convert IsSemialgebraic.zero (MvPolynomial.rename σ p) using 1
    ext z; simp [MvPolynomial.eval_rename]; rfl
  | positive p =>
    convert IsSemialgebraic.positive (MvPolynomial.rename σ p) using 1
    ext z; simp [MvPolynomial.eval_rename]; rfl
  | compl _ ih => exact IsSemialgebraic.compl ih
  | inter _ _ ih1 ih2 => exact IsSemialgebraic.inter ih1 ih2
  | union _ _ ih1 ih2 => exact IsSemialgebraic.union ih1 ih2

lemma sa_empty {ι : Type} : IsSemialgebraic (∅ : Set (ι → ℝ)) := by
  convert IsSemialgebraic.positive (0 : MvPolynomial ι ℝ) using 1
  ext z; simp

lemma sa_univ {ι : Type} : IsSemialgebraic (univ : Set (ι → ℝ)) := by
  convert IsSemialgebraic.zero (0 : MvPolynomial ι ℝ) using 1
  ext z; simp

abbrev V := Fin 1 ⊕ Fin 1

def SA2 (S : Set (ℝ × ℝ)) : Prop :=
  IsSemialgebraic {z : V → ℝ | (z (Sum.inl 0), z (Sum.inr 0)) ∈ S}

def SA1 (I : Set ℝ) : Prop := IsSemialgebraic {z : Fin 1 → ℝ | z 0 ∈ I}

lemma SA2.union {S T : Set (ℝ × ℝ)} (h1 : SA2 S) (h2 : SA2 T) : SA2 (S ∪ T) :=
  IsSemialgebraic.union h1 h2

lemma SA2.inter {S T : Set (ℝ × ℝ)} (h1 : SA2 S) (h2 : SA2 T) : SA2 (S ∩ T) :=
  IsSemialgebraic.inter h1 h2

lemma SA2.empty : SA2 ∅ := by
  unfold SA2; simp only [mem_empty_iff_false, ofPred_false]; exact sa_empty

lemma SA2.swap {S : Set (ℝ × ℝ)} (h : SA2 S) : SA2 (Prod.swap ⁻¹' S) :=
  sa_pull (ι := V) (κ := V) Sum.swap h

lemma SA2.fst {I : Set ℝ} (h : SA1 I) : SA2 {p | p.1 ∈ I} :=
  sa_pull (S := {z : Fin 1 → ℝ | z 0 ∈ I}) (fun _ : Fin 1 => (Sum.inl 0 : V)) h

lemma SA2.snd {I : Set ℝ} (h : SA1 I) : SA2 {p | p.2 ∈ I} :=
  sa_pull (S := {z : Fin 1 → ℝ | z 0 ∈ I}) (fun _ : Fin 1 => (Sum.inr 0 : V)) h

lemma SA2.biUnion {α : Type} (s : Finset α) (S : α → Set (ℝ × ℝ)) (h : ∀ a ∈ s, SA2 (S a)) :
    SA2 (⋃ a ∈ s, S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SA2.empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (by simp)).union (ih fun b hb => h b (by simp [hb]))

lemma aeval_X_eval {ι : Type} (i : ι) (P : Polynomial ℝ) (z : ι → ℝ) :
    MvPolynomial.eval z (Polynomial.aeval (MvPolynomial.X i) P) = P.eval (z i) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a h => simp

lemma SA2.rel (P Q R S : Polynomial ℝ) :
    SA2 {p | P.eval p.1 * Q.eval p.2 = R.eval p.2 * S.eval p.1} := by
  unfold SA2
  convert IsSemialgebraic.zero
    (Polynomial.aeval (MvPolynomial.X (Sum.inl 0 : V)) P *
       Polynomial.aeval (MvPolynomial.X (Sum.inr 0 : V)) Q -
     Polynomial.aeval (MvPolynomial.X (Sum.inr 0 : V)) R *
       Polynomial.aeval (MvPolynomial.X (Sum.inl 0 : V)) S) using 1
  ext z; simp [aeval_X_eval, sub_eq_zero]

lemma SA1.univ : SA1 univ := by
  unfold SA1; simp only [mem_univ, ofPred_true]; exact sa_univ

lemma SA1.Ioi (a : ℝ) : SA1 (Ioi a) := by
  unfold SA1
  convert IsSemialgebraic.positive (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 1) ℝ)
    using 1
  ext z; simp

lemma SA1.Iio (b : ℝ) : SA1 (Iio b) := by
  unfold SA1
  convert IsSemialgebraic.positive (MvPolynomial.C b - MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)
    using 1
  ext z; simp

lemma SA1.Ioo (a b : ℝ) : SA1 (Ioo a b) := by
  have := IsSemialgebraic.inter (SA1.Ioi a) (SA1.Iio b)
  unfold SA1 at *
  convert this using 1
  ext z; simp

noncomputable def sg (s : ℝ) : ℝ := (s + Real.sqrt (s ^ 2 + 4)) / 2

lemma sg_pos (s : ℝ) : 0 < sg s := by
  unfold sg
  have h := Real.sq_sqrt (show (0:ℝ) ≤ s ^ 2 + 4 by positivity)
  have h0 := Real.sqrt_nonneg (s ^ 2 + 4)
  nlinarith

lemma sg_eq (s : ℝ) : sg s - 1 / sg s = s := by
  have hp := sg_pos s
  unfold sg at *
  have h := Real.sq_sqrt (show (0:ℝ) ≤ s ^ 2 + 4 by positivity)
  have hsr : 0 < s + Real.sqrt (s ^ 2 + 4) := by linarith
  have h1 : 1 / ((s + Real.sqrt (s ^ 2 + 4)) / 2) = (Real.sqrt (s ^ 2 + 4) - s) / 2 := by
    rw [one_div_div, div_eq_div_iff hsr.ne' two_ne_zero]; nlinarith
  rw [h1]; ring

lemma sg_inv {u : ℝ} (hu : 0 < u) : sg (u - 1 / u) = u := by
  unfold sg
  have : (u - 1 / u) ^ 2 + 4 = (u + 1 / u) ^ 2 := by field_simp; ring
  rw [this, Real.sqrt_sq (by positivity)]
  ring

lemma sg_analytic (s : ℝ) : AnalyticAt ℝ sg s := by
  have heq : sg = fun s => (s + Real.exp (Real.log (s ^ 2 + 4) * (1 / 2))) / 2 := by
    funext s
    unfold sg
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
  rw [heq]
  have h1 : AnalyticAt ℝ (fun s : ℝ => Real.log (s ^ 2 + 4)) s :=
    (analyticAt_log (by positivity)).comp (f := fun s : ℝ => s ^ 2 + 4) (by fun_prop)
  have h2 := (h1.mul (analyticAt_const (v := (1/2 : ℝ)))).rexp'
  exact (analyticAt_id.add h2).div_const



def Good (I : Set ℝ) : Prop :=
  ∃ (φ ψ : ℝ → ℝ) (P Q : Polynomial ℝ), (∀ s, ψ s ∈ I) ∧ (∀ x ∈ I, ψ (φ x) = x) ∧
    (∀ s, φ (ψ s) = s) ∧ (∀ x ∈ I, AnalyticAt ℝ φ x) ∧ (∀ s, AnalyticAt ℝ ψ s) ∧
    (∀ x ∈ I, 0 < Q.eval x ∧ φ x = P.eval x / Q.eval x) ∧ SA1 I

lemma good_univ : Good univ :=
  ⟨id, id, Polynomial.X, 1, fun _ => mem_univ _, fun _ _ => rfl, fun _ => rfl,
    fun _ _ => analyticAt_id, fun _ => analyticAt_id, fun x _ => by simp, SA1.univ⟩

lemma good_Ioi (a : ℝ) : Good (Ioi a) := by
  refine ⟨fun x => (x - a) - 1 / (x - a), fun s => a + sg s,
    (Polynomial.X - Polynomial.C a) ^ 2 - 1, Polynomial.X - Polynomial.C a,
    fun s => ?_, fun x hx => ?_, fun s => ?_, fun x hx => ?_, fun s => ?_, fun x hx => ?_,
    SA1.Ioi a⟩
  · have := sg_pos s; simp only [mem_Ioi]; linarith
  · have hx' : 0 < x - a := by simp only [mem_Ioi] at hx; linarith
    simp only; rw [sg_inv hx']; ring
  · simp only [add_sub_cancel_left]; exact sg_eq s
  · have hx' : x - a ≠ 0 := by simp only [mem_Ioi] at hx; linarith
    fun_prop (disch := exact hx')
  · exact analyticAt_const.add (sg_analytic s)
  · have hx' : 0 < x - a := by simp only [mem_Ioi] at hx; linarith
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    refine ⟨hx', ?_⟩
    field_simp

lemma good_Iio (b : ℝ) : Good (Iio b) := by
  refine ⟨fun x => 1 / (b - x) - (b - x), fun s => b - sg (-s),
    1 - (Polynomial.C b - Polynomial.X) ^ 2, Polynomial.C b - Polynomial.X,
    fun s => ?_, fun x hx => ?_, fun s => ?_, fun x hx => ?_, fun s => ?_, fun x hx => ?_,
    SA1.Iio b⟩
  · have := sg_pos (-s); simp only [mem_Iio]; linarith
  · have hx' : 0 < b - x := by simp only [mem_Iio] at hx; linarith
    simp only; rw [neg_sub, sg_inv hx']; ring
  · simp only [sub_sub_cancel]
    have := sg_eq (-s); linarith
  · have hx' : b - x ≠ 0 := by simp only [mem_Iio] at hx; linarith
    fun_prop (disch := exact hx')
  · exact analyticAt_const.sub ((sg_analytic (-s)).comp (f := fun s : ℝ => -s) (by fun_prop))
  · have hx' : 0 < b - x := by simp only [mem_Iio] at hx; linarith
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    refine ⟨hx', ?_⟩
    field_simp

lemma good_Ioo {a b : ℝ} (hab : a < b) : Good (Ioo a b) := by
  refine ⟨fun x => (x - a) / (b - x) - (b - x) / (x - a), fun s => (a + b * sg s) / (1 + sg s),
    (Polynomial.X - Polynomial.C a) ^ 2 - (Polynomial.C b - Polynomial.X) ^ 2,
    (Polynomial.X - Polynomial.C a) * (Polynomial.C b - Polynomial.X),
    fun s => ?_, fun x hx => ?_, fun s => ?_, fun x hx => ?_, fun s => ?_, fun x hx => ?_,
    SA1.Ioo a b⟩
  · have := sg_pos s
    have h1 : 0 < 1 + sg s := by linarith
    simp only [mem_Ioo]
    constructor
    · rw [lt_div_iff₀ h1]; nlinarith
    · rw [div_lt_iff₀ h1]; nlinarith
  · simp only [mem_Ioo] at hx
    have h1 : 0 < x - a := by linarith
    have h2 : 0 < b - x := by linarith
    have hu : 0 < (x - a) / (b - x) := div_pos h1 h2
    have : (b - x) / (x - a) = 1 / ((x - a) / (b - x)) := (one_div_div _ _).symm
    simp only
    rw [this, sg_inv hu]
    field_simp
    ring
  · have hp := sg_pos s
    have h1 : 0 < 1 + sg s := by linarith
    have hba : 0 < b - a := by linarith
    have e1 : (a + b * sg s) / (1 + sg s) - a = (b - a) * sg s / (1 + sg s) := by
      field_simp; ring
    have e2 : b - (a + b * sg s) / (1 + sg s) = (b - a) / (1 + sg s) := by
      field_simp; ring
    simp only
    rw [e1, e2]
    have e3 : (b - a) * sg s / (1 + sg s) / ((b - a) / (1 + sg s)) = sg s := by
      field_simp
    have e4 : (b - a) / (1 + sg s) / ((b - a) * sg s / (1 + sg s)) = 1 / sg s := by
      field_simp
    rw [e3, e4]; exact sg_eq s
  · simp only [mem_Ioo] at hx
    have h1 : x - a ≠ 0 := by linarith
    have h2 : b - x ≠ 0 := by linarith
    fun_prop (disch := assumption)
  · have hp := sg_pos s
    have h1 : 1 + sg s ≠ 0 := by linarith
    exact (analyticAt_const.add (analyticAt_const.mul (sg_analytic s))).div
      (analyticAt_const.add (sg_analytic s)) h1
  · simp only [mem_Ioo] at hx
    have h1 : 0 < x - a := by linarith
    have h2 : 0 < b - x := by linarith
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul]
    refine ⟨mul_pos h1 h2, ?_⟩
    field_simp

lemma good_of {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I) (hne : I.Nonempty) :
    Good I := by
  have hlow : ∀ a ∈ I, ∃ y ∈ I, y < a := by
    intro a ha
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho a ha
    refine ⟨a - ε / 2, hb ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, show a - ε / 2 - a = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  have hhigh : ∀ a ∈ I, ∃ y ∈ I, a < y := by
    intro a ha
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho a ha
    refine ⟨a + ε / 2, hb ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, show a + ε / 2 - a = ε / 2 by ring,
      abs_of_pos (by linarith)]
    linarith
  have hm := hc.mem_intervals
  generalize sInf I = a at hm
  generalize sSup I = b at hm
  obtain ⟨x, hx⟩ := hne
  simp only [mem_insert_iff, mem_singleton_iff] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h <;> subst h
  · obtain ⟨y, hy, hlt⟩ := hlow a ⟨le_rfl, hx.1.trans hx.2⟩; linarith [hy.1]
  · obtain ⟨y, hy, hlt⟩ := hlow a ⟨le_rfl, lt_of_le_of_lt hx.1 hx.2⟩; linarith [hy.1]
  · obtain ⟨y, hy, hlt⟩ := hhigh b ⟨lt_of_lt_of_le hx.1 hx.2, le_rfl⟩; linarith [hy.2]
  · exact good_Ioo (hx.1.trans hx.2)
  · obtain ⟨y, hy, hlt⟩ := hlow a (le_refl a); exact absurd hy (not_le.mpr hlt)
  · exact good_Ioi a
  · obtain ⟨y, hy, hlt⟩ := hhigh b (le_refl b); exact absurd hy (not_le.mpr hlt)
  · exact good_Iio b
  · exact good_univ
  · exact absurd hx (notMem_empty x)

lemma graph_swap {h k : ℝ → ℝ} {I J : Set ℝ} (hh : MapsTo h I J) (hk : MapsTo k J I)
    (hinv : InvOn k h I J) :
    {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = k p.1} = Prod.swap ⁻¹' {p | p.1 ∈ I ∧ p.2 = h p.1} := by
  ext ⟨y, x⟩
  simp only [mem_setOf_eq, mem_preimage, Prod.swap_prod_mk]
  constructor
  · rintro ⟨hy, rfl⟩; exact ⟨hk hy, (hinv.2 hy).symm⟩
  · rintro ⟨hx, rfl⟩; exact ⟨hh hx, (hinv.1 hx).symm⟩

lemma pair {I J : Set ℝ} (hI : Good I) (hJ : Good J) :
    ∃ h k : ℝ → ℝ, MapsTo h I J ∧ MapsTo k J I ∧ InvOn k h I J ∧
      (∀ x ∈ I, AnalyticAt ℝ h x) ∧ (∀ y ∈ J, AnalyticAt ℝ k y) ∧
      SA2 {p | p.1 ∈ I ∧ p.2 = h p.1} ∧ SA2 {p | p.1 ∈ J ∧ p.2 = k p.1} := by
  obtain ⟨φ, ψ, P, Q, hψI, hψφ, hφψ, hφa, hψa, hPQ, hsa⟩ := hI
  obtain ⟨φ', ψ', P', Q', hψI', hψφ', hφψ', hφa', hψa', hPQ', hsa'⟩ := hJ
  have hmh : MapsTo (ψ' ∘ φ) I J := fun x _ => hψI' _
  have hmk : MapsTo (ψ ∘ φ') J I := fun y _ => hψI _
  have hinv : InvOn (ψ ∘ φ') (ψ' ∘ φ) I J :=
    ⟨fun x hx => by simp only [Function.comp, hφψ']; exact hψφ x hx,
     fun y hy => by simp only [Function.comp, hφψ]; exact hψφ' y hy⟩
  have hgr : SA2 {p | p.1 ∈ I ∧ p.2 = (ψ' ∘ φ) p.1} := by
    have hset : {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 = (ψ' ∘ φ) p.1} =
        ({p | p.1 ∈ I} ∩ {p | p.2 ∈ J}) ∩
          {p | P.eval p.1 * Q'.eval p.2 = P'.eval p.2 * Q.eval p.1} := by
      ext ⟨x, y⟩
      simp only [mem_setOf_eq, mem_inter_iff, Function.comp]
      constructor
      · rintro ⟨hx, rfl⟩
        refine ⟨⟨hx, hψI' _⟩, ?_⟩
        have e1 := (hPQ x hx).2
        have e2 := (hPQ' _ (hψI' (φ x))).2
        rw [hφψ'] at e2
        have q1 := (hPQ x hx).1
        have q2 := (hPQ' _ (hψI' (φ x))).1
        generalize ψ' (φ x) = y at e2 q2 ⊢
        rw [e1, div_eq_div_iff q1.ne' q2.ne'] at e2
        linarith
      · rintro ⟨⟨hx, hy⟩, he⟩
        refine ⟨hx, ?_⟩
        have : φ x = φ' y := by
          rw [(hPQ x hx).2, (hPQ' y hy).2, div_eq_div_iff (hPQ x hx).1.ne' (hPQ' y hy).1.ne']
          linarith
        rw [this, hψφ' y hy]
    rw [hset]
    exact ((SA2.fst hsa).inter (SA2.snd hsa')).inter (SA2.rel _ _ _ _)
  refine ⟨ψ' ∘ φ, ψ ∘ φ', hmh, hmk, hinv, fun x hx => (hψa' (φ x)).comp (hφa x hx),
    fun y hy => (hψa (φ' y)).comp (hφa' y hy), hgr, ?_⟩
  rw [graph_swap hmh hmk hinv]
  exact hgr.swap


def Sig (F : Finset ℝ) (x y : ℝ) : Prop := ∀ r ∈ F, (x < r ↔ y < r) ∧ (x = r ↔ y = r)

def PC (S : Set ℝ) : Prop := ∃ F : Finset ℝ, ∀ x y, Sig F x y → (x ∈ S ↔ y ∈ S)

lemma Sig.symm {F : Finset ℝ} {x y : ℝ} (h : Sig F x y) : Sig F y x :=
  fun r hr => ⟨(h r hr).1.symm, (h r hr).2.symm⟩

lemma Sig.trans {F : Finset ℝ} {x y z : ℝ} (h : Sig F x y) (h' : Sig F y z) : Sig F x z :=
  fun r hr => ⟨(h r hr).1.trans (h' r hr).1, (h r hr).2.trans (h' r hr).2⟩

lemma Sig.mono {F G : Finset ℝ} {x y : ℝ} (hFG : F ⊆ G) (h : Sig G x y) : Sig F x y :=
  fun r hr => h r (hFG hr)

lemma Sig.between {F : Finset ℝ} {x y z : ℝ} (h : Sig F x y) (hxz : x ≤ z) (hzy : z ≤ y) :
    Sig F x z := by
  intro r hr
  obtain ⟨h1, h2⟩ := h r hr
  refine ⟨⟨fun hxr => lt_of_le_of_lt hzy (h1.mp hxr), fun hzr => ?_⟩,
    ⟨fun hxr => ?_, fun hzr => ?_⟩⟩
  · by_contra hxr
    have hxr := not_lt.mp hxr
    linarith
  · have := h2.mp hxr; linarith
  · rcases lt_or_eq_of_le (show x ≤ r by linarith) with hlt | heq
    · have := h1.mp hlt; linarith
    · exact heq

lemma Sig.uIcc {F : Finset ℝ} {x y z : ℝ} (h : Sig F x y) (hz : z ∈ uIcc x y) : Sig F x z := by
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at hz; exact h.between hz.1 hz.2
  · rw [uIcc_of_ge hyx] at hz; exact h.trans (h.symm.between hz.1 hz.2)

noncomputable def polyOf (p : MvPolynomial (Fin 1) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun _ => Polynomial.X) p

lemma polyOf_eval (p : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    (polyOf p).eval t = MvPolynomial.eval (fun _ => t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyOf]
  | add p q hp hq => simp only [polyOf, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [polyOf, map_mul, Polynomial.eval_mul] at *; rw [hp]; simp

lemma pc_zero (q : Polynomial ℝ) : PC {t | q.eval t = 0} := by
  classical
  by_cases hq : q = 0
  · exact ⟨∅, fun x y _ => by simp [hq]⟩
  refine ⟨q.roots.toFinset, fun x y hs => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hx : x ∈ q.roots.toFinset := by simp [hq]; exact h
    have := (hs x hx).2.mp rfl
    show q.eval y = 0; rw [this]; exact h
  · have hy : y ∈ q.roots.toFinset := by simp [hq]; exact h
    have := (hs y hy).2.mpr rfl
    show q.eval x = 0; rw [this]; exact h

lemma pc_pos (q : Polynomial ℝ) : PC {t | 0 < q.eval t} := by
  classical
  by_cases hq : q = 0
  · exact ⟨∅, fun x y _ => by simp [hq]⟩
  have claim : ∀ x y, Sig q.roots.toFinset x y → 0 < q.eval x → 0 < q.eval y := by
    intro x y hs hx
    by_contra hy
    have hy := not_lt.mp hy
    have h0 : (0:ℝ) ∈ uIcc (q.eval x) (q.eval y) := by
      rw [mem_uIcc]; right; exact ⟨hy, hx.le⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (q.continuous.continuousOn) h0
    have hzF : z ∈ q.roots.toFinset := by simp [hq]; exact hz0
    have := ((hs.uIcc hz) z hzF).2.mpr rfl
    rw [this] at hx; linarith
  exact ⟨q.roots.toFinset, fun x y hs => ⟨claim x y hs, claim y x hs.symm⟩⟩

lemma pc_of_sa {S : Set (Fin 1 → ℝ)} (h : IsSemialgebraic S) :
    PC {t : ℝ | (fun _ => t) ∈ S} := by
  classical
  induction h with
  | zero p => simpa [polyOf_eval] using pc_zero (polyOf p)
  | positive p => simpa [polyOf_eval] using pc_pos (polyOf p)
  | compl _ ih =>
    obtain ⟨F, hF⟩ := ih
    exact ⟨F, fun x y h => not_congr (hF x y h)⟩
  | inter _ _ ih1 ih2 =>
    obtain ⟨F1, hF1⟩ := ih1
    obtain ⟨F2, hF2⟩ := ih2
    exact ⟨F1 ∪ F2, fun x y h => and_congr (hF1 x y (h.mono Finset.subset_union_left))
      (hF2 x y (h.mono Finset.subset_union_right))⟩
  | union _ _ ih1 ih2 =>
    obtain ⟨F1, hF1⟩ := ih1
    obtain ⟨F2, hF2⟩ := ih2
    exact ⟨F1 ∪ F2, fun x y h => or_congr (hF1 x y (h.mono Finset.subset_union_left))
      (hF2 x y (h.mono Finset.subset_union_right))⟩

lemma reps (M : Set ℝ) (F : Finset ℝ) (hF : ∀ x y, Sig F x y → (x ∈ M ↔ y ∈ M)) :
    ∃ T : Finset ℝ, ∀ x ∈ M, ∃ t ∈ T, t ∈ M ∧
      connectedComponentIn M x = connectedComponentIn M t := by
  classical
  let T : Finset ℝ := F ∪ F.image (· + 1) ∪ F.image (· - 1) ∪
    (F ×ˢ F).image (fun p => (p.1 + p.2) / 2) ∪ {0}
  refine ⟨T, fun x hx => ?_⟩
  have key : ∀ t, Sig F x t → t ∈ T → ∃ t ∈ T, t ∈ M ∧
      connectedComponentIn M x = connectedComponentIn M t := by
    intro t hs ht
    have hseg : uIcc x t ⊆ M := fun z hz => (hF x z (hs.uIcc hz)).mp hx
    have htC : t ∈ connectedComponentIn M x :=
      isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hseg right_mem_uIcc
    exact ⟨t, ht, connectedComponentIn_subset _ _ htC, connectedComponentIn_eq htC⟩
  by_cases hxF : x ∈ F
  · exact key x (fun r _ => ⟨Iff.rfl, Iff.rfl⟩) (by simp [T, hxF])
  have hF' : ∀ r ∈ F, r < x ∨ x < r := fun r hr =>
    lt_or_gt_of_ne (fun h => hxF (h ▸ hr))
  have crit : ∀ t, (∀ r ∈ F, (r < x → r < t) ∧ (x < r → t < r)) → Sig F x t := by
    intro t ht r hr
    rcases hF' r hr with h | h
    · have := (ht r hr).1 h
      exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩,
        ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
    · have := (ht r hr).2 h
      exact ⟨⟨fun _ => this, fun _ => h⟩, ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
  set L := F.filter (· < x) with hLdef
  set U := F.filter (x < ·) with hUdef
  rcases L.eq_empty_or_nonempty with hL | hL <;> rcases U.eq_empty_or_nonempty with hU | hU
  · rw [Finset.filter_eq_empty_iff] at hL hU
    exact key 0 (crit 0 fun r hr => ⟨fun h => absurd h (hL hr), fun h => absurd h (hU hr)⟩)
      (by simp [T])
  · rw [Finset.filter_eq_empty_iff] at hL
    have hs0 := Finset.min'_mem U hU
    have hs0F : U.min' hU ∈ F := (Finset.mem_filter.mp hs0).1
    have hs0x : x < U.min' hU := (Finset.mem_filter.mp hs0).2
    refine key (U.min' hU - 1) (crit _ fun r hr => ⟨fun h => absurd h (hL hr), fun h => ?_⟩) ?_
    · have := Finset.min'_le U r (Finset.mem_filter.mpr ⟨hr, h⟩); linarith
    · simp only [T, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨_, hs0F, rfl⟩))
  · rw [Finset.filter_eq_empty_iff] at hU
    have hr0 := Finset.max'_mem L hL
    have hr0F : L.max' hL ∈ F := (Finset.mem_filter.mp hr0).1
    refine key (L.max' hL + 1) (crit _ fun r hr => ⟨fun h => ?_, fun h => absurd h (hU hr)⟩) ?_
    · have := Finset.le_max' L r (Finset.mem_filter.mpr ⟨hr, h⟩); linarith
    · simp only [T, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hr0F, rfl⟩)))
  · have hr0 := Finset.max'_mem L hL
    have hr0F : L.max' hL ∈ F := (Finset.mem_filter.mp hr0).1
    have hr0x : L.max' hL < x := (Finset.mem_filter.mp hr0).2
    have hs0 := Finset.min'_mem U hU
    have hs0F : U.min' hU ∈ F := (Finset.mem_filter.mp hs0).1
    have hs0x : x < U.min' hU := (Finset.mem_filter.mp hs0).2
    refine key ((L.max' hL + U.min' hU) / 2) (crit _ fun r hr => ⟨fun h => ?_, fun h => ?_⟩) ?_
    · have := Finset.le_max' L r (Finset.mem_filter.mpr ⟨hr, h⟩); linarith
    · have := Finset.min'_le U r (Finset.mem_filter.mpr ⟨hr, h⟩); linarith
    · simp only [T, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨(L.max' hL, U.min' hU), Finset.mem_product.mpr ⟨hr0F, hs0F⟩, rfl⟩)


theorem oneD (M N : Set ℝ) (hM : IsOpen M) (hN : IsOpen N) (hPC : PC M) (f g : ℝ → ℝ)
    (hf : ContinuousOn f M) (hg : ContinuousOn g N) (hfm : MapsTo f M N) (hgm : MapsTo g N M)
    (hinv : InvOn g f M N) :
    ∃ F G : ℝ → ℝ, MapsTo F M N ∧ MapsTo G N M ∧ InvOn G F M N ∧
      (∀ x ∈ M, AnalyticAt ℝ F x) ∧ (∀ y ∈ N, AnalyticAt ℝ G y) ∧
      SA2 {p | p.1 ∈ M ∧ p.2 = F p.1} ∧ SA2 {p | p.1 ∈ N ∧ p.2 = G p.1} := by
  classical
  obtain ⟨F0, hF0⟩ := hPC
  obtain ⟨T, hT⟩ := reps M F0 hF0
  have hCsub : ∀ x, connectedComponentIn M x ⊆ M := fun x => connectedComponentIn_subset _ _
  have hCo : ∀ x, IsOpen (connectedComponentIn M x) := fun x => hM.connectedComponentIn
  have hCc : ∀ x, IsPreconnected (connectedComponentIn M x) :=
    fun x => isPreconnected_connectedComponentIn
  have hCeq : ∀ x y, y ∈ connectedComponentIn M x →
      connectedComponentIn M y = connectedComponentIn M x :=
    fun x y h => (connectedComponentIn_eq h).symm
  have hgimg : ∀ x, ∀ y ∈ f '' connectedComponentIn M x, g y ∈ connectedComponentIn M x := by
    rintro x _ ⟨x', hx', rfl⟩
    rw [hinv.1 (hCsub x hx')]; exact hx'
  have himg : ∀ x, f '' connectedComponentIn M x = N ∩ g ⁻¹' connectedComponentIn M x := by
    intro x; ext y; constructor
    · intro hy
      obtain ⟨x', hx', rfl⟩ := hy
      exact ⟨hfm (hCsub x hx'), hgimg x _ ⟨x', hx', rfl⟩⟩
    · rintro ⟨hyN, hyC⟩
      exact ⟨g y, hyC, hinv.2 hyN⟩
  have hDo : ∀ x, IsOpen (f '' connectedComponentIn M x) := by
    intro x; rw [himg]; exact hg.isOpen_inter_preimage hN (hCo x)
  have hDsub : ∀ x, f '' connectedComponentIn M x ⊆ N := by
    rintro x _ ⟨x', hx', rfl⟩; exact hfm (hCsub x hx')
  have hgood : ∀ x ∈ M, Good (connectedComponentIn M x) ∧
      Good (f '' connectedComponentIn M x) := by
    intro x hx
    have hxC := mem_connectedComponentIn hx
    exact ⟨good_of (hCo x) (hCc x) ⟨x, hxC⟩,
      good_of (hDo x) ((hCc x).image f (hf.mono (hCsub x))) ⟨f x, x, hxC, rfl⟩⟩
  have key : ∀ I J : Set ℝ, ∃ hk : (ℝ → ℝ) × (ℝ → ℝ), Good I → Good J →
      (MapsTo hk.1 I J ∧ MapsTo hk.2 J I ∧ InvOn hk.2 hk.1 I J ∧
      (∀ x ∈ I, AnalyticAt ℝ hk.1 x) ∧ (∀ y ∈ J, AnalyticAt ℝ hk.2 y) ∧
      SA2 {p | p.1 ∈ I ∧ p.2 = hk.1 p.1} ∧ SA2 {p | p.1 ∈ J ∧ p.2 = hk.2 p.1}) := by
    intro I J
    by_cases h : Good I ∧ Good J
    · obtain ⟨h1, k1, hs⟩ := pair h.1 h.2
      exact ⟨(h1, k1), fun _ _ => hs⟩
    · exact ⟨(id, id), fun a b => absurd ⟨a, b⟩ h⟩
  choose HK hHK using key
  let Hf : ℝ → ℝ → ℝ := fun x => (HK (connectedComponentIn M x) (f '' connectedComponentIn M x)).1
  let Kf : ℝ → ℝ → ℝ := fun x => (HK (connectedComponentIn M x) (f '' connectedComponentIn M x)).2
  have hsp := fun x (hx : x ∈ M) => hHK _ _ (hgood x hx).1 (hgood x hx).2
  have hHf : ∀ x y, y ∈ connectedComponentIn M x → Hf y = Hf x := by
    intro x y h; simp only [Hf]; rw [hCeq x y h]
  have hKf : ∀ x y, y ∈ connectedComponentIn M x → Kf y = Kf x := by
    intro x y h; simp only [Kf]; rw [hCeq x y h]
  refine ⟨fun x => Hf x x, fun y => Kf (g y) y, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hDsub x ((hsp x hx).1 (mem_connectedComponentIn hx))
  · intro y hy
    have hx0 := hgm hy
    have hyD : y ∈ f '' connectedComponentIn M (g y) :=
      ⟨g y, mem_connectedComponentIn hx0, hinv.2 hy⟩
    exact hCsub _ ((hsp _ hx0).2.1 hyD)
  · intro x hx
    have hxC := mem_connectedComponentIn hx
    have hyD := (hsp x hx).1 hxC
    have hgy := hgimg x _ hyD
    show Kf (g (Hf x x)) (Hf x x) = x
    rw [hKf x _ hgy]
    exact (hsp x hx).2.2.1.1 hxC
  · intro y hy
    have hx0 := hgm hy
    have hyD : y ∈ f '' connectedComponentIn M (g y) :=
      ⟨g y, mem_connectedComponentIn hx0, hinv.2 hy⟩
    have hxC := (hsp _ hx0).2.1 hyD
    show Hf (Kf (g y) y) (Kf (g y) y) = y
    rw [hHf (g y) _ hxC]
    exact (hsp _ hx0).2.2.1.2 hyD
  · intro x hx
    have hxC := mem_connectedComponentIn hx
    refine ((hsp x hx).2.2.2.1 x hxC).congr ?_
    filter_upwards [(hCo x).mem_nhds hxC] with x' hx'
    show Hf x x' = Hf x' x'
    rw [hHf x x' hx']
  · intro y hy
    have hx0 := hgm hy
    have hyD : y ∈ f '' connectedComponentIn M (g y) :=
      ⟨g y, mem_connectedComponentIn hx0, hinv.2 hy⟩
    refine ((hsp _ hx0).2.2.2.2.1 y hyD).congr ?_
    filter_upwards [(hDo (g y)).mem_nhds hyD] with y' hy'
    show Kf (g y) y' = Kf (g y') y'
    rw [hKf (g y) (g y') (hgimg _ _ hy')]
  · have hset : {p : ℝ × ℝ | p.1 ∈ M ∧ p.2 = Hf p.1 p.1} =
        ⋃ t ∈ T.filter (· ∈ M), {p | p.1 ∈ connectedComponentIn M t ∧ p.2 = Hf t p.1} := by
      ext ⟨x, y⟩
      simp only [mem_setOf_eq, mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨hx, rfl⟩
        obtain ⟨t, htT, htM, hCt⟩ := hT x hx
        have hxt : x ∈ connectedComponentIn M t := hCt ▸ mem_connectedComponentIn hx
        exact ⟨t, ⟨htT, htM⟩, hxt, by rw [hHf t x hxt]⟩
      · rintro ⟨t, ⟨htT, htM⟩, hxt, rfl⟩
        exact ⟨hCsub t hxt, by rw [hHf t x hxt]⟩
    rw [hset]
    exact SA2.biUnion _ _ fun t ht => (hsp t (Finset.mem_filter.mp ht).2).2.2.2.2.2.1
  · have hset : {p : ℝ × ℝ | p.1 ∈ N ∧ p.2 = Kf (g p.1) p.1} =
        ⋃ t ∈ T.filter (· ∈ M), {p | p.1 ∈ f '' connectedComponentIn M t ∧ p.2 = Kf t p.1} := by
      ext ⟨y, x⟩
      simp only [mem_setOf_eq, mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨hy, rfl⟩
        have hx0 := hgm hy
        obtain ⟨t, htT, htM, hCt⟩ := hT (g y) hx0
        have hxt : g y ∈ connectedComponentIn M t := hCt ▸ mem_connectedComponentIn hx0
        exact ⟨t, ⟨htT, htM⟩, ⟨g y, hxt, hinv.2 hy⟩, by rw [hKf t (g y) hxt]⟩
      · rintro ⟨t, ⟨htT, htM⟩, hyt, rfl⟩
        exact ⟨hDsub t hyt, by rw [hKf t (g y) (hgimg t y hyt)]⟩
    rw [hset]
    exact SA2.biUnion _ _ fun t ht => (hsp t (Finset.mem_filter.mp ht).2).2.2.2.2.2.2


lemma case0 (M N : Set (Space 0)) (f g : Space 0 → Space 0) (hfm : MapsTo f M N)
    (hgm : MapsTo g N M) : NashDiffeomorphic M N := by
  have hsub : ∀ x y : Space 0, x = y := fun x y => funext fun i => i.elim0
  have hsub2 : ∀ x y : Fin 0 ⊕ Fin 0 → ℝ, x = y := fun x y =>
    funext fun i => by rcases i with i | i <;> exact i.elim0
  have hsa : ∀ S : Set (Fin 0 ⊕ Fin 0 → ℝ), IsSemialgebraic S := by
    intro S
    rcases S.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h]; exact sa_empty
    · have : S = univ := eq_univ_of_forall fun w => hsub2 z w ▸ hz
      rw [this]; exact sa_univ
  refine ⟨id, id, fun x hx => ?_, fun y hy => ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ => analyticAt_id, fun _ _ => analyticAt_id, hsa _, hsa _⟩
  · rw [hsub x (f x)]; exact hfm hx
  · rw [hsub y (g y)]; exact hgm hy

lemma case1 (M N : Set (Space 1)) (hMo : IsOpen M) (hNo : IsOpen N) (hMs : IsSemialgebraic M)
    (f g : Space 1 → Space 1) (hfm : MapsTo f M N) (hgm : MapsTo g N M) (hinv : InvOn g f M N)
    (hf : ContinuousOn f M) (hg : ContinuousOn g N) : NashDiffeomorphic M N := by
  let e : ℝ → Space 1 := fun t _ => t
  let π : Space 1 → ℝ := fun x => x 0
  have he : ∀ x : Space 1, e (π x) = x := fun x => funext fun i => by
    rw [Subsingleton.elim i 0]
  have hec : Continuous e := continuous_pi fun _ => continuous_id
  have hπc : Continuous π := continuous_apply 0
  have hmem : ∀ {S : Set (Space 1)} {x : Space 1}, x ∈ S → π x ∈ e ⁻¹' S := by
    intro S x hx; show e (π x) ∈ S; rw [he]; exact hx
  obtain ⟨F, G, hFm, hGm, hFG, hFa, hGa, hFs, hGs⟩ :=
    oneD (e ⁻¹' M) (e ⁻¹' N) (hMo.preimage hec) (hNo.preimage hec) (pc_of_sa hMs)
      (fun t => π (f (e t))) (fun t => π (g (e t)))
      (hπc.comp_continuousOn (hf.comp hec.continuousOn fun t ht => ht))
      (hπc.comp_continuousOn (hg.comp hec.continuousOn fun t ht => ht))
      (fun t ht => hmem (hfm ht)) (fun t ht => hmem (hgm ht))
      ⟨fun t ht => by
        show π (g (e (π (f (e t))))) = t
        rw [he, hinv.1 ht],
       fun t ht => by
        show π (f (e (π (g (e t))))) = t
        rw [he, hinv.2 ht]⟩
  have hana : ∀ (H : ℝ → ℝ) (x : Space 1), AnalyticAt ℝ H (π x) →
      AnalyticAt ℝ (fun x => e (H (π x))) x := by
    intro H x hH
    have h1 : AnalyticAt ℝ π x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt x
    have h2 : AnalyticAt ℝ e (H (π x)) :=
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ).analyticAt _
    exact h2.comp (f := fun x => H (π x)) (x := x) (hH.comp h1)
  have hgraph : ∀ (H : ℝ → ℝ) (S : Set (Space 1)), SA2 {p | p.1 ∈ e ⁻¹' S ∧ p.2 = H p.1} →
      IsSemialgebraic (restrictedGraph (fun x => e (H (π x))) S) := by
    intro H S hS
    unfold SA2 at hS
    convert hS using 1
    ext z
    simp only [restrictedGraph, mem_image, mem_setOf_eq, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by show e (π x) ∈ S; rw [he]; exact hx, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨e (z (Sum.inl 0)), h1, ?_⟩
      funext i
      rcases i with i | i <;> rw [Subsingleton.elim i 0]
      · rfl
      · exact h2.symm
  refine ⟨fun x => e (F (π x)), fun y => e (G (π y)), fun x hx => hFm (hmem hx),
    fun y hy => hGm (hmem hy), ⟨fun x hx => ?_, fun y hy => ?_⟩,
    fun x hx => hana F x (hFa _ (hmem hx)), fun y hy => hana G y (hGa _ (hmem hy)),
    hgraph F M hFs, hgraph G N hGs⟩
  · show e (G (F (π x))) = x
    rw [hFG.1 (hmem hx), he]
  · show e (F (G (π y))) = y
    rw [hFG.2 (hmem hy), he]

end OMA.P_mo_291250

open OMA.S_mo_291250 OMA.P_mo_291250 in
theorem OMA.solution : OMA.R_mo_291250_R1.H2 := by
  intro n M N hn hMo hNo hMs _ _ hsm
  obtain ⟨f, g, hfm, hgm, hinv, hf, hg⟩ := hsm
  interval_cases n
  · exact case0 M N f g hfm hgm
  · exact case1 M N hMo hNo hMs f g hfm hgm hinv hf.continuousOn hg.continuousOn


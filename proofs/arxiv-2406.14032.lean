import OMAStatements.S_arxiv_2406_14032
import Mathlib

-- Problem: arxiv-2406.14032
-- Upstream: https://arxiv.org/abs/2406.14032
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P2406

open Polynomial

noncomputable def acl (S : Set ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure (IntermediateField.adjoin ℚ S) ℂ).restrictScalars ℚ

lemma mem_acl {S : Set ℂ} {x : ℂ} :
    x ∈ acl S ↔ IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  unfold acl
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

lemma coe_acl (S : Set ℂ) :
    (acl S : Set ℂ) = (AlgebraicIndependent.matroid ℚ ℂ).closure S := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  ext x
  rw [SetLike.mem_coe, mem_acl, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

lemma subset_acl (S : Set ℂ) : S ⊆ acl S := by
  rw [coe_acl]
  exact Matroid.subset_closure _ _ (Set.subset_univ _)

lemma acl_le {S T : Set ℂ} (h : S ⊆ acl T) : acl S ≤ acl T := by
  intro x hx
  have hx' : x ∈ (acl S : Set ℂ) := hx
  show x ∈ (acl T : Set ℂ)
  rw [coe_acl] at h hx' ⊢
  exact Matroid.closure_subset_closure_of_subset_closure h hx'

lemma card_le {n : ℕ} {ι : Type} [Fintype ι] (hn : Fintype.card ι = n) {f : ι → ℂ}
    (hf : AlgebraicIndependent ℚ f) (B : Finset ℂ) (h : ∀ i, f i ∈ acl (B : Set ℂ)) :
    n ≤ B.card := by
  have h1 : (AlgebraicIndependent.matroid ℚ ℂ).Indep (Set.range f) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hf.to_subtype_range
  have h2 : Set.range f ⊆ (AlgebraicIndependent.matroid ℚ ℂ).closure (B : Set ℂ) := by
    rw [← coe_acl]
    rintro _ ⟨i, rfl⟩
    exact h i
  have h3 : (Set.range f).encard ≤ (B : Set ℂ).encard := by
    rw [← h1.eRk_eq_encard]
    refine le_trans (Matroid.eRk_mono _ h2) ?_
    rw [Matroid.eRk_closure_eq]
    exact Matroid.eRk_le_encard _ _
  rw [← Set.image_univ, hf.injective.encard_image, Set.encard_univ, Set.encard_coe_eq_coe_finsetCard,
    ENat.card_eq_coe_fintype_card, hn] at h3
  exact_mod_cast h3

lemma acl_root {S : Set ℂ} {p : ℂ[X]} (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ acl S) {z : ℂ}
    (hz : p.IsRoot z) : z ∈ acl S := by
  let L := IntermediateField.adjoin ℚ S
  let A := algebraicClosure L ℂ
  have hl : p ∈ Polynomial.lifts (algebraMap A ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hl
  have h1 : IsAlgebraic A z := by
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      exact hp (by rw [← hq, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq]
      exact hz
  exact mem_acl.2 (h1.restrictScalars L)

lemma acl_pow {S : Set ℂ} {w : ℂ} {n : ℕ} (hn : 0 < n) (h : w ^ n ∈ acl S) : w ∈ acl S := by
  refine acl_root (p := X ^ n - C (w ^ n)) (X_pow_sub_C_ne_zero hn _) ?_ (by simp)
  intro k
  rw [coeff_sub, coeff_X_pow, coeff_C]
  refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact h | exact one_mem _ | exact zero_mem _

noncomputable def e (x : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * x)

lemma e_add (x y : ℂ) : e (x + y) = e x * e y := by
  unfold e; rw [mul_add, Complex.exp_add]

lemma e_nat (n : ℕ) (x : ℂ) : e (n * x) = e x ^ n := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; ring

lemma e_one : e 1 = -1 := by
  unfold e; rw [mul_one, Complex.exp_pi_mul_I]

lemma e_int (n : ℤ) (x : ℂ) : e (n * x) = e x ^ n := by
  unfold e; rw [← Complex.exp_int_mul]; congr 1; ring

lemma e_rat {S : Set ℂ} {x : ℂ} (h : e x ∈ acl S) (q : ℚ) : e (q • x) ∈ acl S := by
  refine acl_pow (n := q.den) q.den_pos ?_
  rw [← e_nat]
  have : (q.den : ℂ) * (q • x) = (q.num : ℂ) * x := by
    rw [Rat.smul_def, ← mul_assoc]
    congr 1
    have := Rat.den_mul_eq_num q
    exact_mod_cast this
  rw [this, e_int]
  exact zpow_mem h _

def E (V : Submodule ℚ ℂ) : Set ℂ := (V : Set ℂ) ∪ e '' V

lemma E_mono {V W : Submodule ℚ ℂ} (h : V ≤ W) : acl (E V) ≤ acl (E W) := by
  refine acl_le (subset_trans ?_ (subset_acl _))
  exact Set.union_subset_union h (Set.image_mono h)

inductive Good : Submodule ℚ ℂ → Prop
  | base : Good (ℚ ∙ (1 : ℂ))
  | step {V : Submodule ℚ ℂ} (x : ℂ) : Good V → (x ∈ acl (E V) ∨ e x ∈ acl (E V)) →
      Good (V ⊔ ℚ ∙ x)

lemma Good.one_le {V : Submodule ℚ ℂ} (h : Good V) : (ℚ ∙ (1 : ℂ)) ≤ V := by
  induction h with
  | base => exact le_rfl
  | step x _ _ ih => exact ih.trans le_sup_left

lemma Good.sup {V W : Submodule ℚ ℂ} (hV : Good V) (hW : Good W) : Good (V ⊔ W) := by
  induction hW with
  | base => rwa [sup_eq_left.2 hV.one_le]
  | step x _ h ih =>
    rw [← sup_assoc]
    exact Good.step x ih (h.imp (fun h => E_mono le_sup_right h) (fun h => E_mono le_sup_right h))

lemma E_sup {V : Submodule ℚ ℂ} {x : ℂ} {T : Set ℂ} (h : E V ⊆ acl T) (hx : x ∈ acl T)
    (hx' : e x ∈ acl T) : E (V ⊔ ℚ ∙ x) ⊆ acl T := by
  have key : ∀ y ∈ V ⊔ ℚ ∙ x, y ∈ acl T ∧ e y ∈ acl T := by
    intro y hy
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine ⟨add_mem (h (Or.inl hv)) ((acl T).smul_mem hx), ?_⟩
    rw [e_add]
    exact mul_mem (h (Or.inr ⟨v, hv, rfl⟩)) (e_rat hx' q)
  rintro y (hy | ⟨y, hy, rfl⟩)
  · exact (key y hy).1
  · exact (key y hy).2

lemma Good.inv {V : Submodule ℚ ℂ} (h : Good V) : FiniteDimensional ℚ V ∧
    ∃ B : Finset ℂ, B.card + 1 ≤ Module.finrank ℚ V ∧ E V ⊆ acl (B : Set ℂ) := by
  classical
  induction h with
  | base =>
    refine ⟨inferInstance, ∅, ?_, ?_⟩
    · rw [finrank_span_singleton one_ne_zero]; simp
    · have := E_sup (V := ⊥) (x := 1) (T := ((∅ : Finset ℂ) : Set ℂ)) ?_ (one_mem _) ?_
      · rwa [bot_sup_eq] at this
      · rintro y (hy | ⟨y, hy, rfl⟩)
        · have : y = 0 := by simpa using hy
          rw [this]; exact zero_mem _
        · have : y = 0 := by simpa using hy
          rw [this]; unfold e; rw [mul_zero, Complex.exp_zero]; exact one_mem _
      · rw [e_one]; exact neg_mem (one_mem _)
  | @step V x _ hx ih =>
    obtain ⟨hfd, B, hB, hE⟩ := ih
    refine ⟨inferInstance, ?_⟩
    by_cases hxV : x ∈ V
    · have : V ⊔ ℚ ∙ x = V := sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hxV)
      rw [this]
      exact ⟨B, hB, hE⟩
    · have hlt : V < V ⊔ ℚ ∙ x := by
        refine lt_of_le_of_ne le_sup_left fun h => hxV ?_
        rw [h]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
      have hf := Submodule.finrank_lt_finrank_of_lt hlt
      have hstep : ∀ b : ℂ, acl (B : Set ℂ) ≤ acl ((insert b B : Finset ℂ) : Set ℂ) := fun b =>
        acl_le (subset_trans (by simp) (subset_acl _))
      have hb : ∀ b : ℂ, b ∈ acl ((insert b B : Finset ℂ) : Set ℂ) := fun b =>
        subset_acl _ (by simp)
      rcases hx with hx | hx
      · refine ⟨insert (e x) B, by have := Finset.card_insert_le (e x) B; omega, ?_⟩
        exact E_sup (fun y hy => hstep _ (hE hy)) (hstep _ (acl_le hE hx)) (hb _)
      · refine ⟨insert x B, by have := Finset.card_insert_le x B; omega, ?_⟩
        exact E_sup (fun y hy => hstep _ (hE hy)) (hb _) (hstep _ (acl_le hE hx))

lemma I_mem (S : Set ℂ) : Complex.I ∈ acl S := by
  refine acl_pow (n := 2) two_pos ?_
  rw [Complex.I_sq]; exact neg_mem (one_mem _)

lemma pi_notMem (hS : OMA.S_arxiv_2406_14032.SchanuelConjecture) {V : Submodule ℚ ℂ}
    (h : Good V) : (Real.pi : ℂ) ∉ acl (E V) := by
  intro hpi
  obtain ⟨hfd, B, hB, hE⟩ := h.inv
  have hpi' := acl_le hE hpi
  let b := Module.finBasis ℚ V
  have hc : (Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have hli : LinearIndependent ℚ (fun j => (Real.pi * Complex.I : ℂ) * (b j : ℂ)) := by
    have h1 : LinearIndependent ℚ (fun j => (b j : ℂ)) :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
    exact h1.map' (LinearMap.mulLeft ℚ (Real.pi * Complex.I : ℂ))
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hc))
  obtain ⟨s, hs, hsi⟩ := hS _ _ hli
  have := card_le (n := Module.finrank ℚ V) (by rw [Fintype.card_coe, hs]) hsi B (by
    rintro ⟨i | i, hi⟩
    · exact mul_mem (mul_mem hpi' (I_mem _)) (hE (Or.inl (b i).2))
    · exact hE (Or.inr ⟨_, (b i).2, rfl⟩))
  omega

def F : Subfield ℂ where
  carrier := {z | ∃ V, Good V ∧ z ∈ acl (E V)}
  zero_mem' := ⟨_, Good.base, zero_mem _⟩
  one_mem' := ⟨_, Good.base, one_mem _⟩
  add_mem' := by
    rintro a b ⟨V, hV, ha⟩ ⟨W, hW, hb⟩
    exact ⟨_, hV.sup hW, add_mem (E_mono le_sup_left ha) (E_mono le_sup_right hb)⟩
  mul_mem' := by
    rintro a b ⟨V, hV, ha⟩ ⟨W, hW, hb⟩
    exact ⟨_, hV.sup hW, mul_mem (E_mono le_sup_left ha) (E_mono le_sup_right hb)⟩
  neg_mem' := by
    rintro a ⟨V, hV, ha⟩
    exact ⟨V, hV, neg_mem ha⟩
  inv_mem' := by
    rintro a ⟨V, hV, ha⟩
    exact ⟨V, hV, inv_mem ha⟩

lemma mem_F {z : ℂ} : z ∈ F ↔ ∃ V, Good V ∧ z ∈ acl (E V) := Iff.rfl

lemma common (f : ℕ → ℂ) (h : ∀ n, f n ∈ F) (N : ℕ) :
    ∃ V, Good V ∧ ∀ n < N, f n ∈ acl (E V) := by
  induction N with
  | zero => exact ⟨_, Good.base, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨V, hV, h1⟩ := ih
    obtain ⟨W, hW, h2⟩ := mem_F.1 (h N)
    refine ⟨_, hV.sup hW, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · exact E_mono le_sup_left (h1 n hn)
    · exact E_mono le_sup_right h2

lemma F_closed : OMA.S_arxiv_2406_14032.IsELClosed F := by
  have hx : ∀ {V : Submodule ℚ ℂ} (x : ℂ), x ∈ V ⊔ ℚ ∙ x := fun x =>
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  refine ⟨fun p hp hc z hz => ?_, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨V, hV, h⟩ := common p.coeff hc (p.natDegree + 1)
    refine mem_F.2 ⟨V, hV, acl_root hp (fun n => ?_) hz⟩
    by_cases hn : n < p.natDegree + 1
    · exact h n hn
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _
  · rintro ⟨V, hV, h⟩
    exact ⟨_, hV.step x (Or.inl h), subset_acl _ (Or.inr ⟨x, hx x, rfl⟩)⟩
  · rintro ⟨V, hV, h⟩
    exact ⟨_, hV.step x (Or.inr h), subset_acl _ (Or.inl (hx x))⟩

lemma sq_mem {K : Subfield ℂ} (hK : OMA.S_arxiv_2406_14032.IsELClosed K) {w : ℂ}
    (h : w ^ 2 ∈ K) : w ∈ K := by
  refine hK.1 (X ^ 2 - C (w ^ 2)) (X_pow_sub_C_ne_zero two_pos _) ?_ w (by simp)
  intro k
  rw [coeff_sub, coeff_X_pow, coeff_C]
  refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact h | exact one_mem _ | exact zero_mem _

lemma constr {x : ℝ} (h : OMA.S_arxiv_2406_14032.QuadratrixConstructible x) :
    OMA.S_arxiv_2406_14032.AlgebraicallyBased (x : ℂ) := by
  intro K hK
  have hI : Complex.I ∈ K := sq_mem hK (by rw [Complex.I_sq]; exact neg_mem (one_mem _))
  induction h with
  | rat q =>
    rw [Complex.ofReal_ratCast]
    exact SubfieldClass.ratCast_mem K q
  | add _ _ h1 h2 => rw [Complex.ofReal_add]; exact add_mem h1 h2
  | neg _ h1 => rw [Complex.ofReal_neg]; exact neg_mem h1
  | mul _ _ h1 h2 => rw [Complex.ofReal_mul]; exact mul_mem h1 h2
  | inv _ h1 => rw [Complex.ofReal_inv]; exact inv_mem h1
  | sqrt _ h0 h1 =>
    refine sq_mem hK ?_
    rw [← Complex.ofReal_pow, Real.sq_sqrt h0.le]
    exact h1
  | @sinPi x _ h1 =>
    have h2 := (hK.2 _).1 h1
    have h3 : ((Real.sin (Real.pi * x) : ℝ) : ℂ) =
        ((Complex.exp (Real.pi * Complex.I * x))⁻¹ - Complex.exp (Real.pi * Complex.I * x))
          * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg, Complex.ofReal_mul]
      congr 4 <;> ring_nf
    rw [h3]
    exact div_mem (mul_mem (sub_mem (inv_mem h2) h2) hI) (ofNat_mem K 2)
  | @arcsinDivPi x _ h0 h0' h1 =>
    refine (hK.2 _).2 ?_
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h3 : (Real.pi : ℂ) * Complex.I * ((Real.arcsin x / Real.pi : ℝ) : ℂ) =
        (Real.arcsin x : ℂ) * Complex.I := by
      rw [Complex.ofReal_div]; field_simp
    rw [h3, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      Real.sin_arcsin h0 h0']
    refine add_mem (sq_mem hK ?_) (mul_mem h1 hI)
    rw [← Complex.ofReal_pow, Real.cos_sq', Real.sin_arcsin h0 h0']
    push_cast
    exact sub_mem (one_mem _) (pow_mem h1 2)

end OMA.P2406

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14032.main := by
  intro hS
  have h3 : ¬ OMA.S_arxiv_2406_14032.AlgebraicallyBased (Real.pi : ℂ) := by
    intro h
    obtain ⟨V, hV, h⟩ := h OMA.P2406.F OMA.P2406.F_closed
    exact OMA.P2406.pi_notMem hS hV h
  have h2 : ¬ OMA.S_arxiv_2406_14032.QuadratrixConstructible Real.pi :=
    fun h => h3 (OMA.P2406.constr h)
  refine ⟨fun h => h2 ?_, h2, h3⟩
  have := h.mul h
  rwa [Real.mul_self_sqrt Real.pi_pos.le] at this

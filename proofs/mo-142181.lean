import OMAStatements.S_mo_142181

namespace M142
open OMA.S_mo_142181 Filter Topology

noncomputable def wt (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma sum_wt_one {A : Type*} [Fintype A] [DecidableEq A] (p : ℝ) :
    ∑ x : A → Bool, ∏ a, wt p (x a) = 1 := by
  rw [← Fintype.prod_sum (fun _ b => wt p b)]
  simp [wt]

lemma core {W : Type*} [Fintype W] [DecidableEq W] (p : ℝ) (ψ : Bool → Bool → ℝ) :
    ∑ x : W → Bool, ∑ y : W → Bool,
      (∏ w, wt p (x w)) * (∏ w, wt p (y w)) * ∏ w, ψ (x w) (y w)
      = ∏ _w : W, ∑ a, ∑ b, wt p a * wt p b * ψ a b := by
  have h1 : ∀ w : W, ∑ a, ∑ b, wt p a * wt p b * ψ a b =
      ∑ ab : Bool × Bool, wt p ab.1 * wt p ab.2 * ψ ab.1 ab.2 := fun w =>
    (Fintype.sum_prod_type (fun ab : Bool × Bool => wt p ab.1 * wt p ab.2 * ψ ab.1 ab.2)).symm
  rw [Finset.prod_congr rfl (fun w _ => h1 w)]
  rw [Fintype.prod_sum (fun (_ : W) (ab : Bool × Bool) => wt p ab.1 * wt p ab.2 * ψ ab.1 ab.2)]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow W (fun _ => Bool) (fun _ => Bool)).symm _ _ ?_
  intro xy
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma marg {E A : Type*} [Fintype E] [Fintype A] [DecidableEq E] [DecidableEq A] (p : ℝ)
    (ι : A → E) (hι : Function.Injective ι) (φ : (A → Bool) → ℝ) :
    ∑ G : E → Bool, (∏ e, wt p (G e)) * φ (fun a => G (ι a)) =
      ∑ x : A → Bool, (∏ a, wt p (x a)) * φ x := by
  classical
  let C := {e : E // e ∉ Set.range ι}
  let eq : A ⊕ C ≃ E := (Equiv.sumCongr (Equiv.ofInjective ι hι) (Equiv.refl C)).trans
    (Equiv.sumCompl (fun e => e ∈ Set.range ι))
  have heq : ∀ a, eq (Sum.inl a) = ι a := fun a => rfl
  rw [← (Equiv.arrowCongr eq (Equiv.refl Bool)).sum_comp]
  rw [← (Equiv.sumArrowEquivProdArrow A C Bool).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have : ∀ y : C → Bool, (∏ e, wt p (((Equiv.arrowCongr eq (Equiv.refl Bool))
      ((Equiv.sumArrowEquivProdArrow A C Bool).symm (x, y))) e)) *
      φ (fun a => ((Equiv.arrowCongr eq (Equiv.refl Bool))
        ((Equiv.sumArrowEquivProdArrow A C Bool).symm (x, y))) (ι a)) =
      ((∏ a, wt p (x a)) * φ x) * ∏ c, wt p (y c) := by
    intro y
    have hφ : (fun a => ((Equiv.arrowCongr eq (Equiv.refl Bool))
        ((Equiv.sumArrowEquivProdArrow A C Bool).symm (x, y))) (ι a)) = x := by
      funext a
      simp [Equiv.arrowCongr_apply, ← heq]
    rw [hφ]
    have hprod : (∏ e, wt p (((Equiv.arrowCongr eq (Equiv.refl Bool))
        ((Equiv.sumArrowEquivProdArrow A C Bool).symm (x, y))) e)) =
        (∏ a, wt p (x a)) * ∏ c, wt p (y c) := by
      rw [← eq.prod_comp]
      simp [Equiv.arrowCongr_apply, Fintype.prod_sum_type]
    rw [hprod]; ring
  simp only [this]
  rw [← Finset.mul_sum, sum_wt_one, mul_one]

end M142

namespace M142
open OMA.S_mo_142181 Filter Topology

lemma mass_eq {n : ℕ} (p : ℝ) (G : Sample n) : mass p G = ∏ e, wt p (G e) := by
  unfold mass wt
  rfl

lemma wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ wt p b := by
  cases b <;> simp [wt] <;> linarith

def mk {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  ⟨(min u v, max u v), min_lt_max.mpr h⟩

lemma adj_mk {n : ℕ} (G : Sample n) (u v : Fin n) (h : u ≠ v) : adj G u v = G (mk u v h) := by
  unfold adj mk
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [dif_pos h']
    congr 1
    apply Subtype.ext
    simp [min_eq_left h'.le, max_eq_right h'.le]
  · rw [dif_neg (not_lt.mpr h'.le), dif_pos h']
    congr 1
    apply Subtype.ext
    simp [min_eq_right h'.le, max_eq_left h'.le]

lemma mk_eq_iff {n : ℕ} {u v u' v' : Fin n} (h : u ≠ v) (h' : u' ≠ v') (he : mk u v h = mk u' v' h') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  have := congrArg (fun e : Edge n => e.1) he
  simp only [mk, Prod.mk.injEq] at this
  rcases le_total u v with h1 | h1 <;> rcases le_total u' v' with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] at this <;> tauto

lemma mk_self {n : ℕ} (e : Edge n) : mk e.1.1 e.1.2 (ne_of_lt e.2) = e := by
  apply Subtype.ext
  simp [mk, min_eq_left e.2.le, max_eq_right e.2.le]

def sig {n : ℕ} (f : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  mk (f e.1.1) (f e.1.2) (f.injective.ne (ne_of_lt e.2))

lemma sig_inj {n : ℕ} (f : Equiv.Perm (Fin n)) : Function.Injective (sig f) := by
  intro e e' he
  rcases mk_eq_iff _ _ he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply Subtype.ext
    exact Prod.ext (f.injective h1) (f.injective h2)
  · have a1 := f.injective h1
    have a2 := f.injective h2
    have h3 := e.2
    have h4 := e'.2
    rw [a1, a2] at h3
    exact absurd (lt_trans h3 h4) (lt_irrefl _)

lemma bad_cases {n : ℕ} (G H : Sample n) (hG : HasShortPaths G) (hH : HasShortPaths H)
    (h : ¬ HasDistortion G H) :
    ∃ f : Equiv.Perm (Fin n), (∀ e, ¬(G e = true ∧ H (sig f e) = false)) ∨
      (∀ e, ¬(G e = false ∧ H (sig f e) = true)) := by
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨hG, hH, fun f => ⟨?_, ?_, ?_⟩⟩
  · intro u v
    unfold metricDistance
    by_cases huv : u = v
    · subst huv; simp
    · have : f u ≠ f v := f.injective.ne huv
      simp only [huv, this, if_false]
      split_ifs <;> omega
  · obtain ⟨e, he1, he2⟩ := (hc f).1
    refine ⟨e.1.1, e.1.2, ?_, ?_⟩
    · have hne : f e.1.1 ≠ f e.1.2 := f.injective.ne (ne_of_lt e.2)
      unfold metricDistance
      rw [adj_mk H _ _ hne]
      simp [hne, sig] at he2 ⊢
      simp [he2]
    · have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      unfold metricDistance
      rw [adj_mk G _ _ hne, mk_self]
      simp [hne, he1]
  · obtain ⟨e, he1, he2⟩ := (hc f).2
    refine ⟨e.1.1, e.1.2, ?_, ?_⟩
    · have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      unfold metricDistance
      rw [adj_mk G _ _ hne, mk_self]
      simp [hne, he1]
    · have hne : f e.1.1 ≠ f e.1.2 := f.injective.ne (ne_of_lt e.2)
      unfold metricDistance
      rw [adj_mk H _ _ hne]
      simp [hne, sig] at he2 ⊢
      simp [he2]

lemma sp_fail {n : ℕ} (G : Sample n) (h : ¬ HasShortPaths G) :
    ∃ u v : Fin n, ∃ huv : u ≠ v, ∀ w : {w : Fin n // w ≠ u ∧ w ≠ v},
      ¬(G (mk u w.1 w.2.1.symm) = true ∧ G (mk w.1 v w.2.2) = true) := by
  unfold HasShortPaths at h
  push_neg at h
  obtain ⟨u, v, huv, h1, h2⟩ := h
  refine ⟨u, v, huv, fun w hw => ?_⟩
  obtain ⟨w, hwu, hwv⟩ := w
  have := h2 w
  rw [adj_mk G u w hwu.symm, adj_mk G w v hwv] at this
  exact this hw.1 hw.2

end M142

namespace M142
open OMA.S_mo_142181 Filter Topology

lemma sum_mass_one {n : ℕ} (p : ℝ) : ∑ G : Sample n, mass p G = 1 := by
  simp only [mass_eq]
  exact sum_wt_one p

lemma mis_bound {n : ℕ} (p : ℝ) (f : Equiv.Perm (Fin n)) (ψ : Bool → Bool → ℝ) :
    ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * ∏ e, ψ (G e) (H (sig f e)) =
      ∏ _e : Edge n, ∑ a, ∑ b, wt p a * wt p b * ψ a b := by
  rw [← core p ψ]
  apply Finset.sum_congr rfl
  intro G _
  have := marg p (sig f) (sig_inj f) (fun y => (∏ e, wt p (G e)) * ∏ e, ψ (G e) (y e))
  simp only [mass_eq]
  calc _ = ∑ H : Sample n, (∏ e, wt p (H e)) *
          ((∏ e, wt p (G e)) * ∏ e, ψ (G e) (H (sig f e))) := by
          apply Finset.sum_congr rfl; intro H _; ring
    _ = _ := this
    _ = _ := by apply Finset.sum_congr rfl; intro y _; ring

def iota {n : ℕ} (u v : Fin n) :
    {w : Fin n // w ≠ u ∧ w ≠ v} ⊕ {w : Fin n // w ≠ u ∧ w ≠ v} → Edge n :=
  Sum.elim (fun w => mk u w.1 w.2.1.symm) (fun w => mk w.1 v w.2.2)

lemma iota_inj {n : ℕ} (u v : Fin n) (huv : u ≠ v) : Function.Injective (iota u v) := by
  rintro (w | w) (w' | w') h <;> simp only [iota, Sum.elim_inl, Sum.elim_inr] at h
  · rcases mk_eq_iff _ _ h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact congrArg Sum.inl (Subtype.ext h2)
    · exact absurd h2 w.2.1
  · rcases mk_eq_iff _ _ h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd h2 w.2.2
    · exact absurd h1 huv
  · rcases mk_eq_iff _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 w.2.1
    · exact absurd h2.symm huv
  · rcases mk_eq_iff _ _ h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact congrArg Sum.inr (Subtype.ext h1)
    · exact absurd h1 w.2.2

noncomputable def ψ0 (a b : Bool) : ℝ := if ¬(a = true ∧ b = true) then 1 else 0

noncomputable def spTerm {n : ℕ} (G : Sample n) (u v : Fin n) : ℝ :=
  if h : u = v then 0 else
    ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, ψ0 (G (mk u w.1 w.2.1.symm)) (G (mk w.1 v w.2.2))

lemma card_W {n : ℕ} (u v : Fin n) : n - 2 ≤ Fintype.card {w : Fin n // w ≠ u ∧ w ≠ v} := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v) = (Finset.univ.erase u).erase v := by
    ext w; simp; tauto
  rw [this]
  have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase u) (a := v)
  have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin n))) (a := u)
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

lemma spTerm_sum {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : Fin n) :
    ∑ G : Sample n, mass p G * spTerm G u v ≤ (1 - p ^ 2) ^ (n - 2) := by
  by_cases huv : u = v
  · simp [spTerm, huv]; exact pow_nonneg (by nlinarith) _
  simp only [spTerm, huv, dif_neg, not_false_eq_true]
  set W := {w : Fin n // w ≠ u ∧ w ≠ v}
  have hm := marg p (iota u v) (iota_inj u v huv)
    (fun x => ∏ w : W, ψ0 (x (Sum.inl w)) (x (Sum.inr w)))
  simp only [iota, Sum.elim_inl, Sum.elim_inr] at hm
  simp only [mass_eq]
  rw [hm]
  rw [← (Equiv.sumArrowEquivProdArrow W W Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    Fintype.prod_sum_type]
  have hc := core (W := W) p ψ0
  have hval : ∑ a, ∑ b, wt p a * wt p b * ψ0 a b = 1 - p ^ 2 := by
    simp [wt, ψ0]; ring
  rw [hval, Finset.prod_const, Finset.card_univ] at hc
  rw [hc]
  exact pow_le_pow_of_le_one (by nlinarith) (by nlinarith) (card_W u v)

end M142

namespace M142
open OMA.S_mo_142181 Filter Topology
open scoped Classical

noncomputable def ψ1 (a b : Bool) : ℝ := if ¬(a = true ∧ b = false) then 1 else 0
noncomputable def ψ2 (a b : Bool) : ℝ := if ¬(a = false ∧ b = true) then 1 else 0

lemma mass_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Sample n) : 0 ≤ mass p G := by
  rw [mass_eq]; exact Finset.prod_nonneg fun e _ => wt_nonneg hp0 hp1 _

lemma spTerm_nonneg {n : ℕ} (G : Sample n) (u v : Fin n) : 0 ≤ spTerm G u v := by
  unfold spTerm
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => by unfold ψ0; split_ifs <;> norm_num

lemma sp_ind_le {n : ℕ} (G : Sample n) :
    (if HasShortPaths G then (0:ℝ) else 1) ≤ ∑ u, ∑ v, spTerm G u v := by
  split_ifs with h
  · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => spTerm_nonneg G u v
  · obtain ⟨u, v, huv, hw⟩ := sp_fail G h
    have h1 : spTerm G u v = 1 := by
      unfold spTerm
      rw [dif_neg huv]
      apply Finset.prod_eq_one
      intro w _
      unfold ψ0
      rw [if_pos (hw w)]
    calc (1:ℝ) = spTerm G u v := h1.symm
      _ ≤ ∑ v', spTerm G u v' :=
        Finset.single_le_sum (f := fun v' => spTerm G u v') (fun v' _ => spTerm_nonneg G u v')
          (Finset.mem_univ v)
      _ ≤ ∑ u', ∑ v', spTerm G u' v' :=
        Finset.single_le_sum (f := fun u' => ∑ v', spTerm G u' v')
          (fun u' _ => Finset.sum_nonneg fun v' _ => spTerm_nonneg G u' v') (Finset.mem_univ u)

lemma sp_prob {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ G : Sample n, mass p G * (if HasShortPaths G then (0:ℝ) else 1) ≤
      (n:ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2) := by
  calc _ ≤ ∑ G : Sample n, mass p G * ∑ u, ∑ v, spTerm G u v :=
        Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (sp_ind_le G) (mass_nonneg hp0 hp1 G)
    _ = ∑ u, ∑ v, ∑ G : Sample n, mass p G * spTerm G u v := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
    _ ≤ ∑ u : Fin n, ∑ v : Fin n, (1 - p ^ 2) ^ (n - 2) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => spTerm_sum p hp0 hp1 u v
    _ = _ := by simp; ring

lemma hd_ind_le {n : ℕ} (G H : Sample n) :
    (if HasDistortion G H then (0:ℝ) else 1) ≤
      (if HasShortPaths G then (0:ℝ) else 1) + (if HasShortPaths H then (0:ℝ) else 1) +
        ∑ f : Equiv.Perm (Fin n), ((∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e))) := by
  have hψ1 : ∀ a b, 0 ≤ ψ1 a b := fun a b => by unfold ψ1; split_ifs <;> norm_num
  have hψ2 : ∀ a b, 0 ≤ ψ2 a b := fun a b => by unfold ψ2; split_ifs <;> norm_num
  have hS : 0 ≤ ∑ f : Equiv.Perm (Fin n), ((∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e))) :=
    Finset.sum_nonneg fun f _ => add_nonneg (Finset.prod_nonneg fun _ _ => hψ1 _ _)
      (Finset.prod_nonneg fun _ _ => hψ2 _ _)
  by_cases hd : HasDistortion G H
  · rw [if_pos hd]
    have : (0:ℝ) ≤ (if HasShortPaths G then (0:ℝ) else 1) := by split_ifs <;> norm_num
    have : (0:ℝ) ≤ (if HasShortPaths H then (0:ℝ) else 1) := by split_ifs <;> norm_num
    linarith
  rw [if_neg hd]
  by_cases hG : HasShortPaths G
  · by_cases hH : HasShortPaths H
    · rw [if_pos hG, if_pos hH]
      obtain ⟨f, hf⟩ := bad_cases G H hG hH hd
      have hle : (∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e)) ≤
          ∑ f : Equiv.Perm (Fin n), ((∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e))) :=
        Finset.single_le_sum (f := fun f : Equiv.Perm (Fin n) =>
          (∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e)))
          (fun f _ => add_nonneg (Finset.prod_nonneg fun _ _ => hψ1 _ _)
            (Finset.prod_nonneg fun _ _ => hψ2 _ _)) (Finset.mem_univ f)
      have p1 : 0 ≤ ∏ e, ψ1 (G e) (H (sig f e)) := Finset.prod_nonneg fun _ _ => hψ1 _ _
      have p2 : 0 ≤ ∏ e, ψ2 (G e) (H (sig f e)) := Finset.prod_nonneg fun _ _ => hψ2 _ _
      rcases hf with hf | hf
      · have : ∏ e, ψ1 (G e) (H (sig f e)) = 1 :=
          Finset.prod_eq_one fun e _ => by unfold ψ1; rw [if_pos (hf e)]
        linarith
      · have : ∏ e, ψ2 (G e) (H (sig f e)) = 1 :=
          Finset.prod_eq_one fun e _ => by unfold ψ2; rw [if_pos (hf e)]
        linarith
    · rw [if_neg hH]
      have : (0:ℝ) ≤ (if HasShortPaths G then (0:ℝ) else 1) := by split_ifs <;> norm_num
      linarith
  · rw [if_neg hG]
    have : (0:ℝ) ≤ (if HasShortPaths H then (0:ℝ) else 1) := by split_ifs <;> norm_num
    linarith

lemma prob_eq {n : ℕ} (p : ℝ) : probability n p =
    1 - ∑ G : Sample n, ∑ H : Sample n,
      mass p G * mass p H * (if HasDistortion G H then (0:ℝ) else 1) := by
  have h1 : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H = 1 := by
    rw [← Finset.sum_mul_sum, sum_mass_one, one_mul]
  have h2 : probability n p = ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H -
      ∑ G : Sample n, ∑ H : Sample n,
        mass p G * mass p H * (if HasDistortion G H then (0:ℝ) else 1) := by
    unfold probability
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro G _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro H _
    split_ifs <;> ring
  rw [h2, h1]

lemma prob_ge {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (2 * ((n:ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2)) +
      (n.factorial : ℝ) * (2 * (1 - p * (1 - p)) ^ Fintype.card (Edge n))) ≤ probability n p := by
  rw [prob_eq]
  have hm := mass_nonneg (n := n) hp0 hp1
  have h3 : ∑ G : Sample n, ∑ H : Sample n,
      mass p G * mass p H * (if HasDistortion G H then (0:ℝ) else 1) ≤
      ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
        ((if HasShortPaths G then (0:ℝ) else 1) + (if HasShortPaths H then (0:ℝ) else 1) +
        ∑ f : Equiv.Perm (Fin n), ((∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e)))) :=
    Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun H _ =>
      mul_le_mul_of_nonneg_left (hd_ind_le G H) (mul_nonneg (hm G) (hm H))
  have hA : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
      (if HasShortPaths G then (0:ℝ) else 1) =
      ∑ G : Sample n, mass p G * (if HasShortPaths G then (0:ℝ) else 1) := by
    apply Finset.sum_congr rfl
    intro G _
    have : ∑ H : Sample n, mass p G * mass p H * (if HasShortPaths G then (0:ℝ) else 1) =
        (mass p G * (if HasShortPaths G then (0:ℝ) else 1)) * ∑ H : Sample n, mass p H := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro H _; ring
    rw [this, sum_mass_one, mul_one]
  have hB : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
      (if HasShortPaths H then (0:ℝ) else 1) =
      ∑ H : Sample n, mass p H * (if HasShortPaths H then (0:ℝ) else 1) := by
    have : ∀ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
        (if HasShortPaths H then (0:ℝ) else 1) =
        mass p G * ∑ H : Sample n, mass p H * (if HasShortPaths H then (0:ℝ) else 1) := by
      intro G; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro H _; ring
    simp only [this]
    rw [← Finset.sum_mul, sum_mass_one, one_mul]
  have hval1 : ∑ a, ∑ b, wt p a * wt p b * ψ1 a b = 1 - p * (1 - p) := by
    simp [wt, ψ1]; ring
  have hval2 : ∑ a, ∑ b, wt p a * wt p b * ψ2 a b = 1 - p * (1 - p) := by
    simp [wt, ψ2]; ring
  have hC : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
      ∑ f : Equiv.Perm (Fin n), ((∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e))) =
      (n.factorial : ℝ) * (2 * (1 - p * (1 - p)) ^ Fintype.card (Edge n)) := by
    have : ∀ G H : Sample n, mass p G * mass p H *
        ∑ f : Equiv.Perm (Fin n), ((∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e))) =
        ∑ f : Equiv.Perm (Fin n), (mass p G * mass p H * (∏ e, ψ1 (G e) (H (sig f e))) +
          mass p G * mass p H * ∏ e, ψ2 (G e) (H (sig f e))) := by
      intro G H; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro f _; ring
    calc _ = ∑ G : Sample n, ∑ H : Sample n, ∑ f : Equiv.Perm (Fin n),
            (mass p G * mass p H * (∏ e, ψ1 (G e) (H (sig f e))) +
              mass p G * mass p H * ∏ e, ψ2 (G e) (H (sig f e))) := by simp only [this]
      _ = ∑ G : Sample n, ∑ f : Equiv.Perm (Fin n), ∑ H : Sample n,
            (mass p G * mass p H * (∏ e, ψ1 (G e) (H (sig f e))) +
              mass p G * mass p H * ∏ e, ψ2 (G e) (H (sig f e))) :=
          Finset.sum_congr rfl fun G _ => Finset.sum_comm
      _ = ∑ f : Equiv.Perm (Fin n), ∑ G : Sample n, ∑ H : Sample n,
            (mass p G * mass p H * (∏ e, ψ1 (G e) (H (sig f e))) +
              mass p G * mass p H * ∏ e, ψ2 (G e) (H (sig f e))) := Finset.sum_comm
      _ = ∑ f : Equiv.Perm (Fin n), (2 * (1 - p * (1 - p)) ^ Fintype.card (Edge n)) := by
          apply Finset.sum_congr rfl
          intro f _
          simp only [Finset.sum_add_distrib]
          rw [mis_bound p f ψ1, mis_bound p f ψ2, hval1, hval2, Finset.prod_const,
            Finset.card_univ]
          ring
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  have hsum : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
        ((if HasShortPaths G then (0:ℝ) else 1) + (if HasShortPaths H then (0:ℝ) else 1) +
        ∑ f : Equiv.Perm (Fin n), ((∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e)))) =
      ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
        (if HasShortPaths G then (0:ℝ) else 1) +
      ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
        (if HasShortPaths H then (0:ℝ) else 1) +
      ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
        ∑ f : Equiv.Perm (Fin n), ((∏ e, ψ1 (G e) (H (sig f e))) + ∏ e, ψ2 (G e) (H (sig f e))) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsum, hA, hB, hC] at h3
  have s1 := sp_prob (n := n) p hp0 hp1
  linarith

end M142

namespace M142
open OMA.S_mo_142181 Filter Topology
open scoped Classical

lemma prob_le_one {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : probability n p ≤ 1 := by
  rw [prob_eq]
  have hm := mass_nonneg (n := n) hp0 hp1
  have : 0 ≤ ∑ G : Sample n, ∑ H : Sample n,
      mass p G * mass p H * (if HasDistortion G H then (0:ℝ) else 1) :=
    Finset.sum_nonneg fun G _ => Finset.sum_nonneg fun H _ =>
      mul_nonneg (mul_nonneg (hm G) (hm H)) (by split_ifs <;> norm_num)
  linarith

def toE {n : ℕ} (x : Fin n × Fin n) : Edge n ⊕ Edge n ⊕ Fin n :=
  if h : x.1 < x.2 then Sum.inl ⟨x, h⟩
  else if h' : x.2 < x.1 then Sum.inr (Sum.inl ⟨(x.2, x.1), h'⟩) else Sum.inr (Sum.inr x.1)

def fromE {n : ℕ} : Edge n ⊕ Edge n ⊕ Fin n → Fin n × Fin n
  | Sum.inl e => e.1
  | Sum.inr (Sum.inl e) => (e.1.2, e.1.1)
  | Sum.inr (Sum.inr a) => (a, a)

lemma from_to {n : ℕ} (x : Fin n × Fin n) : fromE (toE x) = x := by
  unfold toE
  split_ifs with h1 h2
  · rfl
  · rfl
  · simp only [fromE]
    have : x.1 = x.2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    rw [Prod.ext_iff]
    exact ⟨rfl, this⟩

lemma card_edge {n : ℕ} : n * (n - 1) ≤ 2 * Fintype.card (Edge n) := by
  have h := Fintype.card_le_of_injective (toE (n := n)) (Function.LeftInverse.injective (g := fromE) (from_to (n := n)))
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at h
  have : n * (n - 1) + n = n * n := by
    cases n with
    | zero => simp
    | succ m => simp [Nat.succ_sub_one]; ring
  omega

lemma tendsto_A (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ 2 * q ^ (n - 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (abs_lt.mpr ⟨by linarith, hq1⟩)).mul_const (q ^ 2)⁻¹
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have : q ^ n = q ^ (n - 2) * q ^ 2 := by rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp

lemma tendsto_B (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (n.factorial : ℝ) * (2 * r ^ Fintype.card (Edge n))) atTop (𝓝 0) := by
  set s := Real.sqrt r with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hr0
  have hs1 : s < 1 := by rw [hs, Real.sqrt_lt' one_pos]; simpa using hr1
  have hss : s ^ 2 = r := Real.sq_sqrt hr0.le
  have hx : Tendsto (fun n : ℕ => (n:ℝ) * s ^ n * s⁻¹) atTop (𝓝 0) := by
    have := (tendsto_self_mul_const_pow_of_lt_one hs0.le hs1).mul_const s⁻¹
    rwa [zero_mul] at this
  have hx2 : Tendsto (fun n : ℕ => 2 * ((n:ℝ) * s ^ n * s⁻¹)) atTop (𝓝 0) := by
    simpa using hx.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx2
  · exact Eventually.of_forall fun n => by positivity
  · have hev : ∀ᶠ n : ℕ in atTop, (n:ℝ) * s ^ n * s⁻¹ ≤ 1 :=
      (hx.eventually (gt_mem_nhds one_pos)).mono fun n h => h.le
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have e1 : (n:ℝ) * s ^ n * s⁻¹ = (n:ℝ) * s ^ (n - 1) := by
      have : s ^ n = s ^ (n - 1) * s := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    rw [e1] at hn ⊢
    have hxn : 0 ≤ (n:ℝ) * s ^ (n - 1) := by positivity
    have f1 : (n.factorial : ℝ) ≤ (n:ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have f2 : r ^ Fintype.card (Edge n) ≤ (s ^ (n - 1)) ^ n := by
      rw [← hss, ← pow_mul, ← pow_mul]
      apply pow_le_pow_of_le_one hs0.le hs1.le
      have := card_edge (n := n)
      nlinarith [this]
    have f3 : ((n:ℝ) * s ^ (n - 1)) ^ n ≤ (n:ℝ) * s ^ (n - 1) :=
      pow_le_of_le_one hxn hn (by omega)
    have f4 : (n.factorial : ℝ) * r ^ Fintype.card (Edge n) ≤ ((n:ℝ) * s ^ (n - 1)) ^ n := by
      rw [mul_pow]
      exact mul_le_mul f1 f2 (by positivity) (by positivity)
    nlinarith

end M142

theorem OMA.solution : type_of% @OMA.S_mo_142181.main := by
  intro p hp0 hp1
  have hq0 : 0 < 1 - p ^ 2 := by nlinarith
  have hq1 : 1 - p ^ 2 < 1 := by nlinarith
  have hr0 : 0 < 1 - p * (1 - p) := by nlinarith
  have hr1 : 1 - p * (1 - p) < 1 := by nlinarith
  have hlow := ((M142.tendsto_A _ hq0 hq1).const_mul 2).add (M142.tendsto_B _ hr0 hr1)
  have hlow' := hlow.const_sub 1
  simp only [mul_zero, add_zero, sub_zero] at hlow'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow' tendsto_const_nhds
    (fun n => M142.prob_ge p hp0.le hp1.le) (fun n => M142.prob_le_one p hp0.le hp1.le)

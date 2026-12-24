import OMAStatements.S_mo_401976

open OMA.S_mo_401976

namespace A6

/-- the linear map `(v_0, ..., v_{n+2}) ↦ (v_0, v_1, 0, ..., 0)` -/
def Lv (n m : ℕ) (w : Fin (n + 2 + 1) → ℂ) : Fin (m + 1 + 1) → ℂ :=
  fun i => if i = 0 then w 0 else if i = 1 then w 1 else 0

lemma Lv_smul (n m : ℕ) (a : ℂ) (w : Fin (n + 2 + 1) → ℂ) :
    Lv n m (a • w) = a • Lv n m w := by
  funext i
  simp only [Lv, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma Lv_ne (n m : ℕ) (w : Fin (n + 2 + 1) → ℂ) (h : w 0 ≠ 0 ∨ w 1 ≠ 0) :
    Lv n m w ≠ 0 := by
  intro h0
  have e0 := congrFun h0 0
  have e1 := congrFun h0 1
  simp [Lv] at e0 e1
  rcases h with h | h
  · exact h e0
  · exact h e1

/-- the Zariski open set `{(x_0, x_1) ≠ 0}` -/
def Uset (n : ℕ) : Set (CP (n + 2)) := {p | p.rep 0 ≠ 0 ∨ p.rep 1 ≠ 0}

lemma rep_mk (n : ℕ) (v : Fin (n + 2 + 1) → ℂ) (hv : v ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ (Projectivization.mk ℂ v hv).rep = a • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  exact ⟨(a : ℂ), a.ne_zero, by rw [← ha, Units.smul_def]⟩

lemma mem_U_iff (n : ℕ) (v : Fin (n + 2 + 1) → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Uset n ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  obtain ⟨a, ha, hrep⟩ := rep_mk n v hv
  show (Projectivization.mk ℂ v hv).rep 0 ≠ 0 ∨ (Projectivization.mk ℂ v hv).rep 1 ≠ 0 ↔ _
  rw [hrep]
  simp [ha]

noncomputable def e0 (m : ℕ) : Fin (m + 1 + 1) → ℂ := fun i => if i = 0 then 1 else 0

lemma e0_ne (m : ℕ) : e0 m ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [e0] at this

lemma hrep_ne (n : ℕ) (p : CP (n + 2)) (h : p ∈ Uset n) : Lv n 0 p.rep ≠ 0 := by
  exact Lv_ne n 0 _ h

open scoped Classical in
noncomputable def fW (n m : ℕ) (p : CP (n + 2)) : CP (m + 1) :=
  if h : p ∈ Uset n then Projectivization.mk ℂ (Lv n m p.rep) (Lv_ne n m _ h)
  else Projectivization.mk ℂ (e0 m) (e0_ne m)

lemma fW_mk (n m : ℕ) (v : Fin (n + 2 + 1) → ℂ) (hv : v ≠ 0) (h : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    fW n m (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (Lv n m v) (Lv_ne n m v h) := by
  have hU : Projectivization.mk ℂ v hv ∈ Uset n := (mem_U_iff n v hv).2 h
  obtain ⟨a, ha, hrep⟩ := rep_mk n v hv
  unfold fW
  rw [dif_pos hU, Projectivization.mk_eq_mk_iff']
  exact ⟨a, by rw [hrep, Lv_smul]⟩

noncomputable def hfun (n : ℕ) : CP n → ℝ :=
  Projectivization.lift (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} =>
      ‖v.1 0‖ ^ 2 / ∑ i, ‖v.1 i‖ ^ 2) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t hab
    have ht : t ≠ 0 := by
      rintro rfl
      simp at hab
      exact ha hab
    simp only at hab ⊢
    subst hab
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum]
    have : ‖t‖ ^ 2 ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ this])

lemma hfun_mk (n : ℕ) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    hfun n (Projectivization.mk ℂ v hv) = ‖v 0‖ ^ 2 / ∑ i, ‖v i‖ ^ 2 := rfl

lemma hfun_cont (n : ℕ) : Continuous (hfun n) := by
  apply continuous_coinduced_dom.2
  show Continuous (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} => ‖v.1 0‖ ^ 2 / ∑ i, ‖v.1 i‖ ^ 2)
  have hc : ∀ i : Fin (n + 1), Continuous (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} => v.1 i) :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  refine Continuous.div ?_ ?_ ?_
  · exact (hc 0).norm.pow 2
  · exact continuous_finsetSum _ fun i _ => (hc i).norm.pow 2
  · intro v
    have hv := v.2
    obtain ⟨i, hi⟩ : ∃ i, v.1 i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (funext hcon)
    refine ne_of_gt (Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, ?_⟩)
    have := norm_pos_iff.2 hi
    positivity

/-- the path `t ↦ e_2 + t e_a` -/
def gam (n : ℕ) (a : Fin (n + 2 + 1)) (t : ℂ) : Fin (n + 2 + 1) → ℂ :=
  fun i => (if i = 2 then 1 else 0) + t * (if i = a then 1 else 0)

lemma gam_ne (n : ℕ) (a : Fin (n + 2 + 1)) (ha : a ≠ 2) (t : ℂ) : gam n a t ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [gam, Ne.symm ha] at this

noncomputable def Pp (n : ℕ) (a : Fin (n + 2 + 1)) (ha : a ≠ 2) (t : ℂ) : CP (n + 2) :=
  Projectivization.mk ℂ (gam n a t) (gam_ne n a ha t)

lemma Pp_cont (n : ℕ) (a : Fin (n + 2 + 1)) (ha : a ≠ 2) : Continuous (Pp n a ha) := by
  have h1 : Continuous (fun t : ℂ => (⟨gam n a t, gam_ne n a ha t⟩ :
      {v : Fin (n + 2 + 1) → ℂ // v ≠ 0})) := by
    refine Continuous.subtype_mk ?_ _
    unfold gam
    fun_prop
  exact continuous_coinduced_rng.comp h1

lemma h02 (n : ℕ) : (0 : Fin (n + 2 + 1)) ≠ 2 := by
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 2 + 1 by omega)]

lemma h12 (n : ℕ) : (1 : Fin (n + 2 + 1)) ≠ 2 := by
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 2 + 1 by omega)]

lemma h01 (n : ℕ) : (0 : Fin (n + 2 + 1)) ≠ 1 := by
  simp

lemma Lv_gam0 (n m : ℕ) (t : ℂ) : Lv n m (gam n 0 t) = t • e0 m := by
  funext i
  simp only [Lv, e0, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all [gam, h02, h12, Ne.symm (h01 n)]

end A6

open A6 in
theorem OMA.solution : type_of% @OMA.S_mo_401976.main := by
  intro n m
  have hF : ∀ i : Fin (m + 1 + 1), ((if i = 0 then MvPolynomial.X 0 else if i = 1 then
      MvPolynomial.X 1 else 0 : MvPolynomial (Fin (n + 2 + 1)) ℂ)).IsHomogeneous 1 := by
    intro i
    split_ifs
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  have hE : ∀ v : Fin (n + 2 + 1) → ℂ, (fun i : Fin (m + 1 + 1) => MvPolynomial.eval v
      (if i = 0 then MvPolynomial.X 0 else if i = 1 then MvPolynomial.X 1 else 0 :
        MvPolynomial (Fin (n + 2 + 1)) ℂ)) = Lv n m v := by
    intro v
    funext i
    simp only [Lv]
    split_ifs <;> simp
  refine ⟨Uset n, fW n m, ?_, ?_, ?_, ?_⟩
  · refine ⟨{MvPolynomial.X 0, MvPolynomial.X 1}, ?_, ?_⟩
    · rintro P (rfl | rfl)
      · exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
      · exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
    · intro v hv
      rw [mem_U_iff]
      constructor
      · rintro (h | h)
        · exact ⟨MvPolynomial.X 0, by simp, by simpa using h⟩
        · exact ⟨MvPolynomial.X 1, by simp, by simpa using h⟩
      · rintro ⟨P, (rfl | rfl), h⟩
        · exact Or.inl (by simpa using h)
        · exact Or.inr (by simpa using h)
  · refine ⟨Pp n 0 (h02 n) 1, ?_⟩
    rw [Pp, mem_U_iff]
    left
    simp [gam, h02]
  · intro p hp
    refine ⟨1, fun i => if i = 0 then MvPolynomial.X 0 else if i = 1 then MvPolynomial.X 1 else 0,
      hF, ?_, ?_⟩
    · intro v hv hvp h
      have hp' := hp
      rw [← hvp, mem_U_iff] at hp'
      exact Lv_ne n m v hp' (by rw [← hE v]; exact h)
    · intro v hv hvU hF'
      rw [fW_mk n m v hv ((mem_U_iff n v hv).1 hvU), Projectivization.mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul, hE]⟩
  · rintro ⟨g, hg, hgU⟩
    have hP0 : ∀ t : ℂ, t ≠ 0 → hfun (m + 1) (g (Pp n 0 (h02 n) t)) = 1 := by
      intro t ht
      have hv : gam n 0 t 0 = t := by simp [gam, h02]
      have hU : Pp n 0 (h02 n) t ∈ Uset n := by
        rw [Pp, mem_U_iff]
        left
        rw [hv]
        exact ht
      rw [hgU _ hU, Pp, fW_mk n m _ _ (Or.inl (by rw [hv]; exact ht)), hfun_mk, Lv_gam0]
      have hs : ∑ i, ‖(t • e0 m) i‖ ^ 2 = ‖t‖ ^ 2 := by
        simp [e0, apply_ite]
      have hn : (t • e0 m) 0 = t := by simp [e0]
      rw [hs, hn]
      exact div_self (by positivity)
    have hP1 : ∀ t : ℂ, t ≠ 0 → hfun (m + 1) (g (Pp n 1 (h12 n) t)) = 0 := by
      intro t ht
      have hv : gam n 1 t 1 = t := by simp [gam, h12]
      have hU : Pp n 1 (h12 n) t ∈ Uset n := by
        rw [Pp, mem_U_iff]
        right
        rw [hv]
        exact ht
      rw [hgU _ hU, Pp, fW_mk n m _ _ (Or.inr (by rw [hv]; exact ht)), hfun_mk]
      have : Lv n m (gam n 1 t) 0 = 0 := by simp [Lv, gam, h02]
      rw [this]
      simp
    have c0 : Continuous (fun t : ℂ => hfun (m + 1) (g (Pp n 0 (h02 n) t))) :=
      (hfun_cont _).comp (hg.comp (Pp_cont n 0 (h02 n)))
    have c1 : Continuous (fun t : ℂ => hfun (m + 1) (g (Pp n 1 (h12 n) t))) :=
      (hfun_cont _).comp (hg.comp (Pp_cont n 1 (h12 n)))
    have q0 := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) c0
      (continuous_const (y := (1 : ℝ))) (fun t ht => hP0 t ht)
    have q1 := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) c1
      (continuous_const (y := (0 : ℝ))) (fun t ht => hP1 t ht)
    have hpt : Pp n 0 (h02 n) 0 = Pp n 1 (h12 n) 0 := by
      unfold Pp
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      funext i
      simp [gam]
    have a0 := congrFun q0 0
    have a1 := congrFun q1 0
    rw [hpt] at a0
    rw [a0] at a1
    exact one_ne_zero a1

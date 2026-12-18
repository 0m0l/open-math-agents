import OMAStatements.S_mo_90934

namespace OMA.P_mo_90934
open OMA.S_mo_90934

/-! ### Part 1: De Bruijn Shifting, Free Variables, and λI Closure -/
private theorem hasFree_shift_lt : ∀ (t : Term) (k c : Nat), k < c →
    hasFree k (shift 1 c t) = hasFree k t
  | .var n, k, c, hkc => by
    dsimp [shift]
    by_cases hnc : n < c
    · rw [if_pos hnc]
    · rw [if_neg hnc]; dsimp [hasFree]
      rw [beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr (by omega)]
  | .app t u, k, c, hkc => by
    dsimp [shift, hasFree]; rw [hasFree_shift_lt t k c hkc, hasFree_shift_lt u k c hkc]
  | .lam t, k, c, hkc => by
    dsimp [shift, hasFree]; exact hasFree_shift_lt t (k + 1) (c + 1) (by omega)
private theorem hasFree_shift_ge : ∀ (t : Term) (k c : Nat), c ≤ k →
    hasFree (k + 1) (shift 1 c t) = hasFree k t
  | .var n, k, c, hck => by
    dsimp [shift]
    by_cases hnc : n < c
    · rw [if_pos hnc]; dsimp [hasFree]
      rw [beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr (by omega)]
    · rw [if_neg hnc]; dsimp [hasFree]
      by_cases hnk : n = k
      · subst hnk; simp
      · rw [beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr hnk]
  | .app t u, k, c, hck => by
    dsimp [shift, hasFree]; rw [hasFree_shift_ge t k c hck, hasFree_shift_ge u k c hck]
  | .lam t, k, c, hck => by
    dsimp [shift, hasFree]; exact hasFree_shift_ge t (k + 1) (c + 1) (by omega)
private theorem isLambdaI_shift : ∀ (t : Term) (c : Nat), IsLambdaI t → IsLambdaI (shift 1 c t)
  | .var _, _, _ => by dsimp [shift]; split <;> trivial
  | .app t u, c, ⟨ht, hu⟩ => ⟨isLambdaI_shift t c ht, isLambdaI_shift u c hu⟩
  | .lam t, c, ⟨hf, ht⟩ =>
    ⟨by rw [hasFree_shift_lt t 0 (c + 1) (Nat.zero_lt_succ c)]; exact hf,
     isLambdaI_shift t (c + 1) ht⟩
private theorem hasFree_subst_lt : ∀ (t : Term) (k j : Nat) (s : Term), k < j →
    hasFree k t = true → hasFree k (subst j s t) = true
  | .var n, k, j, s, hkj, hf => by
    dsimp [hasFree] at hf; have hnk : n = k := beq_iff_eq.mp hf; subst hnk
    dsimp [subst]; rw [if_neg (by omega), if_neg (by omega)]; exact hf
  | .app t u, k, j, s, hkj, hf => by
    dsimp [hasFree] at hf; dsimp [subst, hasFree]
    cases (Bool.or_eq_true _ _).mp hf with
    | inl h => rw [hasFree_subst_lt t k j s hkj h]; rfl
    | inr h => rw [hasFree_subst_lt u k j s hkj h]; exact Bool.or_true _
  | .lam t, k, j, s, hkj, hf => by
    dsimp [hasFree] at hf; dsimp [subst, hasFree]
    exact hasFree_subst_lt t (k + 1) (j + 1) (shift 1 0 s) (by omega) hf
private theorem hasFree_subst_gt : ∀ (t : Term) (k j : Nat) (s : Term), j < k →
    hasFree k t = true → hasFree (k - 1) (subst j s t) = true
  | .var n, k, j, s, hjk, hf => by
    dsimp [hasFree] at hf; have hnk : n = k := beq_iff_eq.mp hf; subst hnk
    dsimp [subst]; rw [if_neg (by omega), if_pos hjk]; dsimp [hasFree]; exact beq_self_eq_true _
  | .app t u, k, j, s, hjk, hf => by
    dsimp [hasFree] at hf; dsimp [subst, hasFree]
    cases (Bool.or_eq_true _ _).mp hf with
    | inl h => rw [hasFree_subst_gt t k j s hjk h]; rfl
    | inr h => rw [hasFree_subst_gt u k j s hjk h]; exact Bool.or_true _
  | .lam t, k, j, s, hjk, hf => by
    dsimp [hasFree] at hf; dsimp [subst, hasFree]
    have h := hasFree_subst_gt t (k + 1) (j + 1) (shift 1 0 s) (by omega) hf
    have heq : k + 1 - 1 = k - 1 + 1 := by omega
    rw [heq] at h; exact h
private theorem hasFree_subst_arg : ∀ (t : Term) (j k : Nat) (s : Term),
    hasFree j t = true → hasFree k s = true → hasFree k (subst j s t) = true
  | .var n, j, k, s, hj, hk => by
    dsimp [hasFree] at hj; have hnj : n = j := beq_iff_eq.mp hj; subst hnj
    dsimp [subst]; rw [if_pos rfl]; exact hk
  | .app t u, j, k, s, hj, hk => by
    dsimp [hasFree] at hj; dsimp [subst, hasFree]
    cases (Bool.or_eq_true _ _).mp hj with
    | inl h => rw [hasFree_subst_arg t j k s h hk]; rfl
    | inr h => rw [hasFree_subst_arg u j k s h hk]; exact Bool.or_true _
  | .lam t, j, k, s, hj, hk => by
    dsimp [hasFree] at hj; dsimp [subst, hasFree]
    exact hasFree_subst_arg t (j + 1) (k + 1) (shift 1 0 s) hj
      (by rw [hasFree_shift_ge s k 0 (Nat.zero_le k)]; exact hk)
private theorem isLambdaI_subst : ∀ (t : Term) (j : Nat) (s : Term),
    IsLambdaI t → IsLambdaI s → IsLambdaI (subst j s t)
  | .var n, j, s, _, hs => by
    dsimp [subst]
    by_cases h1 : n = j
    · rw [if_pos h1]; exact hs
    · rw [if_neg h1]; by_cases h2 : j < n
      · rw [if_pos h2]; trivial
      · rw [if_neg h2]; trivial
  | .app t u, j, s, ⟨ht, hu⟩, hs => ⟨isLambdaI_subst t j s ht hs, isLambdaI_subst u j s hu hs⟩
  | .lam t, j, s, ⟨hf, ht⟩, hs =>
    ⟨hasFree_subst_lt t 0 (j + 1) (shift 1 0 s) (Nat.zero_lt_succ j) hf,
     isLambdaI_subst t (j + 1) (shift 1 0 s) ht (isLambdaI_shift s 0 hs)⟩
private theorem hasFree_betaStep {t u : Term} (hI : IsLambdaI t) (h : BetaStep t u) :
    ∀ k, hasFree k t = true → hasFree k u = true := by
  induction h with
  | beta body arg =>
    intro k hf; dsimp [hasFree] at hf
    cases (Bool.or_eq_true _ _).mp hf with
    | inl h1 => exact hasFree_subst_gt body (k + 1) 0 arg (Nat.zero_lt_succ k) h1
    | inr h2 => exact hasFree_subst_arg body 0 k arg hI.1.1 h2
  | appL _ ih =>
    intro k hf; dsimp [hasFree] at hf; dsimp [hasFree]
    cases (Bool.or_eq_true _ _).mp hf with
    | inl h1 => rw [ih hI.1 k h1]; rfl
    | inr h2 => rw [h2]; exact Bool.or_true _
  | appR _ ih =>
    intro k hf; dsimp [hasFree] at hf; dsimp [hasFree]
    cases (Bool.or_eq_true _ _).mp hf with
    | inl h1 => rw [h1]; rfl
    | inr h2 => rw [ih hI.2 k h2]; exact Bool.or_true _
  | lam _ ih => intro k hf; dsimp [hasFree] at hf; exact ih hI.2 (k + 1) hf
private theorem isLambdaI_betaStep {t u : Term} (hI : IsLambdaI t) (h : BetaStep t u) :
    IsLambdaI u := by
  induction h with
  | beta body arg => exact isLambdaI_subst body 0 arg hI.1.2 hI.2
  | appL _ ih => exact ⟨ih hI.1, hI.2⟩
  | appR _ ih => exact ⟨hI.1, ih hI.2⟩
  | lam hstep ih => exact ⟨hasFree_betaStep hI.2 hstep 0 hI.1, ih hI.2⟩
private theorem isLambdaI_betaStar {t u : Term} (hI : IsLambdaI t) (h : BetaStar t u) :
    IsLambdaI u := by
  induction h with | refl _ => exact hI | step hstep _ ih => exact ih (isLambdaI_betaStep hI hstep)

/-! ### Part 2: Non-Erasure Conservation in λI vs Erasure Counterexample in λK -/
private inductive BetaPlus : Term → Term → Prop where
  | single {t u : Term} : BetaStep t u → BetaPlus t u
  | step {t u v : Term} : BetaStep t u → BetaPlus u v → BetaPlus t v
private theorem betaStar_trans {t u v : Term} (h1 : BetaStar t u) (h2 : BetaStar u v) :
    BetaStar t v := by
  induction h1 with | refl _ => exact h2 | step hs _ ih => exact .step hs (ih h2)
private theorem betaPlus_to_star {t u : Term} (h : BetaPlus t u) : BetaStar t u := by
  induction h with | single hs => exact .step hs (.refl _) | step hs _ ih => exact .step hs ih
private theorem betaStar_plus {t u v : Term} (h1 : BetaStar t u) (h2 : BetaPlus u v) :
    BetaPlus t v := by
  induction h1 with | refl _ => exact h2 | step hs _ ih => exact .step hs (ih h2)
private theorem betaStep_star_to_plus {t u v : Term} (h1 : BetaStep t u) (h2 : BetaStar u v) :
    BetaPlus t v := by
  induction h2 generalizing t with
  | refl _ => exact .single h1
  | step hs _ ih => exact .step h1 (ih hs)
private theorem betaPlus_star {t u v : Term} (h1 : BetaPlus t u) (h2 : BetaStar u v) :
    BetaPlus t v := by
  induction h1 with
  | single hs => exact betaStep_star_to_plus hs h2
  | step hs _ ih => exact .step hs (ih h2)
private theorem betaStar_appL {t t' u : Term} (h : BetaStar t t') :
    BetaStar (.app t u) (.app t' u) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.appL hs) ih
private theorem betaStar_appR {t u u' : Term} (h : BetaStar u u') :
    BetaStar (.app t u) (.app t u') := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.appR hs) ih
private theorem betaStar_lam {t t' : Term} (h : BetaStar t t') :
    BetaStar (.lam t) (.lam t') := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.lam hs) ih
private theorem betaPlus_appL {t t' u : Term} (h : BetaPlus t t') :
    BetaPlus (.app t u) (.app t' u) := by
  induction h with | single hs => exact .single (.appL hs) | step hs _ ih => exact .step (.appL hs) ih
private theorem betaPlus_appR {t u u' : Term} (h : BetaPlus u u') :
    BetaPlus (.app t u) (.app t u') := by
  induction h with | single hs => exact .single (.appR hs) | step hs _ ih => exact .step (.appR hs) ih
private theorem betaPlus_lam {t t' : Term} (h : BetaPlus t t') :
    BetaPlus (.lam t) (.lam t') := by
  induction h with | single hs => exact .single (.lam hs) | step hs _ ih => exact .step (.lam hs) ih
private theorem shift_shift : ∀ (t : Term) (d c : Nat), d ≤ c →
    shift 1 (c + 1) (shift 1 d t) = shift 1 d (shift 1 c t)
  | .var n, d, c, hdc => by
    dsimp [shift]
    by_cases hnd : n < d
    · rw [if_pos hnd, if_pos (by omega)]; dsimp [shift]; rw [if_pos (by omega), if_pos hnd]
    · rw [if_neg hnd]; by_cases hnc : n < c
      · rw [if_pos hnc]; dsimp [shift]; rw [if_pos (by omega), if_neg hnd]
      · rw [if_neg hnc]; dsimp [shift]; rw [if_neg (by omega), if_neg (by omega)]
  | .app t u, d, c, hdc => by dsimp [shift]; rw [shift_shift t d c hdc, shift_shift u d c hdc]
  | .lam t, d, c, hdc => by dsimp [shift]; rw [shift_shift t (d + 1) (c + 1) (by omega)]
private theorem shift_subst : ∀ (t : Term) (j c : Nat) (s : Term), j ≤ c →
    shift 1 c (subst j s t) = subst j (shift 1 c s) (shift 1 (c + 1) t)
  | .var n, j, c, s, hjc => by
    dsimp [subst, shift]
    by_cases hnj : n = j
    · subst hnj; rw [if_pos rfl, if_pos (by omega)]; dsimp [subst]; rw [if_pos rfl]
    · rw [if_neg hnj]; by_cases hjn : j < n
      · rw [if_pos hjn]; by_cases hnc : n < c + 1
        · rw [if_pos hnc]; dsimp [shift, subst]; rw [if_pos (by omega), if_neg hnj, if_pos hjn]
        · rw [if_neg hnc]; dsimp [shift, subst]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          congr 1; omega
      · rw [if_neg hjn, if_pos (by omega)]; dsimp [shift, subst]
        rw [if_pos (by omega), if_neg hnj, if_neg hjn]
  | .app t u, j, c, s, hjc => by
    dsimp [subst, shift]; rw [shift_subst t j c s hjc, shift_subst u j c s hjc]
  | .lam t, j, c, s, hjc => by
    dsimp [subst, shift]
    rw [shift_subst t (j + 1) (c + 1) (shift 1 0 s) (by omega), shift_shift s 0 c (Nat.zero_le c)]
private theorem betaStep_shift {t u : Term} (h : BetaStep t u) :
    ∀ c, BetaStep (shift 1 c t) (shift 1 c u) := by
  induction h with
  | beta body arg =>
    intro c; dsimp [shift]; rw [shift_subst body 0 c arg (Nat.zero_le c)]; exact .beta _ _
  | appL _ ih => intro c; exact .appL (ih c)
  | appR _ ih => intro c; exact .appR (ih c)
  | lam _ ih => intro c; exact .lam (ih (c + 1))
private theorem betaStar_subst : ∀ (t : Term) (j : Nat) {s s' : Term}, BetaStep s s' →
    BetaStar (subst j s t) (subst j s' t)
  | .var n, j, s, s', hs => by
    dsimp [subst]
    by_cases h1 : n = j
    · rw [if_pos h1, if_pos h1]; exact .step hs (.refl _)
    · rw [if_neg h1, if_neg h1]; exact .refl _
  | .app t u, j, s, s', hs =>
    betaStar_trans (betaStar_appL (betaStar_subst t j hs)) (betaStar_appR (betaStar_subst u j hs))
  | .lam t, j, s, s', hs => betaStar_lam (betaStar_subst t (j + 1) (betaStep_shift hs 0))
private theorem betaPlus_subst : ∀ (t : Term) (j : Nat) {s s' : Term},
    hasFree j t = true → BetaStep s s' → BetaPlus (subst j s t) (subst j s' t)
  | .var n, j, s, s', hf, hs => by
    dsimp [hasFree] at hf; have hnj : n = j := beq_iff_eq.mp hf; subst hnj
    dsimp [subst]; rw [if_pos rfl, if_pos rfl]; exact .single hs
  | .app t u, j, s, s', hf, hs => by
    dsimp [hasFree] at hf; dsimp [subst]
    cases (Bool.or_eq_true _ _).mp hf with
    | inl ht => exact betaPlus_star (betaPlus_appL (betaPlus_subst t j ht hs)) (betaStar_appR (betaStar_subst u j hs))
    | inr hu => exact betaStar_plus (betaStar_appL (betaStar_subst t j hs)) (betaPlus_appR (betaPlus_subst u j hu hs))
  | .lam t, j, s, s', hf, hs =>
    betaPlus_lam (betaPlus_subst t (j + 1) hf (betaStep_shift hs 0))
private theorem sn_of_subst_aux : ∀ {u : Term}, SN u →
    ∀ {u' t s : Term} {j : Nat}, BetaStar u u' → u' = subst j s t → hasFree j t = true → SN s
  | _, .intro ih, _, t, s, j, hstar, rfl, hf =>
    .intro fun _ hs' =>
      match betaStar_plus hstar (betaPlus_subst t j hf hs') with
      | .single h1 => sn_of_subst_aux (ih _ h1) (.refl _) rfl hf
      | .step h1 hrest => sn_of_subst_aux (ih _ h1) (betaPlus_to_star hrest) rfl hf
private theorem lambdaI_no_erasure (t s : Term) (hI : IsLambdaI (.lam t)) (hnsn : ¬ SN s) :
    ¬ SN (subst 0 s t) :=
  fun hsn => hnsn (sn_of_subst_aux hsn (.refl _) rfl hI.1)
private theorem not_sn_of_loop {t : Term} (h : BetaStep t t) : ¬ SN t := by
  intro hsn
  have aux : ∀ u, SN u → u = t → False := by
    intro u hu; induction hu with | intro _ ih => intro heq; subst heq; exact ih _ h rfl
  exact aux t hsn rfl
private theorem erasingTerm_wn_not_sn : WN erasingTerm ∧ ¬ SN erasingTerm :=
  ⟨⟨.var 0, .step (.appL (.beta _ _)) (.step (.beta _ _) (.refl _)), fun _ h => nomatch h⟩,
   not_sn_of_loop (.appR (.beta _ _))⟩

/-! ### Part 3: Shifted Church Numerals and λI Arithmetic Without Erasure -/
private theorem hasFree_iterApp_0 : ∀ n, hasFree 0 (iterApp n (.var 1) (.var 0)) = true
  | 0 => rfl
  | n + 1 => by dsimp [iterApp, hasFree]; rw [hasFree_iterApp_0 n]; exact Bool.or_true _
private theorem hasFree_iterApp_1 : ∀ n, hasFree 1 (iterApp n (.var 1) (.var 0)) = true
  | 0 => rfl | _ + 1 => rfl
private theorem isLambdaI_iterApp : ∀ n, IsLambdaI (iterApp n (.var 1) (.var 0))
  | 0 => ⟨trivial, trivial⟩ | n + 1 => ⟨trivial, isLambdaI_iterApp n⟩
private theorem isLambdaI_posChurch (n : Nat) : IsLambdaI (posChurch n) :=
  ⟨hasFree_iterApp_1 n, hasFree_iterApp_0 n, isLambdaI_iterApp n⟩
private theorem shift_iterApp_closed : ∀ n c,
    shift 1 (c + 2) (iterApp n (.var 1) (.var 0)) = iterApp n (.var 1) (.var 0)
  | 0, _ => rfl
  | n + 1, c => by dsimp [iterApp, shift]; rw [shift_iterApp_closed n c]
private theorem shift_posChurch (n c : Nat) : shift 1 c (posChurch n) = posChurch n := by
  dsimp [posChurch, shift]; rw [shift_iterApp_closed n c]
private theorem subst_iterApp_closed : ∀ n j s,
    subst (j + 2) s (iterApp n (.var 1) (.var 0)) = iterApp n (.var 1) (.var 0)
  | 0, _, _ => rfl
  | n + 1, j, s => by
    dsimp [iterApp, subst]; rw [subst_iterApp_closed n j s]
private theorem subst_posChurch (n j : Nat) (s : Term) : subst j s (posChurch n) = posChurch n := by
  dsimp [posChurch, subst]; rw [subst_iterApp_closed n j _]
private theorem subst_shift_cancel : ∀ (t : Term) (j : Nat) (s : Term),
    subst j s (shift 1 j t) = t
  | .var n, j, s => by
    dsimp [shift]
    by_cases hnj : n < j
    · rw [if_pos hnj]; dsimp [subst]; rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hnj]; dsimp [subst]; rw [if_neg (by omega), if_pos (by omega)]
  | .app t u, j, s => by dsimp [shift, subst]; rw [subst_shift_cancel t j s, subst_shift_cancel u j s]
  | .lam t, j, s => by dsimp [shift, subst]; rw [subst_shift_cancel t (j + 1) (shift 1 0 s)]
private theorem subst_iterApp_1 : ∀ n f, subst 1 f (iterApp n (.var 1) (.var 0)) = iterApp n f (.var 0)
  | 0, _ => rfl | n + 1, f => by dsimp [iterApp, subst]; rw [subst_iterApp_1 n f]
private theorem subst_iterApp_0 : ∀ n f x,
    subst 0 x (iterApp n (shift 1 0 f) (.var 0)) = iterApp n f x
  | 0, f, x => by dsimp [iterApp, subst]; rw [subst_shift_cancel f 0 x]
  | n + 1, f, x => by dsimp [iterApp, subst]; rw [subst_shift_cancel f 0 x, subst_iterApp_0 n f x]
private theorem posChurch_beta (n : Nat) (f x : Term) :
    BetaStar (.app (.app (posChurch n) f) x) (iterApp n f x) := by
  apply BetaStar.step (.appL (.beta _ _)); dsimp [subst]; rw [subst_iterApp_1]
  apply BetaStar.step (.beta _ _); rw [subst_iterApp_0]; exact .refl _
private theorem iterApp_I_beta : ∀ n t, BetaStar (iterApp n I_term t) t
  | 0, _ => .step (.beta _ _) (.refl _) | n + 1, t => .step (.beta _ _) (iterApp_I_beta n t)
private theorem constI_beta (c n : Nat) : BetaStar (.app (constI c) (posChurch n)) (posChurch c) := by
  apply BetaStar.step (.beta _ _); dsimp [subst]; rw [subst_posChurch c 0]
  have hI : subst 0 (posChurch n) I_term = I_term := rfl
  rw [hI]; exact betaStar_trans (posChurch_beta n I_term (posChurch c)) (iterApp_I_beta n (posChurch c))
private theorem succI_beta (n : Nat) : BetaStar (.app succI (posChurch n)) (posChurch (n + 1)) := by
  apply BetaStar.step (.beta _ _); dsimp [subst]; rw [shift_posChurch, shift_posChurch]
  exact betaStar_lam (betaStar_lam (betaStar_appR (posChurch_beta n (.var 1) (.var 0))))
private theorem iterApp_add : ∀ m n f x, iterApp m f (iterApp n f x) = iterApp (m + n + 1) f x
  | 0, n, _, _ => by dsimp [iterApp]; rw [Nat.zero_add]
  | m + 1, n, f, x => by
    dsimp [iterApp]; rw [iterApp_add m n f x]
    have : m + n + 1 = m + 1 + n := by omega
    rw [this]
private theorem addI_beta (m n : Nat) :
    BetaStar (.app (.app addI (posChurch m)) (posChurch n)) (posChurch (m + n + 1)) := by
  apply BetaStar.step (.appL (.beta _ _))
  dsimp [subst]; rw [shift_posChurch, shift_posChurch, shift_posChurch]
  apply BetaStar.step (.beta _ _)
  dsimp [subst]; rw [subst_posChurch, shift_posChurch, shift_posChurch]
  refine betaStar_lam (betaStar_lam (betaStar_trans
    (betaStar_appR (posChurch_beta n (.var 1) (.var 0))) ?_))
  rw [← iterApp_add m n (.var 1) (.var 0)]
  exact posChurch_beta m (.var 1) (iterApp n (.var 1) (.var 0))

end OMA.P_mo_90934

open OMA.S_mo_90934 OMA.P_mo_90934 in
theorem OMA.solution : type_of% @OMA.S_mo_90934.main :=
  ⟨⟨⟨rfl, trivial⟩, (fun h => by cases h.2.1), (fun h => by cases h.1), isLambdaI_posChurch⟩,
   fun _ _ hI h => isLambdaI_betaStar hI h,
   ⟨lambdaI_no_erasure, erasingTerm_wn_not_sn⟩,
   ⟨fun c => ⟨rfl, ⟨trivial, ⟨rfl, trivial⟩⟩, isLambdaI_posChurch c⟩,
    constI_beta,
    ⟨rfl, rfl, rfl, trivial, ⟨trivial, trivial⟩, trivial⟩,
    succI_beta,
    ⟨rfl, rfl, rfl, rfl, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩,
    addI_beta⟩⟩

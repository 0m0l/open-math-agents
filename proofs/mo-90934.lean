import OMAStatements.S_mo_90934
import Mathlib

open OMA.S_mo_90934
namespace OMA.P_mo_90934

@[simp] lemma sh_iter (d c n : Nat) (f x : Term) :
    shift d c (iterApp n f x) = iterApp n (shift d c f) (shift d c x) := by
  induction n <;> simp_all [iterApp, shift]
@[simp] lemma su_iter (j n : Nat) (s f x : Term) :
    subst j s (iterApp n f x) = iterApp n (subst j s f) (subst j s x) := by
  induction n <;> simp_all [iterApp, subst]
lemma shfree (d c k : Nat) (t : Term) :
    hasFree (if k < c then k else k+d) (shift d c t) = hasFree k t := by
  induction t generalizing c k with
  | var n =>
    simp only [shift]
    split <;> split <;> simp [hasFree, Nat.beq_eq_true_eq] <;> omega
  | app t u ih iu => simp [shift, hasFree, ih, iu]
  | lam t ih =>
    simp only [shift, hasFree]
    have he : (if k < c then k else k+d) + 1 =
        (if k+1 < c+1 then k+1 else k+1+d) := by split <;> split <;> omega
    rw [he, ih]
lemma shI (t : Term) (d c : Nat) : IsLambdaI t → IsLambdaI (shift d c t) := by
  induction t generalizing c with
  | var n => simp [shift, IsLambdaI]; split <;> trivial
  | app t u ih iu => simp_all [shift, IsLambdaI]
  | lam t ih =>
    intro h
    obtain ⟨h0,h1⟩ := h
    exact ⟨by simpa using (shfree d (c+1) 0 t).trans h0, ih _ h1⟩
lemma sukeep (t s : Term) (j k : Nat) :
    hasFree (if k < j then k else k+1) t = true →
    hasFree k (subst j s t) = true := by
  induction t generalizing j k s with
  | var n =>
    simp only [hasFree, Nat.beq_eq_true_eq]
    intro h
    subst n
    by_cases hk : k < j
    · simp [hk, subst, hasFree, show k ≠ j by omega, show ¬ j < k by omega]
    · simp [hk, subst, hasFree, show k+1 ≠ j by omega, show j < k+1 by omega]
  | app t u ih iu =>
    simp only [hasFree, subst, Bool.or_eq_true]
    exact Or.imp (ih s j k) (iu s j k)
  | lam t ih =>
    simp only [hasFree, subst]
    have he : (if k < j then k else k+1) + 1 =
        (if k+1 < j+1 then k+1 else k+1+1) := by split <;> split <;> omega
    rw [he]
    exact ih _ _ _
lemma suinsert (t s : Term) (j k : Nat) :
    hasFree j t = true → hasFree k s = true → hasFree k (subst j s t) = true := by
  induction t generalizing j k s with
  | var n =>
    simp only [hasFree, Nat.beq_eq_true_eq, subst]
    intro h hs
    subst n
    simpa using hs
  | app t u ih iu =>
    simp only [hasFree, subst, Bool.or_eq_true]
    intro h hs
    exact h.elim (fun h => Or.inl (ih s j k h hs)) (fun h => Or.inr (iu s j k h hs))
  | lam t ih =>
    simp only [hasFree, subst]
    intro h hs
    apply ih _ _ _ h
    simpa using (shfree 1 0 k s).trans hs
lemma suI (t s : Term) (j : Nat) : IsLambdaI t → IsLambdaI s → IsLambdaI (subst j s t) := by
  induction t generalizing j s with
  | var n => simp only [subst]; intro _ hs; split <;> (try split) <;> simp_all [IsLambdaI]
  | app t u ih iu => simp_all [subst, IsLambdaI]
  | lam t ih =>
    intro h hs
    obtain ⟨h0,h1⟩ := h
    exact ⟨sukeep t _ (j+1) 0 (by simpa using h0), ih _ _ h1 (shI s 1 0 hs)⟩
lemma betaI {t u : Term} (h : BetaStep t u) (ht : IsLambdaI t) :
    IsLambdaI u ∧ ∀ k, hasFree k t = true → hasFree k u = true := by
  induction h with
  | beta t s =>
    obtain ⟨⟨hb,ht⟩,hs⟩ := ht
    refine ⟨suI t s 0 ht hs, ?_⟩
    intro k hk
    simp only [hasFree, Bool.or_eq_true] at hk
    exact hk.elim (fun h => sukeep t s 0 k (by simpa using h)) (suinsert t s 0 k hb)
  | appL h ih =>
    obtain ⟨ht,hu⟩ := ht
    obtain ⟨ht',hf⟩ := ih ht
    exact ⟨⟨ht',hu⟩, fun k => by simpa only [hasFree,Bool.or_eq_true] using Or.imp (hf k) id⟩
  | appR h ih =>
    obtain ⟨ht,hu⟩ := ht
    obtain ⟨hu',hf⟩ := ih hu
    exact ⟨⟨ht,hu'⟩, fun k => by simpa only [hasFree,Bool.or_eq_true] using Or.imp id (hf k)⟩
  | lam h ih =>
    obtain ⟨hf,ht⟩ := ht
    obtain ⟨ht',hf'⟩ := ih ht
    exact ⟨⟨hf' 0 hf,ht'⟩, fun k => hf' (k+1)⟩
lemma starI {t u : Term} (h : BetaStar t u) : IsLambdaI t → IsLambdaI u := by
  induction h with
  | refl => exact id
  | step h _ ih => exact fun ht => ih (betaI h ht).1

lemma shsh (t : Term) (d a b : Nat) (hab : a ≤ b) :
    shift d (b+1) (shift 1 a t) = shift 1 a (shift d b t) := by
  induction t generalizing a b with
  | var n => simp only [shift]; split <;> split <;> simp only [shift] <;>
      split <;> (try split) <;> (try simp_all) <;> omega
  | app t u ih iu => simp [shift, ih a b hab, iu a b hab]
  | lam t ih => simp [shift, ih (a+1) (b+1) (by omega), Nat.add_assoc]
lemma shsu (t s : Term) (d c j : Nat) (hj : j ≤ c) :
    shift d c (subst j s t) = subst j (shift d c s) (shift d (c+1) t) := by
  induction t generalizing s c j with
  | var n =>
    by_cases h : n = j
    · subst n
      simp [subst, shift, show j < c+1 by omega]
    · by_cases hn : n < j
      · simp [subst, shift, h, show ¬ j < n by omega, show n < c by omega,
          show n < c+1 by omega]
      · by_cases hc : n < c+1
        · simp [subst, shift, h, hc, show j < n by omega, show n-1 < c by omega]
        · simp [subst, shift, h, hc, show j < n by omega, show ¬ n-1 < c by omega,
            show n+d ≠ j by omega, show j < n+d by omega]
          omega
  | app t u ih iu => simp [shift, subst, ih s c j hj, iu s c j hj]
  | lam t ih =>
    simp only [shift,subst]
    rw [ih _ _ _ (by omega), shsh s d 0 c (by omega)]
lemma shbeta {t u : Term} (h : BetaStep t u) (d c : Nat) :
    BetaStep (shift d c t) (shift d c u) := by
  induction h generalizing c with
  | beta t s => rw [shsu t s d c 0 (by omega)]; exact BetaStep.beta _ _
  | appL h ih => exact BetaStep.appL (ih c)
  | appR h ih => exact BetaStep.appR (ih c)
  | lam h ih => exact BetaStep.lam (ih (c+1))
lemma snsim (f : Term → Term) (hf : ∀ t u, BetaStep t u → BetaStep (f t) (f u))
    (t : Term) (h : SN (f t)) : SN t := by
  generalize he : f t = v at h
  induction h generalizing t with
  | intro hs ih =>
    constructor
    intro u hu
    exact ih (f u) (he ▸ hf t u hu) u rfl
lemma sninsert (t s : Term) (j : Nat) :
    hasFree j t = true → SN (subst j s t) → SN s := by
  induction t generalizing s j with
  | var n => simp only [hasFree, Nat.beq_eq_true_eq]; intro h; subst n; simp [subst]
  | app t u ih iu =>
    simp only [hasFree, subst, Bool.or_eq_true]
    intro h hs
    exact h.elim
      (fun h => ih s j h (snsim (fun v => Term.app v (subst j s u)) (fun _ _ => BetaStep.appL) _ hs))
      (fun h => iu s j h (snsim (Term.app (subst j s t)) (fun _ _ => BetaStep.appR) _ hs))
  | lam t ih =>
    simp only [hasFree, subst]
    intro h hs
    exact snsim (shift 1 0) (fun _ _ h => shbeta h 1 0) s
      (ih _ _ h (snsim Term.lam (fun _ _ => BetaStep.lam) _ hs))
lemma tr {t u v : Term} (h : BetaStar t u) (h' : BetaStar u v) : BetaStar t v := by
  induction h with
  | refl => exact h'
  | step h _ ih => exact BetaStar.step h (ih h')
lemma al {t u : Term} (h : BetaStar t u) (v : Term) : BetaStar (.app t v) (.app u v) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.appL h) ih
lemma ar {t u : Term} (h : BetaStar t u) (v : Term) : BetaStar (.app v t) (.app v u) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.appR h) ih
lemma lm {t u : Term} (h : BetaStar t u) : BetaStar (.lam t) (.lam u) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.lam h) ih
lemma one (t s : Term) : BetaStar (.app (.lam t) s) (subst 0 s t) :=
  .step (.beta t s) (.refl _)
lemma nI (n : Nat) : IsLambdaI (posChurch n) := by
  have hi : hasFree 0 (iterApp n (.var 1) (.var 0)) = true ∧
      hasFree 1 (iterApp n (.var 1) (.var 0)) = true ∧
      IsLambdaI (iterApp n (.var 1) (.var 0)) := by
    induction n <;> simp_all [iterApp, hasFree, IsLambdaI]
  exact ⟨hi.2.1,hi.1,hi.2.2⟩
lemma omstep : BetaStep omega omega := by
  exact BetaStep.beta _ _
lemma notself {t : Term} (h : SN t) : ¬ BetaStep t t := by
  induction h with
  | intro hs ih => exact fun h => ih _ h h
lemma erase : WN erasingTerm ∧ ¬ SN erasingTerm := by
  refine ⟨⟨.var 0, ?_, fun _ h => by cases h⟩, ?_⟩
  · exact .step (.appL (.beta _ _)) (.step (.beta _ _) (.refl _))
  · intro h
    exact notself h (.appR omstep)
lemma numvars (n : Nat) (x : Term) :
    BetaStar (.app (.app (posChurch n) (.var 1)) x) (iterApp n (.var 1) x) := by
  apply tr (al (one _ _) x)
  simp [posChurch, subst, shift]
  simpa [subst] using one (iterApp n (.var 2) (.var 0)) x
lemma iterId (n : Nat) (x : Term) : BetaStar (iterApp n I_term x) x := by
  induction n with
  | zero => exact one (.var 0) x
  | succ n ih => exact tr (ar ih I_term) (one (.var 0) x)
lemma constRed (c n : Nat) : BetaStar (.app (constI c) (posChurch n)) (posChurch c) := by
  apply tr (one _ _)
  simp [constI, posChurch, I_term, subst, shift]
  apply tr (al (one _ _) _)
  simp [subst, shift]
  apply tr (one _ _)
  simp [subst, shift]
  exact iterId n (posChurch c)
lemma succRed (n : Nat) : BetaStar (.app succI (posChurch n)) (posChurch (n+1)) := by
  apply tr (one _ _)
  simp [succI, subst, shift, posChurch]
  exact lm (lm (ar (numvars n (.var 0)) (.var 1)))
lemma iterConcat (m n : Nat) (f x : Term) :
    iterApp m f (iterApp n f x) = iterApp (m+n+1) f x := by
  induction m with
  | zero => simp [iterApp]
  | succ m ih =>
    rw [show m+1+n+1 = (m+n+1)+1 by omega]
    simp only [iterApp, ih]
lemma addRed (m n : Nat) :
    BetaStar (.app (.app addI (posChurch m)) (posChurch n)) (posChurch (m+n+1)) := by
  apply tr (al (one _ _) _)
  simp [addI, subst, shift, posChurch]
  apply tr (one _ _)
  simp [subst, shift]
  apply lm
  apply lm
  rw [← iterConcat]
  exact tr (ar (numvars n (.var 0)) (.app (posChurch m) (.var 1))) (numvars m _)
end OMA.P_mo_90934
open OMA.P_mo_90934

theorem OMA.solution : type_of% @OMA.S_mo_90934.main := by
  refine ⟨⟨?_,?_,?_,nI⟩, (fun _ _ h b => starI b h), ⟨?_,erase⟩,
      ⟨?_,constRed,?_,succRed,?_,addRed⟩⟩
  · simp [I_term,IsLambdaI,hasFree]
  · simp [K_term,IsLambdaI,hasFree]
  · simp [churchZero,IsLambdaI,hasFree]
  · intro t s ht hs hn
    exact hs (sninsert t s 0 ht.1 hn)
  · intro c
    exact ⟨rfl,⟨trivial,by simp [I_term,IsLambdaI,hasFree]⟩,nI c⟩
  · simp [succI,IsLambdaI,hasFree]
  · simp [addI,IsLambdaI,hasFree]

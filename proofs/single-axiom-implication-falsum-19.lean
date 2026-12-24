import OMAStatements.S_single_axiom_implication_falsum_19

/-!
# Disproof of completeness of the 17-symbol C/f candidate F17

We prove that `F17 = CCCCCpqfrsCCspCtp` is not a single axiom for classical `{C, f}`
propositional logic under substitution and modus ponens. By Theorem 2 of Fitelson and
Walsh (2026), it follows that Meredith's 19-symbol `{C, f}` single axioms and A7-A12 are
shortest in `{C, f}` under condensed detachment (and substitution + modus ponens).

## Proof overview
We define a syntactic inductive family `InS : F → Prop` consisting of six formula schemata
`b1`-`b6` together with two closure rules:
  - `pad`:  `InS t → InS (C x t)`
  - `lift`: `InS t → InS (C (C t d) (C e d))`

Every substitution instance of `F17` matches `b4`. By strong induction on formula size,
`InS` is closed under modus ponens (`ins_mp`): every non-trivial interaction of `b1`-`b6`
with `InS` either produces another member of `InS` directly or is impossible by structural
occurs-check / right-child shape (`InS.right_is_imp`). Since every member of `InS` has the
form `C u (C v w)`, the classical `{C, f}` tautology `C (v 0) (v 0)` does not lie in `InS`
and is therefore not derivable from `F17`.
-/

namespace OMA.S_single_axiom_implication_falsum_19

private def fsize : F → Nat
  | .v _ => 1
  | .k => 1
  | .N a => 1 + fsize a
  | .C a b => 1 + fsize a + fsize b

private theorem fsize_pos : ∀ t : F, 1 ≤ fsize t
  | .v _ => Nat.le_refl 1
  | .k => Nat.le_refl 1
  | .N a => Nat.le_add_right 1 (fsize a)
  | .C _ _ => by simp [fsize]; omega

private inductive InS : F → Prop
  | b1 (a b c : F) :
      InS (F.C (F.C a b) (F.C c (F.C a b)))
  | b2 (a b c : F) :
      InS (F.C a (F.C (F.C b a) (F.C c a)))
  | b3 (a b c d e : F) :
      InS (F.C (F.C (F.C a (F.C (F.C (F.C b c) .k) d)) b) (F.C e b))
  | b4 (a b c d e : F) :
      InS (F.C (F.C (F.C (F.C (F.C a b) .k) c) d) (F.C (F.C d a) (F.C e a)))
  | b5 (a b c d e : F) :
      InS (F.C (F.C (F.C (F.C a b) (F.C c b)) (F.C b d)) (F.C e (F.C b d)))
  | b6 (a b c d e g : F) :
      InS (F.C (F.C (F.C (F.C a (F.C (F.C (F.C b c) .k) d))
                         (F.C e (F.C (F.C (F.C b c) .k) d))) b) (F.C g b))
  | pad {t : F} (x : F) :
      InS t → InS (F.C x t)
  | lift {t : F} (d e : F) :
      InS t → InS (F.C (F.C t d) (F.C e d))

private theorem InS.is_imp {t : F} (h : InS t) : ∃ u v, t = F.C u v := by
  cases h <;> exact ⟨_, _, rfl⟩

private theorem InS.right_is_imp {t : F} (h : InS t) : ∃ u v w, t = F.C u (F.C v w) := by
  cases h with
  | pad x ht =>
    have ⟨v, w, hv⟩ := ht.is_imp
    subst hv
    exact ⟨x, v, w, rfl⟩
  | _ => exact ⟨_, _, _, rfl⟩

private theorem InS.f17_sub (s : Nat → F) : InS (F17.sub s) := by
  simpa [F17, F.sub] using InS.b4 (s 0) (s 1) (s 2) (s 3) (s 4)

private theorem ins_mp_aux :
    ∀ (n : Nat) {a b : F}, fsize (F.C a b) ≤ n → InS (F.C a b) → InS a → InS b
  | 0, a, b, hle, _, _ => by
    have := fsize_pos a
    have := fsize_pos b
    simp [fsize] at hle
  | n + 1, _, _, hle, hcab, ha => by
    match hcab with
    | .b1 _ _ c1 =>
      exact InS.pad c1 ha
    | .b2 a1 b1 c1 =>
      exact InS.pad (F.C b1 a1) (InS.pad c1 ha)
    | .pad _ ht =>
      exact ht
    | .lift (t := t) d e ht =>
      have hsub : fsize (F.C t d) ≤ n := by
        have h1 := fsize_pos e
        have h2 := fsize_pos d
        simp [fsize] at hle ⊢
        omega
      exact InS.pad e (ins_mp_aux n hsub ha ht)
    | .b3 _ _ _ _ e1 =>
      cases ha with
      | pad _ hb => exact InS.pad e1 hb
    | .b4 a1 b1 c1 _ e1 =>
      match ha with
      | .pad _ hd => exact InS.lift a1 e1 hd
      | .b1 _ _ z => exact InS.b3 z a1 b1 c1 e1
      | .b2 _ y z => exact InS.b6 y a1 b1 c1 z e1
      | .b4 a2 b2 _ _ e2 => exact InS.b5 c1 a2 e2 b2 e1
      | .lift _ _ ht2 =>
        have ⟨u, v, w, hu⟩ := ht2.right_is_imp
        cases hu
    | .b5 a1 b1 c1 _ e1 =>
      match ha with
      | .pad _ hbd => exact InS.pad e1 hbd
      | .b1 _ _ _ => exact InS.pad e1 (InS.b2 b1 a1 c1)
      | .b5 _ _ c2 _ _ => exact InS.pad e1 (InS.b1 c2 c1 c1)
      | .lift _ _ ht2 =>
        have ⟨u, v, w, hu⟩ := ht2.right_is_imp
        cases hu
        exact InS.pad e1 (InS.b1 v w c1)
    | .b6 _ _ _ _ _ g1 =>
      cases ha with
      | pad _ hb => exact InS.pad g1 hb

private theorem ins_mp {a b : F} (h1 : InS (F.C a b)) (h2 : InS a) : InS b :=
  ins_mp_aux (fsize (F.C a b)) (Nat.le_refl _) h1 h2

private theorem thm_imp_ins {a : F} (h : Thm F17 a) : InS a := by
  induction h with
  | ax s => exact InS.f17_sub s
  | mp _ _ ih1 ih2 => exact ins_mp ih1 ih2

private theorem disproof_aux : ¬ (∀ a : F, a.noN → (∀ e, a.val false e = true) → Thm F17 a) := by
  intro hcomp
  have hthm : Thm F17 (F.C (.v 0) (.v 0)) := by
    apply hcomp
    · exact ⟨trivial, trivial⟩
    · intro e
      simp [F.val]
  have hins := thm_imp_ins hthm
  have ⟨u, v, w, h⟩ := hins.right_is_imp
  cases h

end OMA.S_single_axiom_implication_falsum_19

theorem OMA.disproof : ¬ (type_of% @OMA.S_single_axiom_implication_falsum_19.main) :=
  OMA.S_single_axiom_implication_falsum_19.disproof_aux

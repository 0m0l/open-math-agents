import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3`:
shows that random-access bit update (`setBit`) and indexed bounded loops (`forIdx`)
belong to the full algebra.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

open BitstringEncoding
open List (replicate zipWith foldr foldl tail reverse take drop headD)

private def InFull (G : List Bool → List Bool) : Prop :=
  ∀ P : (List Bool → List Bool) → Prop,
    P (fun x => x) → P (fun _ => []) → (∀ b, P (fun x => b :: x)) → P tail → P delimit →
    P (fun x => (undelimit x).elim [] Prod.fst) → P (fun x => (undelimit x).elim [] Prod.snd) →
    P (fun x => replicate (x.length * x.length) false) → (∀ l, P (fun _ => l)) →
    P (fun x => [headD x false]) → P reverse →
    P (fun x => take (x.length / 2) x) → P (fun x => drop (x.length / 2) x) →
    P (fun x => [foldl xor false x]) →
    (∀ f b, P f → P b → P (fun x => take (b x).length (f x))) →
    (∀ f b, P f → P b → P (fun x => drop (b x).length (f x))) →
    (∀ c t e, P c → P t → P e → P (fun x => if headD (c x) false then t x else e x)) →
    (∀ b c, P b → P (fun x => replicate (b x).length c)) →
    (∀ f, P f → P (fun x => (f x).map not)) →
    (∀ f g, P f → P g → P (fun x => zipWith xor (f x) (g x))) →
    (∀ f g, P f → P g → P (fun x => zipWith and (f x) (g x))) →
    (∀ f, P f → P (fun x => [foldl or false (f x)])) →
    (∀ f, P f → P (fun x => [foldl and true (f x)])) →
    (∀ it b s bd, P it → P b → P s → P bd → P (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) (it x))) →
    (∀ n b s bd, P n → P b → P s → P bd → P (fun x => Nat.iterate (fun a => take (bd x).length (s (delimit a ++ x))) (n x).length (take (bd x).length (b x)))) →
    (∀ g f, P g → P f → P (fun x => g (f x))) →
    (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
    (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) → P G

private lemma full_congr {f g : List Bool → List Bool} (h : ∀ x, f x = g x)
    (hf : InFull f) : InFull g := by
  have hfg : f = g := funext h
  subst hfg
  exact hf

private lemma full_nil : InFull (fun _ => []) :=
  fun _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_cons (b : Bool) : InFull (fun x => b :: x) :=
  fun _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a b

private lemma full_tail : InFull tail :=
  fun _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_del : InFull delimit :=
  fun _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_uf : InFull (fun x => (undelimit x).elim [] Prod.fst) :=
  fun _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_us : InFull (fun x => (undelimit x).elim [] Prod.snd) :=
  fun _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_const (l : List Bool) : InFull (fun _ => l) :=
  fun _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a l

private lemma full_head : InFull (fun x => [headD x false]) :=
  fun _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_takeLen {f b} (hf : InFull f) (hb : InFull b) :
    InFull (fun x => take (b x).length (f x)) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    tk f b
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_dropLen {f b} (hf : InFull f) (hb : InFull b) :
    InFull (fun x => drop (b x).length (f x)) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    dr f b
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_cond {c t e} (hc : InFull c) (ht : InFull t) (he : InFull e) :
    InFull (fun x => if headD (c x) false then t x else e x) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    cnd c t e
      (hc P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_rep {b} (hb : InFull b) (c : Bool) :
    InFull (fun x => replicate (b x).length c) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    rep b c
      (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_any {f} (hf : InFull f) : InFull (fun x => [foldl or false (f x)]) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    anyf f
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_iter {n b s bd} (hn : InFull n) (hb : InFull b) (hs : InFull s)
    (hbd : InFull bd) :
    InFull (fun x => Nat.iterate (fun a => take (bd x).length (s (delimit a ++ x)))
      (n x).length (take (bd x).length (b x))) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    it n b s bd
      (hn P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hs P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hbd P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_comp {g f} (hg : InFull g) (hf : InFull f) :
    InFull (fun x => g (f x)) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    cmp g f
      (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_app {f g} (hf : InFull f) (hg : InFull g) :
    InFull (fun x => f x ++ g x) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    app f g
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma foldl_or_true : ∀ l : List Bool, foldl or true l = true
  | [] => rfl
  | b :: l => by
    rw [List.foldl_cons]
    cases b <;> exact foldl_or_true l

private lemma foldl_or_replicate_true : ∀ n : ℕ,
    foldl or false (replicate n true) = decide (0 < n)
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.foldl_cons, Bool.false_or, foldl_or_true]
    simp

private lemma set_eq_take_drop : ∀ (l : List Bool) (n : ℕ) (a : Bool),
    take n l ++ (if 0 < (drop n l).length then [a] else []) ++ tail (drop n l) = l.set n a
  | [], n, a => by cases n <;> simp
  | x :: l, 0, a => by simp
  | x :: l, n + 1, a => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append,
      List.append_assoc]
    congr 1
    simpa [List.append_assoc] using set_eq_take_drop l n a

private lemma full_setBit {v i b} (hv : InFull v) (hi : InFull i) (hb : InFull b) :
    InFull (fun x => (v x).set (i x).length (headD (b x) false)) := by
  let rest := full_dropLen hv hi
  let mid := full_cond (full_any (full_rep rest true)) (full_comp full_head hb) full_nil
  refine full_congr (fun x => ?_) (full_app (full_app (full_takeLen hv hi) mid) (full_comp full_tail rest))
  rw [List.headD_cons, foldl_or_replicate_true]
  simp only [decide_eq_true_eq]
  exact set_eq_take_drop (v x) (i x).length (headD (b x) false)

private lemma take_self_of_le : ∀ (l : List Bool) {n : ℕ}, l.length ≤ n → take n l = l
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | _ :: l, n + 1, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    simp only [List.take_succ_cons, take_self_of_le l h]

private lemma iterate_succ_eq {α : Type*} (f : α → α) (n : ℕ) (a : α) :
    Nat.iterate f (n + 1) a = f (Nat.iterate f n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

private lemma full_forIdx {n b s bd} (hn : InFull n) (hb : InFull b) (hs : InFull s)
    (hbd : InFull bd) :
    InFull (fun x => (List.range (n x).length).foldl
      (fun a i => take (bd x).length (s (delimit (replicate i false) ++ delimit a ++ x)))
      (take (bd x).length (b x))) := by
  let bd' := full_app (full_comp full_del hn) (full_app (full_const [false, false]) hbd)
  let init := full_app (full_comp full_del full_nil) (full_takeLen hb hbd)
  let z_state := full_uf
  let z_x := full_us
  let z_ctr := full_comp full_uf z_state
  let z_pay := full_comp full_us z_state
  let new_ctr := full_comp (full_cons false) z_ctr
  let new_pay := full_takeLen
    (full_comp hs (full_app (full_comp full_del z_ctr) (full_app (full_comp full_del z_pay) z_x)))
    (full_comp hbd z_x)
  let step := full_app (full_comp full_del new_ctr) new_pay
  refine full_congr (fun x => ?_) (full_comp full_us (full_iter hn init step bd'))
  let N := (n x).length
  let B := (bd x).length
  let Bd := (delimit (n x) ++ ([false, false] ++ bd x)).length
  let pay0 := take B (b x)
  let G : List Bool → ℕ → List Bool := fun a i =>
    take B (s (delimit (replicate i false) ++ delimit a ++ x))
  let F : List Bool → List Bool := fun st =>
    take Bd (delimit (false :: (undelimit st).elim [] Prod.fst) ++
      take B (s (delimit ((undelimit st).elim [] Prod.fst) ++
        (delimit ((undelimit st).elim [] Prod.snd) ++ x))))
  have hBd : Bd = 2 * N + 3 + B := by
    simp only [Bd, N, B, List.length_append, length_delimit, List.length_cons,
      List.length_nil]
    omega
  have hinit : take Bd (delimit [] ++ pay0) = delimit (replicate 0 false) ++ pay0 := by
    apply take_self_of_le
    simp only [List.length_append, length_delimit, List.length_nil, hBd]
    have : pay0.length ≤ B := List.length_take_le B (b x)
    omega
  have hinv : ∀ k ≤ N,
      Nat.iterate F k (delimit (replicate 0 false) ++ pay0) =
        delimit (replicate k false) ++ (List.range k).foldl G pay0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_eq, ih (Nat.le_of_succ_le hk)]
      dsimp [F]
      simp only [undelimit_delimit, Option.elim_some]
      have hlen : (delimit (false :: replicate k false) ++
          take B (s (delimit (replicate k false) ++ (delimit ((List.range k).foldl G pay0) ++ x)))).length ≤ Bd := by
        simp only [List.length_append, length_delimit, List.length_cons, List.length_replicate,
          List.length_take, hBd]
        omega
      rw [take_self_of_le _ hlen, ← List.replicate_succ, List.range_succ, List.foldl_append]
      simp [G, List.append_assoc]
  have hstep_eq : ∀ st,
      take Bd (delimit (false :: (undelimit ((undelimit (delimit st ++ x)).elim [] Prod.fst)).elim [] Prod.fst) ++
        take (bd ((undelimit (delimit st ++ x)).elim [] Prod.snd)).length
          (s (delimit ((undelimit ((undelimit (delimit st ++ x)).elim [] Prod.fst)).elim [] Prod.fst) ++
            (delimit ((undelimit ((undelimit (delimit st ++ x)).elim [] Prod.fst)).elim [] Prod.snd) ++
            (undelimit (delimit st ++ x)).elim [] Prod.snd)))) = F st := by
    intro st
    simp [F, B, undelimit_delimit]
  have hiter_eq : ∀ k st,
      Nat.iterate (fun st => take Bd (delimit (false :: (undelimit ((undelimit (delimit st ++ x)).elim [] Prod.fst)).elim [] Prod.fst) ++
        take (bd ((undelimit (delimit st ++ x)).elim [] Prod.snd)).length
          (s (delimit ((undelimit ((undelimit (delimit st ++ x)).elim [] Prod.fst)).elim [] Prod.fst) ++
            (delimit ((undelimit ((undelimit (delimit st ++ x)).elim [] Prod.fst)).elim [] Prod.snd) ++
            (undelimit (delimit st ++ x)).elim [] Prod.snd))))) k st =
      Nat.iterate F k st := by
    intro k
    induction k with
    | zero => intro st; rfl
    | succ k ih => intro st; rw [iterate_succ_eq, iterate_succ_eq, ih st, hstep_eq]
  have hfinal := hinv N le_rfl
  change (undelimit (Nat.iterate _ N (take Bd (delimit [] ++ pay0)))).elim [] Prod.snd = _
  rw [hiter_eq, hinit, hfinal, undelimit_delimit, Option.elim_some]

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  refine ⟨?_, ?_⟩
  · intro v i b hv hi hb
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.full_setBit hv hi hb
  · intro n b s bd hn hb hs hbd
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.full_forIdx hn hb hs hbd

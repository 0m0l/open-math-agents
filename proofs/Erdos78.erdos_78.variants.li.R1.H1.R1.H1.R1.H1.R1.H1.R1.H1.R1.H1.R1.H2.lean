import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`:
shows that unary-length comparison (`lenLe`), multiplication (`lenMul`),
division (`lenDiv`), and modulo (`lenMod`) belong to the full algebra.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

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

private lemma full_id : InFull (fun x => x) :=
  fun _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_nil : InFull (fun _ => []) :=
  fun _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_cons (b : Bool) : InFull (fun x => b :: x) :=
  fun _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a b

private lemma full_del : InFull delimit :=
  fun _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_uf : InFull (fun x => (undelimit x).elim [] Prod.fst) :=
  fun _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_us : InFull (fun x => (undelimit x).elim [] Prod.snd) :=
  fun _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_sq : InFull (fun x => replicate (x.length * x.length) false) :=
  fun _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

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

private lemma full_not {f} (hf : InFull f) : InFull (fun x => (f x).map not) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    mp f
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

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

private lemma full_lenLe {f g} (hf : InFull f) (hg : InFull g) :
    InFull (fun x => [decide ((f x).length ≤ (g x).length)]) := by
  refine full_congr (fun x => ?_) (full_not (full_any (full_rep (full_dropLen hf hg) true)))
  simp only [List.length_drop, foldl_or_replicate_true, List.map_cons, List.map_nil]
  by_cases h : (f x).length ≤ (g x).length
  · have h0 : (f x).length - (g x).length = 0 := Nat.sub_eq_zero_of_le h
    simp [h, h0]
  · have hpos : 0 < (f x).length - (g x).length := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
    simp [h, hpos]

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

private lemma full_lenMul {f g} (hf : InFull f) (hg : InFull g) :
    InFull (fun x => replicate ((f x).length * (g x).length) false) := by
  let bd := full_comp full_sq (full_app hf hg)
  let step := full_app full_uf (full_comp (full_rep hg false) full_us)
  refine full_congr (fun x => ?_) (full_iter hf full_nil step bd)
  let B := ((f x ++ g x).length * (f x ++ g x).length)
  have hbd_len : (f x).length * (g x).length ≤ B := by
    simp only [B, List.length_append]
    nlinarith
  have hiter : ∀ k ≤ (f x).length,
      Nat.iterate (fun a => take B (a ++ replicate (g x).length false)) k [] =
        replicate (k * (g x).length) false := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_eq, ih (Nat.le_of_succ_le hk)]
      have hlen : (replicate (k * (g x).length) false ++ replicate (g x).length false).length ≤ B := by
        simp only [List.length_append, List.length_replicate]
        calc k * (g x).length + (g x).length = (k + 1) * (g x).length := by ring
          _ ≤ (f x).length * (g x).length := Nat.mul_le_mul_right _ hk
          _ ≤ B := hbd_len
      rw [take_self_of_le _ hlen, ← List.replicate_add]
      congr 1
      ring
  have hfinal := hiter (f x).length le_rfl
  change Nat.iterate (fun a => take (replicate B false).length
      ((undelimit (delimit a ++ x)).elim [] Prod.fst ++
        replicate (g ((undelimit (delimit a ++ x)).elim [] Prod.snd)).length false))
      (f x).length (take (replicate B false).length []) = _
  simpa [undelimit_delimit] using hfinal

private lemma full_divmodCore {f g} (hf : InFull f) (hg : InFull g) :
    InFull (fun x =>
      let A := (f x).length
      let B := (g x).length
      if B = 0 then [] else
        delimit (replicate (A % B) false) ++ replicate (A / B) false) := by
  let bd := full_app (full_comp full_del (full_rep hf false)) (full_rep hf false)
  let init := full_comp full_del (full_rep hf false)
  let z_a := full_uf
  let z_x := full_us
  let z_rem := full_comp full_uf z_a
  let z_quot := full_comp full_us z_a
  let z_g := full_comp hg z_x
  let z_cond := full_lenLe z_g z_rem
  let z_then := full_app (full_comp full_del (full_dropLen (full_rep z_rem false) z_g))
    (full_comp (full_cons false) z_quot)
  let z_else := full_app (full_comp full_del z_rem) z_quot
  let step := full_cond z_cond z_then z_else
  let core := full_iter hf init step bd
  let isZero := full_lenLe hg full_nil
  refine full_congr (fun x => ?_) (full_cond isZero full_nil core)
  let Bd := (delimit (replicate (f x).length false) ++ replicate (f x).length false).length
  by_cases hB : (g x).length = 0
  · change (if decide ((g x).length ≤ ([]: List Bool).length) = true then [] else _) = _
    simp [hB]
  · have hBpos : 0 < (g x).length := Nat.pos_of_ne_zero hB
    have hle : ¬ ((g x).length ≤ ([]: List Bool).length) := by simp [hB]
    change (if decide ((g x).length ≤ ([]: List Bool).length) = true then [] else _) = _
    simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, hB]
    let A := (f x).length
    let B := (g x).length
    have hBd : Bd = 3 * A + 1 := by
      simp only [Bd, A, List.length_append, length_delimit, List.length_replicate]
      omega
    let F : List Bool → List Bool := fun a =>
      take Bd (if decide (B ≤ ((undelimit a).elim [] Prod.fst).length) = true then
        delimit (drop B (replicate ((undelimit a).elim [] Prod.fst).length false)) ++
          false :: (undelimit a).elim [] Prod.snd
      else
        delimit ((undelimit a).elim [] Prod.fst) ++ (undelimit a).elim [] Prod.snd)
    have hinit : take Bd (delimit (replicate A false)) =
        delimit (replicate A false) ++ replicate 0 false := by
      simp only [List.replicate_zero, List.append_nil]
      apply take_self_of_le
      simp only [length_delimit, List.length_replicate, hBd]
      omega
    have hinv : ∀ k ≤ A,
        Nat.iterate F k (delimit (replicate A false) ++ replicate 0 false) =
          delimit (replicate (A - min k (A / B) * B) false) ++ replicate (min k (A / B)) false := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_eq, ih (Nat.le_of_succ_le hk)]
        dsimp [F]
        simp only [undelimit_delimit, Option.elim_some, List.length_replicate]
        by_cases hlt : k < A / B
        · have hmink : min k (A / B) = k := Nat.min_eq_left hlt.le
          have hmink1 : min (k + 1) (A / B) = k + 1 := Nat.min_eq_left hlt
          have hdiv_mul : (k + 1) * B ≤ A :=
            (Nat.mul_le_mul_right B hlt).trans (Nat.div_mul_le_self A B)
          have hle' : B ≤ A - k * B := by
            have : (k + 1) * B = k * B + B := by ring
            omega
          simp only [hmink, hmink1, hle', decide_true, ↓reduceIte, List.drop_replicate,
            List.replicate_succ]
          have hlen : (delimit (replicate (A - k * B - B) false) ++
              false :: replicate k false).length ≤ Bd := by
            simp only [List.length_append, length_delimit, List.length_cons,
              List.length_replicate, hBd]
            have : k ≤ A := by omega
            omega
          rw [take_self_of_le _ hlen]
          have hsub : A - k * B - B = A - (k + 1) * B := by
            have : (k + 1) * B = k * B + B := by ring
            omega
          rw [hsub, ← List.replicate_succ]
        · have hge : A / B ≤ k := Nat.le_of_not_lt hlt
          have hmink : min k (A / B) = A / B := Nat.min_eq_right hge
          have hmink1 : min (k + 1) (A / B) = A / B := Nat.min_eq_right (Nat.le_succ_of_le hge)
          have hrem : A - A / B * B = A % B := by
            have hdm := Nat.div_add_mod A B
            rw [Nat.mul_comm] at hdm
            omega
          have hnle : ¬ (B ≤ A - A / B * B) := by
            rw [hrem]
            exact Nat.not_le_of_gt (Nat.mod_lt A hBpos)
          simp only [hmink, hmink1, hnle, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hlen : (delimit (replicate (A - A / B * B) false) ++
              replicate (A / B) false).length ≤ Bd := by
            simp only [List.length_append, length_delimit, List.length_replicate, hBd]
            have hq : A / B ≤ A := Nat.div_le_self A B
            omega
          rw [take_self_of_le _ hlen]
    have hq_le : A / B ≤ A := Nat.div_le_self A B
    have hfinal := hinv A le_rfl
    rw [Nat.min_eq_right hq_le] at hfinal
    have hrem : A - A / B * B = A % B := by
      have hdm := Nat.div_add_mod A B
      rw [Nat.mul_comm] at hdm
      omega
    rw [hrem] at hfinal
    have hstep_eq : ∀ a,
        take Bd (if headD [decide ((g ((undelimit (delimit a ++ x)).elim [] Prod.snd)).length ≤
            ((undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.fst).length)] false then
          delimit (drop (g ((undelimit (delimit a ++ x)).elim [] Prod.snd)).length
            (replicate ((undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.fst).length false)) ++
          false :: (undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.snd
        else
          delimit ((undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.fst) ++
            (undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.snd) = F a := by
      intro a
      simp [F, undelimit_delimit, headD, B]
    have hiter_eq : ∀ k a,
        Nat.iterate (fun a => take Bd (if headD [decide ((g ((undelimit (delimit a ++ x)).elim [] Prod.snd)).length ≤
            ((undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.fst).length)] false then
          delimit (drop (g ((undelimit (delimit a ++ x)).elim [] Prod.snd)).length
            (replicate ((undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.fst).length false)) ++
          false :: (undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.snd
        else
          delimit ((undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.fst) ++
            (undelimit ((undelimit (delimit a ++ x)).elim [] Prod.fst)).elim [] Prod.snd)) k a =
        Nat.iterate F k a := by
      intro k
      induction k with
      | zero => intro a; rfl
      | succ k ih => intro a; rw [iterate_succ_eq, iterate_succ_eq, ih a, hstep_eq]
    change Nat.iterate _ A (take Bd (delimit (replicate A false))) = _
    rw [hiter_eq, hinit]
    exact hfinal

private lemma full_lenDiv {f g} (hf : InFull f) (hg : InFull g) :
    InFull (fun x => replicate ((f x).length / (g x).length) false) := by
  refine full_congr (fun x => ?_) (full_comp full_us (full_divmodCore hf hg))
  by_cases hB : (g x).length = 0
  · simp [hB, undelimit]
  · simp [hB, undelimit_delimit]

private lemma full_lenMod {f g} (hf : InFull f) (hg : InFull g) :
    InFull (fun x => replicate ((f x).length % (g x).length) false) := by
  refine full_congr (fun x => ?_)
    (full_cond (full_lenLe hg full_nil) (full_rep hf false)
      (full_comp full_uf (full_divmodCore hf hg)))
  by_cases hB : (g x).length = 0
  · have hle : (g x).length ≤ ([]: List Bool).length := by simp [hB]
    change (if decide ((g x).length ≤ ([]: List Bool).length) = true then _ else _) = _
    simp [hB]
  · have hle : ¬ ((g x).length ≤ ([]: List Bool).length) := by simp [hB]
    change (if decide ((g x).length ≤ ([]: List Bool).length) = true then _ else _) = _
    simp [hB, undelimit_delimit]

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.full_lenLe hf hg
  · intro f g hf hg
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.full_lenMul hf hg
  · intro f g hf hg
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.full_lenDiv hf hg
  · intro f g hf hg
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.full_lenMod hf hg

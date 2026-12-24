import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4`:
shows that binary/unary conversions (`unaryToBin` and `binToUnaryBound`)
belong to the full algebra.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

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

private lemma full_tail : InFull tail :=
  fun _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_uf : InFull (fun x => (undelimit x).elim [] Prod.fst) :=
  fun _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_const (l : List Bool) : InFull (fun _ => l) :=
  fun _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a l

private lemma full_head : InFull (fun x => [headD x false]) :=
  fun _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_rev : InFull reverse :=
  fun _ _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma full_cond {c t e} (hc : InFull c) (ht : InFull t) (he : InFull e) :
    InFull (fun x => if headD (c x) false then t x else e x) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    cnd c t e
      (hc P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_zxor {f g} (hf : InFull f) (hg : InFull g) :
    InFull (fun x => zipWith xor (f x) (g x)) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    zx f g
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_zand {f g} (hf : InFull f) (hg : InFull g) :
    InFull (fun x => zipWith and (f x) (g x)) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
    za f g
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
      (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)

private lemma full_iterFoldr {it b s bd} (hit : InFull it) (hb : InFull b) (hs : InFull s)
    (hbd : InFull bd) :
    InFull (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x)))
      (take (bd x).length (b x)) (it x)) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it' cmp app br =>
    fr it b s bd
      (hit P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it' cmp app br)
      (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it' cmp app br)
      (hs P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it' cmp app br)
      (hbd P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it' cmp app br)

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

private def incBits : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incBits t

private lemma incBits_eq_bits_succ (n : ℕ) : incBits (Nat.bits n) = Nat.bits (n + 1) := by
  induction n using Nat.binaryRec' with
  | zero => simp [incBits]
  | bit b m hm ih =>
    rw [Nat.bits_append_bit m b hm]
    cases b
    · have hval : Nat.bit false m = 2 * m := Nat.bit_val false m
      rw [hval]
      simp [incBits, Nat.bit1_bits]
    · have hval : Nat.bit true m = 2 * m + 1 := Nat.bit_val true m
      rw [hval]
      simp only [incBits, ih]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h2, Nat.bit0_bits (m + 1) hne]

private lemma length_bits_le (n : ℕ) : (Nat.bits n).length ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m hm ih =>
    rw [Nat.bits_append_bit m b hm, List.length_cons]
    cases b
    · have hm0 : m ≠ 0 := fun h => by simp [h] at hm
      have hval : Nat.bit false m = 2 * m := Nat.bit_val false m
      rw [hval]
      omega
    · have hval : Nat.bit true m = 2 * m + 1 := Nat.bit_val true m
      rw [hval]
      omega

private def incStep (c : Bool) (st : List Bool) : List Bool :=
  (c && headD st false) :: xor c (headD st false) :: tail st

private lemma foldr_incStep_inv : ∀ (ys : List Bool) (carry : Bool) (out : List Bool),
    let res := foldr incStep (carry :: out) (reverse ys)
    (if headD res false then true :: tail res else tail res) =
      reverse (if carry then incBits ys else ys) ++ out ∧
    res.length = out.length + ys.length + 1
  | [], carry, out => by
    cases carry <;> simp [incBits, headD]
  | b :: t, carry, out => by
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hstep : incStep b (carry :: out) = (b && carry) :: (xor b carry :: out) := by
      simp [incStep, headD]
    rw [hstep]
    have ih := foldr_incStep_inv t (b && carry) (xor b carry :: out)
    constructor
    · rw [ih.1]
      cases carry <;> cases b <;> simp [incBits, List.append_assoc]
    · rw [ih.2]
      simp [List.length_cons]
      omega

private lemma full_incBits : InFull incBits := by
  let bd := full_app full_id (full_const [false, false])
  let init := full_const [true]
  let z_c := full_head
  let z_st := full_comp full_uf full_tail
  let z_carry := full_comp full_head z_st
  let z_out := full_comp full_tail z_st
  let step := full_app (full_zand z_c z_carry) (full_app (full_zxor z_c z_carry) z_out)
  let loop := full_comp (full_iterFoldr full_rev init step bd) full_id
  let finish := full_cond full_head (full_comp (full_cons true) full_tail) full_tail
  refine full_congr (fun l => ?_) (full_comp full_rev (full_comp finish loop))
  let B := (l ++ [false, false]).length
  have hB : B = l.length + 2 := by simp [B]
  have hfold : ∀ (ys : List Bool) (st : List Bool),
      st ≠ [] → st.length + ys.length ≤ B →
      foldr (fun c a => take B (incStep c a)) (take B st) ys = foldr incStep st ys := by
    intro ys
    induction ys with
    | nil =>
      intro st _ hlen
      simp only [List.foldr_nil]
      exact take_self_of_le st hlen
    | cons c ys ih =>
      intro st hne_st hlen
      rw [List.foldr_cons, List.foldr_cons, ih st hne_st (by simp only [List.length_cons] at hlen; omega)]
      apply take_self_of_le
      have hinc : ∀ (u : Bool) (v : List Bool), v ≠ [] → (incStep u v).length = v.length + 1 := by
        intro u v hv
        cases v with
        | nil => exact (hv rfl).elim
        | cons _ _ => simp [incStep]
      have hbound : ∀ (zs : List Bool) (v : List Bool),
          v ≠ [] → foldr incStep v zs ≠ [] ∧ (foldr incStep v zs).length ≤ v.length + zs.length := by
        intro zs
        induction zs with
        | nil => intro v hv; simp [hv]
        | cons u zs ihz =>
          intro v hv
          rw [List.foldr_cons]
          have h1 := ihz v hv
          have hne : incStep u (foldr incStep v zs) ≠ [] := by simp [incStep]
          exact ⟨hne, (hinc u _ h1.1).le.trans (by simp only [List.length_cons]; omega)⟩
      have h1 := hbound ys st hne_st
      calc (incStep c (foldr incStep st ys)).length
          ≤ (foldr incStep st ys).length + 1 := (hinc c _ h1.1).le
        _ ≤ st.length + ys.length + 1 := by omega
        _ = st.length + (c :: ys).length := by simp only [List.length_cons]; omega
        _ ≤ B := hlen
  have hstep_eq : ∀ (c : Bool) (a : List Bool),
      zipWith and [(c :: delimit a ++ l).headD false]
          [((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).headD false] ++
        (zipWith xor [(c :: delimit a ++ l).headD false]
            [((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).headD false] ++
          ((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).tail) = incStep c a := by
    intro c a
    simp [incStep, undelimit_delimit, headD]
  have hcore : foldr (fun c a => take B
      (zipWith and [(c :: delimit a ++ l).headD false]
          [((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).headD false] ++
        (zipWith xor [(c :: delimit a ++ l).headD false]
            [((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).headD false] ++
          ((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).tail)))
      (take B [true]) (reverse l) = foldr incStep [true] (reverse l) := by
    have heq : foldr (fun c a => take B
        (zipWith and [(c :: delimit a ++ l).headD false]
            [((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).headD false] ++
          (zipWith xor [(c :: delimit a ++ l).headD false]
              [((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).headD false] ++
            ((undelimit (c :: delimit a ++ l).tail).elim [] Prod.fst).tail)))
        (take B [true]) (reverse l) =
        foldr (fun c a => take B (incStep c a)) (take B [true]) (reverse l) := by
      clear hfold
      induction (reverse l) with
      | nil => rfl
      | cons c t ih =>
        rw [List.foldr_cons, List.foldr_cons, ih, hstep_eq]
    rw [heq]
    exact hfold (reverse l) [true] (by simp) (by simp [hB]; omega)
  have hinv := (foldr_incStep_inv l true []).1
  dsimp only [B] at hcore
  rw [List.headD_cons, hcore, hinv]
  simp

private lemma full_unaryToBin {f} (hf : InFull f) :
    InFull (fun x => Nat.bits (f x).length) := by
  let bd := full_app hf (full_const [false])
  let step := full_comp full_incBits full_uf
  refine full_congr (fun x => ?_) (full_iter hf full_nil step bd)
  let N := (f x).length
  let B := (f x ++ [false]).length
  have hB : B = N + 1 := by simp [B, N]
  have hinv : ∀ k ≤ N,
      Nat.iterate (fun a => take B (incBits ((undelimit (delimit a ++ x)).elim [] Prod.fst))) k (take B []) =
        Nat.bits k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_eq, ih (Nat.le_of_succ_le hk)]
      simp only [undelimit_delimit, Option.elim_some, incBits_eq_bits_succ]
      apply take_self_of_le
      exact (length_bits_le (k + 1)).trans (by omega)
  exact hinv N le_rfl

private lemma full_binToUnaryBound {b bd} (hb : InFull b) (hbd : InFull bd) :
    InFull (fun x => replicate
      (min (foldr (fun bit a => 2 * a + if bit then 1 else 0) 0 (b x)) (bd x).length) false) := by
  let z_a := full_comp full_uf full_tail
  let step := full_cond full_head
    (full_app (full_app z_a z_a) (full_const [false]))
    (full_app z_a z_a)
  refine full_congr (fun x => ?_) (full_iterFoldr hb full_nil step hbd)
  let B := (bd x).length
  have hstep_eq : ∀ (c : Bool) (a : List Bool),
      (if headD [c] false = true then
        (undelimit (c :: delimit a ++ x).tail).elim [] Prod.fst ++
          (undelimit (c :: delimit a ++ x).tail).elim [] Prod.fst ++ [false]
      else
        (undelimit (c :: delimit a ++ x).tail).elim [] Prod.fst ++
          (undelimit (c :: delimit a ++ x).tail).elim [] Prod.fst) =
      if c then a ++ a ++ [false] else a ++ a := by
    intro c a
    cases c <;> simp [undelimit_delimit, headD]
  have hfold : ∀ (l : List Bool),
      foldr (fun c a => take B
        (if headD [c] false = true then
          (undelimit (c :: delimit a ++ x).tail).elim [] Prod.fst ++
            (undelimit (c :: delimit a ++ x).tail).elim [] Prod.fst ++ [false]
        else
          (undelimit (c :: delimit a ++ x).tail).elim [] Prod.fst ++
            (undelimit (c :: delimit a ++ x).tail).elim [] Prod.fst)) (take B []) l =
        replicate (min (foldr (fun bit a => 2 * a + if bit then 1 else 0) 0 l) B) false := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.foldr_cons, List.foldr_cons, ih, hstep_eq]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [← List.replicate_add, List.take_replicate]
        congr 1
        omega
      · simp only [↓reduceIte]
        have h1 : ([false] : List Bool) = replicate 1 false := rfl
        rw [h1, ← List.replicate_add, ← List.replicate_add, List.take_replicate]
        congr 1
        omega
  exact hfold (b x)

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  refine ⟨?_, ?_⟩
  · intro f hf
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4.full_unaryToBin hf
  · intro b bd hb hbd
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4.full_binToUnaryBound hb hbd

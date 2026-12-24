import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`:
shows that all derived bitvector combinators (`const`, `head`, `reverse`, `halfTake`,
`halfDrop`, `halfXor`, `halfAnd`, `parity`, `takeLen`, `dropLen`, `cond`) belong
to Cobham's base `PolyFn` class.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open BitstringEncoding

private def InPolyFn (G : List Bool → List Bool) : Prop :=
  ∀ P : (List Bool → List Bool) → Prop,
    P (fun x => x) →
    P (fun _ => []) →
    (∀ b : Bool, P (fun x => b :: x)) →
    P List.tail →
    P delimit →
    P (fun x => (undelimit x).elim [] Prod.fst) →
    P (fun x => (undelimit x).elim [] Prod.snd) →
    P (fun x => List.replicate (x.length * x.length) false) →
    (∀ g f, P g → P f → P (fun x => g (f x))) →
    (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
    (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
    (∀ base step bound, P base → P step → P bound →
      P (fun x => x.foldr (fun b acc =>
        (step (b :: delimit acc ++ x)).take (bound x).length)
        ((base x).take (bound x).length))) →
    P G

private lemma poly_congr {f g : List Bool → List Bool} (h : ∀ x, f x = g x)
    (hf : InPolyFn f) : InPolyFn g := by
  have hfg : f = g := funext h
  subst hfg
  exact hf

private lemma poly_id : InPolyFn (fun x => x) :=
  fun _ h _ _ _ _ _ _ _ _ _ _ _ => h

private lemma poly_nil : InPolyFn (fun _ => []) :=
  fun _ _ h _ _ _ _ _ _ _ _ _ _ => h

private lemma poly_cons (b : Bool) : InPolyFn (fun x => b :: x) :=
  fun _ _ _ h _ _ _ _ _ _ _ _ _ => h b

private lemma poly_tail : InPolyFn List.tail :=
  fun _ _ _ _ h _ _ _ _ _ _ _ _ => h

private lemma poly_del : InPolyFn delimit :=
  fun _ _ _ _ _ h _ _ _ _ _ _ _ => h

private lemma poly_uf : InPolyFn (fun x => (undelimit x).elim [] Prod.fst) :=
  fun _ _ _ _ _ _ h _ _ _ _ _ _ => h

private lemma poly_us : InPolyFn (fun x => (undelimit x).elim [] Prod.snd) :=
  fun _ _ _ _ _ _ _ h _ _ _ _ _ => h

private lemma poly_comp {g f} (hg : InPolyFn g) (hf : InPolyFn f) :
    InPolyFn (fun x => g (f x)) :=
  fun P a b c d e u v s cmp app br rec =>
    cmp g f (hg P a b c d e u v s cmp app br rec) (hf P a b c d e u v s cmp app br rec)

private lemma poly_app {f g} (hf : InPolyFn f) (hg : InPolyFn g) :
    InPolyFn (fun x => f x ++ g x) :=
  fun P a b c d e u v s cmp app br rec =>
    app f g (hf P a b c d e u v s cmp app br rec) (hg P a b c d e u v s cmp app br rec)

private lemma poly_br {t e} (ht : InPolyFn t) (he : InPolyFn e) :
    InPolyFn (fun x => if x.headD false then t x else e x) :=
  fun P a b c d e' u v s cmp app br rec =>
    br t e (ht P a b c d e' u v s cmp app br rec) (he P a b c d e' u v s cmp app br rec)

private lemma poly_rec {base step bound} (hb : InPolyFn base) (hs : InPolyFn step)
    (hbd : InPolyFn bound) :
    InPolyFn (fun x => x.foldr (fun b acc =>
      (step (b :: delimit acc ++ x)).take (bound x).length)
      ((base x).take (bound x).length)) :=
  fun P a b c d e u v s cmp app br rec =>
    rec base step bound
      (hb P a b c d e u v s cmp app br rec)
      (hs P a b c d e u v s cmp app br rec)
      (hbd P a b c d e u v s cmp app br rec)

private lemma poly_const (l : List Bool) : InPolyFn (fun _ => l) := by
  induction l with
  | nil => exact poly_nil
  | cons b l ih => exact poly_comp (poly_cons b) ih

private lemma poly_head : InPolyFn (fun x => [x.headD false]) := by
  refine poly_congr (fun x => ?_) (poly_br (poly_const [true]) (poly_const [false]))
  cases x.headD false <;> rfl

private lemma poly_cond {c t e} (hc : InPolyFn c) (ht : InPolyFn t) (he : InPolyFn e) :
    InPolyFn (fun x => if (c x).headD false then t x else e x) := by
  refine poly_congr (fun x => ?_)
    (poly_comp (poly_br (poly_comp ht poly_tail) (poly_comp he poly_tail))
      (poly_app (poly_comp poly_head hc) poly_id))
  cases (c x).headD false <;> simp

private lemma take_self_of_le : ∀ (l : List Bool) {n : ℕ}, l.length ≤ n → l.take n = l
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | a :: l, n + 1, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    simp only [List.take_succ_cons, take_self_of_le l h]

private lemma poly_takeLen {f b} (hf : InPolyFn f) (hb : InPolyFn b) :
    InPolyFn (fun x => (f x).take (b x).length) := by
  refine poly_congr (fun x => ?_) (poly_rec hf (poly_comp poly_uf poly_tail) hb)
  have aux (xs : List Bool) :
      xs.foldr (fun a acc => ((undelimit (a :: delimit acc ++ x).tail).elim [] Prod.fst).take (b x).length)
        ((f x).take (b x).length) = (f x).take (b x).length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.foldr_cons, ih]
      simp only [List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some]
      exact take_self_of_le _ (by simp)
  exact aux x

private lemma poly_reverse : InPolyFn List.reverse := by
  refine poly_congr (fun x => ?_)
    (poly_rec poly_nil (poly_app (poly_comp poly_uf poly_tail) poly_head) poly_id)
  have aux (xs : List Bool) (hx : xs.length ≤ x.length) :
      xs.foldr (fun a acc => (((undelimit (a :: delimit acc ++ x).tail).elim [] Prod.fst) ++
        [(a :: delimit acc ++ x).headD false]).take x.length) ([].take x.length) = xs.reverse := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.length_cons] at hx
      rw [List.foldr_cons, ih (by omega)]
      simp only [List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some,
        List.headD_cons, List.reverse_cons]
      exact take_self_of_le _ (by simp; omega)
  exact aux x le_rfl

private lemma foldr_xor_eq_foldl (xs : List Bool) (c : Bool) :
    xs.foldr xor c = xs.foldl xor c := by
  have hcomm : ∀ (l : List Bool) (u v : Bool), l.foldl xor (xor u v) = xor u (l.foldl xor v) := by
    intro l
    induction l with
    | nil => intro u v; rfl
    | cons a l ih =>
      intro u v
      simp only [List.foldl_cons]
      rw [show xor (xor u v) a = xor u (xor v a) by cases u <;> cases v <;> cases a <;> rfl]
      exact ih u (xor v a)
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldr_cons, List.foldl_cons]
    rw [ih, Bool.xor_comm c a, hcomm xs a c]

private lemma poly_parity : InPolyFn (fun x => [x.foldl xor false]) := by
  let stepFn := poly_cond poly_id
    (poly_cond (poly_comp poly_uf poly_tail) (poly_const [false]) (poly_const [true]))
    (poly_cond (poly_comp poly_uf poly_tail) (poly_const [true]) (poly_const [false]))
  refine poly_congr (fun x => ?_) (poly_rec (poly_const [false]) stepFn (poly_const [false]))
  have aux (xs : List Bool) :
      xs.foldr (fun b acc =>
        (if (b :: delimit acc ++ x).headD false then
          if ((undelimit (b :: delimit acc ++ x).tail).elim [] Prod.fst).headD false then [false] else [true]
        else
          if ((undelimit (b :: delimit acc ++ x).tail).elim [] Prod.fst).headD false then [true] else [false]).take
          ([false] : List Bool).length)
        (([false] : List Bool).take ([false] : List Bool).length) = [xs.foldr xor false] := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [List.foldr_cons, ih]
      simp only [List.cons_append, List.headD_cons, List.tail_cons, undelimit_delimit,
        Option.elim_some, List.length_singleton, List.foldr_cons]
      cases b <;> cases xs.foldr xor false <;> rfl
  rw [aux x, foldr_xor_eq_foldl]

private lemma headD_delimit_append (l r : List Bool) :
    (delimit l ++ r).headD false = decide (l ≠ []) := by
  cases l <;> simp [delimit]

private lemma drop_tail_eq : ∀ (l : List Bool) (k : ℕ), (l.drop k).tail = l.drop (k + 1)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: l, k + 1 => by simp [drop_tail_eq l k]

private lemma poly_dropLen {f b} (hf : InPolyFn f) (hb : InPolyFn b) :
    InPolyFn (fun x => (f x).drop (b x).length) := by
  let accFn := poly_comp poly_uf poly_tail
  let stepFn := poly_cond accFn
    (poly_app (poly_comp poly_del (poly_comp poly_tail (poly_comp poly_uf accFn)))
      (poly_comp poly_tail (poly_comp poly_us accFn)))
    accFn
  let recFn := poly_rec
    (poly_app (poly_comp poly_del poly_us) poly_uf)
    stepFn
    (poly_app (poly_comp poly_del poly_us) (poly_comp poly_del poly_uf))
  let fullFn := poly_comp poly_us (poly_comp recFn (poly_app (poly_comp poly_del hf) hb))
  refine poly_congr (fun x => ?_) fullFn
  let y := delimit (f x) ++ b x
  have huy : undelimit y = some (f x, b x) := undelimit_delimit (f x) (b x)
  have hlenBnd : ((delimit (b x)).length + (delimit (f x)).length) =
      (delimit ((undelimit y).elim [] Prod.snd) ++ delimit ((undelimit y).elim [] Prod.fst)).length := by
    simp [huy]
  have aux (ys : List Bool) :
      ys.foldr (fun a acc =>
        (if (a :: delimit acc ++ y).tail |> undelimit |>.elim [] Prod.fst |>.headD false then
          delimit ((undelimit ((undelimit (a :: delimit acc ++ y).tail).elim [] Prod.fst)).elim [] Prod.fst).tail ++
            ((undelimit ((undelimit (a :: delimit acc ++ y).tail).elim [] Prod.fst)).elim [] Prod.snd).tail
        else (undelimit (a :: delimit acc ++ y).tail).elim [] Prod.fst).take
          (delimit ((undelimit y).elim [] Prod.snd) ++ delimit ((undelimit y).elim [] Prod.fst)).length)
        ((delimit ((undelimit y).elim [] Prod.snd) ++ (undelimit y).elim [] Prod.fst).take
          (delimit ((undelimit y).elim [] Prod.snd) ++ delimit ((undelimit y).elim [] Prod.fst)).length) =
      delimit ((b x).drop ys.length) ++ (f x).drop (min ys.length (b x).length) := by
    induction ys with
    | nil =>
      simp only [List.foldr_nil, List.length_nil, List.drop_zero, Nat.zero_min, huy, Option.elim_some]
      exact take_self_of_le _ (by simp [length_delimit]; omega)
    | cons a ys ih =>
      rw [List.foldr_cons, ih]
      simp only [List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some,
        headD_delimit_append, List.length_cons]
      by_cases hlt : ys.length < (b x).length
      · have hne : (b x).drop ys.length ≠ [] := by
          intro heq
          have h := congrArg List.length heq
          simp only [List.length_drop, List.length_nil] at h
          omega
        simp only [hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          drop_tail_eq, show min (ys.length + 1) (b x).length = min ys.length (b x).length + 1 by omega]
        exact take_self_of_le _ (by simp [length_delimit, huy]; omega)
      · have heq : (b x).drop ys.length = [] := List.drop_eq_nil_of_le (by omega)
        simp only [heq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          show (b x).drop (ys.length + 1) = [] from List.drop_eq_nil_of_le (by omega),
          show min (ys.length + 1) (b x).length = min ys.length (b x).length by omega]
        exact take_self_of_le _ (by simp [length_delimit, huy]; omega)
  have hres := aux y
  have hyl : (b x).length ≤ y.length := by simp [y, length_delimit]
  rw [List.drop_eq_nil_of_le hyl, Nat.min_eq_right hyl] at hres
  dsimp only [y] at hres ⊢
  simp only [hres, show delimit ([] : List Bool) = [false] from rfl, List.singleton_append,
    show undelimit (false :: (f x).drop (b x).length) = some ([], (f x).drop (b x).length) from rfl,
    Option.elim_some]

private lemma poly_halfCnt : InPolyFn (fun x => List.replicate (x.length / 2) false) := by
  let accFn := poly_comp poly_uf poly_tail
  let stepFn := poly_cond accFn
    (poly_app (poly_const [false, false]) (poly_comp poly_tail accFn))
    (poly_app (poly_const [true]) (poly_comp poly_tail accFn))
  let recFn := poly_rec (poly_const [false]) stepFn (poly_app (poly_const [false]) poly_id)
  refine poly_congr (fun x => ?_) (poly_comp poly_tail recFn)
  have aux (xs : List Bool) (hx : xs.length ≤ x.length) :
      xs.foldr (fun a acc =>
        (if ((undelimit (a :: delimit acc ++ x).tail).elim [] Prod.fst).headD false then
          [false, false] ++ ((undelimit (a :: delimit acc ++ x).tail).elim [] Prod.fst).tail
        else
          [true] ++ ((undelimit (a :: delimit acc ++ x).tail).elim [] Prod.fst).tail).take
          ([false] ++ x).length)
        (([false] : List Bool).take ([false] ++ x).length) =
      decide (xs.length % 2 = 1) :: List.replicate (xs.length / 2) false := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.length_cons] at hx ⊢
      rw [List.foldr_cons, ih (by omega)]
      simp only [List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some,
        List.headD_cons]
      by_cases hp : xs.length % 2 = 1
      · simp only [hp, decide_true, ↓reduceIte,
          show (xs.length + 1) % 2 = 0 by omega,
          show (xs.length + 1) / 2 = xs.length / 2 + 1 by omega]
        rw [take_self_of_le _ (by simp; omega)]
        simp [List.replicate_succ]
      · have hp0 : xs.length % 2 = 0 := by omega
        simp only [hp0, show (xs.length + 1) % 2 = 1 by omega,
          show (xs.length + 1) / 2 = xs.length / 2 by omega]
        rw [take_self_of_le _ (by simp; omega)]
        rfl
  rw [aux x le_rfl]
  rfl

private lemma poly_halfTake : InPolyFn (fun x => x.take (x.length / 2)) := by
  refine poly_congr (fun x => ?_) (poly_takeLen poly_id poly_halfCnt)
  simp

private lemma poly_halfDrop : InPolyFn (fun x => x.drop (x.length / 2)) := by
  refine poly_congr (fun x => ?_) (poly_dropLen poly_id poly_halfCnt)
  simp

private lemma zipWith_take_succ (op : Bool → Bool → Bool) (a b : List Bool) (k : ℕ)
    (hk : k < min a.length b.length) :
    List.zipWith op (a.take (k + 1)) (b.take (k + 1)) =
      List.zipWith op (a.take k) (b.take k) ++ [op (a.drop k |>.headD false) (b.drop k |>.headD false)] := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x a iha =>
    cases b with
    | nil => simp at hk
    | cons y b =>
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.length_cons, Nat.lt_min] at hk
        simp only [List.take_succ_cons, List.zipWith_cons_cons, List.drop_succ_cons, List.cons_append]
        congr 1
        exact iha b k (Nat.lt_min.mpr ⟨by omega, by omega⟩)

private lemma zipWith_take_ge (op : Bool → Bool → Bool) (a b : List Bool) (k : ℕ)
    (hk : min a.length b.length ≤ k) :
    List.zipWith op (a.take (k + 1)) (b.take (k + 1)) = List.zipWith op (a.take k) (b.take k) := by
  induction a generalizing b k with
  | nil => simp
  | cons x a iha =>
    cases b with
    | nil => simp
    | cons y b =>
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [List.length_cons, min_le_iff, Nat.add_le_add_iff_right] at hk
        simp only [List.take_succ_cons, List.zipWith_cons_cons]
        congr 1
        exact iha b k (min_le_iff.mpr hk)

private lemma poly_halfZip (op : Bool → Bool → Bool)
    (hop : ∀ {f g}, InPolyFn f → InPolyFn g →
      InPolyFn (fun x => [op ((f x).headD false) ((g x).headD false)])) :
    InPolyFn (fun x => List.zipWith op (x.take (x.length / 2)) (x.drop (x.length / 2))) := by
  let accFn := poly_comp poly_uf poly_tail
  let aFn := poly_comp poly_uf accFn
  let bFn := poly_comp poly_uf (poly_comp poly_us accFn)
  let revFn := poly_comp poly_us (poly_comp poly_us accFn)
  let stepFn := poly_cond accFn
    (poly_cond (poly_comp poly_us accFn)
      (poly_app (poly_comp poly_del (poly_comp poly_tail aFn))
        (poly_app (poly_comp poly_del (poly_comp poly_tail bFn))
          (poly_app (hop aFn bFn) revFn)))
      accFn)
    accFn
  let baseFn := poly_app (poly_comp poly_del poly_halfTake) (poly_comp poly_del poly_halfDrop)
  let boundFn := poly_app (poly_comp poly_del poly_id) (poly_app (poly_comp poly_del poly_id) poly_id)
  let recFn := poly_rec baseFn stepFn boundFn
  refine poly_congr (fun x => ?_)
    (poly_comp poly_reverse (poly_comp poly_us (poly_comp poly_us recFn)))
  let A₀ := x.take (x.length / 2)
  let B₀ := x.drop (x.length / 2)
  have hAl : A₀.length ≤ x.length := by simp [A₀]
  have hBl : B₀.length ≤ x.length := by simp [B₀]
  have hAB : A₀.length ≤ B₀.length := by simp [A₀, B₀]; omega
  have aux (xs : List Bool) :
      xs.foldr (fun bit acc =>
        (if ((undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst).headD false then
          if ((undelimit ((undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst)).elim [] Prod.snd).headD false then
            delimit ((undelimit ((undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst)).elim [] Prod.fst).tail ++
              (delimit ((undelimit ((undelimit ((undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst)).elim [] Prod.snd)).elim [] Prod.fst).tail ++
                ([op (((undelimit ((undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst)).elim [] Prod.fst).headD false)
                    (((undelimit ((undelimit ((undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst)).elim [] Prod.snd)).elim [] Prod.fst).headD false)] ++
                  (undelimit ((undelimit ((undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst)).elim [] Prod.snd)).elim [] Prod.snd))
          else (undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst
        else (undelimit (bit :: delimit acc ++ x).tail).elim [] Prod.fst).take
          (delimit x ++ (delimit x ++ x)).length)
        ((delimit A₀ ++ delimit B₀).take (delimit x ++ (delimit x ++ x)).length) =
      delimit (A₀.drop xs.length) ++ (delimit (B₀.drop (min xs.length A₀.length)) ++
        (List.zipWith op (A₀.take xs.length) (B₀.take xs.length)).reverse) := by
    induction xs with
    | nil =>
      simp only [List.foldr_nil, List.length_nil, List.drop_zero, Nat.zero_min,
        List.take_zero, List.zipWith_nil_left, List.reverse_nil, List.append_nil]
      rw [take_self_of_le _ (by simp [length_delimit]; omega)]
    | cons bit xs ih =>
      simp only [List.length_cons]
      rw [List.foldr_cons, ih]
      simp only [List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some,
        headD_delimit_append]
      have hzlen : (List.zipWith op (A₀.take (xs.length + 1)) (B₀.take (xs.length + 1))).length ≤ x.length := by
        rw [List.length_zipWith, List.length_take, List.length_take]; omega
      have hzlen0 : (List.zipWith op (A₀.take xs.length) (B₀.take xs.length)).length ≤ x.length := by
        rw [List.length_zipWith, List.length_take, List.length_take]; omega
      by_cases hlt : xs.length < A₀.length
      · have hmin : min xs.length A₀.length = xs.length := Nat.min_eq_left (by omega)
        have hmin1 : min (xs.length + 1) A₀.length = xs.length + 1 := Nat.min_eq_left (by omega)
        have hlt_min : xs.length < min A₀.length B₀.length := by omega
        have hneA : A₀.drop xs.length ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hneB : B₀.drop (min xs.length A₀.length) ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
        simp only [hneA, hneB, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          drop_tail_eq, hmin1, zipWith_take_succ op A₀ B₀ xs.length hlt_min,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
        rw [hmin]
        exact take_self_of_le _ (by simp [length_delimit]; omega)
      · have hge : A₀.length ≤ xs.length := by omega
        have hmin : min xs.length A₀.length = A₀.length := Nat.min_eq_right hge
        have hmin1 : min (xs.length + 1) A₀.length = A₀.length := Nat.min_eq_right (by omega)
        have hge_min : min A₀.length B₀.length ≤ xs.length := by omega
        have hA0 : A₀.drop xs.length = [] := List.drop_eq_nil_of_le hge
        have hA1 : A₀.drop (xs.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp only [hA0, hA1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          hmin, hmin1, zipWith_take_ge op A₀ B₀ xs.length hge_min]
        exact take_self_of_le _ (by simp [length_delimit]; omega)
  have hres := aux x
  have hminx : min x.length A₀.length = A₀.length := Nat.min_eq_right hAl
  rw [List.drop_eq_nil_of_le hAl, hminx, take_self_of_le _ hAl, take_self_of_le _ hBl] at hres
  dsimp only [A₀, B₀] at hres ⊢
  rw [hres]
  simp only [show delimit ([] : List Bool) = [false] from rfl, List.singleton_append]
  have hud1 : undelimit (false :: (delimit ((x.drop (x.length / 2)).drop (x.take (x.length / 2)).length) ++
      (List.zipWith op (x.take (x.length / 2)) (x.drop (x.length / 2))).reverse)) =
      some ([], delimit ((x.drop (x.length / 2)).drop (x.take (x.length / 2)).length) ++
        (List.zipWith op (x.take (x.length / 2)) (x.drop (x.length / 2))).reverse) := rfl
  simp only [hud1, Option.elim_some, undelimit_delimit, List.reverse_reverse]

private lemma poly_halfXor :
    InPolyFn (fun x => List.zipWith xor (x.take (x.length / 2)) (x.drop (x.length / 2))) := by
  refine poly_halfZip xor (fun {f g} hf hg => poly_congr (fun x => ?_)
    (poly_cond hf (poly_cond hg (poly_const [false]) (poly_const [true]))
      (poly_cond hg (poly_const [true]) (poly_const [false]))))
  cases (f x).headD false <;> cases (g x).headD false <;> rfl

private lemma poly_halfAnd :
    InPolyFn (fun x => List.zipWith and (x.take (x.length / 2)) (x.drop (x.length / 2))) := by
  refine poly_halfZip and (fun {f g} hf hg => poly_congr (fun x => ?_)
    (poly_cond hf (poly_cond hg (poly_const [true]) (poly_const [false]))
      (poly_const [false])))
  cases (f x).headD false <;> cases (g x).headD false <;> rfl

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2
open OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨poly_const, poly_head, poly_reverse, poly_halfTake, poly_halfDrop,
    poly_halfXor, poly_halfAnd, poly_parity, ?_, ?_, ?_⟩
  · intro f b hf hb; exact poly_takeLen hf hb
  · intro f b hf hb; exact poly_dropLen hf hb
  · intro c t e hc ht he; exact poly_cond hc ht he

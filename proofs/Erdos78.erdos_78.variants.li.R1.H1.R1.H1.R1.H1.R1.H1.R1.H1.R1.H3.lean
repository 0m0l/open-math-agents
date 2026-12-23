import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3`:
shows that polynomial-length bounded recursion (`iterFoldr` and `iterateN`)
belongs to the enriched bitvector algebra.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

open BitstringEncoding

private def InEnriched (F : List Bool → List Bool) : Prop :=
  ∀ P : (List Bool → List Bool) → Prop,
    P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
    P List.tail → P delimit →
    P (fun x => (undelimit x).elim [] Prod.fst) →
    P (fun x => (undelimit x).elim [] Prod.snd) →
    P (fun x => List.replicate (x.length * x.length) false) →
    (∀ l : List Bool, P (fun _ => l)) →
    P (fun x => [x.headD false]) → P List.reverse →
    P (fun x => x.take (x.length / 2)) → P (fun x => x.drop (x.length / 2)) →
    P (fun x => List.zipWith xor (x.take (x.length / 2)) (x.drop (x.length / 2))) →
    P (fun x => List.zipWith and (x.take (x.length / 2)) (x.drop (x.length / 2))) →
    P (fun x => [x.foldl xor false]) →
    (∀ f b, P f → P b → P (fun x => (f x).take (b x).length)) →
    (∀ f b, P f → P b → P (fun x => (f x).drop (b x).length)) →
    (∀ c t e, P c → P t → P e → P (fun x => if (c x).headD false then t x else e x)) →
    (∀ g f, P g → P f → P (fun x => g (f x))) →
    (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
    (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
    (∀ b s bd, P b → P s → P bd → P (fun x => x.foldr (fun c a => (s (c :: delimit a ++ x)).take (bd x).length) ((b x).take (bd x).length))) →
    P F

private lemma enr_congr {f g : List Bool → List Bool} (h : ∀ x, f x = g x)
    (hf : InEnriched f) : InEnriched g := by
  have hfg : f = g := funext h
  subst hfg
  exact hf

private lemma enr_id : InEnriched (fun x => x) :=
  fun _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_tail : InEnriched List.tail :=
  fun _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_del : InEnriched delimit :=
  fun _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_uf : InEnriched (fun x => (undelimit x).elim [] Prod.fst) :=
  fun _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_us : InEnriched (fun x => (undelimit x).elim [] Prod.snd) :=
  fun _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_head : InEnriched (fun x => [x.headD false]) :=
  fun _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_takeLen {f b} (hf : InEnriched f) (hb : InEnriched b) :
    InEnriched (fun x => (f x).take (b x).length) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
    tk f b (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
           (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)

private lemma enr_cond {c t e} (hc : InEnriched c) (ht : InEnriched t) (he : InEnriched e) :
    InEnriched (fun x => if (c x).headD false then t x else e x) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
    cnd c t e
      (hc P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
      (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
      (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)

private lemma enr_comp {g f} (hg : InEnriched g) (hf : InEnriched f) :
    InEnriched (fun x => g (f x)) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
    cmp g f
      (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)

private lemma enr_app {f g} (hf : InEnriched f) (hg : InEnriched g) :
    InEnriched (fun x => f x ++ g x) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
    app f g
      (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
      (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)

private lemma enr_rec {b s bd} (hb : InEnriched b) (hs : InEnriched s) (hbd : InEnriched bd) :
    InEnriched (fun x => x.foldr (fun c a => (s (c :: delimit a ++ x)).take (bd x).length)
      ((b x).take (bd x).length)) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
    rec b s bd
      (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
      (hs P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
      (hbd P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)

private lemma take_self_of_le : ∀ (l : List Bool) {n : ℕ}, l.length ≤ n → l.take n = l
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | _ :: l, n + 1, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    simp only [List.take_succ_cons, take_self_of_le l h]

private lemma headD_delimit_eq_true (c : List Bool) (hc : 0 < c.length) :
    (delimit c).headD false = true := by
  cases c with
  | nil => simp at hc
  | cons a t => rfl

private lemma headD_delimit_nil : (delimit []).headD false = false := rfl

private lemma foldr_enc_it (F : Bool → List Bool → List Bool)
    (G : Bool → List Bool → List Bool) (M N : ℕ)
    (hG_len : ∀ (c : Bool) (pay : List Bool), pay.length ≤ N → (G c pay).length ≤ N)
    (hF_step : ∀ (c : Bool) (ctr pay : List Bool),
      0 < ctr.length → ctr.length ≤ M → pay.length ≤ N →
      F c (delimit ctr ++ pay) = delimit ctr.tail ++ G c pay) :
    ∀ (l ctr pay : List Bool),
      l.length ≤ ctr.length → ctr.length ≤ M → pay.length ≤ N →
      l.foldr F (delimit ctr ++ pay) = delimit (ctr.drop l.length) ++ l.foldr G pay := by
  intro l
  induction l with
  | nil =>
    intro ctr pay _ _ _
    simp
  | cons c l ih =>
    intro ctr pay hl hctr hpay
    simp only [List.length_cons] at hl
    rw [List.foldr_cons, ih ctr pay (by omega) hctr hpay]
    have hpay_res : (l.foldr G pay).length ≤ N := by
      clear hl hF_step ih
      induction l with
      | nil => exact hpay
      | cons d t iht =>
        rw [List.foldr_cons]
        exact hG_len d _ iht
    have hdrop_pos : 0 < (ctr.drop l.length).length := by
      rw [List.length_drop]
      omega
    have hdrop_len : (ctr.drop l.length).length ≤ M := by
      rw [List.length_drop]
      omega
    rw [hF_step c (ctr.drop l.length) (l.foldr G pay) hdrop_pos hdrop_len hpay_res]
    rw [List.tail_drop]
    rfl

private lemma foldr_enc_del (F : Bool → List Bool → List Bool) (N : ℕ)
    (hF_nil : ∀ (c : Bool) (pay : List Bool), pay.length ≤ N →
      F c (delimit [] ++ pay) = delimit [] ++ pay) :
    ∀ (d pay : List Bool), pay.length ≤ N →
      d.foldr F (delimit [] ++ pay) = delimit [] ++ pay := by
  intro d
  induction d with
  | nil => intro pay _; simp
  | cons c d ih =>
    intro pay hpay
    rw [List.foldr_cons, ih pay hpay, hF_nil c pay hpay]

private lemma enr_iterFoldr {it b s bd : List Bool → List Bool}
    (hit : InEnriched it) (hb : InEnriched b) (hs : InEnriched s) (hbd : InEnriched bd) :
    InEnriched (fun x => (it x).foldr (fun c a => (s (c :: delimit a ++ x)).take (bd x).length)
      ((b x).take (bd x).length)) := by
  let getX := enr_uf
  let getIt := enr_us
  let base' := enr_app (enr_comp enr_del getIt) (enr_takeLen (enr_comp hb getX) (enr_comp hbd getX))
  let bound' := enr_app (enr_comp enr_del getIt) (enr_comp hbd getX)
  let z_c := enr_head
  let z_acc := enr_comp enr_uf enr_tail
  let z_y := enr_comp enr_us enr_tail
  let z_x := enr_comp enr_uf z_y
  let z_ctr := enr_comp enr_uf z_acc
  let z_pay := enr_comp enr_us z_acc
  let z_cond := enr_comp enr_del z_ctr
  let z_then := enr_app (enr_comp enr_del (enr_comp enr_tail z_ctr))
    (enr_takeLen (enr_comp hs (enr_app z_c (enr_app (enr_comp enr_del z_pay) z_x)))
      (enr_comp hbd z_x))
  let step' := enr_cond z_cond z_then z_acc
  let recCore := enr_rec base' step' bound'
  let mkY := enr_app (enr_comp enr_del enr_id) hit
  refine enr_congr (fun x => ?_) (enr_comp enr_us (enr_comp recCore mkY))
  let y := delimit x ++ it x
  let G : Bool → List Bool → List Bool := fun c a => (s (c :: delimit a ++ x)).take (bd x).length
  have hy_x : (undelimit y).elim [] Prod.fst = x := by simp [y, undelimit_delimit]
  have hy_it : (undelimit y).elim [] Prod.snd = it x := by simp [y, undelimit_delimit]
  have hF_step : ∀ (c : Bool) (ctr pay : List Bool),
      0 < ctr.length → ctr.length ≤ (it x).length → pay.length ≤ (bd x).length →
      ((if (delimit ((undelimit ((undelimit (c :: delimit (delimit ctr ++ pay) ++ y).tail).elim [] Prod.fst)).elim [] Prod.fst)).headD false then
        delimit ((undelimit ((undelimit (c :: delimit (delimit ctr ++ pay) ++ y).tail).elim [] Prod.fst)).elim [] Prod.fst).tail ++
          (s ([((c :: delimit (delimit ctr ++ pay) ++ y).headD false)] ++
            (delimit ((undelimit ((undelimit (c :: delimit (delimit ctr ++ pay) ++ y).tail).elim [] Prod.fst)).elim [] Prod.snd) ++
            (undelimit ((undelimit (c :: delimit (delimit ctr ++ pay) ++ y).tail).elim [] Prod.snd)).elim [] Prod.fst))).take
            (bd ((undelimit ((undelimit (c :: delimit (delimit ctr ++ pay) ++ y).tail).elim [] Prod.snd)).elim [] Prod.fst)).length
      else
        (undelimit (c :: delimit (delimit ctr ++ pay) ++ y).tail).elim [] Prod.fst).take
        (delimit (it x) ++ bd x).length) =
      delimit ctr.tail ++ G c pay := by
    intro c ctr pay hpos hctr hpay
    simp only [List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some,
      hy_x, List.headD_cons, headD_delimit_eq_true ctr hpos, ↓reduceIte]
    apply take_self_of_le
    simp only [List.length_append, length_delimit, List.length_take]
    have h1 : ctr.tail.length ≤ (it x).length := by
      cases ctr
      · exact hctr
      · simp at hctr ⊢; omega
    omega
  have hF_nil : ∀ (c : Bool) (pay : List Bool), pay.length ≤ (bd x).length →
      ((if (delimit ((undelimit ((undelimit (c :: delimit (delimit [] ++ pay) ++ y).tail).elim [] Prod.fst)).elim [] Prod.fst)).headD false then
        delimit ((undelimit ((undelimit (c :: delimit (delimit [] ++ pay) ++ y).tail).elim [] Prod.fst)).elim [] Prod.fst).tail ++
          (s ([((c :: delimit (delimit [] ++ pay) ++ y).headD false)] ++
            (delimit ((undelimit ((undelimit (c :: delimit (delimit [] ++ pay) ++ y).tail).elim [] Prod.fst)).elim [] Prod.snd) ++
            (undelimit ((undelimit (c :: delimit (delimit [] ++ pay) ++ y).tail).elim [] Prod.snd)).elim [] Prod.fst))).take
            (bd ((undelimit ((undelimit (c :: delimit (delimit [] ++ pay) ++ y).tail).elim [] Prod.snd)).elim [] Prod.fst)).length
      else
        (undelimit (c :: delimit (delimit [] ++ pay) ++ y).tail).elim [] Prod.fst).take
        (delimit (it x) ++ bd x).length) =
      delimit [] ++ pay := by
    intro c pay hpay
    simp only [List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some,
      headD_delimit_nil, Bool.false_eq_true, ↓reduceIte]
    apply take_self_of_le
    simp only [List.length_append, length_delimit, List.length_nil]
    omega
  have hbase_len : (delimit (it x) ++ (b x).take (bd x).length).length ≤
      (delimit (it x) ++ bd x).length := by
    simp only [List.length_append, length_delimit]
    have : ((b x).take (bd x).length).length ≤ (bd x).length := by simp
    omega
  have hres_len : ((it x).foldr G ((b x).take (bd x).length)).length ≤ (bd x).length := by
    cases h : it x with
    | nil => simp
    | cons c t =>
      rw [List.foldr_cons]
      simp [G]
  change (undelimit ((delimit x ++ it x).foldr _
    ((delimit ((undelimit y).elim [] Prod.snd) ++
      (b ((undelimit y).elim [] Prod.fst)).take (bd ((undelimit y).elim [] Prod.fst)).length).take
      (delimit ((undelimit y).elim [] Prod.snd) ++ bd ((undelimit y).elim [] Prod.fst)).length))).elim
      [] Prod.snd = (it x).foldr G ((b x).take (bd x).length)
  rw [hy_x, hy_it, take_self_of_le _ hbase_len, List.foldr_append]
  rw [foldr_enc_it _ G (it x).length (bd x).length (fun c pay _ => by simp [G]) hF_step
    (it x) (it x) ((b x).take (bd x).length) le_rfl le_rfl (by simp)]
  rw [List.drop_length]
  rw [foldr_enc_del _ (bd x).length hF_nil (delimit x) _ hres_len]
  simp only [undelimit_delimit, Option.elim_some]

private lemma iterate_succ_eq {α : Type*} (f : α → α) (n : ℕ) (a : α) :
    Nat.iterate f (n + 1) a = f (Nat.iterate f n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

private lemma foldr_const_eq_iterate {α : Type*} (f : α → α) (a : α) :
    ∀ l : List Bool, l.foldr (fun _ x => f x) a = Nat.iterate f l.length a
  | [] => rfl
  | _ :: l => by
    rw [List.foldr_cons, foldr_const_eq_iterate f a l, List.length_cons, iterate_succ_eq]

private lemma enr_iterateN {n b s bd : List Bool → List Bool}
    (hn : InEnriched n) (hb : InEnriched b) (hs : InEnriched s) (hbd : InEnriched bd) :
    InEnriched (fun x => Nat.iterate (fun a => (s (delimit a ++ x)).take (bd x).length)
      (n x).length ((b x).take (bd x).length)) := by
  refine enr_congr (fun x => ?_) (enr_iterFoldr hn hb (enr_comp hs enr_tail) hbd)
  exact foldr_const_eq_iterate (fun a => (s (delimit a ++ x)).take (bd x).length)
    ((b x).take (bd x).length) (n x)

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  refine ⟨?_, ?_⟩
  · intro it b s bd hit hb hs hbd
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.enr_iterFoldr
      hit hb hs hbd
  · intro n b s bd hn hb hs hbd
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.enr_iterateN
      hn hb hs hbd

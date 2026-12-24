import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`:
shows that `replicateLen`, `mapNot`, `zipWithXor`, `zipWithAnd`, `anyTrue`,
and `allTrue` belong to the enriched bitvector algebra.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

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

private lemma enr_nil : InEnriched (fun _ => []) :=
  fun _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_tail : InEnriched List.tail :=
  fun _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_del : InEnriched delimit :=
  fun _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_uf : InEnriched (fun x => (undelimit x).elim [] Prod.fst) :=
  fun _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_us : InEnriched (fun x => (undelimit x).elim [] Prod.snd) :=
  fun _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_sq : InEnriched (fun x => List.replicate (x.length * x.length) false) :=
  fun _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_const (l : List Bool) : InEnriched (fun _ => l) :=
  fun _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a l

private lemma enr_head : InEnriched (fun x => [x.headD false]) :=
  fun _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ => a

private lemma enr_hxor :
    InEnriched (fun x => List.zipWith xor (x.take (x.length / 2)) (x.drop (x.length / 2))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ => a

private lemma enr_hand :
    InEnriched (fun x => List.zipWith and (x.take (x.length / 2)) (x.drop (x.length / 2))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ => a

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

private lemma enr_br {t e} (ht : InEnriched t) (he : InEnriched e) :
    InEnriched (fun x => if x.headD false then t x else e x) :=
  fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
    br t e
      (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
      (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)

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
    have h1 : ctr.tail.length ≤ (it x).length := by cases ctr <;> simp at hctr ⊢ <;> omega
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

private lemma enr_replicateFalse {b : List Bool → List Bool} (hb : InEnriched b) :
    InEnriched (fun x => List.replicate (b x).length false) := by
  refine enr_congr (fun x => ?_) (enr_takeLen (enr_comp enr_sq hb) hb)
  have hle : (b x).length ≤ (b x).length * (b x).length := by nlinarith
  simp [List.take_replicate, Nat.min_eq_left hle]

private lemma foldr_mapNot_aux (N : ℕ) :
    ∀ l : List Bool, l.length ≤ N →
      l.foldr (fun c a => ((if c then [false] else [true]) ++ a).take N) ([] : List Bool) =
        l.map not
  | [], _ => rfl
  | c :: l, h => by
    simp only [List.length_cons] at h
    rw [List.foldr_cons, foldr_mapNot_aux N l (by omega)]
    have hlen : ((if c then [false] else [true]) ++ l.map not).length ≤ N := by
      cases c <;> simp <;> omega
    rw [take_self_of_le _ hlen]
    cases c <;> rfl

private lemma enr_mapNot {f : List Bool → List Bool} (hf : InEnriched f) :
    InEnriched (fun x => (f x).map not) := by
  let step := enr_app (enr_br (enr_const [false]) (enr_const [true])) (enr_comp enr_uf enr_tail)
  refine enr_congr (fun x => ?_) (enr_iterFoldr hf enr_nil step hf)
  simp only [List.take_nil, List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some,
    List.headD_cons]
  exact foldr_mapNot_aux (f x).length (f x) le_rfl

private lemma enr_replicateLen {b : List Bool → List Bool} (c : Bool) (hb : InEnriched b) :
    InEnriched (fun x => List.replicate (b x).length c) := by
  cases c
  · exact enr_replicateFalse hb
  · refine enr_congr (fun x => ?_) (enr_mapNot (enr_replicateFalse hb))
    simp [List.map_replicate]

private lemma zipWith_take_pad (op : Bool → Bool → Bool) (p₁ p₂ : List Bool) :
    ∀ (u v : List Bool) (m : ℕ), u.length ≤ m → v.length ≤ m →
      ((List.zipWith op ((u ++ p₁).take m) ((v ++ p₂).take m)).take u.length).take v.length =
        List.zipWith op u v
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | a :: u, b :: v, m, hu, hv => by
    cases m with
    | zero => simp at hu
    | succ m =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hu hv
      simp only [List.cons_append, List.take_succ_cons, List.zipWith_cons_cons]
      exact congrArg (op a b :: ·) (zipWith_take_pad op p₁ p₂ u v m hu hv)

private lemma enr_zipWithXor {f g : List Bool → List Bool}
    (hf : InEnriched f) (hg : InEnriched g) :
    InEnriched (fun x => List.zipWith xor (f x) (g x)) := by
  let fg := enr_app hf hg
  let pad := enr_replicateFalse fg
  let u' := enr_takeLen (enr_app hf pad) fg
  let v' := enr_takeLen (enr_app hg pad) fg
  refine enr_congr (fun x => ?_)
    (enr_takeLen (enr_takeLen (enr_comp enr_hxor (enr_app u' v')) hf) hg)
  let m := (f x ++ g x).length
  let u := ((f x ++ List.replicate m false).take m)
  let v := ((g x ++ List.replicate m false).take m)
  have hu_len : u.length = m := by
    apply List.length_take_of_le
    simp only [List.length_append, List.length_replicate]
    omega
  have hv_len : v.length = m := by
    apply List.length_take_of_le
    simp only [List.length_append, List.length_replicate]
    omega
  have hhalf : (u ++ v).length / 2 = m := by
    rw [List.length_append, hu_len, hv_len]
    omega
  have htake : (u ++ v).take ((u ++ v).length / 2) = u := by
    rw [hhalf, ← hu_len]
    exact List.take_left
  have hdrop : (u ++ v).drop ((u ++ v).length / 2) = v := by
    rw [hhalf, ← hu_len]
    exact List.drop_left
  change ((List.zipWith xor ((u ++ v).take ((u ++ v).length / 2))
    ((u ++ v).drop ((u ++ v).length / 2))).take (f x).length).take (g x).length =
    List.zipWith xor (f x) (g x)
  rw [htake, hdrop]
  exact zipWith_take_pad xor (List.replicate m false) (List.replicate m false) (f x) (g x) m
    (by simp [m]) (by simp [m])

private lemma enr_zipWithAnd {f g : List Bool → List Bool}
    (hf : InEnriched f) (hg : InEnriched g) :
    InEnriched (fun x => List.zipWith and (f x) (g x)) := by
  let fg := enr_app hf hg
  let pad := enr_replicateFalse fg
  let u' := enr_takeLen (enr_app hf pad) fg
  let v' := enr_takeLen (enr_app hg pad) fg
  refine enr_congr (fun x => ?_)
    (enr_takeLen (enr_takeLen (enr_comp enr_hand (enr_app u' v')) hf) hg)
  let m := (f x ++ g x).length
  let u := ((f x ++ List.replicate m false).take m)
  let v := ((g x ++ List.replicate m false).take m)
  have hu_len : u.length = m := by
    apply List.length_take_of_le
    simp only [List.length_append, List.length_replicate]
    omega
  have hv_len : v.length = m := by
    apply List.length_take_of_le
    simp only [List.length_append, List.length_replicate]
    omega
  have hhalf : (u ++ v).length / 2 = m := by
    rw [List.length_append, hu_len, hv_len]
    omega
  have htake : (u ++ v).take ((u ++ v).length / 2) = u := by
    rw [hhalf, ← hu_len]
    exact List.take_left
  have hdrop : (u ++ v).drop ((u ++ v).length / 2) = v := by
    rw [hhalf, ← hu_len]
    exact List.drop_left
  change ((List.zipWith and ((u ++ v).take ((u ++ v).length / 2))
    ((u ++ v).drop ((u ++ v).length / 2))).take (f x).length).take (g x).length =
    List.zipWith and (f x) (g x)
  rw [htake, hdrop]
  exact zipWith_take_pad and (List.replicate m false) (List.replicate m false) (f x) (g x) m
    (by simp [m]) (by simp [m])

private lemma foldr_or_eq_foldl (xs : List Bool) (c : Bool) :
    xs.foldr or c = xs.foldl or c := by
  have hcomm : ∀ (l : List Bool) (u v : Bool),
      l.foldl or (u || v) = (u || l.foldl or v) := by
    intro l
    induction l with
    | nil => intro u v; rfl
    | cons a l ih =>
      intro u v
      simp only [List.foldl_cons]
      rw [Bool.or_assoc, ih u (v || a)]
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldr_cons, List.foldl_cons, ih]
    rw [← hcomm xs a c, Bool.or_comm]

private lemma foldr_or_list_aux :
    ∀ (l : List Bool) (acc : Bool),
      l.foldr (fun c a => (if c then [true] else [a.headD false]).take 1) [acc] =
        [l.foldr or acc]
  | [], _ => rfl
  | c :: l, acc => by
    rw [List.foldr_cons, foldr_or_list_aux l acc]
    cases c <;> simp

private lemma enr_anyTrue {f : List Bool → List Bool} (hf : InEnriched f) :
    InEnriched (fun x => [(f x).foldl or false]) := by
  let step := enr_br (enr_const [true]) (enr_comp enr_head (enr_comp enr_uf enr_tail))
  refine enr_congr (fun x => ?_)
    (enr_iterFoldr hf (enr_const [false]) step (enr_const [true]))
  simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_nil,
    List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some, List.headD_cons]
  rw [foldr_or_list_aux (f x) false, foldr_or_eq_foldl]

private lemma foldr_and_eq_foldl (xs : List Bool) (c : Bool) :
    xs.foldr and c = xs.foldl and c := by
  have hcomm : ∀ (l : List Bool) (u v : Bool),
      l.foldl and (u && v) = (u && l.foldl and v) := by
    intro l
    induction l with
    | nil => intro u v; rfl
    | cons a l ih =>
      intro u v
      simp only [List.foldl_cons]
      rw [Bool.and_assoc, ih u (v && a)]
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldr_cons, List.foldl_cons, ih]
    rw [← hcomm xs a c, Bool.and_comm]

private lemma foldr_and_list_aux :
    ∀ (l : List Bool) (acc : Bool),
      l.foldr (fun c a => (if c then [a.headD false] else [false]).take 1) [acc] =
        [l.foldr and acc]
  | [], _ => rfl
  | c :: l, acc => by
    rw [List.foldr_cons, foldr_and_list_aux l acc]
    cases c <;> simp

private lemma enr_allTrue {f : List Bool → List Bool} (hf : InEnriched f) :
    InEnriched (fun x => [(f x).foldl and true]) := by
  let step := enr_br (enr_comp enr_head (enr_comp enr_uf enr_tail)) (enr_const [false])
  refine enr_congr (fun x => ?_)
    (enr_iterFoldr hf (enr_const [true]) step (enr_const [true]))
  simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_nil,
    List.cons_append, List.tail_cons, undelimit_delimit, Option.elim_some, List.headD_cons]
  rw [foldr_and_list_aux (f x) true, foldr_and_eq_foldl]

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b c hb
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.enr_replicateLen
      c hb
  · intro f hf
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.enr_mapNot hf
  · intro f g hf hg
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.enr_zipWithXor
      hf hg
  · intro f g hf hg
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.enr_zipWithAnd
      hf hg
  · intro f hf
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.enr_anyTrue hf
  · intro f hf
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.enr_allTrue hf

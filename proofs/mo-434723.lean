import OMAStatements.S_mo_434723

namespace OMA.P_mo_434723
open OMA.S_mo_434723

/-! ### Part 1: Derived Connectives, Diamonds, Universal Modality, and Soundness -/
private theorem eval_and (M : KripkeModel) (w : M.W) (φ ψ : Form) :
    eval M w (and φ ψ) ↔ eval M w φ ∧ eval M w ψ :=
  ⟨fun h => ⟨Classical.byContradiction fun h1 => h fun hf _ => h1 hf,
             Classical.byContradiction fun h2 => h fun _ hg => h2 hg⟩,
   fun ⟨h1, h2⟩ h => h h1 h2⟩
private theorem eval_or (M : KripkeModel) (w : M.W) (φ ψ : Form) :
    eval M w (or φ ψ) ↔ eval M w φ ∨ eval M w ψ :=
  ⟨fun h => match Classical.em (eval M w φ) with
     | Or.inl h1 => Or.inl h1 | Or.inr h1 => Or.inr (h h1),
   fun h hnf => match h with | Or.inl h1 => False.elim (hnf h1) | Or.inr h2 => h2⟩
private theorem eval_dia (M : KripkeModel) (w : M.W) (φ : Form) :
    eval M w (dia φ) ↔ ∃ v, M.R w v ∧ eval M v φ :=
  ⟨fun h => Classical.byContradiction fun hne => h fun v hR hv => hne ⟨v, hR, hv⟩,
   fun ⟨v, hR, hv⟩ h => h v hR hv⟩
private theorem eval_cdia (M : KripkeModel) (w : M.W) (φ : Form) :
    eval M w (cdia φ) ↔ ∃ v, ¬ M.R w v ∧ eval M v φ :=
  ⟨fun h => Classical.byContradiction fun hne => h fun v hnR hv => hne ⟨v, hnR, hv⟩,
   fun ⟨v, hnR, hv⟩ h => h v hnR hv⟩
private theorem eval_univ (M : KripkeModel) (w : M.W) (φ : Form) :
    eval M w (univ φ) ↔ ∀ v, eval M v φ :=
  ⟨fun h v =>
    let ⟨h1, h2⟩ := (eval_and M w (.box φ) (.cbox φ)).mp h
    match Classical.em (M.R w v) with | Or.inl hR => h1 v hR | Or.inr hnR => h2 v hnR,
   fun h => (eval_and M w (.box φ) (.cbox φ)).mpr ⟨fun v _ => h v, fun v _ => h v⟩⟩
private theorem eval_exis (M : KripkeModel) (w : M.W) (φ : Form) :
    eval M w (exis φ) ↔ ∃ v, eval M v φ :=
  ⟨fun h => match (eval_or M w (dia φ) (cdia φ)).mp h with
     | Or.inl h1 => let ⟨v, _, hv⟩ := (eval_dia M w φ).mp h1; ⟨v, hv⟩
     | Or.inr h2 => let ⟨v, _, hv⟩ := (eval_cdia M w φ).mp h2; ⟨v, hv⟩,
   fun ⟨v, hv⟩ => (eval_or M w (dia φ) (cdia φ)).mpr
     (match Classical.em (M.R w v) with
     | Or.inl hR => Or.inl ((eval_dia M w φ).mpr ⟨v, hR, hv⟩)
     | Or.inr hnR => Or.inr ((eval_cdia M w φ).mpr ⟨v, hnR, hv⟩))⟩
private theorem soundness {φ : Form} (h : Provable φ) : Valid φ := by
  induction h with
  | axK _ _ => exact fun _ _ h1 _ => h1
  | axS _ _ _ => exact fun _ _ h1 h2 h3 => h1 h3 (h2 h3)
  | axDNE _ => exact fun _ _ h1 => Classical.byContradiction h1
  | axKBox _ _ => exact fun _ _ h1 h2 v hR => h1 v hR (h2 v hR)
  | axKCBox _ _ => exact fun _ _ h1 h2 v hnR => h1 v hnR (h2 v hnR)
  | axUnivT φ => exact fun M w h1 => (eval_univ M w φ).mp h1 w
  | axUniv4 φ => exact fun M w h1 =>
      (eval_univ M w (univ φ)).mpr fun u => (eval_univ M u φ).mpr ((eval_univ M w φ).mp h1)
  | axUnivB φ => exact fun M w h1 =>
      (eval_univ M w (neg (univ (neg φ)))).mpr fun u hnu => (eval_univ M u (neg φ)).mp hnu w h1
  | mp _ _ ih1 ih2 => exact fun M w => ih1 M w (ih2 M w)
  | necBox _ ih => exact fun M _ v _ => ih M v
  | necCBox _ ih => exact fun M _ v _ => ih M v
private theorem strong_soundness {Γ : Form → Prop} {φ : Form} (h : Derives Γ φ) :
    SemConseq Γ φ := by
  induction h with
  | hyp hΓ => exact fun _ _ hsat => hsat _ hΓ
  | thm hthm => exact fun M w _ => soundness hthm M w
  | mp _ _ ih1 ih2 => exact fun M w hsat => ih1 M w hsat (ih2 M w hsat)

/-! ### Part 2: Hilbert Deduction Helpers and Formula Enumeration -/
private def insertSet (Γ : Form → Prop) (α ψ : Form) : Prop := ψ = α ∨ Γ ψ
private theorem prov_id (φ : Form) : Provable (.imp φ φ) :=
  .mp (.mp (.axS φ (.imp φ φ) φ) (.axK φ (.imp φ φ))) (.axK φ φ)
private theorem prov_comp {φ ψ χ : Form} (h1 : Provable (.imp φ ψ)) (h2 : Provable (.imp ψ χ)) :
    Provable (.imp φ χ) :=
  .mp (.mp (.axS φ ψ χ) (.mp (.axK (.imp ψ χ) φ) h2)) h1
private theorem prov_efq (φ : Form) : Provable (.imp .bot φ) :=
  prov_comp (.axK .bot (neg φ)) (.axDNE φ)
private theorem derives_mono {Γ Δ : Form → Prop} (hsub : ∀ φ, Γ φ → Δ φ) {φ : Form}
    (h : Derives Γ φ) : Derives Δ φ := by
  induction h with
  | hyp hΓ => exact .hyp (hsub _ hΓ)
  | thm hthm => exact .thm hthm
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
private theorem derives_empty {φ : Form} (h : Derives (fun _ => False) φ) : Provable φ := by
  induction h with
  | hyp hF => exact False.elim hF
  | thm hthm => exact hthm
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
private theorem deduction {Γ : Form → Prop} {α β : Form} (h : Derives (insertSet Γ α) β) :
    Derives Γ (.imp α β) := by
  induction h with
  | hyp hψ =>
    match hψ with
    | Or.inl heq => subst heq; exact .thm (prov_id _)
    | Or.inr hΓ => exact .mp (.thm (.axK _ α)) (.hyp hΓ)
  | thm hthm => exact .mp (.thm (.axK _ α)) (.thm hthm)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.thm (.axS α _ _)) ih1) ih2
private theorem derives_box {Γ : Form → Prop} {ψ : Form}
    (h : Derives (fun φ => Γ (.box φ)) ψ) : Derives Γ (.box ψ) := by
  induction h with
  | hyp hΓ => exact .hyp hΓ
  | thm hthm => exact .thm (.necBox hthm)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.thm (.axKBox _ _)) ih1) ih2
private theorem derives_cbox {Γ : Form → Prop} {ψ : Form}
    (h : Derives (fun φ => Γ (.cbox φ)) ψ) : Derives Γ (.cbox ψ) := by
  induction h with
  | hyp hΓ => exact .hyp hΓ
  | thm hthm => exact .thm (.necCBox hthm)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.thm (.axKCBox _ _)) ih1) ih2
private theorem prov_dni (φ : Form) : Provable (.imp φ (neg (neg φ))) :=
  derives_empty (deduction (deduction (.mp (.hyp (Or.inl rfl)) (.hyp (Or.inr (Or.inl rfl))))))
private theorem prov_or_inl (φ ψ : Form) : Provable (.imp φ (or φ ψ)) :=
  derives_empty (deduction (deduction
    (.mp (.thm (prov_efq ψ)) (.mp (.hyp (Or.inl rfl)) (.hyp (Or.inr (Or.inl rfl)))))))
private def pair_aux : Nat → Nat → Nat
  | 0, b => 2 * b
  | a + 1, b => 2 * pair_aux a b + 1
private theorem le_pair_left : ∀ a b, a ≤ pair_aux a b
  | 0, _ => Nat.zero_le _
  | a + 1, b => by have := le_pair_left a b; dsimp [pair_aux]; omega
private theorem le_pair_right : ∀ a b, b ≤ pair_aux a b
  | 0, b => by dsimp [pair_aux]; omega
  | a + 1, b => by have := le_pair_right a b; dsimp [pair_aux]; omega
private def unpairAux : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | f + 1, n => if n % 2 = 0 then (0, n / 2)
                else ((unpairAux f (n / 2)).1 + 1, (unpairAux f (n / 2)).2)
private theorem unpairAux_pair :
    ∀ (a b f : Nat), a < f → unpairAux f (pair_aux a b) = (a, b)
  | 0, b, f + 1, _ => by
    dsimp [pair_aux, unpairAux]
    rw [if_pos (by omega), show (2 * b) / 2 = b by omega]
  | a + 1, b, f + 1, hlt => by
    dsimp [pair_aux, unpairAux]
    rw [if_neg (by omega), show (2 * pair_aux a b + 1) / 2 = pair_aux a b by omega,
        unpairAux_pair a b f (by omega)]
  | _, _, 0, hlt => by omega
private def unpair (n : Nat) : Nat × Nat := unpairAux (n + 1) n
private theorem unpair_pair (a b : Nat) : unpair (pair_aux a b) = (a, b) :=
  unpairAux_pair a b (pair_aux a b + 1) (Nat.lt_succ_of_le (le_pair_left a b))
private def enc : Form → Nat
  | .var k => 5 * k
  | .bot => 1
  | .imp φ ψ => 5 * pair_aux (enc φ) (enc ψ) + 2
  | .box φ => 5 * enc φ + 3
  | .cbox φ => 5 * enc φ + 4
private def decAux : Nat → Nat → Form
  | 0, _ => .bot
  | f + 1, n => match n % 5 with
    | 0 => .var (n / 5)
    | 1 => .bot
    | 2 => .imp (decAux f (unpair (n / 5)).1) (decAux f (unpair (n / 5)).2)
    | 3 => .box (decAux f (n / 5))
    | _ => .cbox (decAux f (n / 5))
private theorem mod5_eq (k r : Nat) (hr : r < 5) : (5 * k + r) % 5 = r := by omega
private theorem div5_eq (k r : Nat) (hr : r < 5) : (5 * k + r) / 5 = k := by omega
private theorem decAux_enc : ∀ (φ : Form) (f : Nat), enc φ < f → decAux f (enc φ) = φ
  | _, 0, hlt => by omega
  | .var k, f + 1, _ => by
    dsimp [enc, decAux]; rw [show (5 * k) % 5 = 0 by omega, show (5 * k) / 5 = k by omega]; rfl
  | .bot, _ + 1, _ => rfl
  | .imp φ ψ, f + 1, hlt => by
    dsimp [enc] at hlt
    have hl := le_pair_left (enc φ) (enc ψ); have hr := le_pair_right (enc φ) (enc ψ)
    dsimp [enc, decAux]
    rw [mod5_eq _ 2 (by omega), div5_eq _ 2 (by omega), unpair_pair]
    exact congrArg₂ Form.imp (decAux_enc φ f (by omega)) (decAux_enc ψ f (by omega))
  | .box φ, f + 1, hlt => by
    dsimp [enc] at hlt; dsimp [enc, decAux]
    rw [mod5_eq _ 3 (by omega), div5_eq _ 3 (by omega)]
    exact congrArg Form.box (decAux_enc φ f (by omega))
  | .cbox φ, f + 1, hlt => by
    dsimp [enc] at hlt; dsimp [enc, decAux]
    rw [mod5_eq _ 4 (by omega), div5_eq _ 4 (by omega)]
    exact congrArg Form.cbox (decAux_enc φ f (by omega))
private def dec (n : Nat) : Form := decAux (n + 1) n
private theorem dec_enc (φ : Form) : dec (enc φ) = φ :=
  decAux_enc φ (enc φ + 1) (Nat.lt_succ_self _)

/-! ### Part 3: Maximally Consistent Sets and Lindenbaum's Lemma -/
private def Consistent (Γ : Form → Prop) : Prop := ¬ Derives Γ .bot
private def IsMCS (w : Form → Prop) : Prop := Consistent w ∧ ∀ φ, w φ ∨ w (neg φ)
private abbrev MCS := { w : Form → Prop // IsMCS w }
private theorem mcs_deduct {w : MCS} {φ : Form} (h : Derives w.1 φ) : w.1 φ :=
  match w.2.2 φ with | Or.inl hφ => hφ | Or.inr hnφ => False.elim (w.2.1 (.mp (.hyp hnφ) h))
private theorem mcs_thm {w : MCS} {φ : Form} (h : Provable φ) : w.1 φ := mcs_deduct (.thm h)
private theorem mcs_mp {w : MCS} {φ ψ : Form} (h1 : w.1 (.imp φ ψ)) (h2 : w.1 φ) : w.1 ψ :=
  mcs_deduct (.mp (.hyp h1) (.hyp h2))
private theorem mcs_neg_iff {w : MCS} {φ : Form} : w.1 (neg φ) ↔ ¬ w.1 φ :=
  ⟨fun hn hφ => w.2.1 (.mp (.hyp hn) (.hyp hφ)),
   fun hn => match w.2.2 φ with | Or.inl hφ => False.elim (hn hφ) | Or.inr h => h⟩
private theorem mcs_imp_iff {w : MCS} {φ ψ : Form} : w.1 (.imp φ ψ) ↔ (w.1 φ → w.1 ψ) :=
  ⟨fun h => mcs_mp h,
   fun h => match w.2.2 φ with
     | Or.inl hφ => mcs_deduct (.mp (.thm (.axK ψ φ)) (.hyp (h hφ)))
     | Or.inr hnφ => mcs_deduct (deduction
         (.mp (.thm (prov_efq ψ)) (.mp (.hyp (Or.inr hnφ)) (.hyp (Or.inl rfl)))))⟩
private theorem mcs_and_iff {w : MCS} {φ ψ : Form} : w.1 (and φ ψ) ↔ w.1 φ ∧ w.1 ψ := by
  have h1 : w.1 (and φ ψ) ↔ ¬ (w.1 φ → ¬ w.1 ψ) := by
    rw [S_mo_434723.and, mcs_neg_iff, mcs_imp_iff]
    exact ⟨fun h h2 => h fun hφ => mcs_neg_iff.mpr (h2 hφ),
           fun h h2 => h fun hφ => mcs_neg_iff.mp (h2 hφ)⟩
  rw [h1]
  exact ⟨fun h => ⟨Classical.byContradiction fun hφ => h fun hf => False.elim (hφ hf),
                   Classical.byContradiction fun hψ => h fun _ => hψ⟩,
         fun ⟨hφ, hψ⟩ h => h hφ hψ⟩
private theorem mcs_or_iff {w : MCS} {φ ψ : Form} : w.1 (or φ ψ) ↔ w.1 φ ∨ w.1 ψ := by
  rw [S_mo_434723.or, mcs_imp_iff, mcs_neg_iff]
  exact ⟨fun h => match Classical.em (w.1 φ) with
           | Or.inl hφ => Or.inl hφ | Or.inr hnφ => Or.inr (h hnφ),
         fun h hnφ => match h with | Or.inl hφ => False.elim (hnφ hφ) | Or.inr hψ => hψ⟩
private def step (S : Form → Prop) (n : Nat) (φ : Form) : Prop :=
  (Consistent (insertSet S (dec n)) ∧ insertSet S (dec n) φ) ∨
  (¬ Consistent (insertSet S (dec n)) ∧ S φ)
private theorem step_mono {S : Form → Prop} {n : Nat} {φ : Form} (h : S φ) : step S n φ :=
  match Classical.em (Consistent (insertSet S (dec n))) with
  | Or.inl hc => Or.inl ⟨hc, Or.inr h⟩ | Or.inr hnc => Or.inr ⟨hnc, h⟩
private theorem step_consistent {S : Form → Prop} {n : Nat} (hS : Consistent S) :
    Consistent (step S n) :=
  match Classical.em (Consistent (insertSet S (dec n))) with
  | Or.inl hc => fun hbot => hc (derives_mono (fun _ h =>
      match h with | Or.inl ⟨_, h1⟩ => h1 | Or.inr ⟨hnc, _⟩ => False.elim (hnc hc)) hbot)
  | Or.inr hnc => fun hbot => hS (derives_mono (fun _ h =>
      match h with | Or.inl ⟨hc, _⟩ => False.elim (hnc hc) | Or.inr ⟨_, h2⟩ => h2) hbot)
private def chain (Γ : Form → Prop) : Nat → Form → Prop
  | 0 => Γ | n + 1 => step (chain Γ n) n
private theorem chain_mono {Γ : Form → Prop} {m n : Nat} (hmn : m ≤ n) {φ : Form}
    (h : chain Γ m φ) : chain Γ n φ := by
  induction hmn with | refl => exact h | step _ ih => exact step_mono ih
private theorem chain_consistent {Γ : Form → Prop} (hΓ : Consistent Γ) :
    ∀ n, Consistent (chain Γ n)
  | 0 => hΓ | n + 1 => step_consistent (chain_consistent hΓ n)
private def limit (Γ : Form → Prop) (φ : Form) : Prop := ∃ n, chain Γ n φ
private theorem derives_iUnion {S : Nat → Form → Prop}
    (hmono : ∀ {m n φ}, m ≤ n → S m φ → S n φ) {φ : Form}
    (h : Derives (fun ψ => ∃ n, S n ψ) φ) : ∃ n, Derives (S n) φ := by
  induction h with
  | hyp hψ => cases hψ with | intro n hn => exact ⟨n, .hyp hn⟩
  | thm hthm => exact ⟨0, .thm hthm⟩
  | mp _ _ ih1 ih2 =>
    cases ih1 with | intro n1 h1 => cases ih2 with | intro n2 h2 =>
      if hle : n1 ≤ n2 then exact ⟨n2, .mp (derives_mono (fun _ h => hmono hle h) h1) h2⟩
      else exact ⟨n1, .mp h1 (derives_mono (fun _ h => hmono (by omega) h) h2)⟩
private theorem lindenbaum {Γ : Form → Prop} (hΓ : Consistent Γ) :
    ∃ w : MCS, ∀ φ, Γ φ → w.1 φ := by
  have hlim_cons : Consistent (limit Γ) := fun hbot =>
    let ⟨n, hn⟩ := derives_iUnion (S := chain Γ) (fun hle h => chain_mono hle h) hbot
    chain_consistent hΓ n hn
  have hlim_max : ∀ φ, limit Γ φ ∨ limit Γ (neg φ) := fun φ =>
    match Classical.em (Consistent (insertSet (chain Γ (enc φ)) φ)) with
    | Or.inl hc =>
      Or.inl ⟨enc φ + 1, Or.inl ⟨by rw [dec_enc]; exact hc, Or.inl (dec_enc φ).symm⟩⟩
    | Or.inr hnc =>
      have hneg : Derives (limit Γ) (neg φ) :=
        derives_mono (fun _ h => ⟨enc φ, h⟩) (deduction (Classical.byContradiction hnc))
      have hc2 : Consistent (insertSet (chain Γ (enc (neg φ))) (neg φ)) := fun hbot =>
        have hbot' : Derives (insertSet (limit Γ) (neg φ)) .bot :=
          derives_mono (fun _ h => match h with
            | Or.inl heq => Or.inl heq | Or.inr h1 => Or.inr ⟨enc (neg φ), h1⟩) hbot
        hlim_cons (.mp (deduction hbot') hneg)
      Or.inr ⟨enc (neg φ) + 1, Or.inl ⟨by rw [dec_enc]; exact hc2, Or.inl (dec_enc (neg φ)).symm⟩⟩
  exact ⟨⟨limit Γ, hlim_cons, hlim_max⟩, fun _ h => ⟨0, h⟩⟩

/-! ### Part 4: Doubled Canonical Cluster Model, Truth Lemma, and Strong Completeness -/
private def RBox (u v : MCS) : Prop := ∀ φ, u.1 (.box φ) → v.1 φ
private def RCBox (u v : MCS) : Prop := ∀ φ, u.1 (.cbox φ) → v.1 φ
private def RUniv (u v : MCS) : Prop := ∀ φ, u.1 (univ φ) → v.1 φ
private theorem RBox_sub_RUniv {u v : MCS} (h : RBox u v) : RUniv u v :=
  fun _ hu => h _ (mcs_and_iff.mp hu).1
private theorem RCBox_sub_RUniv {u v : MCS} (h : RCBox u v) : RUniv u v :=
  fun _ hu => h _ (mcs_and_iff.mp hu).2
private theorem RUniv_refl (u : MCS) : RUniv u u := fun φ hu => mcs_mp (mcs_thm (.axUnivT φ)) hu
private theorem RUniv_trans {u v w : MCS} (h1 : RUniv u v) (h2 : RUniv v w) : RUniv u w :=
  fun φ hu => h2 φ (h1 (univ φ) (mcs_mp (mcs_thm (.axUniv4 φ)) hu))
private theorem RUniv_symm {u v : MCS} (h : RUniv u v) : RUniv v u := fun φ hv =>
  Classical.byContradiction fun hnu =>
    have h1 : u.1 (univ (neg (univ (neg (neg φ))))) :=
      mcs_mp (mcs_thm (.axUnivB (neg φ))) (mcs_neg_iff.mpr hnu)
    have hbox : v.1 (.box (neg (neg φ))) :=
      mcs_mp (mcs_thm (.mp (.axKBox φ (neg (neg φ))) (.necBox (prov_dni φ)))) (mcs_and_iff.mp hv).1
    have hcbox : v.1 (.cbox (neg (neg φ))) :=
      mcs_mp (mcs_thm (.mp (.axKCBox φ (neg (neg φ))) (.necCBox (prov_dni φ)))) (mcs_and_iff.mp hv).2
    mcs_neg_iff.mp (h _ h1) (mcs_and_iff.mpr ⟨hbox, hcbox⟩)
private theorem RBox_or_RCBox {u v : MCS} (h : RUniv u v) : RBox u v ∨ RCBox u v :=
  Classical.byContradiction fun hboth =>
    have hφ : ∃ φ, u.1 (.box φ) ∧ ¬ v.1 φ := Classical.byContradiction fun hall =>
      hboth (Or.inl fun φ hb => Classical.byContradiction fun hn => hall ⟨φ, hb, hn⟩)
    have hψ : ∃ ψ, u.1 (.cbox ψ) ∧ ¬ v.1 ψ := Classical.byContradiction fun hall =>
      hboth (Or.inr fun ψ hc => Classical.byContradiction fun hn => hall ⟨ψ, hc, hn⟩)
    let ⟨φ, hbφ, hnvφ⟩ := hφ
    let ⟨ψ, hcψ, hnvψ⟩ := hψ
    have hb : u.1 (.box (or φ ψ)) :=
      mcs_mp (mcs_thm (.mp (.axKBox φ (or φ ψ)) (.necBox (prov_or_inl φ ψ)))) hbφ
    have hc : u.1 (.cbox (or φ ψ)) :=
      mcs_mp (mcs_thm (.mp (.axKCBox ψ (or φ ψ)) (.necCBox (.axK ψ (neg φ))))) hcψ
    match mcs_or_iff.mp (h (or φ ψ) (mcs_and_iff.mpr ⟨hb, hc⟩)) with
    | Or.inl h1 => hnvφ h1 | Or.inr h2 => hnvψ h2
private theorem box_witness {u : MCS} {φ : Form} (h : ¬ u.1 (.box φ)) :
    ∃ v : MCS, RBox u v ∧ ¬ v.1 φ := by
  have hcons : Consistent (insertSet (fun ψ => u.1 (.box ψ)) (neg φ)) := fun hbot =>
    h (mcs_deduct (.mp (.thm (.mp (.axKBox (neg (neg φ)) φ) (.necBox (.axDNE φ))))
      (derives_box (deduction hbot))))
  let ⟨v, hv⟩ := lindenbaum hcons
  exact ⟨v, fun ψ hψ => hv ψ (Or.inr hψ), mcs_neg_iff.mp (hv (neg φ) (Or.inl rfl))⟩
private theorem cbox_witness {u : MCS} {φ : Form} (h : ¬ u.1 (.cbox φ)) :
    ∃ v : MCS, RCBox u v ∧ ¬ v.1 φ := by
  have hcons : Consistent (insertSet (fun ψ => u.1 (.cbox ψ)) (neg φ)) := fun hbot =>
    h (mcs_deduct (.mp (.thm (.mp (.axKCBox (neg (neg φ)) φ) (.necCBox (.axDNE φ))))
      (derives_cbox (deduction hbot))))
  let ⟨v, hv⟩ := lindenbaum hcons
  exact ⟨v, fun ψ hψ => hv ψ (Or.inr hψ), mcs_neg_iff.mp (hv (neg φ) (Or.inl rfl))⟩
private abbrev Cluster (w₀ : MCS) := { u : MCS // RUniv w₀ u }
private def relDoubled (w₀ : MCS) (x y : Cluster w₀ × Bool) : Prop :=
  (RBox x.1.1 y.1.1 ∧ ¬ RCBox x.1.1 y.1.1) ∨
  (RBox x.1.1 y.1.1 ∧ RCBox x.1.1 y.1.1 ∧ x.2 = y.2)
private def doubledModel (w₀ : MCS) : KripkeModel where
  W := Cluster w₀ × Bool
  R := relDoubled w₀
  V := fun x n => x.1.1.1 (.var n)
private theorem bool_ne_not : ∀ b : Bool, b ≠ !b | true => by decide | false => by decide
private theorem truth_lemma (w₀ : MCS) :
    ∀ (φ : Form) (x : Cluster w₀ × Bool), eval (doubledModel w₀) x φ ↔ x.1.1.1 φ
  | .var _, _ => Iff.rfl
  | .bot, x => ⟨False.elim, fun h => x.1.1.2.1 (.hyp h)⟩
  | .imp φ ψ, x => by dsimp [eval]; rw [truth_lemma w₀ φ x, truth_lemma w₀ ψ x, mcs_imp_iff]
  | .box φ, x => by
    dsimp [eval, doubledModel]; constructor
    · intro h; exact Classical.byContradiction fun hnb =>
        let ⟨v, hRv, hnv⟩ := box_witness hnb
        let y : Cluster w₀ × Bool := (⟨v, RUniv_trans x.1.2 (RBox_sub_RUniv hRv)⟩, x.2)
        have hrel : relDoubled w₀ x y := match Classical.em (RCBox x.1.1 v) with
          | Or.inl hrc => Or.inr ⟨hRv, hrc, rfl⟩ | Or.inr hnrc => Or.inl ⟨hRv, hnrc⟩
        hnv ((truth_lemma w₀ φ y).mp (h y hrel))
    · intro hbox y hrel
      exact (truth_lemma w₀ φ y).mpr ((match hrel with | Or.inl h => h.1 | Or.inr h => h.1) φ hbox)
  | .cbox φ, x => by
    dsimp [eval, doubledModel]; constructor
    · intro h; exact Classical.byContradiction fun hnc =>
        let ⟨v, hRv, hnv⟩ := cbox_witness hnc
        let y : Cluster w₀ × Bool := (⟨v, RUniv_trans x.1.2 (RCBox_sub_RUniv hRv)⟩, !x.2)
        have hnrel : ¬ relDoubled w₀ x y := fun hrel => match hrel with
          | Or.inl ⟨_, hnrc⟩ => hnrc hRv | Or.inr ⟨_, _, heq⟩ => bool_ne_not x.2 heq
        hnv ((truth_lemma w₀ φ y).mp (h y hnrel))
    · intro hcbox y hnrel
      have hRc : RCBox x.1.1 y.1.1 :=
        match RBox_or_RCBox (RUniv_trans (RUniv_symm x.1.2) y.1.2) with
        | Or.inr hrc => hrc
        | Or.inl hrb => Classical.byContradiction fun hnrc => hnrel (Or.inl ⟨hrb, hnrc⟩)
      exact (truth_lemma w₀ φ y).mpr (hRc φ hcbox)
private theorem strong_completeness {Γ : Form → Prop} {φ : Form} (h : SemConseq Γ φ) :
    Derives Γ φ :=
  Classical.byContradiction fun hnd =>
    have hcons : Consistent (insertSet Γ (neg φ)) := fun hbot =>
      hnd (.mp (.thm (.axDNE φ)) (deduction hbot))
    let ⟨w₀, hw₀⟩ := lindenbaum hcons
    let x₀ : Cluster w₀ × Bool := (⟨w₀, RUniv_refl w₀⟩, false)
    have hsat : ∀ ψ, Γ ψ → eval (doubledModel w₀) x₀ ψ :=
      fun ψ hψ => (truth_lemma w₀ ψ x₀).mpr (hw₀ ψ (Or.inr hψ))
    mcs_neg_iff.mp (hw₀ (neg φ) (Or.inl rfl)) ((truth_lemma w₀ φ x₀).mp (h (doubledModel w₀) x₀ hsat))

end OMA.P_mo_434723

open OMA.S_mo_434723 OMA.P_mo_434723 in
theorem OMA.solution : type_of% @OMA.S_mo_434723.main :=
  ⟨fun M w φ => ⟨eval_dia M w φ, eval_cdia M w φ⟩,
   fun M w φ => ⟨eval_univ M w φ, eval_exis M w φ⟩,
   fun _ _ => ⟨strong_soundness, strong_completeness⟩,
   fun _ => ⟨soundness, fun h => derives_empty (strong_completeness fun M w _ => h M w)⟩⟩

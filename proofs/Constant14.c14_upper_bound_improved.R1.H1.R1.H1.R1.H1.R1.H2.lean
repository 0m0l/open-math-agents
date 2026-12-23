import OMAReductions.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
Proof of Constant14.c14_upper_bound_improved.R1.H1.R1.H1.R1.H1.R1.H2:
Every ZF-definable cumulative, continuous, mem-linear, transitive, upward-covering,
Def-closed hierarchy phiS in a normal model (V, mem) of ZF generates a transitive
inner model ({x // P x}, mem) satisfying all schemas and set-existence rules of ZF,
proved via Scott-trick Levy-Montague reflection along omega^V chains together with
Def-closure verification of Empty, Extensionality, Pairing, Union, Separation,
Infinity (a stage reflecting the successor operation), Power Set, Foundation, and Replacement.
-/

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open private exTv tv_bvar tv_fvar exEv ev_verum ev_verum_raw ev_falsum ev_falsum_raw ev_rel_eq ev_rel_mem ev_nrel_eq ev_nrel_mem ev_and ev_and_raw ev_or ev_or_raw ev_all ev_all_raw ev_exs ev_exs_raw ev_eq_raw ev_neg ev_imp ev_iff ev_congr ev_rew ev_subst ev_eq_op ev_mem_op ev_ballMem ev_bexsMem ev_existsUnique ev_isSubsetOf ev_isEmpty ev_isNonempty ev_isSucc ev_congr_fv lt_fvSup_of_mem ev_univCl_iff exCloseFvars exRelativize zf_empty zf_ext zf_pair zf_power zf_inf zf_found zf_sep zf_rep v_finset_of_pred normal_eq_axioms from OMAReductions.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1
open private no_self_mem no_two_cycle kpair_exists kpair_inj exists_succ exists_insert from OMAReductions.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1

namespace OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2

namespace Refl

private lemma ev_b1 {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (j : Fin n) (φ : SetTheorySemisentence 1) :
    exEv.choose mem e ε (Rew.bind ![#j] Empty.elim ▹ φ) ↔ exEv.choose mem ![e j] Empty.elim φ := by
  rw [ev_rew]; exact ev_congr mem φ (funext fun i => by fin_cases i; exact tv_bvar _ _ _) (funext fun x => x.elim)

private lemma ev_emp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (j : Fin n) : exEv.choose mem e ε (Rew.bind ![#j] Empty.elim ▹ isEmpty) ↔ ∀ y, ¬ mem y (e j) := by
  rw [ev_b1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_
  rw [ev_neg, ev_mem_op]; simp only [tv_bvar]; rfl

private lemma ev_sub {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (s t : Semiterm ℒₛₑₜ ξ n) : exEv.choose mem e ε (Rew.bind ![s, t] Empty.elim ▹ isSubsetOf) ↔
      ∀ w, mem w (exTv.choose e ε s) → mem w (exTv.choose e ε t) := by
  rw [ev_rew]; unfold isSubsetOf; rw [ev_ballMem, tv_bvar]
  refine forall_congr' fun w => imp_congr Iff.rfl ?_
  rw [ev_mem_op]; simp only [tv_bvar]; rfl

private def pAt0 (φP : SetTheorySemisentence 1) {ξ : Type} {m : ℕ} :
    Semiformula ℒₛₑₜ ξ (m + 1) :=
  Rew.bind ![#0] Empty.elim ▹ φP

private def relativize (φP : SetTheorySemisentence 1) {ξ : Type} :
    ∀ {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m
  | _, Semiformula.verum => ⊤
  | _, Semiformula.falsum => ⊥
  | _, Semiformula.rel r v => Semiformula.rel r v
  | _, Semiformula.nrel r v => Semiformula.nrel r v
  | _, Semiformula.and φ ψ => relativize φP φ ⋏ relativize φP ψ
  | _, Semiformula.or φ ψ => relativize φP φ ⋎ relativize φP ψ
  | _, Semiformula.all φ => ∀¹ (∼pAt0 φP ⋎ relativize φP φ)
  | _, Semiformula.exs φ => ∃¹ (pAt0 φP ⋏ relativize φP φ)

private lemma ev_pAt0 {V : Type} (mem : V → V → Prop) (φP : SetTheorySemisentence 1)
    (P : V → Prop) (hP : ∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP)
    {ξ : Type} {m : ℕ} (d : V) (e : Fin m → V) (ε : ξ → V) :
    exEv.choose mem (d :> e) ε (pAt0 φP) ↔ P d := by
  unfold pAt0
  rw [ev_b1]; exact (hP d).symm

private lemma ev_relativize {V : Type} (mem : V → V → Prop) (φP : SetTheorySemisentence 1)
    (P : V → Prop) (hP : ∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP)
    {ξ : Type} :
    ∀ {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (ψ : Semiformula ℒₛₑₜ ξ m),
      exEv.choose mem (fun i => (e i).1) (fun x => (ε x).1) (relativize φP ψ) ↔
      exEv.choose (fun a b : {x // P x} => mem a.1 b.1) e ε ψ := by
  have htv : ∀ {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (t : Semiterm ℒₛₑₜ ξ m),
      exTv.choose (fun i => (e i).1) (fun x => (ε x).1) t = (exTv.choose e ε t).1 := by
    intro m e ε t
    cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]
    | func f _ => exact f.elim
  intro m e ε ψ
  induction ψ with
  | verum => simp only [relativize, ev_verum, ev_verum_raw]
  | falsum => simp only [relativize, ev_falsum, ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq => simp only [relativize, ev_rel_eq, htv, Subtype.ext_iff]
    | mem => simp only [relativize, ev_rel_mem, htv]
  | nrel r v =>
    cases r with
    | eq => simp only [relativize, ev_nrel_eq, htv, ne_eq, Subtype.ext_iff]
    | mem => simp only [relativize, ev_nrel_mem, htv]
  | and ψ₁ ψ₂ ih1 ih2 =>
    simp only [relativize, ev_and, ev_and_raw]
    exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 =>
    simp only [relativize, ev_or, ev_or_raw]
    exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    simp only [relativize, ev_all, ev_all_raw]
    constructor
    · intro h d
      have hd := h d.1
      rw [ev_or, ev_neg, ev_pAt0 mem φP P hP] at hd
      rcases hd with hnp | hrel
      · exact False.elim (hnp d.2)
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel
        exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg, ev_pAt0 mem φP P hP]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d, hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons]
        exact (ih (⟨d, hd⟩ :> e)).mpr (h ⟨d, hd⟩)
      · exact Or.inl hd
  | exs ψ₁ ih =>
    simp only [relativize, ev_exs, ev_exs_raw]
    constructor
    · rintro ⟨d, hd⟩
      rw [ev_and, ev_pAt0 mem φP P hP] at hd
      obtain ⟨hdP, hrel⟩ := hd
      refine ⟨⟨d, hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d, hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel
      exact (ih (⟨d, hdP⟩ :> e)).mp hrel
    · rintro ⟨d, hd⟩
      refine ⟨d.1, ?_⟩
      rw [ev_and, ev_pAt0 mem φP P hP]
      refine ⟨d.2, ?_⟩
      have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons]
      exact (ih (d :> e)).mpr hd

private def finSuccN {n : ℕ} (idx : Fin n) : ∀ m : ℕ, Fin (n + m)
  | 0 => idx
  | m + 1 => (finSuccN idx m).succ

private def finCastL (n : ℕ) {m : ℕ} (i : Fin m) : Fin (n + m) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_left m n)⟩

private def vecPrepend {V : Type} : ∀ {n m : ℕ}, (Fin m → V) → (Fin n → V) → (Fin (n + m) → V)
  | _, 0, _, e => e
  | _, _ + 1, a, e => a 0 :> vecPrepend (fun i => a i.succ) e

private lemma vecPrepend_finSuccN {V : Type} {n : ℕ} (idx : Fin n) :
    ∀ {m : ℕ} (a : Fin m → V) (e : Fin n → V),
      vecPrepend a e (finSuccN idx m) = e idx
  | 0, _, _ => rfl
  | _ + 1, a, e => vecPrepend_finSuccN idx (fun i => a i.succ) e

private lemma vecPrepend_finCastL {V : Type} (n : ℕ) :
    ∀ {m : ℕ} (a : Fin m → V) (e : Fin n → V) (i : Fin m),
      vecPrepend a e (finCastL n i) = a i
  | 0, _, _, i => i.elim0
  | m + 1, a, e, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact vecPrepend_finCastL n (fun k => a k.succ) e j

private def ballMemMany {ξ : Type} :
    ∀ {n : ℕ}, Fin n → (m : ℕ) → Semiformula ℒₛₑₜ ξ (n + m) → Semiformula ℒₛₑₜ ξ n
  | _, _, 0, φ => φ
  | _, idx, m + 1, φ =>
    ballMemMany idx m (Semiformula.ballMem (#(finSuccN idx m)) φ)

private lemma ev_ballMemMany {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (idx : Fin n) :
    ∀ (m : ℕ) (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + m)),
      exEv.choose mem e ε (ballMemMany idx m φ) ↔
        ∀ a : Fin m → V, (∀ i : Fin m, mem (a i) (e idx)) → exEv.choose mem (vecPrepend a e) ε φ
  | 0, e, ε, φ => by
    constructor
    · intro h a _; exact h
    · intro h; exact h Fin.elim0 (fun i => i.elim0)
  | m + 1, e, ε, φ => by
    dsimp only [ballMemMany]
    rw [ev_ballMemMany mem idx m e ε]
    constructor
    · intro h a ha
      have h1 := h (fun i => a i.succ) (fun i => ha i.succ)
      rw [ev_ballMem, tv_bvar] at h1
      have h2 := h1 (a 0)
      change mem (a 0) (vecPrepend (fun i => a i.succ) e (finSuccN idx m)) → _ at h2
      rw [vecPrepend_finSuccN] at h2
      exact h2 (ha 0)
    · intro h a ha
      rw [ev_ballMem, tv_bvar]
      intro d hd
      change mem d (vecPrepend a e (finSuccN idx m)) at hd
      rw [vecPrepend_finSuccN] at hd
      exact h (d :> a) (fun i => by
        cases i using Fin.cases with
        | zero => exact hd
        | succ j => exact ha j)

private def ballMemFvar (kx : ℕ) :
    ∀ {n : ℕ} (m : ℕ), SetTheorySemiproposition (n + m) → SetTheorySemiproposition n
  | _, 0, φ => φ
  | _, m + 1, φ => ballMemFvar kx m (Semiformula.ballMem (&kx) φ)

private lemma ev_ballMemFvar {V : Type} (mem : V → V → Prop) (kx : ℕ) {n : ℕ} :
    ∀ (m : ℕ) (e : Fin n → V) (ε : ℕ → V) (φ : SetTheorySemiproposition (n + m)),
      exEv.choose mem e ε (ballMemFvar kx m φ) ↔
        ∀ a : Fin m → V, (∀ i : Fin m, mem (a i) (ε kx)) → exEv.choose mem (vecPrepend a e) ε φ
  | 0, e, ε, φ => by
    constructor
    · intro h a _; exact h
    · intro h; exact h Fin.elim0 (fun i => i.elim0)
  | m + 1, e, ε, φ => by
    dsimp only [ballMemFvar]
    rw [ev_ballMemFvar mem kx m e ε]
    constructor
    · intro h a ha
      have h1 := h (fun i => a i.succ) (fun i => ha i.succ)
      rw [ev_ballMem, tv_fvar] at h1
      exact h1 (a 0) (ha 0)
    · intro h a ha
      rw [ev_ballMem, tv_fvar]
      intro d hd
      exact h (d :> a) (fun i => by
        cases i using Fin.cases with
        | zero => exact hd
        | succ j => exact ha j)

private lemma ev_emb {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (φ : SetTheorySemisentence n) :
    exEv.choose mem e ε (Rew.emb ▹ φ) ↔ exEv.choose mem e Empty.elim φ := by
  rw [ev_rew]; exact ev_congr mem φ (funext fun i => tv_bvar e ε i) (funext fun x => x.elim)

private lemma ev_kp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (i j k : Fin n) :
    exEv.choose mem e ε (Rew.bind ![#i, #j, #k] Empty.elim ▹ SetTheory.kpair.dfn) ↔
      exEv.choose mem ![e i, e j, e k] Empty.elim SetTheory.kpair.dfn := by
  rw [ev_rew]; exact ev_congr mem _ (funext fun l => by fin_cases l <;> exact tv_bvar _ _ _) (funext fun w => w.elim)

private lemma exφP (φS : SetTheorySemisentence 1) : ∃ φP : SetTheorySemisentence 1,
    ∀ {V : Type} (mem : V → V → Prop) (x : V),
      (∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W) ↔ exEv.choose mem ![x] Empty.elim φP := by
  refine ⟨∃¹ ((Rew.bind ![#0] Empty.elim ▹ φS) ⋏
    Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0]), fun mem x => ?_⟩
  rw [ev_exs]
  refine exists_congr fun W => ?_
  rw [ev_and, ev_b1, ev_mem_op, tv_bvar, tv_bvar]; rfl

private def isInω : SetTheorySemisentence 1 :=
  ∀¹ ((Rew.bind ![#0] Empty.elim ▹ SetTheory.IsInductive.dfn) 🡒
      Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])

private lemma ev_isInω {V : Type} {mem : V → V → Prop} (x : V) :
    exEv.choose mem ![x] Empty.elim isInω ↔
      ∀ J : V, ((∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
        (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J)) → mem x J := by
  unfold isInω
  rw [ev_all]
  refine forall_congr' fun J => ?_
  rw [ev_imp, ev_b1, ev_mem_op, tv_bvar, tv_bvar]
  refine imp_congr ?_ Iff.rfl
  unfold SetTheory.IsInductive.dfn
  rw [ev_and]
  refine and_congr ?_ ?_
  · rw [ev_all]
    refine forall_congr' fun e => ?_
    rw [ev_imp, ev_isEmpty, ev_mem_op]; simp only [tv_bvar]; rfl
  · rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun u => imp_congr Iff.rfl ?_
    rw [ev_all]
    refine forall_congr' fun u' => ?_
    rw [ev_imp, ev_isSucc, ev_mem_op]; simp only [tv_bvar]; rfl

private lemma exists_omega {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ ωV : V,
      (∀ x : V, mem x ωV ↔ exEv.choose mem ![x] Empty.elim isInω) ∧
      (∀ e : V, (∀ y, ¬ mem y e) → mem e ωV) ∧
      (∀ u : V, mem u ωV → ∀ u' : V, (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' ωV) ∧
      (∀ J : V, (∀ e, (∀ y, ¬ mem y e) → mem e J) →
        (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J) →
        ∀ x : V, mem x ωV → mem x J) := by
  obtain ⟨eV, _⟩ := zf_empty hZF
  obtain ⟨I₀, hI₀_emp, hI₀_succ⟩ := zf_inf hZF
  obtain ⟨ωV, hωV⟩ := zf_sep hZF (Rew.emb ▹ isInω) (fun _ => eV) I₀
  have hω_iff : ∀ x : V, mem x ωV ↔ exEv.choose mem ![x] Empty.elim isInω := by
    intro x
    rw [hωV, ev_emb]
    exact ⟨fun h => h.2, fun h => ⟨(ev_isInω x).mp h I₀ ⟨hI₀_emp, hI₀_succ⟩, h⟩⟩
  refine ⟨ωV, hω_iff, ?_, ?_, ?_⟩
  · intro e he; exact (hω_iff e).mpr ((ev_isInω e).mpr fun J hJ => hJ.1 e he)
  · intro u hu u' hu'
    exact (hω_iff u').mpr ((ev_isInω u').mpr fun J hJ => hJ.2 u ((ev_isInω u).mp ((hω_iff u).mp hu) J hJ) u' hu')
  · intro J hJ1 hJ2 x hx
    exact (ev_isInω x).mp ((hω_iff x).mp hx) J ⟨hJ1, hJ2⟩

private lemma stage_sup {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    {X Y : V} (hX : S X) (hY : S Y) :
    ∃ Z : V, (Z = X ∨ Z = Y) ∧ S Z ∧ (∀ u, mem u X → mem u Z) ∧ (∀ u, mem u Y → mem u Z) := by
  rcases hTrichS X Y hX hY with rfl | hXY | hYX
  · exact ⟨X, Or.inl rfl, hX, fun _ h => h, fun _ h => h⟩
  · exact ⟨Y, Or.inr rfl, hY, fun u hu => hTransS Y hY u X hXY hu, fun _ h => h⟩
  · exact ⟨X, Or.inl rfl, hX, fun _ h => h, fun u hu => hTransS X hX u Y hYX hu⟩

private lemma stage_sup_fin {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    {C : V} (hCS : ∀ X, mem X C → S X) {X₀ : V} (hX₀C : mem X₀ C) :
    ∀ {m : ℕ} (q : Fin m → V), (∀ i : Fin m, ∃ Z, mem Z C ∧ mem (q i) Z) →
      ∃ Z : V, mem Z C ∧ ∀ i : Fin m, mem (q i) Z
  | 0, _, _ => ⟨X₀, hX₀C, fun i => i.elim0⟩
  | m + 1, q, hq => by
    obtain ⟨Z₁, hZ₁C, hZ₁⟩ := stage_sup_fin hTransS hTrichS hCS hX₀C
      (fun i : Fin m => q i.succ) (fun i => hq i.succ)
    obtain ⟨Z₀, hZ₀C, hq0⟩ := hq 0
    obtain ⟨Z, hZeq, _, hsub0, hsub1⟩ := stage_sup hTransS hTrichS (hCS Z₀ hZ₀C) (hCS Z₁ hZ₁C)
    refine ⟨Z, ?_, fun i => ?_⟩
    · rcases hZeq with rfl | rfl <;> assumption
    · cases i using Fin.cases with
      | zero => exact hsub0 (q 0) hq0
      | succ j => exact hsub1 (q j.succ) (hZ₁ j)

private def scottLeast {ξ : Type} (Φ : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 2 :=
  let ΦW : Semiformula ℒₛₑₜ ξ 3 := Rew.bind ![#1, #0] (fun x => &x) ▹ Φ
  let ΦE : Semiformula ℒₛₑₜ ξ 3 := Rew.bind ![#1, #0] (fun x => &x) ▹ Φ
  let isEmp1 : Semiformula ℒₛₑₜ ξ 2 := Rew.bind ![#1] Empty.elim ▹ isEmpty
  (Φ ⋏ Semiformula.ballMem #1 (∼ΦW)) ⋎ ((∼(∃¹ ΦE)) ⋏ isEmp1)

private lemma ev_scottLeast {V : Type} {mem : V → V → Prop} {ξ : Type}
    (Φ : Semiformula ℒₛₑₜ ξ 2) (ε : ξ → V) (X Z : V) :
    exEv.choose mem ![X, Z] ε (scottLeast Φ) ↔
      (exEv.choose mem ![X, Z] ε Φ ∧ ∀ W : V, mem W Z → ¬ exEv.choose mem ![X, W] ε Φ) ∨
      ((¬ ∃ W : V, exEv.choose mem ![X, W] ε Φ) ∧ ∀ y : V, ¬ mem y Z) := by
  unfold scottLeast
  rw [ev_or, ev_and, ev_and, ev_ballMem, ev_neg, ev_exs, ev_emp, tv_bvar]
  refine or_congr (and_congr Iff.rfl (forall_congr' fun W => imp_congr Iff.rfl ?_))
    (and_congr (not_congr (exists_congr fun W => ?_)) Iff.rfl)
  · rw [ev_neg, ev_rew]
    refine not_congr (ev_congr mem Φ (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun x => tv_fvar _ _ _))
  · rw [ev_rew]
    exact ev_congr mem Φ (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun x => tv_fvar _ _ _)

private lemma scottLeast_unique {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    (Φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hΦS : ∀ X Z : V, exEv.choose mem ![X, Z] ε Φ → S Z) (X : V) :
    (∃! Z : V, exEv.choose mem ![X, Z] ε (scottLeast Φ)) ∧
    ((∃ Z₀ : V, exEv.choose mem ![X, Z₀] ε Φ) →
      ∀ Z : V, exEv.choose mem ![X, Z] ε (scottLeast Φ) → exEv.choose mem ![X, Z] ε Φ) := by
  have hExt := zf_ext hZF
  have hFound := zf_found hZF
  by_cases hex : ∃ Z₀ : V, exEv.choose mem ![X, Z₀] ε Φ
  · obtain ⟨Z₀, hZ₀⟩ := hex
    let K : ℕ := Φ.fvSup
    let ε' : ℕ → V := fun j => if j = K then X else ε j
    let ΦX : SetTheorySemiproposition 1 := Rew.bind ![&K, #0] (fun j => &j) ▹ Φ
    have hΦX : ∀ W : V, exEv.choose mem ![W] ε' ΦX ↔ exEv.choose mem ![X, W] ε Φ := by
      intro W
      dsimp only [ΦX]
      rw [ev_rew]
      have he1 : (fun i : Fin 2 => exTv.choose ![W] ε' (Rew.bind ![&K, #0] (fun j => &j) #i)) = ![X, W] := by
        funext i; fin_cases i
        · exact (tv_fvar _ _ _).trans (if_pos rfl)
        · exact tv_bvar _ _ _
      rw [he1]
      refine ev_congr_fv mem Φ ![X, W] _ ε fun j hj => ?_
      exact (tv_fvar _ _ _).trans (if_neg (ne_of_lt (lt_fvSup_of_mem hj)))
    obtain ⟨B, hB⟩ := zf_sep hZF ΦX ε' Z₀
    have hB_iff : ∀ W : V, mem W B ↔ mem W Z₀ ∧ exEv.choose mem ![X, W] ε Φ := by
      intro W; rw [hB, hΦX]
    have hMin : ∃ Z : V, exEv.choose mem ![X, Z] ε Φ ∧ ∀ W : V, mem W Z → ¬ exEv.choose mem ![X, W] ε Φ := by
      by_cases hBne : ∃ W, mem W B
      · obtain ⟨Z, hZB, hZmin⟩ := hFound B hBne
        obtain ⟨hZZ₀, hZΦ⟩ := (hB_iff Z).mp hZB
        refine ⟨Z, hZΦ, fun W hWZ hWΦ => ?_⟩
        have hWZ₀ : mem W Z₀ := hTransS Z₀ (hΦS X Z₀ hZ₀) W Z hZZ₀ hWZ
        exact hZmin W ((hB_iff W).mpr ⟨hWZ₀, hWΦ⟩) hWZ
      · refine ⟨Z₀, hZ₀, fun W hWZ₀ hWΦ => hBne ⟨W, (hB_iff W).mpr ⟨hWZ₀, hWΦ⟩⟩⟩
    obtain ⟨Z, hZΦ, hZmin⟩ := hMin
    have hZls : exEv.choose mem ![X, Z] ε (scottLeast Φ) :=
      (ev_scottLeast Φ ε X Z).mpr (Or.inl ⟨hZΦ, hZmin⟩)
    refine ⟨⟨Z, hZls, fun Z' hZ' => ?_⟩, fun _ Z' hZ' => ?_⟩
    · rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, hZ'min⟩ | ⟨hno, _⟩
      · rcases hTrichS Z' Z (hΦS X Z' hZ'Φ) (hΦS X Z hZΦ) with rfl | h1 | h2
        · rfl
        · exact False.elim (hZmin Z' h1 hZ'Φ)
        · exact False.elim (hZ'min Z h2 hZΦ)
      · exact False.elim (hno ⟨Z₀, hZ₀⟩)
    · rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, _⟩ | ⟨hno, _⟩
      · exact hZ'Φ
      · exact False.elim (hno ⟨Z₀, hZ₀⟩)
  · obtain ⟨eV, heV⟩ := zf_empty hZF
    refine ⟨⟨eV, (ev_scottLeast Φ ε X eV).mpr (Or.inr ⟨hex, heV⟩), fun Z' hZ' => ?_⟩,
      fun h => False.elim (hex h)⟩
    rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, _⟩ | ⟨_, hZ'emp⟩
    · exact False.elim (hex ⟨Z', hZ'Φ⟩)
    · exact (hExt Z' eV).mpr fun w => ⟨fun h => False.elim (hZ'emp w h), fun h => False.elim (heV w h)⟩

private lemma exists_closed_stage {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1)
    (hTransS : ∀ X, exEv.choose mem ![X] Empty.elim φS → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, exEv.choose mem ![X] Empty.elim φS → exEv.choose mem ![Y] Empty.elim φS → X = Y ∨ mem X Y ∨ mem Y X)
    (hUnionS : ∀ C, (∀ X, mem X C → exEv.choose mem ![X] Empty.elim φS) →
      ∃ U, exEv.choose mem ![U] Empty.elim φS ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X) :
    let S : V → Prop := fun X => exEv.choose mem ![X] Empty.elim φS
    let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
    ∀ (m : ℕ) (χ : SetTheorySemiproposition (m + 1)) (ε : ℕ → {x // P x}) (X : V) (hSX : S X),
      ∃ Z : V, S Z ∧ (∀ u, mem u X → mem u Z) ∧
        ∀ a : Fin m → {x // mem x X},
          (∃ d : {x // P x}, exEv.choose (fun x y : {x // P x} => mem x.1 y.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) ε χ) →
          ∃ d : {x // mem x Z}, ∃ hZ : S Z,
            exEv.choose (fun x y : {x // P x} => mem x.1 y.1)
              (⟨d.1, ⟨Z, hZ, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) ε χ := by
  intro S P m
  obtain ⟨φP, hφP⟩ := exφP φS
  replace hφP := hφP mem
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  induction m with
  | zero =>
    intro χ ε X hSX
    by_cases hex : ∃ d : {x // P x}, exEv.choose memP (d :> fun i : Fin 0 => i.elim0) ε χ
    · obtain ⟨d, hd⟩ := hex
      obtain ⟨W, hSW, hdW⟩ := d.2
      obtain ⟨Z, _, hSZ, hXZ, hWZ⟩ := stage_sup hTransS hTrichS hSX hSW
      exact ⟨Z, hSZ, hXZ, fun a _ => ⟨⟨d.1, hWZ d.1 hdW⟩, hSZ,
        (ev_congr memP χ (funext fun i => by fin_cases i; exact Subtype.ext rfl) rfl).mp hd⟩⟩
    · exact ⟨X, hSX, fun _ h => h, fun a ⟨d, hd⟩ =>
        (hex ⟨d, (ev_congr memP χ (funext fun i => by fin_cases i; exact Subtype.ext rfl) rfl).mp hd⟩).elim⟩
  | succ m ih =>
    intro χ ε X hSX
    let K : ℕ := χ.fvSup + (relativize φP χ).fvSup
    let ε' : ℕ → V := fun j => if j = K then X else (ε j).1
    let relChi : SetTheorySemiproposition ((2 + m) + 1) :=
      Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
        fun i : Fin m => #((finCastL 2 i).succ)) (fun j => &j) ▹ relativize φP χ
    let body : SetTheorySemiproposition (2 + m) :=
      (∃¹ (pAt0 φP ⋏ relChi)) 🡒
        Semiformula.bexsMem (#(finSuccN (1 : Fin 2) m)) (pAt0 φP ⋏ relChi)
    let φGood : SetTheorySemiproposition 2 :=
      (Rew.bind ![#1] Empty.elim ▹ φS) ⋏
        ((Rew.bind ![&K, #1] Empty.elim ▹ isSubsetOf) ⋏
          ballMemFvar K m body)
    have hGood_iff : ∀ u Z : V, exEv.choose mem ![u, Z] ε' φGood ↔
        S Z ∧ (∀ w, mem w X → mem w Z) ∧
        ∀ a : Fin m → V, (∀ i, mem (a i) X) →
          (∃ d : V, P d ∧ exEv.choose mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ)) →
          (∃ d : V, mem d Z ∧ P d ∧ exEv.choose mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ)) := by
      intro u Z
      dsimp only [φGood]
      have hεK : ε' K = X := if_pos rfl
      rw [ev_and, ev_and, ev_b1, ev_sub, ev_ballMemFvar, tv_fvar, tv_bvar, hεK]
      refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => ?_))
      refine imp_congr Iff.rfl ?_
      dsimp only [body]
      rw [ev_imp, ev_exs, ev_bexsMem]
      have hZslot : exTv.choose (vecPrepend a ![u, Z]) ε' (#(finSuccN (1 : Fin 2) m)) = Z := by
        exact (tv_bvar _ _ _).trans (vecPrepend_finSuccN (1 : Fin 2) a ![u, Z])
      rw [hZslot]
      have hInner : ∀ d : V,
          exEv.choose mem (d :> vecPrepend a ![u, Z]) ε' (pAt0 φP ⋏ relChi) ↔
            P d ∧ exEv.choose mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ) := by
        intro d
        rw [ev_and, ev_pAt0 mem φP P hφP]
        refine and_congr Iff.rfl ?_
        dsimp only [relChi]
        rw [ev_rew]
        have hev : (fun i : Fin (m + 2) =>
            exTv.choose (d :> vecPrepend a ![u, Z]) ε'
              (Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
                fun j : Fin m => #((finCastL 2 j).succ)) (fun j => &j) #i)) =
            (d :> u :> a) := by
          funext i
          cases i using Fin.cases with
          | zero => exact tv_bvar _ _ _
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero => exact (tv_bvar _ _ _).trans (vecPrepend_finSuccN (0 : Fin 2) a ![u, Z])
            | succ j => exact (tv_bvar _ _ _).trans (vecPrepend_finCastL 2 a ![u, Z] j)
        have hεv : (fun j : ℕ =>
            exTv.choose (d :> vecPrepend a ![u, Z]) ε'
              (Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
                fun j : Fin m => #((finCastL 2 j).succ)) (fun j => &j) &j)) = ε' := by
          funext j; exact tv_fvar _ _ _
        rw [hev, hεv]
        exact ev_congr_fv mem _ _ ε' (fun j => (ε j).1)
          fun j hj => if_neg (ne_of_lt (lt_of_lt_of_le (lt_fvSup_of_mem hj) (Nat.le_add_left _ _)))
      exact imp_congr (exists_congr fun d => hInner d)
        (exists_congr fun d => and_congr Iff.rfl (hInner d))
    have hΦS : ∀ u Z : V, exEv.choose mem ![u, Z] ε' φGood → S Z := fun u Z h => ((hGood_iff u Z).mp h).1
    have hFunc : ∀ u : V, ∃! Z : V, exEv.choose mem ![u, Z] ε' (scottLeast φGood) :=
      fun u => (scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS u).1
    obtain ⟨C, hC⟩ := zf_rep hZF (scottLeast φGood) ε' hFunc X
    have hGood_of_mem : ∀ u : V, mem u X → ∃ Z₀ : V, exEv.choose mem ![u, Z₀] ε' φGood := by
      intro u huX
      have huP : P u := ⟨X, hSX, huX⟩
      let ε_u : ℕ → {x // P x} := fun j => if j = K then ⟨u, huP⟩ else ε j
      let χ_u : SetTheorySemiproposition (m + 1) :=
        Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun i : Fin m => #(i.succ)) (fun j => &j) ▹ χ
      obtain ⟨Z₀, hSZ₀, hXZ₀, hWit₀⟩ := ih χ_u ε_u X hSX
      refine ⟨Z₀, (hGood_iff u Z₀).mpr ⟨hSZ₀, hXZ₀, fun a haX ⟨d, hdP, hdRel⟩ => ?_⟩⟩
      let aX : Fin m → {x // mem x X} := fun i => ⟨a i, haX i⟩
      have hdP_eval := (ev_relativize mem φP P hφP
        (⟨d, hdP⟩ :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩) ε χ).mp
        ((ev_congr mem _ (by funext i; cases i using Fin.cases with | zero => rfl | succ i1 => cases i1 using Fin.cases <;> rfl) rfl).mp hdRel)
      have hχu_iff : ∀ d' : {x // P x},
          exEv.choose memP (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u χ_u ↔
          exEv.choose memP (d' :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩) ε χ := by
        intro d'
        dsimp only [χ_u]
        rw [ev_rew]
        have he1 : (fun i : Fin (m + 2) =>
            exTv.choose (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u
              (Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun j : Fin m => #(j.succ)) (fun j => &j) #i)) =
            (d' :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩) := by
          funext i
          cases i using Fin.cases with
          | zero => exact tv_bvar _ _ _
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero => exact (tv_fvar _ _ _).trans (if_pos rfl)
            | succ j => exact tv_bvar _ _ _
        have hε1 : (fun j : ℕ =>
            exTv.choose (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u
              (Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun j : Fin m => #(j.succ)) (fun j => &j) &j)) = ε_u := by
          funext j; exact tv_fvar _ _ _
        rw [he1, hε1]
        exact ev_congr_fv memP χ _ ε_u ε fun j hj =>
          if_neg (ne_of_lt (lt_of_lt_of_le (lt_fvSup_of_mem hj) (Nat.le_add_right _ _)))
      obtain ⟨dZ, hSZ₀', hdZ⟩ := hWit₀ aX ⟨⟨d, hdP⟩, (hχu_iff ⟨d, hdP⟩).mpr hdP_eval⟩
      have hdZ_eval := (hχu_iff ⟨dZ.1, ⟨Z₀, hSZ₀', dZ.2⟩⟩).mp hdZ
      exact ⟨dZ.1, dZ.2, ⟨Z₀, hSZ₀', dZ.2⟩, (ev_congr mem _ (by funext i; cases i using Fin.cases with | zero => rfl | succ i1 => cases i1 using Fin.cases <;> rfl) rfl).mp
        ((ev_relativize mem φP P hφP _ ε χ).mpr hdZ_eval)⟩
    obtain ⟨C', hC'_iff⟩ := exists_insert hZF X C
    have hC'S : ∀ W : V, mem W C' → S W := by
      intro W hWC'
      rcases (hC'_iff W).mp hWC' with rfl | hWC
      · exact hSX
      · obtain ⟨u, huX, hls⟩ := (hC W).mp hWC
        exact hΦS u W ((scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS u).2 (hGood_of_mem u huX) W hls)
    obtain ⟨U, hSU, hU⟩ := hUnionS C' hC'S
    refine ⟨U, hSU, fun w hwX => (hU w).mpr ⟨X, (hC'_iff X).mpr (Or.inl rfl), hwX⟩, fun a ⟨d, hd⟩ => ?_⟩
    obtain ⟨Zu, hZu_ls, _⟩ := hFunc (a 0).1
    have hZuC : mem Zu C := (hC Zu).mpr ⟨(a 0).1, (a 0).2, hZu_ls⟩
    have hZuGood : exEv.choose mem ![(a 0).1, Zu] ε' φGood :=
      (scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS (a 0).1).2
        (hGood_of_mem (a 0).1 (a 0).2) Zu hZu_ls
    obtain ⟨_, _, hZuWit⟩ := (hGood_iff (a 0).1 Zu).mp hZuGood
    obtain ⟨d', hd'Zu, hd'P, hd'Rel⟩ := hZuWit (fun j => (a j.succ).1) (fun j => (a j.succ).2)
      ⟨d.1, d.2, (ev_congr mem _ (by funext i; cases i using Fin.cases with | zero => rfl | succ i1 => cases i1 using Fin.cases <;> rfl) rfl).mp ((ev_relativize mem φP P hφP _ ε χ).mpr hd)⟩
    have hd'U : mem d' U := (hU d').mpr ⟨Zu, (hC'_iff Zu).mpr (Or.inr hZuC), hd'Zu⟩
    refine ⟨⟨d', hd'U⟩, hSU, ?_⟩
    exact (ev_relativize mem φP P hφP _ ε χ).mp ((ev_congr mem _ (by funext i; cases i using Fin.cases with | zero => rfl | succ i1 => cases i1 using Fin.cases <;> rfl) rfl).mp hd'Rel)

private def witnessList : {m : ℕ} → SetTheorySemisentence m → List (Σ k : ℕ, SetTheorySemisentence (k + 1))
  | _, Semiformula.verum => []
  | _, Semiformula.falsum => []
  | _, Semiformula.rel _ _ => []
  | _, Semiformula.nrel _ _ => []
  | _, Semiformula.and φ₁ φ₂ => witnessList φ₁ ++ witnessList φ₂
  | _, Semiformula.or φ₁ φ₂ => witnessList φ₁ ++ witnessList φ₂
  | k, Semiformula.all φ => ⟨k, ∼φ⟩ :: witnessList φ
  | k, Semiformula.exs φ => ⟨k, φ⟩ :: witnessList φ

private def closedOne (φP : SetTheorySemisentence 1) {m : ℕ} (χ : SetTheorySemisentence (m + 1)) :
    SetTheorySemisentence 2 :=
  let relChi : SetTheorySemisentence ((2 + m) + 1) :=
    Rew.bind (#0 :> fun i : Fin m => #((finCastL 2 i).succ)) Empty.elim ▹ relativize φP χ
  ballMemMany (0 : Fin 2) m
    ((∃¹ (pAt0 φP ⋏ relChi)) 🡒
      Semiformula.bexsMem (#(finSuccN (1 : Fin 2) m)) (pAt0 φP ⋏ relChi))

private def closedAll (φP : SetTheorySemisentence 1) :
    List (Σ k : ℕ, SetTheorySemisentence (k + 1)) → SetTheorySemisentence 2
  | [] => ⊤
  | ⟨_, χ⟩ :: rest => closedOne φP χ ⋏ closedAll φP rest

private lemma ev_closedOne {V : Type} {mem : V → V → Prop} (φS : SetTheorySemisentence 1)
    (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W) ↔ exEv.choose mem ![x] Empty.elim φP)
    {m : ℕ} (χ : SetTheorySemisentence (m + 1)) (X Y : V) (hSX : exEv.choose mem ![X] Empty.elim φS)
    (hSY : exEv.choose mem ![Y] Empty.elim φS) :
    exEv.choose mem ![X, Y] Empty.elim (closedOne φP χ) ↔
      ∀ a : Fin m → {x // mem x X},
        (∃ d : {x // ∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W},
          exEv.choose (fun u v : {x // ∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim χ) →
        ∃ d : {x // mem x Y},
          exEv.choose (fun u v : {x // ∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim χ := by
  let S : V → Prop := fun W => exEv.choose mem ![W] Empty.elim φS
  let P : V → Prop := fun x => ∃ W, S W ∧ mem x W
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  unfold closedOne
  rw [ev_ballMemMany]
  have hInner : ∀ (a : Fin m → V) (ha : ∀ i, mem (a i) X) (d : V),
      exEv.choose mem (d :> vecPrepend a ![X, Y]) Empty.elim
        (pAt0 φP ⋏ (Rew.bind (#0 :> fun i : Fin m => #((finCastL 2 i).succ)) Empty.elim ▹ relativize φP χ)) ↔
      ∃ hdP : P d, exEv.choose memP (⟨d, hdP⟩ :> fun i => ⟨a i, ⟨X, hSX, ha i⟩⟩) Empty.elim χ := by
    intro a ha d
    rw [ev_and, ev_pAt0 mem φP P hφP, ev_rew]
    have hev : (fun i : Fin (m + 1) =>
        exTv.choose (d :> vecPrepend a ![X, Y]) Empty.elim
          (Rew.bind (#0 :> fun j : Fin m => #((finCastL 2 j).succ)) Empty.elim #i)) = (d :> a) := by
      funext i
      cases i using Fin.cases with
      | zero => exact tv_bvar _ _ _
      | succ j => exact (tv_bvar _ _ _).trans (vecPrepend_finCastL 2 a ![X, Y] j)
    have hεv : (fun w : Empty =>
        exTv.choose (d :> vecPrepend a ![X, Y]) Empty.elim
          (Rew.bind (#0 :> fun j : Fin m => #((finCastL 2 j).succ)) Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [hev, hεv]
    have K : ∀ hdP : P d, exEv.choose mem (d :> a) Empty.elim (relativize φP χ) ↔
        exEv.choose memP (⟨d, hdP⟩ :> fun i => ⟨a i, ⟨X, hSX, ha i⟩⟩) Empty.elim χ := fun hdP =>
      (ev_congr mem _ (by funext i; cases i using Fin.cases <;> rfl) (funext fun w => w.elim)).trans
        (ev_relativize mem φP P hφP _ Empty.elim χ)
    exact ⟨fun ⟨hdP, h⟩ => ⟨hdP, (K hdP).mp h⟩, fun ⟨hdP, h⟩ => ⟨hdP, (K hdP).mpr h⟩⟩
  constructor
  · intro h a ⟨d, hd⟩
    have h1 := h (fun i => (a i).1) (fun i => (a i).2)
    rw [ev_imp, ev_exs, ev_bexsMem] at h1
    have hYslot : exTv.choose (vecPrepend (fun i => (a i).1) ![X, Y]) Empty.elim (#(finSuccN (1 : Fin 2) m)) = Y :=
      (tv_bvar _ _ _).trans (vecPrepend_finSuccN (1 : Fin 2) (fun i => (a i).1) ![X, Y])
    rw [hYslot] at h1
    obtain ⟨d', hd'Y, hd'in⟩ := h1 ⟨d.1, (hInner (fun i => (a i).1) (fun i => (a i).2) d.1).mpr ⟨d.2, hd⟩⟩
    obtain ⟨_, hd'ev⟩ := (hInner (fun i => (a i).1) (fun i => (a i).2) d').mp hd'in
    exact ⟨⟨d', hd'Y⟩, hd'ev⟩
  · intro h a ha
    rw [ev_imp, ev_exs, ev_bexsMem]
    have hYslot : exTv.choose (vecPrepend a ![X, Y]) Empty.elim (#(finSuccN (1 : Fin 2) m)) = Y :=
      (tv_bvar _ _ _).trans (vecPrepend_finSuccN (1 : Fin 2) a ![X, Y])
    rw [hYslot]
    rintro ⟨d, hdin⟩
    obtain ⟨hdP, hdev⟩ := (hInner a ha d).mp hdin
    obtain ⟨d', hd'ev⟩ := h (fun i => ⟨a i, ha i⟩) ⟨⟨d, hdP⟩, hdev⟩
    exact ⟨d'.1, d'.2, (hInner a ha d'.1).mpr ⟨⟨Y, hSY, d'.2⟩, hd'ev⟩⟩

private lemma ev_closedAll {V : Type} {mem : V → V → Prop} (φS : SetTheorySemisentence 1)
    (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W) ↔ exEv.choose mem ![x] Empty.elim φP)
    (L : List (Σ k : ℕ, SetTheorySemisentence (k + 1))) (X Y : V)
    (hSX : exEv.choose mem ![X] Empty.elim φS) (hSY : exEv.choose mem ![Y] Empty.elim φS) :
    exEv.choose mem ![X, Y] Empty.elim (closedAll φP L) ↔
      ∀ p ∈ L, ∀ a : Fin p.1 → {x // mem x X},
        (∃ d : {x // ∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W},
          exEv.choose (fun u v : {x // ∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim p.2) →
        ∃ d : {x // mem x Y},
          exEv.choose (fun u v : {x // ∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim p.2 := by
  induction L with
  | nil =>
    simp only [closedAll, ev_verum, List.not_mem_nil, false_implies, forall_const]
  | cons hd tl ih =>
    rcases hd with ⟨m, χ⟩
    dsimp only [closedAll]
    rw [ev_and, ev_closedOne φS φP hφP χ X Y hSX hSY, ih]
    constructor
    · rintro ⟨h1, h2⟩ p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact h1
      · exact h2 p htl
    · intro h
      exact ⟨h ⟨m, χ⟩ (List.mem_cons_self ..), fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

private lemma exists_closedAll_stage {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1) (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, exEv.choose mem ![W] Empty.elim φS ∧ mem x W) ↔ exEv.choose mem ![x] Empty.elim φP)
    (hTransS : ∀ X, exEv.choose mem ![X] Empty.elim φS → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, exEv.choose mem ![X] Empty.elim φS → exEv.choose mem ![Y] Empty.elim φS → X = Y ∨ mem X Y ∨ mem Y X)
    (hUnionS : ∀ C, (∀ X, mem X C → exEv.choose mem ![X] Empty.elim φS) →
      ∃ U, exEv.choose mem ![U] Empty.elim φS ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X)
    (L : List (Σ k : ℕ, SetTheorySemisentence (k + 1))) (X : V) (hSX : exEv.choose mem ![X] Empty.elim φS) :
    ∃ Z : V, exEv.choose mem ![Z] Empty.elim φS ∧ (∀ u, mem u X → mem u Z) ∧
      exEv.choose mem ![X, Z] Empty.elim (closedAll φP L) := by
  let S : V → Prop := fun W => exEv.choose mem ![W] Empty.elim φS
  let P : V → Prop := fun x => ∃ W, S W ∧ mem x W
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  induction L with
  | nil => exact ⟨X, hSX, fun _ h => h, (ev_verum _ _ _).2 trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨m, χ⟩
    obtain ⟨Z₁, hSZ₁, hXZ₁, hCl₁⟩ := ih
    have hZ₂_ex : ∃ Z₂ : V, S Z₂ ∧ (∀ u, mem u X → mem u Z₂) ∧
        exEv.choose mem ![X, Z₂] Empty.elim (closedOne φP χ) := by
      by_cases hPne : ∃ p0 : V, P p0
      · obtain ⟨p0, hp0⟩ := hPne
        let ε0 : ℕ → {x // P x} := fun _ => ⟨p0, hp0⟩
        obtain ⟨Z₂, hSZ₂, hXZ₂, hWit⟩ :=
          exists_closed_stage hZF φS hTransS hTrichS hUnionS m (Rew.emb ▹ χ) ε0 X hSX
        refine ⟨Z₂, hSZ₂, hXZ₂, (ev_closedOne φS φP hφP χ X Z₂ hSX hSZ₂).mpr fun a ⟨d, hd⟩ => ?_⟩
        obtain ⟨dZ, _, hdZ⟩ := hWit a ⟨d, (ev_emb ..).mpr hd⟩
        exact ⟨dZ, (ev_emb ..).mp hdZ⟩
      · refine ⟨X, hSX, fun _ h => h, (ev_closedOne φS φP hφP χ X X hSX hSX).mpr fun _ ⟨d, _⟩ => ?_⟩
        exact False.elim (hPne ⟨d.1, d.2⟩)
    obtain ⟨Z₂, hSZ₂, hXZ₂, hCl₂⟩ := hZ₂_ex
    obtain ⟨Z, _, hSZ, hZ₁Z, hZ₂Z⟩ := stage_sup hTransS hTrichS hSZ₁ hSZ₂
    refine ⟨Z, hSZ, fun u hu => hZ₁Z u (hXZ₁ u hu), ?_⟩
    dsimp only [closedAll]
    rw [ev_and, ev_closedOne φS φP hφP χ X Z hSX hSZ, ev_closedAll φS φP hφP tl X Z hSX hSZ]
    refine ⟨fun a h => ?_, fun p hp a h => ?_⟩
    · obtain ⟨d, hd⟩ := (ev_closedOne φS φP hφP χ X Z₂ hSX hSZ₂).mp hCl₂ a h
      exact ⟨⟨d.1, hZ₂Z d.1 d.2⟩, hd⟩
    · obtain ⟨d, hd⟩ := (ev_closedAll φS φP hφP tl X Z₁ hSX hSZ₁).mp hCl₁ p hp a h
      exact ⟨⟨d.1, hZ₁Z d.1 d.2⟩, hd⟩

private def isAttempt (φNext : SetTheorySemisentence 2) : SetTheorySemiproposition 2 :=
  let cBase : SetTheorySemiproposition 2 :=
    ∀¹ ((Rew.bind ![#0] Empty.elim ▹ isEmpty) 🡒
      Semiformula.bexsMem #1 (Rew.bind ![#0, #1, (&0 : Semiterm ℒₛₑₜ ℕ 4)] Empty.elim ▹ SetTheory.kpair.dfn))
  let cStep : SetTheorySemiproposition 2 :=
    Semiformula.ballMem #1
      (∀¹ ((Semiformula.bexsMem #2 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (∀¹ ((Rew.bind ![#0, #2] Empty.elim ▹ isSucc) 🡒
          (∀¹ ((Rew.bind ![#2, #0] Empty.elim ▹ φNext) 🡒
            Semiformula.bexsMem #4 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)))))))
  let cUniq : SetTheorySemiproposition 2 :=
    ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2]) ⋎
         (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2])) 🡒
      ∀¹ (∀¹ ((Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0])))
  cBase ⋏ (cStep ⋏ cUniq)

private lemma ev_isAttempt {V : Type} {mem : V → V → Prop} (φNext : SetTheorySemisentence 2)
    (X₀ f n : V) :
    exEv.choose mem ![f, n] (fun _ => X₀) (isAttempt φNext) ↔
      (∀ e : V, (∀ y, ¬ mem y e) → ∃ p, mem p f ∧ exEv.choose mem ![p, e, X₀] Empty.elim SetTheory.kpair.dfn) ∧
      (∀ k : V, mem k n → ∀ y : V, (∃ p, mem p f ∧ exEv.choose mem ![p, k, y] Empty.elim SetTheory.kpair.dfn) →
        ∀ k' : V, (∀ z, mem z k' ↔ z = k ∨ mem z k) →
        ∀ y' : V, exEv.choose mem ![y, y'] Empty.elim φNext →
          ∃ p', mem p' f ∧ exEv.choose mem ![p', k', y'] Empty.elim SetTheory.kpair.dfn) ∧
      (∀ k : V, (k = n ∨ mem k n) → ∀ y₁ y₂ : V,
        (∃ p, mem p f ∧ exEv.choose mem ![p, k, y₁] Empty.elim SetTheory.kpair.dfn) →
        (∃ p, mem p f ∧ exEv.choose mem ![p, k, y₂] Empty.elim SetTheory.kpair.dfn) → y₁ = y₂) := by
  unfold isAttempt
  rw [ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [ev_all]
    refine forall_congr' fun e => ?_
    rw [ev_imp, ev_emp, ev_bexsMem, tv_bvar]
    refine imp_congr Iff.rfl (exists_congr fun p => and_congr Iff.rfl ?_)
    rw [ev_rew]
    exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i; exacts [tv_bvar _ _ _, tv_bvar _ _ _, tv_fvar _ _ _]) (funext fun w => w.elim)
  · rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun k => imp_congr Iff.rfl ?_
    rw [ev_all]
    refine forall_congr' fun y => ?_
    rw [ev_imp, ev_bexsMem, tv_bvar]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) ?_
    · exact ev_kp ..
    · rw [ev_all]
      refine forall_congr' fun k' => ?_
      rw [ev_imp, ev_rew]
      refine imp_congr ?_ ?_
      · have he1 : (fun i : Fin 2 => exTv.choose (k' :> y :> k :> ![f, n]) (fun _ : ℕ => X₀)
            (Rew.bind ![#0, #2] Empty.elim #i)) = ![k', k] := by funext i; fin_cases i <;> exact tv_bvar _ _ _
        have hε1 : (fun w : Empty => exTv.choose (k' :> y :> k :> ![f, n]) (fun _ : ℕ => X₀)
            (Rew.bind ![#0, #2] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
        rw [he1, hε1]
        unfold isSucc; rw [ev_all]; refine forall_congr' fun z => ?_
        rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op]; simp only [tv_bvar]; rfl
      · rw [ev_all]
        refine forall_congr' fun y' => ?_
        rw [ev_imp, ev_rew, ev_bexsMem, tv_bvar]
        refine imp_congr (ev_congr mem φNext (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
          (exists_congr fun p' => and_congr Iff.rfl ?_)
        exact ev_kp ..
  · rw [ev_all]
    refine forall_congr' fun k => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar]
    refine imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun y₁ => ?_
    rw [ev_all]; refine forall_congr' fun y₂ => ?_
    rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op]
    simp only [tv_bvar]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl)
    · exact ev_kp ..
    · exact ev_kp ..

private lemma att_restrict {V : Type} {mem : V → V → Prop} (φNext : SetTheorySemisentence 2) (X₀ f n n' : V)
    (hn' : ∀ z, mem z n' ↔ z = n ∨ mem z n) (h : exEv.choose mem ![f, n'] (fun _ => X₀) (isAttempt φNext)) :
    exEv.choose mem ![f, n] (fun _ => X₀) (isAttempt φNext) := by
  obtain ⟨hBase, hStep, hUniq⟩ := (ev_isAttempt φNext X₀ f n').mp h
  exact (ev_isAttempt φNext X₀ f n).mpr ⟨hBase, fun k hkn => hStep k ((hn' k).mpr (Or.inr hkn)),
    fun k hkn => hUniq k (Or.inr ((hn' k).mpr hkn))⟩

private def φIter (φNext : SetTheorySemisentence 2) : SetTheorySemiproposition 2 :=
  ∃¹ ((Rew.bind ![#0, #1] (fun j => &j) ▹ isAttempt φNext) ⋏
      Semiformula.bexsMem #0 (Rew.bind ![#0, #2, #3] Empty.elim ▹ SetTheory.kpair.dfn))

private lemma ev_φIter {V : Type} {mem : V → V → Prop} (φNext : SetTheorySemisentence 2)
    (X₀ n y : V) :
    exEv.choose mem ![n, y] (fun _ => X₀) (φIter φNext) ↔
      ∃ f : V, exEv.choose mem ![f, n] (fun _ => X₀) (isAttempt φNext) ∧
        ∃ p : V, mem p f ∧ exEv.choose mem ![p, n, y] Empty.elim SetTheory.kpair.dfn := by
  unfold φIter
  rw [ev_exs]
  refine exists_congr fun f => ?_
  rw [ev_and, ev_rew, ev_bexsMem, tv_bvar]
  refine and_congr (ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun _ => tv_fvar _ _ _))
    (exists_congr fun p => and_congr Iff.rfl ?_)
  exact ev_kp ..

private def φInd (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2) :
    SetTheorySemiproposition 1 :=
  ∃¹ (∃¹ (
    (Rew.bind ![#1, #2] (fun j => &j) ▹ isAttempt φNext) ⋏
    (Semiformula.ballMem #1
      (∃¹ (∃¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #5]) ⋎
                (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #5])) ⋏
               (Rew.bind ![#2, #1, #0] Empty.elim ▹ SetTheory.kpair.dfn))))) ⋏
    (Semiformula.bexsMem #1 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
    (Rew.bind ![#0] Empty.elim ▹ φS) ⋏
    (∀¹ ((Rew.bind ![#0, #3] (fun j => &j) ▹ isAttempt φNext) 🡒
      ((Semiformula.bexsMem #0 (Rew.bind ![#0, #4, #2] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
       (∀¹ ((Semiformula.bexsMem #1 (Rew.bind ![#0, #5, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
         Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2])))))))

private lemma ev_φInd {V : Type} {mem : V → V → Prop}
    (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2) (X₀ n : V) :
    exEv.choose mem ![n] (fun _ => X₀) (φInd φS φNext) ↔
      ∃ f y : V,
        exEv.choose mem ![f, n] (fun _ => X₀) (isAttempt φNext) ∧
        (∀ p, mem p f → ∃ k w, (k = n ∨ mem k n) ∧ exEv.choose mem ![p, k, w] Empty.elim SetTheory.kpair.dfn) ∧
        (∃ p, mem p f ∧ exEv.choose mem ![p, n, y] Empty.elim SetTheory.kpair.dfn) ∧
        exEv.choose mem ![y] Empty.elim φS ∧
        (∀ f', exEv.choose mem ![f', n] (fun _ => X₀) (isAttempt φNext) →
          (∃ p, mem p f' ∧ exEv.choose mem ![p, n, y] Empty.elim SetTheory.kpair.dfn) ∧
          (∀ y', (∃ p, mem p f' ∧ exEv.choose mem ![p, n, y'] Empty.elim SetTheory.kpair.dfn) → y' = y)) := by
  unfold φInd
  rw [ev_exs]; refine exists_congr fun f => ?_
  rw [ev_exs]; refine exists_congr fun y => ?_
  rw [ev_and, ev_and, ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [ev_rew]
    exact ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun _ => tv_fvar _ _ _)
  · rw [ev_ballMem, tv_bvar]; refine forall_congr' fun p => imp_congr Iff.rfl ?_
    rw [ev_exs]; refine exists_congr fun k => ?_
    rw [ev_exs]; refine exists_congr fun w => ?_
    rw [ev_and, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar]
    exact and_congr Iff.rfl (ev_kp ..)
  · rw [ev_bexsMem, tv_bvar]; refine exists_congr fun p => and_congr Iff.rfl ?_
    exact ev_kp ..
  · exact ev_b1 ..
  · rw [ev_all]; refine forall_congr' fun f' => ?_
    rw [ev_imp, ev_rew, ev_and]
    refine imp_congr
      (ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun _ => tv_fvar _ _ _))
      (and_congr ?_ ?_)
    · rw [ev_bexsMem, tv_bvar]; refine exists_congr fun p => and_congr Iff.rfl ?_
      exact ev_kp ..
    · rw [ev_all]; refine forall_congr' fun y' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      exact ev_kp ..

private lemma iter_omega_chain {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2)
    (hNextFunc : ∀ X : V, ∃! Y : V, exEv.choose mem ![X, Y] Empty.elim φNext)
    (hNextStage : ∀ X Y : V, exEv.choose mem ![X] Empty.elim φS → exEv.choose mem ![X, Y] Empty.elim φNext →
      exEv.choose mem ![Y] Empty.elim φS)
    (X₀ : V) (hX₀ : exEv.choose mem ![X₀] Empty.elim φS) :
    ∃ C : V, mem X₀ C ∧ (∀ Z : V, mem Z C → exEv.choose mem ![Z] Empty.elim φS) ∧
      (∀ Z Y : V, mem Z C → exEv.choose mem ![Z, Y] Empty.elim φNext → mem Y C) := by
  have hExt := zf_ext hZF
  obtain ⟨eV, heV⟩ := zf_empty hZF
  obtain ⟨ωV, hω_iff, hω_emp, hω_succ, hω_ind⟩ := exists_omega hZF
  obtain ⟨J, hJ⟩ := zf_sep hZF (φInd φS φNext) (fun _ => X₀) ωV
  have hJ_iff : ∀ n : V, mem n J ↔ mem n ωV ∧ exEv.choose mem ![n] (fun _ => X₀) (φInd φS φNext) := hJ
  have hJ_emp : ∀ e : V, (∀ y, ¬ mem y e) → mem e J := by
    intro e he
    refine (hJ_iff e).mpr ⟨hω_emp e he, (ev_φInd φS φNext X₀ e).mpr ?_⟩
    obtain ⟨p0, hp0⟩ := kpair_exists hZF e X₀
    obtain ⟨f0, hf0⟩ := zf_pair hZF p0 p0
    have hf0_iff : ∀ q : V, mem q f0 ↔ q = p0 := fun q => (hf0 q).trans or_self_iff
    have hf0_att : exEv.choose mem ![f0, e] (fun _ => X₀) (isAttempt φNext) := by
      rw [ev_isAttempt]
      refine ⟨?_, ?_, ?_⟩
      · intro e' he'
        have heq : e' = e := (hExt e' e).mpr fun z => ⟨fun h => False.elim (he' z h), fun h => False.elim (he z h)⟩
        subst heq
        exact ⟨p0, (hf0_iff p0).mpr rfl, hp0⟩
      · intro k hk; exact False.elim (he k hk)
      · intro k _ y₁ y₂ ⟨p1, hp1, hk1⟩ ⟨p2, hp2, hk2⟩
        rw [(hf0_iff p1).mp hp1] at hk1
        rw [(hf0_iff p2).mp hp2] at hk2
        exact (kpair_inj hZF hk1 hk2).2
    refine ⟨f0, X₀, hf0_att, ?_, ⟨p0, (hf0_iff p0).mpr rfl, hp0⟩, hX₀, ?_⟩
    · intro p hp
      rw [(hf0_iff p).mp hp]
      exact ⟨e, X₀, Or.inl rfl, hp0⟩
    · intro f' hf'
      obtain ⟨hBase, _, hUniq⟩ := (ev_isAttempt φNext X₀ f' e).mp hf'
      have h0 : ∃ p, mem p f' ∧ exEv.choose mem ![p, e, X₀] Empty.elim SetTheory.kpair.dfn := hBase e he
      exact ⟨h0, fun y' hy' => hUniq e (Or.inl rfl) y' X₀ hy' h0⟩
  have hJ_succ : ∀ n : V, mem n J → ∀ n' : V, (∀ z, mem z n' ↔ z = n ∨ mem z n) → mem n' J := by
    intro n hnJ n' hn'
    obtain ⟨hnω, hnInd⟩ := (hJ_iff n).mp hnJ
    obtain ⟨f, y, hf_att, hf_dom, ⟨pn, hpnf, hpnk⟩, hyS, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp hnInd
    obtain ⟨y', hy'Next, hy'Uniq⟩ := hNextFunc y
    have hy'S : exEv.choose mem ![y'] Empty.elim φS := hNextStage y y' hyS hy'Next
    have hn'_ne_n : n' ≠ n := fun h => no_self_mem hZF n (h ▸ (hn' n).mpr (Or.inl rfl))
    have hn'_nmem_n : ¬ mem n' n := no_two_cycle hZF ((hn' n).mpr (Or.inl rfl))
    obtain ⟨p', hp'k⟩ := kpair_exists hZF n' y'
    obtain ⟨f', hf'_iff⟩ := exists_insert hZF p' f
    have hf'_att : exEv.choose mem ![f', n'] (fun _ => X₀) (isAttempt φNext) := by
      obtain ⟨hBase, hStep, hUniq⟩ := (ev_isAttempt φNext X₀ f n).mp hf_att
      have hmem : ∀ k p w, mem k n' → mem p f' →
          exEv.choose mem ![p, k, w] Empty.elim SetTheory.kpair.dfn → mem p f := by
        intro k p w hk hpf' hpk
        rcases (hf'_iff p).mp hpf' with rfl | hpf
        · exact (no_self_mem hZF n' ((kpair_inj hZF hpk hp'k).1 ▸ hk)).elim
        · exact hpf
      have heq : ∀ p w, mem p f' → exEv.choose mem ![p, n', w] Empty.elim SetTheory.kpair.dfn → p = p' := by
        intro p w hpf' hpk
        rcases (hf'_iff p).mp hpf' with rfl | hpf
        · rfl
        · obtain ⟨k0, w0, hk0, hpk0⟩ := hf_dom p hpf
          obtain rfl := (kpair_inj hZF hpk hpk0).1
          exact (hk0.elim hn'_ne_n hn'_nmem_n).elim
      rw [ev_isAttempt]
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨p, hpf, hpk⟩ := hBase e he
        exact ⟨p, (hf'_iff p).mpr (Or.inr hpf), hpk⟩
      · intro k hkn' u ⟨p, hpf', hpk⟩ k' hk' u' hu'Next
        have hpf := hmem k p u hkn' hpf' hpk
        rcases (hn' k).mp hkn' with rfl | hkn
        · have hu_eq : u = y := hUniq k (Or.inl rfl) u y ⟨p, hpf, hpk⟩ ⟨pn, hpnf, hpnk⟩
          subst hu_eq
          have hk'_eq : k' = n' := (hExt k' n').mpr fun z => (hk' z).trans (hn' z).symm
          subst hk'_eq
          have hu'_eq : u' = y' := hy'Uniq u' hu'Next
          subst hu'_eq
          exact ⟨p', (hf'_iff p').mpr (Or.inl rfl), hp'k⟩
        · obtain ⟨q, hqf, hqk⟩ := hStep k hkn u ⟨p, hpf, hpk⟩ k' hk' u' hu'Next
          exact ⟨q, (hf'_iff q).mpr (Or.inr hqf), hqk⟩
      · intro k hkn' u₁ u₂ ⟨p1, hp1f', hp1k⟩ ⟨p2, hp2f', hp2k⟩
        rcases hkn' with rfl | hkn'
        · obtain rfl := heq p1 _ hp1f' hp1k
          obtain rfl := heq p2 _ hp2f' hp2k
          exact (kpair_inj hZF hp1k hp2k).2
        · exact hUniq k ((hn' k).mp hkn') u₁ u₂ ⟨p1, hmem k p1 _ hkn' hp1f' hp1k, hp1k⟩
            ⟨p2, hmem k p2 _ hkn' hp2f' hp2k, hp2k⟩
    refine (hJ_iff n').mpr ⟨hω_succ n hnω n' hn', (ev_φInd φS φNext X₀ n').mpr ?_⟩
    refine ⟨f', y', hf'_att, ?_, ⟨p', (hf'_iff p').mpr (Or.inl rfl), hp'k⟩, hy'S, ?_⟩
    · intro p hp
      rcases (hf'_iff p).mp hp with rfl | hpf
      · exact ⟨n', y', Or.inl rfl, hp'k⟩
      · obtain ⟨k0, w0, hk0, hpk0⟩ := hf_dom p hpf
        exact ⟨k0, w0, Or.inr ((hn' k0).mpr hk0), hpk0⟩
    · intro g hg_att
      obtain ⟨hgn, _⟩ := hUniqN g (att_restrict φNext X₀ g n n' hn' hg_att)
      obtain ⟨_, hStepG, hUniqG⟩ := (ev_isAttempt φNext X₀ g n').mp hg_att
      have hgn' : ∃ p, mem p g ∧ exEv.choose mem ![p, n', y'] Empty.elim SetTheory.kpair.dfn :=
        hStepG n ((hn' n).mpr (Or.inl rfl)) y hgn n' hn' y' hy'Next
      exact ⟨hgn', fun z hz => hUniqG n' (Or.inl rfl) z y' hz hgn'⟩
  have hω_ind_all : ∀ n : V, mem n ωV → exEv.choose mem ![n] (fun _ => X₀) (φInd φS φNext) :=
    fun n hn => ((hJ_iff n).mp (hω_ind J hJ_emp hJ_succ n hn)).2
  let φChain : SetTheorySemiproposition 2 :=
    ((Rew.bind ![#0] Empty.elim ▹ isInω) ⋏ φIter φNext) ⋎
    ((∼(Rew.bind ![#0] Empty.elim ▹ isInω)) ⋏ (Rew.bind ![#1] Empty.elim ▹ isEmpty))
  have hChain_iff : ∀ n y : V, exEv.choose mem ![n, y] (fun _ => X₀) φChain ↔
      (mem n ωV ∧ exEv.choose mem ![n, y] (fun _ => X₀) (φIter φNext)) ∨
      (¬ mem n ωV ∧ ∀ z : V, ¬ mem z y) := by
    intro n y
    dsimp only [φChain]
    rw [ev_or, ev_and, ev_and, ev_neg, ev_emp, ev_b1, ← hω_iff]; rfl
  have hChainFunc : ∀ n : V, ∃! y : V, exEv.choose mem ![n, y] (fun _ => X₀) φChain := by
    intro n
    by_cases hnω : mem n ωV
    · obtain ⟨f, y, hf_att, _, hfy, _, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
      refine ⟨y, (hChain_iff n y).mpr (Or.inl ⟨hnω, (ev_φIter φNext X₀ n y).mpr ⟨f, hf_att, hfy⟩⟩), fun z hz => ?_⟩
      rcases (hChain_iff n z).mp hz with ⟨_, hIter⟩ | ⟨hno, _⟩
      · obtain ⟨f', hf'_att, hfz⟩ := (ev_φIter φNext X₀ n z).mp hIter
        exact (hUniqN f' hf'_att).2 z hfz
      · exact False.elim (hno hnω)
    · refine ⟨eV, (hChain_iff n eV).mpr (Or.inr ⟨hnω, heV⟩), fun z hz => ?_⟩
      rcases (hChain_iff n z).mp hz with ⟨hyes, _⟩ | ⟨_, hzEmp⟩
      · exact False.elim (hnω hyes)
      · exact (hExt z eV).mpr fun w => ⟨fun h => False.elim (hzEmp w h), fun h => False.elim (heV w h)⟩
  obtain ⟨C, hC⟩ := zf_rep hZF φChain (fun _ => X₀) hChainFunc ωV
  have hC_iff : ∀ Z : V, mem Z C ↔ ∃ n : V, mem n ωV ∧ exEv.choose mem ![n, Z] (fun _ => X₀) (φIter φNext) := by
    intro Z
    rw [hC]
    refine exists_congr fun n => ?_
    constructor
    · rintro ⟨hnω, hCh⟩
      rcases (hChain_iff n Z).mp hCh with ⟨_, hIt⟩ | ⟨hno, _⟩
      · exact ⟨hnω, hIt⟩
      · exact False.elim (hno hnω)
    · rintro ⟨hnω, hIt⟩
      exact ⟨hnω, (hChain_iff n Z).mpr (Or.inl ⟨hnω, hIt⟩)⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · 
    have heω : mem eV ωV := hω_emp eV heV
    obtain ⟨f, y, hf_att, _, hfy, _, _⟩ := (ev_φInd φS φNext X₀ eV).mp (hω_ind_all eV heω)
    obtain ⟨hBase, _, hUniq⟩ := (ev_isAttempt φNext X₀ f eV).mp hf_att
    have hyX₀ : y = X₀ := hUniq eV (Or.inl rfl) y X₀ hfy (hBase eV heV)
    rw [← hyX₀]
    exact (hC_iff y).mpr ⟨eV, heω, (ev_φIter φNext X₀ eV y).mpr ⟨f, hf_att, hfy⟩⟩
  · 
    intro Z hZC
    obtain ⟨n, hnω, hIt⟩ := (hC_iff Z).mp hZC
    obtain ⟨_, y, _, _, _, hyS, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
    obtain ⟨f', hf'_att, hf'Z⟩ := (ev_φIter φNext X₀ n Z).mp hIt
    have hZy : Z = y := (hUniqN f' hf'_att).2 Z hf'Z
    rw [hZy]; exact hyS
  · 
    intro Z Y hZC hNextZY
    obtain ⟨n, hnω, hIt⟩ := (hC_iff Z).mp hZC
    obtain ⟨n', hn'⟩ := exists_succ hZF n
    have hn'ω : mem n' ωV := hω_succ n hnω n' hn'
    obtain ⟨f', y', hf'_att, _, _, _, _⟩ := (ev_φInd φS φNext X₀ n').mp (hω_ind_all n' hn'ω)
    obtain ⟨_, y0, _, _, _, _, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
    obtain ⟨fZ, hfZ_att, hfZZ⟩ := (ev_φIter φNext X₀ n Z).mp hIt
    have hZy0 : Z = y0 := (hUniqN fZ hfZ_att).2 Z hfZZ
    subst hZy0
    have hf'Z : ∃ p, mem p f' ∧ exEv.choose mem ![p, n, Z] Empty.elim SetTheory.kpair.dfn := (hUniqN f' (att_restrict φNext X₀ f' n n' hn' hf'_att)).1
    obtain ⟨_, hStep', _⟩ := (ev_isAttempt φNext X₀ f' n').mp hf'_att
    have hf'Y : ∃ p, mem p f' ∧ exEv.choose mem ![p, n', Y] Empty.elim SetTheory.kpair.dfn :=
      hStep' n ((hn' n).mpr (Or.inl rfl)) Z hf'Z n' hn' Y hNextZY
    exact (hC_iff Y).mpr ⟨n', hn'ω, (ev_φIter φNext X₀ n' Y).mpr ⟨f', hf'_att, hf'Y⟩⟩

private lemma tarski_vaught {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (Y : V) (hY : S Y) :
    let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
    ∀ {m : ℕ} (φ : SetTheorySemisentence m),
      (∀ p ∈ witnessList φ, ∀ q : Fin p.1 → {x // mem x Y},
        (∃ d : {x // P x}, exEv.choose (fun a b : {x // P x} => mem a.1 b.1)
          (d :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim p.2) →
        ∃ d : {x // mem x Y}, exEv.choose (fun a b : {x // P x} => mem a.1 b.1)
          (⟨d.1, ⟨Y, hY, d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim p.2) →
      ∀ q : Fin m → {x // mem x Y},
        exEv.choose (fun a b : {x // mem x Y} => mem a.1 b.1) q Empty.elim φ ↔
        exEv.choose (fun a b : {x // P x} => mem a.1 b.1)
          (fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ := by
  intro P
  let memY : {x // mem x Y} → {x // mem x Y} → Prop := fun a b => mem a.1 b.1
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  have htv : ∀ {m : ℕ} (q : Fin m → {x // mem x Y}) (t : Semiterm ℒₛₑₜ Empty m),
      (exTv.choose q Empty.elim t).1 = (exTv.choose (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim t).1 := by
    intro m q t
    cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  have H : ∀ {m : ℕ} (φ₁ : SetTheorySemisentence (m + 1)) (q : Fin m → {x // mem x Y}),
      (∀ q', exEv.choose memY q' Empty.elim φ₁ ↔
        exEv.choose memP (fun i => ⟨(q' i).1, ⟨Y, hY, (q' i).2⟩⟩) Empty.elim φ₁) → ∀ d : {x // mem x Y},
      exEv.choose memY (d :> q) Empty.elim φ₁ ↔
        exEv.choose memP (⟨d.1, ⟨Y, hY, d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ₁ :=
    fun φ₁ q ih d => (ih (d :> q)).trans (ev_congr memP φ₁ (by funext i; cases i using Fin.cases <;> rfl) rfl)
  intro m φ
  induction φ with
  | verum => intro _ _; simp only [ev_verum_raw]
  | falsum => intro _ _; simp only [ev_falsum_raw]
  | rel r v =>
    intro _ q
    cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, Subtype.ext_iff, Subtype.ext_iff, htv q (v 0), htv q (v 1)]
    | mem => rw [ev_rel_mem, ev_rel_mem, htv q (v 0), htv q (v 1)]
  | nrel r v =>
    intro _ q
    cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, ne_eq, ne_eq, Subtype.ext_iff, Subtype.ext_iff, htv q (v 0), htv q (v 1)]
    | mem => rw [ev_nrel_mem, ev_nrel_mem, htv q (v 0), htv q (v 1)]
  | and φ₁ φ₂ ih1 ih2 =>
    intro hw q
    rw [ev_and_raw, ev_and_raw]
    exact and_congr
      (ih1 (fun p hp => hw p (List.mem_append_left _ hp)) q)
      (ih2 (fun p hp => hw p (List.mem_append_right _ hp)) q)
  | or φ₁ φ₂ ih1 ih2 =>
    intro hw q
    rw [ev_or_raw, ev_or_raw]
    exact or_congr
      (ih1 (fun p hp => hw p (List.mem_append_left _ hp)) q)
      (ih2 (fun p hp => hw p (List.mem_append_right _ hp)) q)
  | all φ₁ ih =>
    intro hw q
    have hih := H φ₁ q (ih fun p hp => hw p (List.mem_cons_of_mem _ hp))
    rw [ev_all_raw, ev_all_raw]
    constructor
    · intro hAll d
      by_contra hnd
      have hneg : exEv.choose memP (d :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim (∼φ₁) :=
        (ev_neg memP _ Empty.elim φ₁).mpr hnd
      obtain ⟨dY, hdY⟩ := hw ⟨_, ∼φ₁⟩ (List.mem_cons_self ..) q ⟨d, hneg⟩
      have hndY : ¬ exEv.choose memP (⟨dY.1, ⟨Y, hY, dY.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ₁ :=
        (ev_neg memP _ Empty.elim φ₁).mp hdY
      exact hndY ((hih dY).mp (hAll dY))
    · intro hAll d
      exact (hih d).mpr (hAll ⟨d.1, ⟨Y, hY, d.2⟩⟩)
  | exs φ₁ ih =>
    intro hw q
    have hih := H φ₁ q (ih fun p hp => hw p (List.mem_cons_of_mem _ hp))
    rw [ev_exs_raw, ev_exs_raw]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨⟨d.1, ⟨Y, hY, d.2⟩⟩, (hih d).mp hd⟩
    · rintro ⟨d, hd⟩
      obtain ⟨dY, hdY⟩ := hw ⟨_, φ₁⟩ (List.mem_cons_self ..) q ⟨d, hd⟩
      exact ⟨dY, (hih dY).mpr hdY⟩

private theorem refl_main {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (φS : SetTheorySemisentence 1)
    (T : V → Prop) (hT : ∀ X, T X ↔ exEv.choose mem ![X] Empty.elim φS)
    (hTransS : ∀ X, T X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, T X → T Y → X = Y ∨ mem X Y ∨ mem Y X)
    (hUnionS : ∀ C, (∀ X, mem X C → T X) → ∃ U, T U ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X)
    (k : ℕ) (ψ : SetTheorySemisentence k) (X₀ : V) (hX₀ : T X₀) :
    ∃ Y, ∃ hY : T Y, (∀ u, mem u X₀ → mem u Y) ∧ ∀ q : Fin k → {x // mem x Y},
      exEv.choose (fun a b : {x // mem x Y} => mem a.1 b.1) q Empty.elim ψ ↔
      exEv.choose (fun a b : {x // ∃ X, T X ∧ mem x X} => mem a.1 b.1)
        (fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim ψ := by
  let S : V → Prop := fun X => exEv.choose mem ![X] Empty.elim φS
  let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
  obtain rfl : S = T := funext fun X => propext (hT X).symm
  
  obtain ⟨φP, hφP⟩ := exφP φS
  replace hφP := hφP mem
  let L := witnessList ψ
  let φGood : SetTheorySemisentence 2 :=
    (Rew.bind ![#1] Empty.elim ▹ φS) ⋏
      ((Rew.bind ![#0, #1] Empty.elim ▹ isSubsetOf) ⋏ closedAll φP L)
  have hGood_iff : ∀ X Z : V, exEv.choose mem ![X, Z] Empty.elim φGood ↔
      S Z ∧ (∀ u, mem u X → mem u Z) ∧ exEv.choose mem ![X, Z] Empty.elim (closedAll φP L) := by
    intro X Z
    dsimp only [φGood]
    rw [ev_and, ev_and, ev_b1, ev_sub, tv_bvar, tv_bvar]; rfl
  let φNext : SetTheorySemisentence 2 := scottLeast φGood
  have hGoodEmb : ∀ X Z : V,
      exEv.choose mem ![X, Z] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) ↔ exEv.choose mem ![X, Z] Empty.elim φGood :=
    fun _ _ => ev_emb ..
  have hNextEmb : ∀ X Z : V,
      exEv.choose mem ![X, Z] (fun _ : ℕ => X₀) (scottLeast (Rew.emb ▹ φGood)) ↔
      exEv.choose mem ![X, Z] Empty.elim φNext := by
    intro X Z
    rw [ev_scottLeast, ev_scottLeast]
    simp_rw [hGoodEmb]
  have hΦS : ∀ X Z : V, exEv.choose mem ![X, Z] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) → S Z :=
    fun X Z h => ((hGood_iff X Z).mp ((hGoodEmb X Z).mp h)).1
  have hNextFunc : ∀ X : V, ∃! Z : V, exEv.choose mem ![X, Z] Empty.elim φNext := by
    intro X
    obtain ⟨Z, hZ, hUniq⟩ := (scottLeast_unique hZF hTransS hTrichS (Rew.emb ▹ φGood) (fun _ => X₀) hΦS X).1
    exact ⟨Z, (hNextEmb X Z).mp hZ, fun Z' hZ' => hUniq Z' ((hNextEmb X Z').mpr hZ')⟩
  have hNextProps : ∀ X Z : V, S X → exEv.choose mem ![X, Z] Empty.elim φNext →
      S Z ∧ (∀ u, mem u X → mem u Z) ∧ exEv.choose mem ![X, Z] Empty.elim (closedAll φP L) := by
    intro X Z hSX hNext
    obtain ⟨Z₀, hSZ₀, hXZ₀, hCl₀⟩ := exists_closedAll_stage hZF φS φP hφP hTransS hTrichS hUnionS L X hSX
    have hex : ∃ Z₀ : V, exEv.choose mem ![X, Z₀] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) :=
      ⟨Z₀, (hGoodEmb X Z₀).mpr ((hGood_iff X Z₀).mpr ⟨hSZ₀, hXZ₀, hCl₀⟩)⟩
    have hG := (scottLeast_unique hZF hTransS hTrichS (Rew.emb ▹ φGood) (fun _ => X₀) hΦS X).2
      hex Z ((hNextEmb X Z).mpr hNext)
    exact (hGood_iff X Z).mp ((hGoodEmb X Z).mp hG)
  
  obtain ⟨C, hX₀C, hCS, hCNext⟩ :=
    iter_omega_chain hZF φS φNext hNextFunc (fun X Z hSX hN => (hNextProps X Z hSX hN).1) X₀ hX₀
  obtain ⟨Y, hSY, hY_iff⟩ := hUnionS C hCS
  refine ⟨Y, hSY, fun u hu => (hY_iff u).mpr ⟨X₀, hX₀C, hu⟩, fun q => ?_⟩
  
  have hWitY : ∀ p ∈ L, ∀ q' : Fin p.1 → {x // mem x Y},
      (∃ d : {x // P x}, exEv.choose (fun a b : {x // P x} => mem a.1 b.1)
        (d :> fun i => ⟨(q' i).1, ⟨Y, hSY, (q' i).2⟩⟩) Empty.elim p.2) →
      ∃ d : {x // mem x Y}, exEv.choose (fun a b : {x // P x} => mem a.1 b.1)
        (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(q' i).1, ⟨Y, hSY, (q' i).2⟩⟩) Empty.elim p.2 := by
    intro p hp q' ⟨d, hd⟩
    obtain ⟨Z, hZC, hqZ⟩ := stage_sup_fin hTransS hTrichS hCS hX₀C
      (fun i => (q' i).1) (fun i => (hY_iff (q' i).1).mp (q' i).2)
    have hSZ : S Z := hCS Z hZC
    obtain ⟨Z', hNextZZ', _⟩ := hNextFunc Z
    have hZ'C : mem Z' C := hCNext Z Z' hZC hNextZZ'
    obtain ⟨hSZ', _, hCl'⟩ := hNextProps Z Z' hSZ hNextZZ'
    have hAll := (ev_closedAll φS φP hφP L Z Z' hSZ hSZ').mp hCl' p hp
      (fun i => ⟨(q' i).1, hqZ i⟩)
    have hdZ : exEv.choose (fun a b : {x // P x} => mem a.1 b.1)
        (d :> fun i => ⟨(q' i).1, ⟨Z, hSZ, hqZ i⟩⟩) Empty.elim p.2 := by
      refine (ev_congr _ p.2 ?_ rfl).mp hd
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Subtype.ext rfl
    obtain ⟨d', hd'⟩ := hAll ⟨d, hdZ⟩
    have hd'Y : mem d'.1 Y := (hY_iff d'.1).mpr ⟨Z', hZ'C, d'.2⟩
    refine ⟨⟨d'.1, hd'Y⟩, ?_⟩
    refine (ev_congr _ p.2 ?_ rfl).mp hd'
    funext i; cases i using Fin.cases with
    | zero => exact Subtype.ext rfl
    | succ j => exact Subtype.ext rfl
  exact tarski_vaught Y hSY ψ hWitY q

end Refl

end OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V mem hZF_sat φS S P hTransS hSTrich hSUnion hCoverS hSDef
  have hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ := fun ψ hψ =>
    (ev_eq_raw mem ψ Fin.elim0).mpr (hZF_sat ψ hψ)
  have hDefS : ∀ X, S X → ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
      ∃ Y, S Y ∧ ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
        ∃ hu : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, hu⟩ :> p) Empty.elim ψ := by
    intro X hX k ψ p
    obtain ⟨Y, hY, Z, hZY, hZ⟩ := hSDef X hX k ψ p
    refine ⟨Y, hY, Z, hZY, fun u => (hZ u).trans ?_⟩
    exact exists_congr fun hu => (ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p)).symm
  have hReflS := OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.Refl.refl_main hZF φS S (fun X => (ev_eq_raw mem φS ![X]).symm) hTransS hSTrich hSUnion
  have hPTrans : ∀ x y : V, P y → mem x y → P x := by
    rintro x y ⟨X, hSX, hyX⟩ hxy
    exact ⟨X, hSX, hTransS X hSX x y hyX hxy⟩
  have hExtV := zf_ext hZF
  have hPowerV := zf_power hZF
  have hFoundV := zf_found hZF
  
  obtain ⟨φP, hφP⟩ := OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.Refl.exφP φS
  have hφP_iff : ∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP := fun x =>
    (exists_congr fun X => and_congr (ev_eq_raw mem φS ![X]).symm Iff.rfl).trans (hφP mem x)
  
  have hCoverFin : ∀ {k : ℕ} (p : Fin k → {x // P x}),
      ∃ X : V, S X ∧ ∀ i : Fin k, mem (p i).1 X := by
    intro k p
    obtain ⟨A, hA⟩ := v_finset_of_pred hZF p
    obtain ⟨X, hSX, hAX⟩ := hCoverS A (fun a ha => let ⟨i, hi⟩ := (hA a).mp ha; hi ▸ (p i).2)
    exact ⟨X, hSX, fun i => hAX (p i).1 ((hA (p i).1).mpr ⟨i, rfl⟩)⟩
  
  have hStageInP : ∀ X : V, S X → P X := by
    intro X hSX
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 0 ⊤ Fin.elim0
    have hZX : Z = X := (hExtV Z X).mpr fun u =>
      (hZ u).trans ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, (ev_verum _ _ _).mpr trivial⟩⟩
    rw [hZX] at hZY
    exact ⟨Y, hSY, hZY⟩
  
  let memL : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  
  have hEmptyL : ∃ e : {x // P x}, ∀ y : {x // P x}, ¬ memL y e := by
    obtain ⟨eV, heV⟩ := zf_empty hZF
    obtain ⟨X, hSX, _⟩ := hCoverS eV (fun a ha => False.elim (heV a ha))
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 0 ⊥ Fin.elim0
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun y hy => ?_⟩
    obtain ⟨_, hbot⟩ := (hZ y.1).mp hy
    exact (ev_falsum _ _ _).mp hbot
  obtain ⟨eL, heL⟩ := hEmptyL
  have heL_V : ∀ y : V, ¬ mem y eL.1 := fun y hy => heL ⟨y, hPTrans y eL.1 eL.2 hy⟩ hy
  
  have hExtL : ∀ x y : {x // P x}, x = y ↔ ∀ z : {x // P x}, memL z x ↔ memL z y := by
    intro x y
    refine ⟨fun h => by subst h; intro _; exact Iff.rfl, fun h => Subtype.ext ?_⟩
    exact (hExtV x.1 y.1).mpr fun z =>
      ⟨fun hzx => (h ⟨z, hPTrans z x.1 x.2 hzx⟩).mp hzx,
       fun hzy => (h ⟨z, hPTrans z y.1 y.2 hzy⟩).mpr hzy⟩
  
  have hPairL : ∀ x y : {x // P x}, ∃ z : {x // P x}, ∀ w : {x // P x}, memL w z ↔ w = x ∨ w = y := by
    intro x y
    obtain ⟨X, hSX, hxyX⟩ := hCoverFin ![x, y]
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 2
      ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #1]) ⋎
        (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2])) ![⟨x.1, hxyX 0⟩, ⟨y.1, hxyX 1⟩]
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun w => ?_⟩
    change mem w.1 Z ↔ w = x ∨ w = y
    rw [hZ w.1]
    simp only [ev_or, ev_eq_op, tv_bvar]
    constructor
    · rintro ⟨_, h | h⟩ <;> have := congrArg Subtype.val h
      exacts [Or.inl (Subtype.ext this), Or.inr (Subtype.ext this)]
    · rintro (rfl | rfl)
      exacts [⟨hxyX 0, Or.inl rfl⟩, ⟨hxyX 1, Or.inr rfl⟩]
  
  have hUnionL : ∀ x : {x // P x}, ∃ y : {x // P x}, ∀ z : {x // P x},
      memL z y ↔ ∃ w : {x // P x}, memL w x ∧ memL z w := by
    intro x
    obtain ⟨X, hSX, hxX⟩ := x.2
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 1 (Semiformula.bexsMem #1
      (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])) ![⟨x.1, hxX⟩]
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ ∃ w : {x // P x}, mem w.1 x.1 ∧ mem z.1 w.1
    rw [hZ z.1]
    simp only [ev_bexsMem, ev_mem_op, tv_bvar]
    constructor
    · rintro ⟨_, w, hwx, hzw⟩
      exact ⟨⟨w.1, ⟨X, hSX, w.2⟩⟩, hwx, hzw⟩
    · rintro ⟨w, hwx, hzw⟩
      have hwX := hTransS X hSX w.1 x.1 hxX hwx
      exact ⟨hTransS X hSX z.1 w.1 hwX hzw, ⟨w.1, hwX⟩, hwx, hzw⟩
  
  have hSepL : ∀ (φ : SetTheorySemiproposition 1) (ε : ℕ → {x // P x}) (a : {x // P x}),
      ∃ y : {x // P x}, ∀ z : {x // P x}, memL z y ↔ memL z a ∧ exEv.choose memL ![z] ε φ := by
    intro φ ε a
    obtain ⟨k, ψ, hψ⟩ := exCloseFvars φ
    let pP : Fin (k + 1) → {x // P x} := a :> fun i : Fin k => ε i.val
    obtain ⟨X₀, hSX₀, hcov⟩ := hCoverFin pP
    obtain ⟨Y, hSY, hsub, hrefl⟩ := hReflS (k + 1) ψ X₀ hSX₀
    have haY : mem a.1 Y := hsub a.1 (hcov 0)
    have hpY : ∀ i : Fin k, mem (ε i.val).1 Y := fun i => hsub (ε i.val).1 (hcov i.succ)
    let ψ' : SetTheorySemisentence (k + 2) :=
      (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]) ⋏
      (Rew.bind (#0 :> fun i : Fin k => (#(i.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim ▹ ψ)
    let paramsY : Fin (k + 1) → {u // mem u Y} := ⟨a.1, haY⟩ :> fun i : Fin k => ⟨(ε i.val).1, hpY i⟩
    obtain ⟨W, hSW, Z, hZW, hZ⟩ := hDefS Y hSY (k + 1) ψ' paramsY
    refine ⟨⟨Z, ⟨W, hSW, hZW⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ mem z.1 a.1 ∧ exEv.choose memL ![z] ε φ
    rw [hZ z.1]
    have key : ∀ hzY : mem z.1 Y, exEv.choose (fun a b : {x // mem x Y} => mem a.1 b.1)
        (⟨z.1, hzY⟩ :> paramsY) Empty.elim ψ' ↔ mem z.1 a.1 ∧ exEv.choose memL ![z] ε φ := by
      intro hzY
      dsimp only [ψ']
      rw [ev_and, ev_mem_op, tv_bvar, tv_bvar, ev_rew]
      refine and_congr Iff.rfl ((ev_congr _ ψ ?_ (funext fun x => x.elim)).trans
        ((hrefl (⟨z.1, hzY⟩ :> fun j : Fin k => ⟨(ε j.val).1, hpY j⟩)).trans
          ((ev_congr _ ψ ?_ rfl).trans (hψ {x // P x} memL ε z))))
      · funext i; cases i using Fin.cases <;> exact tv_bvar _ _ _
      · funext i; cases i using Fin.cases <;> exact Subtype.ext rfl
    exact ⟨fun ⟨hzY, h⟩ => (key hzY).mp h, fun h => ⟨hTransS Y hSY z.1 a.1 haY h.1, (key _).mpr h⟩⟩
  
  have hInfL : ∃ I : {x // P x},
      (∀ e : {x // P x}, (∀ y : {x // P x}, ¬ memL y e) → memL e I) ∧
      (∀ x : {x // P x}, memL x I → ∀ x' : {x // P x},
        (∀ z : {x // P x}, memL z x' ↔ z = x ∨ memL z x) → memL x' I) := by
    obtain ⟨X₀, hSX₀, heX₀⟩ := eL.2
    obtain ⟨Y, hSY, hsub, hrefl⟩ := hReflS 1 (∃¹ (isSucc ⇜ ![#0, #1])) X₀ hSX₀
    refine ⟨⟨Y, hStageInP Y hSY⟩, fun e he => ?_, fun x hx x' hx' => ?_⟩
    · change mem e.1 Y
      rw [(hExtV e.1 eL.1).mpr fun z =>
        ⟨fun h => (he ⟨z, hPTrans z e.1 e.2 h⟩ h).elim, fun h => (heL_V z h).elim⟩]
      exact hsub _ heX₀
    · obtain ⟨d, hd⟩ := (ev_exs ..).mp ((hrefl ![⟨x.1, hx⟩]).mpr
        ((ev_exs ..).mpr ⟨x', (ev_isSucc ..).mpr fun z => by rw [tv_bvar, tv_bvar]; exact hx' z⟩))
      rw [ev_isSucc, tv_bvar, tv_bvar] at hd
      have hxd : x'.1 = d.1 := (hExtV _ _).mpr fun z => by
        constructor
        · intro hz
          rcases (hx' ⟨z, hPTrans z _ x'.2 hz⟩).mp hz with h | h
          · subst h; exact (hd ⟨z, hx⟩).mpr (Or.inl rfl)
          · exact (hd ⟨z, hTransS Y hSY z x.1 hx h⟩).mpr (Or.inr h)
        · intro hz
          have hzY := hTransS Y hSY z d.1 d.2 hz
          refine (hx' ⟨z, ⟨Y, hSY, hzY⟩⟩).mpr ?_
          rcases (hd ⟨z, hzY⟩).mp hz with h | h
          · have := congrArg Subtype.val h
            exact Or.inl (Subtype.ext this)
          · exact Or.inr h
      change mem x'.1 Y
      rw [hxd]; exact d.2
  
  have hPowerL : ∀ x : {x // P x}, ∃ y : {x // P x},
      ∀ z : {x // P x}, memL z y ↔ ∀ u : {x // P x}, memL u z → memL u x := by
    intro x
    obtain ⟨pV, hpV⟩ := hPowerV x.1
    obtain ⟨A, hA⟩ := zf_sep hZF (Rew.emb ▹ φP) (fun _ => eL.1) pV
    have hA_iff : ∀ z : V, mem z A ↔ (∀ u : V, mem u z → mem u x.1) ∧ P z := by
      intro z
      rw [hA, hpV, OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.Refl.ev_emb, ← hφP_iff z]
    obtain ⟨Ax, hAx⟩ := exists_insert hZF x.1 A
    have hAx_P : ∀ a : V, mem a Ax → P a := by
      intro a ha
      rcases (hAx a).mp ha with rfl | haA
      · exact x.2
      · exact ((hA_iff a).mp haA).2
    obtain ⟨X, hSX, hAxX⟩ := hCoverS Ax hAx_P
    have hxX : mem x.1 X := hAxX x.1 ((hAx x.1).mpr (Or.inl rfl))
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 1 isSubsetOf ![⟨x.1, hxX⟩]
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ ∀ u : {x // P x}, mem u.1 z.1 → mem u.1 x.1
    rw [hZ z.1]
    simp only [isSubsetOf, ev_ballMem, ev_mem_op, tv_bvar]
    constructor
    · rintro ⟨hzX, hsub⟩ u huz
      exact hsub ⟨u.1, hTransS X hSX u.1 z.1 hzX huz⟩ huz
    · intro hsub
      have hsubV : ∀ u : V, mem u z.1 → mem u x.1 := fun u huz => hsub ⟨u, hPTrans u z.1 z.2 huz⟩ huz
      exact ⟨hAxX z.1 ((hAx z.1).mpr (Or.inr ((hA_iff z.1).mpr ⟨hsubV, z.2⟩))), fun u huz => hsubV u.1 huz⟩
  
  have hRepL : ∀ (φ : SetTheorySemiproposition 2) (ε : ℕ → {x // P x}),
      (∀ x : {x // P x}, ∃! y : {x // P x}, exEv.choose memL ![x, y] ε φ) →
      ∀ A : {x // P x}, ∃ Y : {x // P x},
        ∀ y : {x // P x}, memL y Y ↔ ∃ x : {x // P x}, memL x A ∧ exEv.choose memL ![x, y] ε φ := by
    obtain ⟨rel, hrel⟩ := exRelativize φP
    intro φ ε hfunc A
    let φP0 : SetTheorySemiproposition 2 := Rew.bind ![#0] Empty.elim ▹ φP
    let φP1 : SetTheorySemiproposition 2 := Rew.bind ![#1] Empty.elim ▹ φP
    let isEmp1 : SetTheorySemiproposition 2 := Rew.bind ![#1] Empty.elim ▹ isEmpty
    let ψRep : SetTheorySemiproposition 2 :=
      (φP0 ⋏ (φP1 ⋏ rel φ)) ⋎ ((∼φP0) ⋏ isEmp1)
    have hψRep_iff : ∀ x y : V,
        exEv.choose mem ![x, y] (fun j => (ε j).1) ψRep ↔
          (∃ hx : P x, ∃ hy : P y, exEv.choose memL ![⟨x, hx⟩, ⟨y, hy⟩] ε φ) ∨
          (¬ P x ∧ ∀ z : V, ¬ mem z y) := by
      intro x y
      dsimp only [ψRep, φP0, φP1, isEmp1]
      rw [ev_or, ev_and, ev_and, ev_and, ev_neg, OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.Refl.ev_emp, OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.Refl.ev_b1, OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.Refl.ev_b1, ← hφP_iff, ← hφP_iff]
      have K : ∀ (hx : P x) (hy : P y), exEv.choose mem ![x, y] (fun j => (ε j).1) (rel φ) ↔
          exEv.choose memL ![⟨x, hx⟩, ⟨y, hy⟩] ε φ := fun hx hy =>
        (ev_congr mem _ (by funext i; fin_cases i <;> rfl) rfl).trans (hrel mem P hφP_iff _ ε φ)
      exact or_congr ⟨fun ⟨hx, hy, hr⟩ => ⟨hx, hy, (K hx hy).mp hr⟩,
        fun ⟨hx, hy, hr⟩ => ⟨hx, hy, (K hx hy).mpr hr⟩⟩ Iff.rfl
    have hfuncV : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] (fun j => (ε j).1) ψRep := by
      intro x
      by_cases hx : P x
      · obtain ⟨yL, hyL, huniq⟩ := hfunc ⟨x, hx⟩
        refine ⟨yL.1, (hψRep_iff x yL.1).mpr (Or.inl ⟨hx, yL.2, hyL⟩), fun z hz => ?_⟩
        rcases (hψRep_iff x z).mp hz with ⟨_, hzP, hrz⟩ | ⟨hnx, _⟩
        · exact congrArg Subtype.val (huniq ⟨z, hzP⟩ hrz)
        · exact False.elim (hnx hx)
      · refine ⟨eL.1, (hψRep_iff x eL.1).mpr (Or.inr ⟨hx, heL_V⟩), fun z hz => ?_⟩
        rcases (hψRep_iff x z).mp hz with ⟨hx', _, _⟩ | ⟨_, hzEmp⟩
        · exact False.elim (hx hx')
        · exact (hExtV z eL.1).mpr fun w =>
            ⟨fun hw => False.elim (hzEmp w hw), fun hw => False.elim (heL_V w hw)⟩
    obtain ⟨B, hB⟩ := zf_rep hZF ψRep (fun j => (ε j).1) hfuncV A.1
    have hBP : ∀ y : V, mem y B → P y := by
      intro y hy
      obtain ⟨x, hxA, hxy⟩ := (hB y).mp hy
      have hxP : P x := hPTrans x A.1 A.2 hxA
      rcases (hψRep_iff x y).mp hxy with ⟨_, hyP, _⟩ | ⟨hnx, _⟩
      · exact hyP
      · exact False.elim (hnx hxP)
    obtain ⟨X, hSX, hBX⟩ := hCoverS B hBP
    have hXP : P X := hStageInP X hSX
    let K : ℕ := φ.fvSup
    let ε' : ℕ → {x // P x} := fun j => if j = K then A else ε j
    let φImg : SetTheorySemiproposition 1 :=
      Semiformula.bexsMem (&K : Semiterm ℒₛₑₜ ℕ 1) φ
    obtain ⟨Y, hY⟩ := hSepL φImg ε' ⟨X, hXP⟩
    refine ⟨Y, fun y => ?_⟩
    rw [hY y]
    have hImg_iff : exEv.choose memL ![y] ε' φImg ↔
        ∃ x : {x // P x}, memL x A ∧ exEv.choose memL ![x, y] ε φ := by
      dsimp only [φImg]
      rw [ev_bexsMem, tv_fvar, show ε' K = A from if_pos rfl]
      exact exists_congr fun x => and_congr Iff.rfl
        (ev_congr_fv memL φ _ ε' ε fun j hj => if_neg (ne_of_lt (lt_fvSup_of_mem hj)))
    rw [hImg_iff]
    constructor
    · exact fun h => h.2
    · rintro ⟨x, hxA, hxy⟩
      have hyB : mem y.1 B :=
        (hB y.1).mpr ⟨x.1, hxA, (hψRep_iff x.1 y.1).mpr (Or.inl ⟨x.2, y.2, hxy⟩)⟩
      exact ⟨hBX y.1 hyB, ⟨x, hxA, hxy⟩⟩
  intro ψ hψZF
  refine (ev_eq_raw memL ψ Fin.elim0).mp ?_
  cases hψZF with
  | axiom_of_equality _ hφ => exact normal_eq_axioms memL ψ hφ
  | axiom_of_empty_set =>
    unfold Axiom.empty
    rw [ev_exs]
    refine ⟨eL, ?_⟩
    rw [ev_all]
    intro y
    rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
    exact heL y
  | axiom_of_extentionality =>
    unfold Axiom.extentionality
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all]
    refine (hExtL x y).trans (forall_congr' fun z => ?_)
    rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
    rfl
  | axiom_of_pairing =>
    unfold Axiom.pairing
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_exs]
    obtain ⟨z, hz⟩ := hPairL x y
    refine ⟨z, ?_⟩
    rw [ev_all]; intro w
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]
    exact hz w
  | axiom_of_union =>
    unfold Axiom.union
    rw [ev_all]; intro x
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hUnionL x
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (exists_congr fun w => and_congr Iff.rfl ?_)
    rw [ev_mem_op, tv_bvar, tv_bvar]
    rfl
  | axiom_of_power_set =>
    unfold Axiom.power
    rw [ev_all]; intro x
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hPowerL x
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_isSubsetOf, tv_bvar, tv_bvar, tv_bvar]
    exact hy z
  | axiom_of_infinity =>
    unfold Axiom.infinity
    rw [ev_exs]
    obtain ⟨I, hIemp, hIsucc⟩ := hInfL
    refine ⟨I, ?_⟩
    rw [ev_and]
    refine ⟨?_, ?_⟩
    · rw [ev_all]; intro e
      rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar]
      exact hIemp e
    · rw [ev_ballMem, tv_bvar]; intro x hx
      rw [ev_all]; intro x'
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      exact hIsucc x hx x'
  | axiom_of_foundation =>
    unfold Axiom.foundation
    rw [ev_all]; intro x
    rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar]
    rintro ⟨y0, hy0⟩
    obtain ⟨y, hyx, hymin⟩ := hFoundV x.1 ⟨y0.1, hy0⟩
    refine ⟨⟨y, hPTrans y x.1 x.2 hyx⟩, hyx, ?_⟩
    rw [ev_ballMem, tv_bvar]; intro z hz
    rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
    exact hymin z.1 hz
  | axiom_of_separation φ =>
    unfold Axiom.separationSchema
    refine (ev_univCl_iff memL eL _).mpr fun ε => ?_
    rw [ev_all]; intro a
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hSepL φ ε a
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (and_congr Iff.rfl ?_)
    refine ev_congr memL φ ?_ rfl
    funext i; fin_cases i; exact (tv_bvar (z :> y :> a :> Fin.elim0) ε 0).symm
  | axiom_of_replacement φ =>
    unfold Axiom.replacementSchema
    refine (ev_univCl_iff memL eL _).mpr fun ε => ?_
    rw [ev_imp]
    intro hdom
    have hfunc : ∀ x : {x // P x}, ∃! y : {x // P x}, exEv.choose memL ![x, y] ε φ := by
      intro x
      rw [ev_all] at hdom
      have hx := hdom x
      rw [ev_existsUnique] at hx
      obtain ⟨y, hy, huniq⟩ := hx
      refine ⟨y, ?_, fun z hz => ?_⟩
      · rw [ev_subst] at hy
        refine (ev_congr memL φ ?_ rfl).mp hy
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      · apply huniq z
        rw [ev_subst]
        refine (ev_congr memL φ ?_ rfl).mpr hz
        funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [ev_all]; intro A
    rw [ev_exs]
    obtain ⟨Y, hY⟩ := hRepL φ ε hfunc A
    refine ⟨Y, ?_⟩
    rw [ev_all]; intro y
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    refine (hY y).trans (exists_congr fun x => and_congr Iff.rfl ?_)
    rw [ev_subst]
    refine ev_congr memL φ ?_ rfl
    funext i
    fin_cases i
    · exact (tv_bvar (x :> y :> Y :> A :> Fin.elim0) ε 0).symm
    · exact (tv_bvar (x :> y :> Y :> A :> Fin.elim0) ε 1).symm

end

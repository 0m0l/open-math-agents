import OMAStatements.S_mo_426197

namespace OMA.S_mo_426197.Proof

open OMA.S_mo_426197

/-! ### Basic `AbGroup` and `sumList` helpers -/

private theorem ab_add_neg_cancel (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm]; exact A.neg_add_cancel a

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.neg a) = A.zero := A.neg_add_cancel (A.neg a)
  have h2 := congrArg (fun x => A.add x a) h1
  rw [A.add_assoc, A.neg_add_cancel, A.add_zero, A.zero_add] at h2
  exact h2

private theorem ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
        A.neg_add_cancel, A.add_zero, A.neg_add_cancel]
  have h2 := congrArg (fun x => A.add x (A.neg (A.add a b))) h1
  rw [A.add_assoc, ab_add_neg_cancel, A.add_zero, A.zero_add] at h2
  exact h2.symm

private theorem sumList_map_add {α : Type} (A : AbGroup) (l : List α) (f g : α → A.Carrier) :
    A.sumList (l.map (fun x => A.add (f x) (g x))) =
      A.add (A.sumList (l.map f)) (A.sumList (l.map g)) := by
  induction l with
  | nil => simp [AbGroup.sumList, A.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, AbGroup.sumList, ih]
    rw [A.add_assoc, ← A.add_assoc (g x), A.add_comm (g x) (A.sumList (xs.map f)),
        A.add_assoc (A.sumList (xs.map f)), ← A.add_assoc]

private theorem sumList_map_neg {α : Type} (A : AbGroup) (l : List α) (f : α → A.Carrier) :
    A.sumList (l.map (fun x => A.neg (f x))) = A.neg (A.sumList (l.map f)) := by
  induction l with
  | nil => simp [AbGroup.sumList, ab_neg_zero]
  | cons x xs ih =>
    simp only [List.map_cons, AbGroup.sumList, ih, ab_neg_add]

private theorem sumList_map_hom {α : Type} {A B : AbGroup} (h : A.Carrier → B.Carrier)
    (hzero : h A.zero = B.zero) (hadd : ∀ x y, h (A.add x y) = B.add (h x) (h y))
    (l : List α) (f : α → A.Carrier) :
    h (A.sumList (l.map f)) = B.sumList (l.map (fun x => h (f x))) := by
  induction l with
  | nil => exact hzero
  | cons x xs ih =>
    simp only [List.map_cons, AbGroup.sumList, hadd, ih]

private theorem sumList_map_zero {α : Type} (A : AbGroup) (l : List α) :
    A.sumList (l.map (fun _ => A.zero)) = A.zero := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [AbGroup.sumList, ih, A.zero_add]

/-! ### Part 1: Existence of 1-connections on principal `G`-bundles -/

private theorem part1 (I : Type) (ctx : Principal1BundleCtx I) : Nonempty (Principal1Conn ctx) := by
  refine ⟨{
    A := fun k => ctx.gAlg.sumList (ctx.pou.cover.map (fun α => ctx.pou.weight α (ctx.mcForm α k)))
    gauge_law := fun j k => by
      have h1 : ctx.pou.cover.map (fun α => ctx.pou.weight α (ctx.mcForm α k)) =
          ctx.pou.cover.map (fun α =>
            ctx.gAlg.add (ctx.ad (ctx.G.inv (ctx.gCocycle j k)) (ctx.pou.weight α (ctx.mcForm α j)))
              (ctx.pou.weight α (ctx.mcForm j k))) := by
        apply List.map_congr_left
        intro α _
        rw [ctx.mc_cocycle α j k, ctx.pou.weight_add, ctx.ad_weight]
      rw [h1, sumList_map_add, ctx.pou.sum_weight,
          ← sumList_map_hom (ctx.ad (ctx.G.inv (ctx.gCocycle j k))) (ctx.ad_zero _) (ctx.ad_add _)]
  }⟩

/-! ### Čech contracting homotopy and Čech-de Rham lemmas -/

private def prependFin {I : Type} {p : Nat} (α : I) (σ : Fin (p + 1) → I) : Fin (p + 2) → I :=
  fun i => Fin.cases α σ i

private theorem prependFin_face_zero {I : Type} {p : Nat} (α : I) (σ : Fin (p + 1) → I) :
    (fun j : Fin (p + 1) => prependFin α σ (face ⟨0, Nat.zero_lt_succ _⟩ j)) = σ := by
  funext j
  simp only [face, prependFin]
  have hnot : ¬ (j.val < 0) := by omega
  simp only [if_neg hnot]
  rfl

private theorem prependFin_face_succ {I : Type} {p : Nat} (α : I) (σ : Fin (p + 2) → I)
    (r : Fin (p + 2)) :
    (fun j : Fin (p + 2) => prependFin α σ (face r.succ j)) =
      prependFin α (fun j : Fin (p + 1) => σ (face r j)) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp only [face, prependFin, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, if_true]
    rfl
  · intro j'
    simp only [face, prependFin, Fin.val_succ]
    by_cases hlt : j'.val < r.val
    · have hlt' : j'.val + 1 < r.val + 1 := by omega
      simp only [Fin.cases_succ, if_pos hlt, if_pos hlt']
      rfl
    · have hlt' : ¬ (j'.val + 1 < r.val + 1) := by omega
      simp only [Fin.cases_succ, if_neg hlt, if_neg hlt']
      rfl

private def cechHomotopy {I : Type} {A : AbGroup} (pou : PartOfUnity I A) (p : Nat)
    (c : CechCochain I A (p + 1)) : CechCochain I A p :=
  fun σ => A.sumList (pou.cover.map (fun α => pou.weight α (c (prependFin α σ))))

private theorem altSum_hom {A B : AbGroup} (h : A.Carrier → B.Carrier)
    (hzero : h A.zero = B.zero) (hadd : ∀ x y, h (A.add x y) = B.add (h x) (h y))
    (hneg : ∀ x, h (A.neg x) = B.neg (h x)) :
    ∀ {m : Nat} (f : Fin m → A.Carrier), h (altSum A f) = altSum B (fun i => h (f i))
  | 0, _ => hzero
  | _ + 1, f => by
    simp only [altSum, hadd, hneg, altSum_hom h hzero hadd hneg]

private theorem altSum_sumList {α : Type} (A : AbGroup) (l : List α) :
    ∀ {m : Nat} (f : Fin m → α → A.Carrier),
      altSum A (fun i => A.sumList (l.map (f i))) =
        A.sumList (l.map (fun a => altSum A (fun i => f i a)))
  | 0, _ => (sumList_map_zero A l).symm
  | _ + 1, f => by
    simp only [altSum, altSum_sumList A l, ← sumList_map_neg, ← sumList_map_add]

private theorem cechDelta_homotopy {I : Type} {A : AbGroup} (pou : PartOfUnity I A)
    (p : Nat) (c : CechCochain I A (p + 1)) (σ : Fin (p + 2) → I) :
    cechDelta A p (cechHomotopy pou p c) σ =
      A.sub (c σ) (cechHomotopy pou (p + 1) (cechDelta A (p + 1) c) σ) := by
  simp only [cechDelta, cechHomotopy, AbGroup.sub]
  rw [altSum_sumList]
  have hcongr : pou.cover.map (fun a => altSum A (fun r : Fin (p + 2) =>
        pou.weight a (c (prependFin a (fun j => σ (face r j)))))) =
      pou.cover.map (fun a => A.add (pou.weight a (c σ))
        (A.neg (pou.weight a (altSum A (fun r : Fin (p + 3) => c (fun j => prependFin a σ (face r j))))))) := by
    apply List.map_congr_left
    intro α _
    rw [altSum_hom (pou.weight α) (pou.weight_zero α) (pou.weight_add α) (pou.weight_neg α)]
    have h1 : altSum A (fun r : Fin (p + 3) => pou.weight α (c (fun j => prependFin α σ (face r j)))) =
        A.add (pou.weight α (c σ))
          (A.neg (altSum A (fun r : Fin (p + 2) => pou.weight α (c (prependFin α (fun j => σ (face r j))))))) := by
      change A.add (pou.weight α (c (fun j => prependFin α σ (face ⟨0, Nat.zero_lt_succ _⟩ j))))
          (A.neg (altSum A (fun r : Fin (p + 2) => pou.weight α (c (fun j => prependFin α σ (face r.succ j)))))) = _
      rw [prependFin_face_zero]
      congr 3
      funext r
      rw [prependFin_face_succ]
    rw [h1, ab_neg_add, ab_neg_neg, ← A.add_assoc, ab_add_neg_cancel, A.zero_add]
  rw [hcongr, sumList_map_add, sumList_map_neg, pou.sum_weight]

private theorem cechDelta_homotopy_of_cocycle {I : Type} {A : AbGroup} (pou : PartOfUnity I A)
    (p : Nat) (c : CechCochain I A (p + 1))
    (hc : ∀ τ, cechDelta A (p + 1) c τ = A.zero) (σ : Fin (p + 2) → I) :
    cechDelta A p (cechHomotopy pou p c) σ = c σ := by
  rw [cechDelta_homotopy, cechHomotopy]
  have hzero : pou.cover.map (fun α => pou.weight α (cechDelta A (p + 1) c (prependFin α σ))) =
      pou.cover.map (fun _ => A.zero) := by
    apply List.map_congr_left
    intro α _
    rw [hc, pou.weight_zero]
  rw [hzero, sumList_map_zero, AbGroup.sub, ab_neg_zero, A.add_zero]

private theorem dCochain_cechDelta {I : Type} (ctx : CechDeRhamCtx I) (k p : Nat)
    (c : CechCochain I (ctx.forms k) p) (σ : Fin (p + 2) → I) :
    dCochain ctx k (p + 1) (cechDelta (ctx.forms k) p c) σ =
      cechDelta (ctx.forms (k + 1)) p (dCochain ctx k p c) σ :=
  altSum_hom (ctx.d k) (ctx.d_zero k) (ctx.d_add k) (ctx.d_neg k) _

private theorem cechDelta_add {I : Type} (A : AbGroup) (p : Nat)
    (c₁ c₂ : CechCochain I A p) (σ : Fin (p + 2) → I) :
    cechDelta A p (fun τ => A.add (c₁ τ) (c₂ τ)) σ =
      A.add (cechDelta A p c₁ σ) (cechDelta A p c₂ σ) := by
  simp only [cechDelta]
  have h : ∀ {m : Nat} (f g : Fin m → A.Carrier),
      altSum A (fun i => A.add (f i) (g i)) = A.add (altSum A f) (altSum A g) := by
    intro m
    induction m with
    | zero => intro _ _; simp [altSum, A.zero_add]
    | succ m ih =>
      intro f g
      simp only [altSum, ih, ab_neg_add]
      rw [A.add_assoc, ← A.add_assoc (g ⟨0, Nat.zero_lt_succ _⟩),
          A.add_comm (g ⟨0, Nat.zero_lt_succ _⟩) (A.neg (altSum A _)),
          A.add_assoc (A.neg (altSum A _)), ← A.add_assoc]
  exact h _ _

private theorem cechDelta_sub {I : Type} (A : AbGroup) (p : Nat)
    (c₁ c₂ : CechCochain I A p) (σ : Fin (p + 2) → I) :
    cechDelta A p (fun τ => A.sub (c₁ τ) (c₂ τ)) σ =
      A.sub (cechDelta A p c₁ σ) (cechDelta A p c₂ σ) := by
  simp only [AbGroup.sub]
  rw [cechDelta_add A p c₁ (fun τ => A.neg (c₂ τ)) σ]
  congr 1
  exact (altSum_hom A.neg (ab_neg_zero A) (ab_neg_add A) (fun _ => rfl) _).symm

/-! ### Part 2: Deligne `(m + 1)`-connection for all `m ≥ 0` -/

private def deligneChain {I : Type} (ctx : CechDeRhamCtx I) (m : Nat)
    (theta : CechCochain I (ctx.forms 1) (m + 1)) :
    ∀ (j : Nat), j ≤ m → CechCochain I (ctx.forms (j + 1)) (m - j)
  | 0, _ => cechHomotopy (ctx.pou 1) m theta
  | j + 1, hj =>
    let prev : CechCochain I (ctx.forms (j + 1)) (m - j) := deligneChain ctx m theta j (by omega)
    let prev' : CechCochain I (ctx.forms (j + 1)) ((m - (j + 1)) + 1) :=
      (show m - j = (m - (j + 1)) + 1 by omega) ▸ prev
    cechHomotopy (ctx.pou (j + 2)) (m - (j + 1)) (dCochain ctx (j + 1) ((m - (j + 1)) + 1) prev')

private theorem deligneChain_delta {I : Type} (ctx : CechDeRhamCtx I) (m : Nat)
    (theta : CechCochain I (ctx.forms 1) (m + 1))
    (hdelta : ∀ σ, cechDelta (ctx.forms 1) (m + 1) theta σ = (ctx.forms 1).zero)
    (hd : ∀ σ, dCochain ctx 1 (m + 1) theta σ = (ctx.forms 2).zero) :
    (∀ σ, cechDelta (ctx.forms 1) m (deligneChain ctx m theta 0 (Nat.zero_le m)) σ = theta σ) ∧
    (∀ (j : Nat) (hj : j + 1 ≤ m) (σ : Fin (m - (j + 1) + 2) → I),
      cechDelta (ctx.forms (j + 2)) (m - (j + 1)) (deligneChain ctx m theta (j + 1) hj) σ =
        dCochain ctx (j + 1) (m - (j + 1) + 1)
          ((show m - j = (m - (j + 1)) + 1 by omega) ▸ deligneChain ctx m theta j (by omega)) σ) := by
  have h0 : ∀ σ, cechDelta (ctx.forms 1) m (deligneChain ctx m theta 0 (Nat.zero_le m)) σ = theta σ :=
    fun σ => cechDelta_homotopy_of_cocycle (ctx.pou 1) m theta hdelta σ
  have hstep : ∀ (j : Nat) (hj : j + 1 ≤ m) (σ : Fin (m - (j + 1) + 2) → I),
      cechDelta (ctx.forms (j + 2)) (m - (j + 1)) (deligneChain ctx m theta (j + 1) hj) σ =
        dCochain ctx (j + 1) (m - (j + 1) + 1)
          ((show m - j = (m - (j + 1)) + 1 by omega) ▸ deligneChain ctx m theta j (by omega)) σ := by
    intro j
    induction j with
    | zero =>
      intro hj σ
      simp only [deligneChain]
      apply cechDelta_homotopy_of_cocycle
      intro τ
      rw [← dCochain_cechDelta]
      -- Clean transport: let p' = m - 1, so m = p' + 1
      have hcoc : ∀ (p q : Nat) (h : p = q) (c : CechCochain I (ctx.forms 1) p),
          (∀ σ', dCochain ctx 1 (p + 1) (cechDelta (ctx.forms 1) p c) σ' = (ctx.forms 2).zero) →
          ∀ τ, dCochain ctx 1 (q + 1) (cechDelta (ctx.forms 1) q (h ▸ c)) τ = (ctx.forms 2).zero := by
        intro p q h c hc τ; subst h; exact hc τ
      exact hcoc m (m - 1 + 1) (by omega) (deligneChain ctx m theta 0 (Nat.zero_le m))
        (fun σ' => by simp only [dCochain, h0 σ']; exact hd σ') τ
    | succ j ih =>
      intro hj σ
      simp only [deligneChain]
      apply cechDelta_homotopy_of_cocycle
      intro τ
      rw [← dCochain_cechDelta]
      have hcoc : ∀ (p q : Nat) (h : p = q) (c : CechCochain I (ctx.forms (j + 2)) p),
          (∀ σ', dCochain ctx (j + 2) (p + 1) (cechDelta (ctx.forms (j + 2)) p c) σ' = (ctx.forms (j + 3)).zero) →
          ∀ τ, dCochain ctx (j + 2) (q + 1) (cechDelta (ctx.forms (j + 2)) q (h ▸ c)) τ = (ctx.forms (j + 3)).zero := by
        intro p q h c hc τ; subst h; exact hc τ
      exact hcoc (m - (j + 1)) (m - (j + 2) + 1) (by omega) (deligneChain ctx m theta (j + 1) (by omega))
        (fun σ' => by
          simp only [dCochain, ih (by omega) σ']
          exact ctx.dd_zero (j + 1) _) τ
  exact ⟨h0, hstep⟩

private theorem part2 (I : Type) (ctx : CechDeRhamCtx I) (m : Nat)
    (theta : CechCochain I (ctx.forms 1) (m + 1))
    (hdelta : ∀ σ, cechDelta (ctx.forms 1) (m + 1) theta σ = (ctx.forms 1).zero)
    (hd : ∀ σ, dCochain ctx 1 (m + 1) theta σ = (ctx.forms 2).zero) :
    ∃ conn : DeligneNConn ctx m theta,
      (∀ σ, cechDelta (ctx.forms (m + 2)) 0 (deligneCurvature conn) σ =
        (ctx.forms (m + 2)).zero) ∧
      (∀ σ, dCochain ctx (m + 2) 0 (deligneCurvature conn) σ =
        (ctx.forms (m + 3)).zero) := by
  have hchain := deligneChain_delta ctx m theta hdelta hd
  let omega : ∀ (p k : Nat), p + k = m + 1 → 1 ≤ k → CechCochain I (ctx.forms k) p :=
    fun p k hpk hk =>
      let j := k - 1
      have hj : j ≤ m := by omega
      have hp : m - j = p := by omega
      have hkj : j + 1 = k := by omega
      hkj ▸ (hp ▸ deligneChain ctx m theta j hj)
  let conn : DeligneNConn ctx m theta := {
    omega := omega
    top_law := fun σ => hchain.1 σ
    step_law := fun p k h1 h2 hk σ => by
      have hgen : ∀ (j : Nat) (hj : j + 1 ≤ m) (p' : Nat) (hp' : m - (j + 1) = p')
          (h1' : (p' + 1) + (j + 1) = m + 1) (h2' : p' + (j + 2) = m + 1) (σ' : Fin (p' + 2) → I),
          cechDelta (ctx.forms (j + 2)) p' (omega p' (j + 2) h2' (Nat.succ_le_succ (Nat.zero_le _))) σ' =
            dCochain ctx (j + 1) (p' + 1) (omega (p' + 1) (j + 1) h1' (Nat.succ_le_succ (Nat.zero_le _))) σ' := by
        intro j hj p' hp' h1' h2' σ'
        subst hp'
        exact hchain.2 j hj σ'
      rcases k with _ | j
      · omega
      · exact hgen j (by omega) p (by omega) h1 h2 σ
  }
  refine ⟨conn, ?_, fun σ => ctx.dd_zero (m + 1) _⟩
  intro σ
  simp only [deligneCurvature]
  rw [← dCochain_cechDelta]
  cases m with
  | zero =>
    simp only [dCochain, conn.top_law σ]
    exact hd σ
  | succ m' =>
    have hst := conn.step_law 0 (m' + 1) (by omega) (Nat.zero_add (m' + 2)) (by omega) σ
    simp only [dCochain, hst]
    exact ctx.dd_zero (m' + 1) _

/-! ### Part 3: Waldorf String 2-connection -/

private theorem part3 (I : Type) (ctx : StringBundleCtx I) :
    ∃ S : String2Conn ctx,
      (∀ σ, cechDelta (ctx.cdr.forms 3) 0 (stringCurvature S) σ =
        (ctx.cdr.forms 3).zero) ∧
      (∀ σ, dCochain ctx.cdr 3 0 (stringCurvature S) σ =
        ctx.pontryagin S.conn1 σ) := by
  rcases part1 I ctx.base with ⟨conn1⟩
  let connective : CechCochain I (ctx.cdr.forms 1) 1 :=
    cechHomotopy (ctx.cdr.pou 1) 1 (ctx.gerbeTheta conn1)
  have hconn_law : ∀ σ, cechDelta (ctx.cdr.forms 1) 1 connective σ = ctx.gerbeTheta conn1 σ :=
    fun σ => cechDelta_homotopy_of_cocycle (ctx.cdr.pou 1) 1 (ctx.gerbeTheta conn1) (ctx.delta_theta conn1) σ
  let rhs : CechCochain I (ctx.cdr.forms 2) 1 :=
    fun σ => (ctx.cdr.forms 2).sub (dCochain ctx.cdr 1 1 connective σ) (ctx.tr conn1 σ)
  have hrhs_coc : ∀ σ, cechDelta (ctx.cdr.forms 2) 1 rhs σ = (ctx.cdr.forms 2).zero := by
    intro σ
    simp only [rhs]
    rw [cechDelta_sub, ← dCochain_cechDelta]
    have h1 : dCochain ctx.cdr 1 2 (cechDelta (ctx.cdr.forms 1) 1 connective) σ =
        dCochain ctx.cdr 1 2 (ctx.gerbeTheta conn1) σ := by
      simp only [dCochain, hconn_law σ]
    rw [h1, ctx.d_theta conn1 σ, AbGroup.sub, ab_add_neg_cancel]
  let curving : CechCochain I (ctx.cdr.forms 2) 0 :=
    cechHomotopy (ctx.cdr.pou 2) 0 rhs
  have hcurv_law : ∀ σ, cechDelta (ctx.cdr.forms 2) 0 curving σ = rhs σ :=
    fun σ => cechDelta_homotopy_of_cocycle (ctx.cdr.pou 2) 0 rhs hrhs_coc σ
  let S : String2Conn ctx := {
    conn1 := conn1
    connective := connective
    curving := curving
    connective_law := hconn_law
    curving_law := hcurv_law
  }
  refine ⟨S, ?_, ?_⟩
  · intro σ
    unfold stringCurvature
    rw [cechDelta_add, ← dCochain_cechDelta]
    have h1 : dCochain ctx.cdr 2 1 (cechDelta (ctx.cdr.forms 2) 0 curving) σ =
        (ctx.cdr.forms 3).neg (dCochain ctx.cdr 2 1 (ctx.tr conn1) σ) := by
      simp only [dCochain, hcurv_law σ, rhs, AbGroup.sub, ctx.cdr.d_add, ctx.cdr.d_neg,
        ctx.cdr.dd_zero, (ctx.cdr.forms 3).zero_add]
    rw [h1, ctx.d_tr conn1 σ, (ctx.cdr.forms 3).neg_add_cancel]
  · intro σ
    simp only [dCochain, stringCurvature, ctx.cdr.d_add, ctx.cdr.dd_zero,
      (ctx.cdr.forms 4).zero_add]
    exact ctx.d_cs conn1 σ

/-! ### Part 4: Fake-flatness obstruction & concrete 2-patch Hopf model -/

private theorem part4a (ctx : TwoPatch2Bundle)
    (ht : ∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero)
    (hper : ctx.int1 ctx.theta1 ≠ 0) :
    ¬ Nonempty (TwoPatchFakeFlat2Conn ctx) := by
  rintro ⟨conn⟩
  have hd0 : ctx.d1 false (conn.A false) = (ctx.form2Patch false).zero := by
    have h := conn.fake_flat false
    rw [ht false (conn.B false), (ctx.form2Patch false).add_zero] at h
    exact h
  have hd1 : ctx.d1 true (conn.A true) = (ctx.form2Patch true).zero := by
    have h := conn.fake_flat true
    rw [ht true (conn.B true), (ctx.form2Patch true).add_zero] at h
    exact h
  have hi0 : ctx.int1 (ctx.res1 false (conn.A false)) = 0 := by
    rw [← ctx.stokes_false, hd0, ctx.int2_zero]
  have hi1 : ctx.int1 (ctx.res1 true (conn.A true)) = 0 := by
    have h := ctx.stokes_true (conn.A true)
    rw [hd1, ctx.int2_zero] at h
    omega
  have hth : ctx.int1 ctx.theta1 = 0 := by
    rw [← conn.gauge_law, ctx.int1_sub, hi1, hi0]; rfl
  exact hper hth

private def intAb : AbGroup where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg

private def hopfCtx : TwoPatch2Bundle where
  form1Patch := fun _ => intAb
  form1Overlap := intAb
  form2Patch := fun _ => intAb
  form2Gerbe := fun _ => intAb
  res1 := fun _ x => x
  d1 := fun i (x : Int) => if i then -x else x
  tMap := fun _ _ => (0 : Int)
  theta1 := (1 : Int)
  int2 := fun _ x => x
  int1 := fun x => x
  int2_zero := fun _ => rfl
  int1_sub := fun _ _ => rfl
  stokes_false := fun _ => rfl
  stokes_true := fun _ => rfl

private theorem part4b :
    ∃ ctx : TwoPatch2Bundle,
      (∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero) ∧
      ctx.int1 ctx.theta1 ≠ 0 ∧
      Nonempty (TwoPatchGeneral2Conn ctx) ∧
      ¬ Nonempty (TwoPatchFakeFlat2Conn ctx) := by
  have ht : ∀ i b, hopfCtx.tMap i b = (hopfCtx.form2Patch i).zero := fun _ _ => rfl
  have hper : hopfCtx.int1 hopfCtx.theta1 ≠ 0 := by decide
  refine ⟨hopfCtx, ht, hper, ⟨{
    A := fun i => if i then (1 : Int) else (0 : Int)
    B := fun _ => (0 : Int)
    gauge_law := rfl
  }⟩, part4a hopfCtx ht hper⟩

end OMA.S_mo_426197.Proof

theorem OMA.solution : type_of% @OMA.S_mo_426197.main :=
  ⟨OMA.S_mo_426197.Proof.part1,
   OMA.S_mo_426197.Proof.part2,
   OMA.S_mo_426197.Proof.part3,
   ⟨OMA.S_mo_426197.Proof.part4a, OMA.S_mo_426197.Proof.part4b⟩⟩

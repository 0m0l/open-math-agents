import OMAStatements.S_mo_514413
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_514413

namespace OMA.R87W8G

theorem appL {u v : List Lit} (w : List Lit) (h : ArtinEq u v) : ArtinEq (w ++ u) (w ++ v) :=
  ArtinEq.congr_append (ArtinEq.refl w) h

theorem appR {u v : List Lit} (w : List Lit) (h : ArtinEq u v) : ArtinEq (u ++ w) (v ++ w) :=
  ArtinEq.congr_append h (ArtinEq.refl w)

theorem lit_inv_inv (l : Lit) : l.inv.inv = l := by cases l <;> rfl

theorem invW_append (u v : List Lit) : invW (u ++ v) = invW v ++ invW u := by
  simp [invW]

theorem invW_cons (l : Lit) (t : List Lit) : invW (l :: t) = invW t ++ [l.inv] := by
  simp [invW]

theorem invW_invW (w : List Lit) : invW (invW w) = w := by
  simp [invW, List.map_reverse, Function.comp_def, lit_inv_inv]

theorem invW_nil : invW [] = [] := rfl

theorem cancel_right (w : List Lit) : ArtinEq (w ++ invW w) [] := by
  induction w with
  | nil => exact ArtinEq.refl _
  | cons l t ih =>
    rw [invW_cons]
    have h1 : ArtinEq (l :: t ++ (invW t ++ [l.inv])) ([l] ++ (t ++ invW t) ++ [l.inv]) := by
      simp only [List.cons_append, List.singleton_append, List.append_assoc]
      exact ArtinEq.refl _
    have h2 : ArtinEq ([l] ++ (t ++ invW t) ++ [l.inv]) ([l] ++ [] ++ [l.inv]) :=
      appR _ (appL _ ih)
    have h3 : ArtinEq ([l] ++ [] ++ [l.inv]) [] := by
      cases l with
      | pos g => exact ArtinEq.cancel_pn g
      | neg g => exact ArtinEq.cancel_np g
    exact h1.trans (h2.trans h3)

theorem cancel_left (w : List Lit) : ArtinEq (invW w ++ w) [] := by
  have := cancel_right (invW w)
  rwa [invW_invW] at this

theorem inv_of_eq {u v : List Lit} (h : ArtinEq u v) : ArtinEq (invW u) (invW v) := by
  have h1 : ArtinEq (invW u) (invW u ++ (v ++ invW v)) := by
    have := appL (invW u) (cancel_right v)
    rw [List.append_nil] at this
    exact this.symm
  have h2 : ArtinEq (invW u ++ (v ++ invW v)) (invW u ++ (u ++ invW v)) :=
    appL _ (appR _ h.symm)
  have h3 : ArtinEq (invW u ++ (u ++ invW v)) (invW v) := by
    rw [← List.append_assoc]
    have := appR (invW v) (cancel_left u)
    rwa [List.nil_append] at this
  exact h1.trans (h2.trans h3)

theorem phiW_append (u v : List Lit) : phiW (u ++ v) = phiW u ++ phiW v := by
  simp [phiW]

theorem phiW_nil : phiW [] = [] := rfl

theorem phiW3 (w : List Lit) : phiW (phiW (phiW w)) = w := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    simp only [phiW, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨by cases l with | pos g => cases g <;> rfl | neg g => cases g <;> rfl, ih⟩

theorem phiW_invW (w : List Lit) : phiW (invW w) = invW (phiW w) := by
  simp only [phiW, invW, List.map_reverse, List.map_map]
  congr 2
  funext l
  cases l <;> rfl

theorem phi_resp {u v : List Lit} (h : ArtinEq u v) : ArtinEq (phiW u) (phiW v) := by
  induction h with
  | refl w => exact ArtinEq.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 =>
    rw [phiW_append, phiW_append]; exact ArtinEq.congr_append ih1 ih2
  | cancel_pn g => exact ArtinEq.cancel_pn _
  | cancel_np g => exact ArtinEq.cancel_np _
  | braid hxy =>
    rename_i x y
    apply ArtinEq.braid
    intro h; apply hxy
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem phi_ker (w : List Lit) : ArtinEq (phiW w) [] ↔ ArtinEq w [] := by
  constructor
  · intro h
    have := phi_resp (phi_resp h)
    rwa [phiW3] at this
  · intro h; exact phi_resp h

theorem expSum_append (u v : List Lit) : expSum (u ++ v) = expSum u + expSum v := by
  induction u with
  | nil => simp [expSum]
  | cons l t ih => cases l <;> simp [expSum, ih] <;> ring

theorem expSum_invW (w : List Lit) : expSum (invW w) = - expSum w := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    rw [invW_cons, expSum_append, ih]
    cases l <;> simp [expSum, Lit.inv] <;> ring

theorem expSum_phiW (w : List Lit) : expSum (phiW w) = expSum w := by
  induction w with
  | nil => rfl
  | cons l t ih => cases l <;> simp_all [phiW, phiLit, expSum]

theorem S3_assoc (a b c : S3) : S3.mul (S3.mul a b) c = S3.mul a (S3.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem toS3_append (u v : List Lit) : toS3 (u ++ v) = S3.mul (toS3 u) (toS3 v) := by
  induction u with
  | nil => show toS3 v = S3.mul S3.e (toS3 v); cases toS3 v <;> rfl
  | cons l t ih => cases l <;> simp only [List.cons_append, toS3, ih, S3_assoc]

def sinv : S3 → S3 | .r1 => .r2 | .r2 => .r1 | x => x

theorem toS3_invW (w : List Lit) : toS3 (invW w) = sinv (toS3 w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    rw [invW_cons, toS3_append, ih]
    cases l with
    | pos g =>
      show S3.mul (sinv (toS3 t)) (S3.mul (toS3Gen g) S3.e) = sinv (S3.mul (toS3Gen g) (toS3 t))
      cases g <;> generalize toS3 t = x <;> cases x <;> rfl
    | neg g =>
      show S3.mul (sinv (toS3 t)) (S3.mul (toS3Gen g) S3.e) = sinv (S3.mul (toS3Gen g) (toS3 t))
      cases g <;> generalize toS3 t = x <;> cases x <;> rfl

def cf : S3 → S3 | .s01 => .s12 | .s12 => .s02 | .s02 => .s01 | x => x

theorem toS3_phiW (w : List Lit) : toS3 (phiW w) = cf (toS3 w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    cases l with
    | pos g =>
      simp only [phiW, List.map_cons, phiLit, toS3] at ih ⊢
      rw [ih]; cases g <;> generalize toS3 t = x <;> cases x <;> rfl
    | neg g =>
      simp only [phiW, List.map_cons, phiLit, toS3] at ih ⊢
      rw [ih]; cases g <;> generalize toS3 t = x <;> cases x <;> rfl

def par : S3 → Int | .e => 0 | .r1 => 0 | .r2 => 0 | _ => 1

theorem par_toS3 (w : List Lit) : par (toS3 w) = expSum w % 2 := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    have key : ∀ g x, par (S3.mul (toS3Gen g) x) = 1 - par x := by
      intro g x; cases g <;> cases x <;> rfl
    have hp : par (toS3 t) = 0 ∨ par (toS3 t) = 1 := by
      generalize toS3 t = x; cases x <;> simp [par]
    cases l with
    | pos g => simp only [toS3, expSum, key, ih] at hp ⊢; omega
    | neg g => simp only [toS3, expSum, key, ih] at hp ⊢; omega

theorem part1 (u v : List Lit) (h : ArtinEq u v) :
    expSum u = expSum v ∧ toS3 u = toS3 v ∧ ArtinEq (phiW u) (phiW v) := by
  refine ⟨?_, ?_, phi_resp h⟩
  · induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | congr_append _ _ ih1 ih2 => rw [expSum_append, expSum_append, ih1, ih2]
    | cancel_pn g => simp [expSum]
    | cancel_np g => simp [expSum]
    | braid _ => simp [expSum]
  · induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | congr_append _ _ ih1 ih2 => rw [toS3_append, toS3_append, ih1, ih2]
    | cancel_pn g => cases g <;> rfl
    | cancel_np g => cases g <;> rfl
    | braid hxy =>
      rename_i x y
      cases x <;> cases y <;> first | rfl | exact absurd rfl hxy

theorem psiW_append (α u v : List Lit) : psiW α (u ++ v) = psiW α u ++ psiW α v := by
  induction u with
  | nil => rfl
  | cons l t ih => cases l <;> simp [psiW, ih]

theorem psiW_single_inv (α : List Lit) (l : Lit) :
    psiW α [l.inv] = invW (psiW α [l]) := by
  cases l <;> simp [psiW, Lit.inv, invW_invW]

theorem psiW_invW (α w : List Lit) : psiW α (invW w) = invW (psiW α w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    rw [invW_cons, psiW_append, ih, psiW_single_inv]
    have : psiW α (l :: t) = psiW α [l] ++ psiW α t := by
      rw [← psiW_append]; rfl
    rw [this, invW_append]

theorem psiW_phiW (α w : List Lit) : psiW α (phiW w) = phiW (psiW α w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    have e1 : phiW (l :: t) = [phiLit l] ++ phiW t := rfl
    have e2 : ∀ m : Lit, psiW α (m :: t) = psiW α [m] ++ psiW α t := by
      intro m; rw [← psiW_append]; rfl
    rw [e1, psiW_append, ih, e2, phiW_append]
    congr 1
    cases l with
    | pos g => cases g <;> simp [psiW, psiGen, phiLit, phiGen, phiW3]
    | neg g => cases g <;> simp [psiW, psiGen, phiLit, phiGen, phiW3, phiW_invW]

theorem psiW_phi_alpha (α w : List Lit) : psiW (phiW α) w = phiW (psiW α w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    cases l with
    | pos g => cases g <;> simp [psiW, psiGen, ih, phiW_append]
    | neg g => cases g <;> simp [psiW, psiGen, ih, phiW_append, phiW_invW]

theorem psi_resp (α : List Lit) (hB : BraidCond α) {u v : List Lit} (h : ArtinEq u v) :
    ArtinEq (psiW α u) (psiW α v) := by
  have hB0 : ArtinEq (α ++ (phiW α ++ α)) (phiW α ++ (α ++ phiW α)) := by
    have := hB; simp only [BraidCond, List.append_assoc] at this; exact this
  have hB1 : ArtinEq (phiW α ++ (phiW (phiW α) ++ phiW α))
      (phiW (phiW α) ++ (phiW α ++ phiW (phiW α))) := by
    have := phi_resp hB0; simpa only [phiW_append] using this
  have hB2 : ArtinEq (phiW (phiW α) ++ (α ++ phiW (phiW α)))
      (α ++ (phiW (phiW α) ++ α)) := by
    have := phi_resp hB1; simpa only [phiW_append, phiW3] using this
  induction h with
  | refl => exact ArtinEq.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 =>
    rw [psiW_append, psiW_append]; exact ArtinEq.congr_append ih1 ih2
  | cancel_pn g =>
    simp only [psiW, List.append_nil]; exact cancel_right _
  | cancel_np g =>
    simp only [psiW, List.append_nil]; exact cancel_left _
  | braid hxy =>
    rename_i x y
    simp only [psiW, psiGen, List.append_nil]
    cases x <;> cases y <;> first | exact absurd rfl hxy | skip
    · exact hB0
    · exact hB2.symm
    · exact hB0.symm
    · exact hB1
    · exact hB2
    · exact hB1.symm

theorem par_cases (s : S3) : par s = 0 ∨ par s = 1 := by cases s <;> simp [par]

def gimg (s : S3) : Gen → S3 | .a => s | .b => cf s | .c => cf (cf s)

def T (s : S3) : S3 → S3 :=
  match s with
  | .s12 => cf
  | .s02 => fun x => cf (cf x)
  | _ => id

theorem toS3_psiW (α w : List Lit) (hs : par (toS3 α) = 1) :
    toS3 (psiW α w) = T (toS3 α) (toS3 w) := by
  have hg : ∀ g, toS3 (psiGen α g) = gimg (toS3 α) g := by
    intro g; cases g <;> simp [psiGen, gimg, toS3_phiW]
  induction w with
  | nil =>
    generalize toS3 α = s at hs; cases s <;> first | rfl | simp [par] at hs
  | cons l t ih =>
    cases l with
    | pos g =>
      simp only [psiW, toS3, toS3_append, hg, ih]
      generalize toS3 α = s at hs; generalize toS3 t = x
      cases s <;> simp [par] at hs <;> cases g <;> cases x <;> rfl
    | neg g =>
      simp only [psiW, toS3, toS3_append, toS3_invW, hg, ih]
      generalize toS3 α = s at hs; generalize toS3 t = x
      cases s <;> simp [par] at hs <;> cases g <;> cases x <;> rfl

def iota (w : List Lit) : List Lit := w.map Lit.inv

theorem iota_resp {u v : List Lit} (h : ArtinEq u v) : ArtinEq (iota u) (iota v) := by
  induction h with
  | refl => exact ArtinEq.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 =>
    simp only [iota, List.map_append] at ih1 ih2 ⊢; exact ArtinEq.congr_append ih1 ih2
  | cancel_pn g => exact ArtinEq.cancel_np g
  | cancel_np g => exact ArtinEq.cancel_pn g
  | braid hxy => exact inv_of_eq (ArtinEq.braid hxy)

theorem iota_iota (w : List Lit) : iota (iota w) = w := by
  simp [iota, Function.comp_def, lit_inv_inv]

theorem psiW_genA (w : List Lit) : psiW genA w = w := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    unfold genA at ih ⊢
    cases l with
    | pos g => cases g <;> simp [psiW, psiGen, phiW, phiLit, phiGen, ih]
    | neg g => cases g <;> simp [psiW, psiGen, phiW, phiLit, phiGen, invW, Lit.inv, ih]

theorem psiW_negA (w : List Lit) : psiW [.neg .a] w = iota w := by
  induction w with
  | nil => rfl
  | cons l t ih => cases l with
    | pos g => cases g <;> simp [psiW, psiGen, phiW, phiLit, phiGen, iota, Lit.inv, invW, ih] <;> rfl
    | neg g => cases g <;> simp [psiW, psiGen, phiW, phiLit, phiGen, iota, Lit.inv, invW, ih] <;> rfl

theorem good_phi (α : List Lit) (hB : BraidCond α) (hK : ∀ w, InKerPsi α w ↔ ArtinEq w []) :
    BraidCond (phiW α) ∧ ∀ w, InKerPsi (phiW α) w ↔ ArtinEq w [] := by
  refine ⟨?_, fun w => ?_⟩
  · have := phi_resp hB
    simpa only [BraidCond, phiW_append] using this
  · rw [← hK w]
    simp only [InKerPsi, psiW_phi_alpha]
    exact phi_ker _

theorem good_A : BraidCond genA ∧ ∀ w, InKerPsi genA w ↔ ArtinEq w [] := by
  refine ⟨ArtinEq.braid (by decide), fun w => ?_⟩
  simp only [InKerPsi, psiW_genA]

theorem good_negA : BraidCond [.neg .a] ∧ ∀ w, InKerPsi [.neg .a] w ↔ ArtinEq w [] := by
  refine ⟨?_, fun w => ?_⟩
  · have := inv_of_eq (ArtinEq.braid (x := .a) (y := .b) (by decide))
    exact this
  · simp only [InKerPsi, psiW_negA]
    constructor
    · intro h; have := iota_resp h; rwa [iota_iota] at this
    · intro h; exact iota_resp h

end OMA.R87W8G

open OMA.R87W8G in
theorem OMA.solution : type_of% @OMA.S_mo_514413.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hB
    refine ⟨fun u v h => psi_resp α hB h, psiW_append α, fun w => by rw [psiW_phiW]; exact ArtinEq.refl _,
      ArtinEq.refl _, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv
      unfold InKerPsi at *
      rw [psiW_append]
      exact ArtinEq.congr_append hu hv
    · intro w hw
      unfold InKerPsi at *
      rw [psiW_invW]
      exact inv_of_eq hw
    · intro g w hw
      unfold InKerPsi at *
      rw [psiW_append, psiW_append, psiW_invW]
      have := appR (invW (psiW α g)) (appL (psiW α g) hw)
      rw [List.append_nil] at this
      exact this.trans (cancel_right _)
    · intro w
      unfold InKerPsi
      rw [psiW_phiW]
      exact phi_ker _
  · intro α _
    have hE : ∀ w, expSum (psiW α w) = expSum α * expSum w := by
      intro w
      induction w with
      | nil => simp [psiW, expSum]
      | cons l t ih =>
        cases l with
        | pos g => cases g <;> simp [psiW, psiGen, expSum_append, expSum_phiW, ih, expSum] <;> ring
        | neg g => cases g <;> simp [psiW, psiGen, expSum_append, expSum_phiW, expSum_invW, ih, expSum] <;> ring
    refine ⟨hE, fun h0 => ⟨fun w hw => ?_, fun hw => ?_⟩⟩
    · have := (part1 _ _ hw).1
      rw [hE] at this
      simp only [expSum] at this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h0
      · exact h
    · have := (part1 _ _ hw).1
      rw [hE] at this
      simp [expSum, genA] at this
      exact h0 this
  · intro α _ hodd
    have hs : par (toS3 α) = 1 := by
      rw [par_toS3]; omega
    have key : ∀ w, InKerPsi α w → toS3 w = S3.e := by
      intro w hw
      have := (part1 _ _ hw).2.1
      rw [toS3_psiW α w hs] at this
      revert this
      generalize toS3 α = s at hs
      generalize toS3 w = x
      cases s <;> simp [par] at hs <;> cases x <;> simp [T, cf, toS3]
    refine ⟨key, fun hw => ?_⟩
    have := key _ hw
    simp [toS3, genA, genB, invW, Lit.inv, toS3Gen, S3.mul] at this
  · intro α _ hev
    have hs : par (toS3 α) = 0 := by
      rw [par_toS3]; omega
    have e : genA ++ invW genB = [Lit.pos .a, Lit.neg .b] := rfl
    rw [e]
    simp only [psiW, psiGen, List.append_nil, toS3_append, toS3_invW, toS3_phiW]
    generalize toS3 α = s at hs
    cases s <;> simp [par] at hs <;> rfl
  · refine ⟨ArtinEq.refl _, fun w => ?_⟩
    have : ∀ w, psiW [] w = [] := by
      intro w
      induction w with
      | nil => rfl
      | cons l t ih => cases l with
        | pos g => cases g <;> simp [psiW, psiGen, phiW, ih]
        | neg g => cases g <;> simp [psiW, psiGen, phiW, invW, ih]
    unfold InKerPsi; rw [this]; exact ArtinEq.refl _
  · intro α hα
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · exact good_A
    · exact good_phi _ good_A.1 good_A.2
    · exact good_phi _ (good_phi _ good_A.1 good_A.2).1 (good_phi _ good_A.1 good_A.2).2
    · exact good_negA
    · exact good_phi _ good_negA.1 good_negA.2
    · exact good_phi _ (good_phi _ good_negA.1 good_negA.2).1 (good_phi _ good_negA.1 good_negA.2).2

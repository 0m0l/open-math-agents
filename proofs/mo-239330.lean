import OMAStatements.S_mo_239330
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_239330

namespace OMA.X239330

abbrev acg {R E : Type} (L : LieAlgAct R E) : AddCommGroup R :=
  letI : Add R := ⟨L.rAdd⟩
  letI : Zero R := ⟨L.rZero⟩
  letI : Neg R := ⟨L.rNeg⟩
  { AddGroup.ofLeftAxioms L.rAdd_assoc L.rZero_add
      (fun a => by show L.rAdd (L.rNeg a) a = L.rZero; rw [L.rAdd_comm, L.rAdd_neg]) with
    add_comm := L.rAdd_comm }

variable {R E : Type} {L : LieAlgAct R E}

theorem radd_zero (a : R) : L.rAdd a L.rZero = a := by rw [L.rAdd_comm, L.rZero_add]

theorem act_zero' (X : E) : L.act X L.rZero = L.rZero := by
  let _ := acg L
  have hA : ∀ a b : R, L.rAdd a b = a + b := fun _ _ => rfl
  have hZ : L.rZero = 0 := rfl
  have h := L.act_add_right X L.rZero L.rZero
  rw [L.rZero_add] at h
  simp only [hA, hZ] at h ⊢
  exact (left_eq_add.mp h)

theorem rNeg_eq_zero' {a : R} (h : L.rNeg a = L.rZero) : a = L.rZero := by
  let _ := acg L
  have hN : ∀ a : R, L.rNeg a = -a := fun _ => rfl
  have hZ : L.rZero = 0 := rfl
  simp only [hN, hZ] at h ⊢
  exact neg_eq_zero.mp h

theorem rNeg_zero' : L.rNeg L.rZero = L.rZero := by
  let _ := acg L
  have hN : ∀ a : R, L.rNeg a = -a := fun _ => rfl
  have hZ : L.rZero = 0 := rfl
  simp only [hN, hZ]
  exact neg_zero

theorem vzr (g : SymForm L) (X : E) : g.val X L.eZero = L.rZero := by
  rw [g.symm]; exact g.zero_left X

theorem pH0 (S : Splitting L) : S.projH L.eZero = L.eZero := by
  have h6 := S.projH_projV (S.projH L.eZero)
  rw [S.projV_projH] at h6
  exact h6

theorem pV0 (S : Splitting L) : S.projV L.eZero = L.eZero := by
  have h6 := S.projV_projH (S.projV L.eZero)
  rw [S.projH_projV] at h6
  exact h6

theorem eAdd00 (S : Splitting L) : L.eAdd L.eZero L.eZero = L.eZero := by
  have := S.decomp L.eZero
  rwa [pH0, pV0] at this

theorem horiz_projH (S : Splitting L) (X : E) : IsHoriz S (S.projH X) :=
  ⟨S.projH_idem X, S.projV_projH X⟩

theorem vert_projV (S : Splitting L) (X : E) : IsVert S (S.projV X) :=
  ⟨S.projV_idem X, S.projH_projV X⟩

theorem horiz_add (S : Splitting L) {X Y : E} (hX : IsHoriz S X) (hY : IsHoriz S Y) :
    IsHoriz S (L.eAdd X Y) :=
  ⟨by rw [S.projH_add, hX.1, hY.1], by rw [S.projV_add, hX.2, hY.2, eAdd00 S]⟩

theorem gV_eq (S : Splitting L) (g : SymForm L)
    (hp : ∀ X V, IsHoriz S X → IsVert S V → g.val X V = L.rZero)
    {V : E} (hV : IsVert S V) (Y : E) : g.val Y V = g.val (S.projV Y) V := by
  conv_lhs => rw [← S.decomp Y]
  rw [g.add_left, hp _ _ (horiz_projH S Y) hV, L.rZero_add]

theorem gH_eq (S : Splitting L) (g : SymForm L)
    (hp : ∀ X V, IsHoriz S X → IsVert S V → g.val X V = L.rZero)
    {X : E} (hX : IsHoriz S X) (Y : E) : g.val Y X = g.val (S.projH Y) X := by
  conv_lhs => rw [← S.decomp Y]
  rw [g.add_left, g.symm (S.projV Y) X, hp _ _ hX (vert_projV S Y), radd_zero]

theorem kos_XXV (S : Splitting L) (g : SymForm L)
    (hp : ∀ X V, IsHoriz S X → IsVert S V → g.val X V = L.rZero)
    {X V : E} (hX : IsHoriz S X) (hV : IsVert S V) :
    koszul L g X X V = L.rNeg (lieDerivH L S g V X X) := by
  have e1 : g.val X V = L.rZero := hp X V hX hV
  have e2 : g.val (L.bracket X X) V = L.rZero := by rw [L.bracket_self, g.zero_left]
  have e3 : g.val (L.bracket X V) X = L.rNeg (g.val (S.projH (L.bracket V X)) X) := by
    rw [gH_eq S g hp hX, L.bracket_skew V X, S.projH_neg, g.neg_left]
  have e4 : g.val X (S.projH (L.bracket V X)) = g.val (S.projH (L.bracket V X)) X := g.symm _ _
  unfold koszul lieDerivH rSub
  rw [e1, e2, e3, e4, act_zero']
  let _ := acg L
  have hA : ∀ a b : R, L.rAdd a b = a + b := fun _ _ => rfl
  have hN : ∀ a : R, L.rNeg a = -a := fun _ => rfl
  have hZ : L.rZero = 0 := rfl
  simp only [hA, hN, hZ]
  abel

theorem kos_UVX (S : Splitting L) (g : SymForm L)
    (hp : ∀ X V, IsHoriz S X → IsVert S V → g.val X V = L.rZero)
    (hinv : IsInvolutive S)
    {U V X : E} (hU : IsVert S U) (hV : IsVert S V) (hX : IsHoriz S X) :
    koszul L g U V X = L.rNeg (lieDerivV L S g X U V) := by
  have e1 : g.val V X = L.rZero := by rw [g.symm]; exact hp X V hX hV
  have e2 : g.val U X = L.rZero := by rw [g.symm]; exact hp X U hX hU
  have e3 : g.val (L.bracket U V) X = L.rZero := by
    rw [g.symm]; exact hp X _ hX (hinv U V hU hV)
  have e4 : g.val (L.bracket U X) V = L.rNeg (g.val (S.projV (L.bracket X U)) V) := by
    rw [gV_eq S g hp hV, L.bracket_skew X U, S.projV_neg, g.neg_left]
  have e5 : g.val (L.bracket V X) U = L.rNeg (g.val U (S.projV (L.bracket X V))) := by
    rw [gV_eq S g hp hU, L.bracket_skew X V, S.projV_neg, g.neg_left,
      g.symm (S.projV (L.bracket X V)) U]
  unfold koszul lieDerivV rSub
  rw [e1, e2, e3, e4, e5, act_zero', act_zero']
  let _ := acg L
  have hA : ∀ a b : R, L.rAdd a b = a + b := fun _ _ => rfl
  have hN : ∀ a : R, L.rNeg a = -a := fun _ => rfl
  have hZ : L.rZero = 0 := rfl
  simp only [hA, hN, hZ]
  abel

theorem lieH_agree (S : Splitting L) (g h : SymForm L)
    (hag : ∀ X Y, IsHoriz S X → IsHoriz S Y → g.val X Y = h.val X Y)
    (V : E) {X Y : E} (hX : IsHoriz S X) (hY : IsHoriz S Y) :
    lieDerivH L S g V X Y = lieDerivH L S h V X Y := by
  unfold lieDerivH
  rw [hag X Y hX hY, hag _ Y (horiz_projH S _) hY, hag X _ hX (horiz_projH S _)]

theorem lieV_agree (S : Splitting L) (g h : SymForm L)
    (hag : ∀ X Y, IsVert S X → IsVert S Y → g.val X Y = h.val X Y)
    (V : E) {X Y : E} (hX : IsVert S X) (hY : IsVert S Y) :
    lieDerivV L S g V X Y = lieDerivV L S h V X Y := by
  unfold lieDerivV
  rw [hag X Y hX hY, hag _ Y (vert_projV S _) hY, hag X _ hX (vert_projV S _)]

theorem brH_add (S : Splitting L) (g : SymForm L) (V X Y Z : E) :
    g.val (S.projH (L.bracket V (L.eAdd X Y))) Z =
      L.rAdd (g.val (S.projH (L.bracket V X)) Z) (g.val (S.projH (L.bracket V Y)) Z) := by
  rw [L.bracket_skew (L.eAdd X Y) V, L.bracket_skew X V, L.bracket_skew Y V,
    L.bracket_add_left]
  simp only [S.projH_neg, S.projH_add, g.neg_left, g.add_left]
  let _ := acg L
  have hA : ∀ a b : R, L.rAdd a b = a + b := fun _ _ => rfl
  have hN : ∀ a : R, L.rNeg a = -a := fun _ => rfl
  simp only [hA, hN]
  abel

theorem Q_add_left (S : Splitting L) (h : SymForm L) (V X Y Z : E) :
    lieDerivH L S h V (L.eAdd X Y) Z =
      L.rAdd (lieDerivH L S h V X Z) (lieDerivH L S h V Y Z) := by
  unfold lieDerivH rSub
  rw [h.add_left, L.act_add_right, brH_add, h.add_left]
  let _ := acg L
  have hA : ∀ a b : R, L.rAdd a b = a + b := fun _ _ => rfl
  have hN : ∀ a : R, L.rNeg a = -a := fun _ => rfl
  simp only [hA, hN]
  abel

theorem Q_symm (S : Splitting L) (h : SymForm L) (V X Y : E) :
    lieDerivH L S h V X Y = lieDerivH L S h V Y X := by
  unfold lieDerivH rSub
  rw [h.symm Y X, h.symm (S.projH (L.bracket V Y)) X, h.symm Y (S.projH (L.bracket V X))]
  let _ := acg L
  have hA : ∀ a b : R, L.rAdd a b = a + b := fun _ _ => rfl
  have hN : ∀ a : R, L.rNeg a = -a := fun _ => rfl
  simp only [hA, hN]
  abel

theorem polar (S : Splitting L) (h : SymForm L) (V : E)
    (hzero : ∀ X, IsHoriz S X → lieDerivH L S h V X X = L.rZero)
    (X Y : E) (hX : IsHoriz S X) (hY : IsHoriz S Y) :
    lieDerivH L S h V X Y = L.rZero := by
  have h1 := hzero (L.eAdd X Y) (horiz_add S hX hY)
  have e : lieDerivH L S h V (L.eAdd X Y) (L.eAdd X Y) =
      L.rAdd (L.rAdd (lieDerivH L S h V X X) (lieDerivH L S h V Y X))
        (L.rAdd (lieDerivH L S h V X Y) (lieDerivH L S h V Y Y)) := by
    rw [Q_add_left, Q_symm S h V X (L.eAdd X Y), Q_symm S h V Y (L.eAdd X Y), Q_add_left,
      Q_add_left]
  rw [e, hzero X hX, hzero Y hY, Q_symm S h V Y X, L.rZero_add, radd_zero] at h1
  exact L.rTwo_cancel _ h1

theorem sol_aux : ∀ {R E : Type} (L : LieAlgAct R E) (D : Fields L)
    (H : E → Prop) (h : SymForm L), Tensor D h → PositiveOn D H h →
    (∀ a b c, D.mul a (L.rAdd b c) = L.rAdd (D.mul a b) (D.mul a c)) →
    ((∃ (S : Splitting L) (g : SymForm L), Adapted D H S ∧ IsInvolutive S ∧
      Tensor D g ∧ PositiveOn D (fun _ => True) g ∧
      (∀ X Y, H X → H Y → g.val X Y = h.val X Y) ∧
      (∀ X V, H X → IsVert S V → g.val X V = L.rZero) ∧
      IsBundleLike L S g ∧ IsTotallyGeodesic L S g) ↔
    (∃ (S : Splitting L), Adapted D H S ∧ IsInvolutive S ∧
      IsTransverselyInvariant L S h ∧ ∃ v : SymForm L,
      Tensor D v ∧ PositiveOn D (IsVert S) v ∧ IsHorizontallyParallel L S v)) := by
  intro R E L D H h hT hP hmul
  constructor
  · rintro ⟨S, g, hAd, hInv, hTg, hPg, hgh, hperp, hBL, hTG⟩
    have hp : ∀ X V, IsHoriz S X → IsVert S V → g.val X V = L.rZero :=
      fun X V hX hV => hperp X V ((hAd.1 X).1 hX) hV
    have hag : ∀ X Y, IsHoriz S X → IsHoriz S Y → g.val X Y = h.val X Y :=
      fun X Y hX hY => hgh X Y ((hAd.1 X).1 hX) ((hAd.1 Y).1 hY)
    refine ⟨S, hAd, hInv, ?_, g, hTg, fun p X _ hz => hPg p X trivial hz, ?_⟩
    · intro V X Y hV hX hY
      refine polar S h V (fun X hX => ?_) X Y hX hY
      rw [← lieH_agree S g h hag V hX hX]
      have := hBL X V hX hV
      rw [kos_XXV S g hp hX hV] at this
      exact rNeg_eq_zero' this
    · intro X U V hX hU hV
      have := hTG U V X hU hV hX
      rw [kos_UVX S g hp hInv hU hV hX] at this
      exact rNeg_eq_zero' this
  · rintro ⟨S, hAd, hInv, hTI, v, hTv, hPv, hHP⟩
    have hpo : ∀ X V, IsHoriz S X → IsVert S V → (orthSum S h v).val X V = L.rZero := by
      intro X V hX hV
      show L.rAdd (h.val (S.projH X) (S.projH V)) (v.val (S.projV X) (S.projV V)) = L.rZero
      rw [hX.2, hV.2, v.zero_left, vzr h, L.rZero_add]
    have hagH : ∀ X Y, IsHoriz S X → IsHoriz S Y → (orthSum S h v).val X Y = h.val X Y := by
      intro X Y hX hY
      show L.rAdd (h.val (S.projH X) (S.projH Y)) (v.val (S.projV X) (S.projV Y)) = h.val X Y
      rw [hX.1, hX.2, hY.1, v.zero_left, radd_zero]
    have hagV : ∀ X Y, IsVert S X → IsVert S Y → (orthSum S h v).val X Y = v.val X Y := by
      intro X Y hX hY
      show L.rAdd (h.val (S.projH X) (S.projH Y)) (v.val (S.projV X) (S.projV Y)) = v.val X Y
      rw [hX.1, hX.2, hY.1, h.zero_left, L.rZero_add]
    refine ⟨S, orthSum S h v, hAd, hInv, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro a X Y
      show L.rAdd (h.val (S.projH (D.smul a X)) (S.projH Y))
          (v.val (S.projV (D.smul a X)) (S.projV Y)) =
        D.mul a (L.rAdd (h.val (S.projH X) (S.projH Y)) (v.val (S.projV X) (S.projV Y)))
      rw [hAd.2.1, hAd.2.2.1, hT.1, hTv.1, hmul]
    · intro p X Y hz
      show D.val p (L.rAdd (h.val (S.projH X) (S.projH Y)) (v.val (S.projV X) (S.projV Y))) = 0
      rw [D.add, hT.2 p _ _ (hAd.2.2.2 p X hz).1, hTv.2 p _ _ (hAd.2.2.2 p X hz).2, add_zero]
    · intro p X _ hz
      show 0 < D.val p (L.rAdd (h.val (S.projH X) (S.projH X)) (v.val (S.projV X) (S.projV X)))
      rw [D.add]
      by_cases h1 : D.zeroAt p (S.projH X)
      · by_cases h2 : D.zeroAt p (S.projV X)
        · exfalso
          have := D.vanish p _ _ h1 h2
          rw [S.decomp] at this
          exact hz this
        · rw [hT.2 p _ _ h1, zero_add]
          exact hPv p _ (vert_projV S X) h2
      · have a1 := hP p _ ((hAd.1 _).1 (horiz_projH S X)) h1
        by_cases h2 : D.zeroAt p (S.projV X)
        · rw [hTv.2 p _ _ h2]; linarith
        · have a2 := hPv p _ (vert_projV S X) h2
          linarith
    · intro X Y hX hY
      exact hagH X Y ((hAd.1 X).2 hX) ((hAd.1 Y).2 hY)
    · intro X V hX hV
      exact hpo X V ((hAd.1 X).2 hX) hV
    · intro X V hX hV
      rw [kos_XXV S _ hpo hX hV, lieH_agree S _ h hagH V hX hX, hTI V X X hV hX hX, rNeg_zero']
    · intro U V X hU hV hX
      rw [kos_UVX S _ hpo hInv hU hV hX, lieV_agree S _ v hagV X hU hV, hHP X U V hX hU hV,
        rNeg_zero']

end OMA.X239330

theorem OMA.solution : type_of% @OMA.S_mo_239330.main := @OMA.X239330.sol_aux

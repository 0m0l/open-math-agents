import OMAStatements.S_mo_320096

open Set
open scoped Topology

namespace OMA.S_mo_320096

variable {G : Type} [Group G] [TopologicalSpace G]

private def differences (A B : Set G) : Set G :=
  {x | ∃ b ∈ B, x * b ∈ A}

variable [IsTopologicalGroup G] in
private lemma isOpen_differences {A B : Set G} (hA : IsOpen A) :
    IsOpen (differences A B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨b, hb, hxb⟩
  exact Filter.mem_of_superset ((hA.preimage (continuous_mul_const b)).mem_nhds hxb)
    (fun y hy => ⟨b, hb, hy⟩)

variable [IsTopologicalGroup G] in
private lemma exists_firstMove {A B U : Set G} {x : G}
    (hA : IsOpen A) (hB : IsOpen B) (hU : IsOpen U)
    (hx : x ∈ U) (hxAB : x ∈ differences A B) :
    ∃ W : Set G, IsOpen W ∧ W.Nonempty ∧ W ⊆ A ∧
      (∀ a ∈ W, x⁻¹ * a ∈ B) ∧
      ∀ a ∈ W, ∀ c ∈ W, a * (x⁻¹ * c)⁻¹ ∈ U := by
  obtain ⟨b, hb, hab⟩ := hxAB
  let a := x * b
  let f : G × G → G := fun p => p.1 * (x⁻¹ * p.2)⁻¹
  have hf : Continuous f :=
    continuous_fst.mul ((continuous_const.mul continuous_snd).inv)
  have haa : (a, a) ∈ f ⁻¹' U := by
    simpa [f, a, mul_assoc] using hx
  obtain ⟨L, R, hL, haL, hR, haR, hLR⟩ :=
    mem_nhds_prod_iff'.mp ((hU.preimage hf).mem_nhds haa)
  let W := (L ∩ R) ∩ (A ∩ (fun y => x⁻¹ * y) ⁻¹' B)
  have haW : a ∈ W := ⟨⟨haL, haR⟩, hab, by simpa [a] using hb⟩
  exact ⟨W, (hL.inter hR).inter (hA.inter (hB.preimage (continuous_const_mul x⁻¹))),
    ⟨a, haW⟩, fun _ hy => hy.2.1, fun _ hy => hy.2.2,
    fun y hy z hz => hLR (show (y, z) ∈ L ×ˢ R from ⟨hy.1.1, hz.1.2⟩)⟩

private noncomputable def firstMove (A B U : Set G) (x : G) : Set G := by
  classical
  exact if h : ∃ W : Set G, IsOpen W ∧ W.Nonempty ∧ W ⊆ A ∧
      (∀ a ∈ W, x⁻¹ * a ∈ B) ∧
      ∀ a ∈ W, ∀ c ∈ W, a * (x⁻¹ * c)⁻¹ ∈ U
    then h.choose else ∅

variable [IsTopologicalGroup G] in
private lemma firstMove_spec {A B U : Set G} {x : G}
    (hA : IsOpen A) (hB : IsOpen B) (hU : IsOpen U)
    (hx : x ∈ U) (hxAB : x ∈ differences A B) :
    let W := firstMove A B U x
    IsOpen W ∧ W.Nonempty ∧ W ⊆ A ∧
      (∀ a ∈ W, x⁻¹ * a ∈ B) ∧
      ∀ a ∈ W, ∀ c ∈ W, a * (x⁻¹ * c)⁻¹ ∈ U := by
  have h := exists_firstMove hA hB hU hx hxAB
  dsimp only [firstMove]
  rw [dif_pos h]
  exact h.choose_spec

private def initialMoves {α : Type} (P : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => P i

private lemma initialMoves_succ {α : Type} (P : ℕ → α) (n : ℕ) :
    initialMoves P (n + 1) = initialMoves P n ++ [P n] := by
  simp only [initialMoves, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
    Fin.val_last]

private def ordinaryReply (σ : List (Set G) → Set G) : List (Set G) → Set G
  | [] => univ
  | A :: As => σ (A :: As)

omit [Group G] [TopologicalSpace G] in
private lemma ordinaryReply_snoc (σ : List (Set G) → Set G) (As : List (Set G)) (A : Set G) :
    ordinaryReply σ (As ++ [A]) = σ (As ++ [A]) := by
  cases As <;> rfl

private abbrev Histories (G : Type) := List (Set G) × List (Set G)

/-- At a move with point `x`, the second ordinary move is the first reply translated by `x⁻¹`. -/
private noncomputable def moves (σ : List (Set G) → Set G) (H : Histories G)
    (p : G × Set G) : Set G × Set G :=
  let A := firstMove (ordinaryReply σ H.1) (ordinaryReply σ H.2) p.2 p.1
  (A, (fun b => p.1 * b) ⁻¹' σ (H.1 ++ [A]))

private noncomputable def extend (σ : List (Set G) → Set G) (H : Histories G)
    (p : G × Set G) : Histories G :=
  (H.1 ++ [(moves σ H p).1], H.2 ++ [(moves σ H p).2])

private noncomputable def histories (σ : List (Set G) → Set G) :
    List (G × Set G) → Histories G
  | [] => ([], [])
  | p :: ps => extend σ (histories σ ps) p

private noncomputable def strongReply (σ : List (Set G) → Set G)
    (ps : List (G × Set G)) : Set G :=
  let H := histories σ ps.reverse
  differences (ordinaryReply σ H.1) (ordinaryReply σ H.2)

private lemma histories_succ (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    histories σ (initialMoves P (n + 1)).reverse =
      extend σ (histories σ (initialMoves P n).reverse) (P n) := by
  rw [initialMoves_succ, List.reverse_append]
  rfl

private noncomputable def ordinaryMoves (σ : List (Set G) → Set G)
    (P : ℕ → G × Set G) (n : ℕ) : Set G × Set G :=
  moves σ (histories σ (initialMoves P n).reverse) (P n)

private lemma histories_eq (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    histories σ (initialMoves P n).reverse =
      (initialMoves (fun k => (ordinaryMoves σ P k).1) n,
        initialMoves (fun k => (ordinaryMoves σ P k).2) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [histories_succ, initialMoves_succ, initialMoves_succ]
    unfold extend
    rw [congrArg Prod.fst ih, congrArg Prod.snd ih]
    rfl

private lemma strongReply_eq (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    strongReply σ (initialMoves P (n + 1)) =
      differences (σ (initialMoves (fun k => (ordinaryMoves σ P k).1) (n + 1)))
        (σ (initialMoves (fun k => (ordinaryMoves σ P k).2) (n + 1))) := by
  rw [strongReply, histories_eq]
  simp only [initialMoves_succ _ n, ordinaryReply_snoc]

private def OrdinaryLegal (σ : List (Set G) → Set G) (U : ℕ → Set G) (k : ℕ) : Prop :=
  IsOpen (U k) ∧ (U k).Nonempty ∧
    ∀ j, k = j + 1 → U k ⊆ σ (initialMoves U (j + 1))

private def StrongLegal (τ : List (G × Set G) → Set G) (P : ℕ → G × Set G)
    (k : ℕ) : Prop :=
  IsOpen (P k).2 ∧ (P k).1 ∈ (P k).2 ∧
    ∀ j, k = j + 1 → (P k).2 ⊆ τ (initialMoves P (j + 1))

variable [IsTopologicalGroup G] in
/-- The two ordinary plays are legal, and their replies give a legal strong reply. -/
private lemma simulate (σ : List (Set G) → Set G)
    (hσ : ∀ (U : ℕ → Set G) (n : ℕ), (∀ k ≤ n, OrdinaryLegal σ U k) →
      IsOpen (σ (initialMoves U (n + 1))) ∧ (σ (initialMoves U (n + 1))).Nonempty ∧
      σ (initialMoves U (n + 1)) ⊆ U n)
    (P : ℕ → G × Set G) (n : ℕ) (hP : ∀ k ≤ n, StrongLegal (strongReply σ) P k) :
    let A := fun k => (ordinaryMoves σ P k).1
    let B := fun k => (ordinaryMoves σ P k).2
    (∀ k ≤ n, OrdinaryLegal σ A k ∧ OrdinaryLegal σ B k) ∧
      IsOpen (strongReply σ (initialMoves P (n + 1))) ∧
      (P n).1 ∈ strongReply σ (initialMoves P (n + 1)) ∧
      strongReply σ (initialMoves P (n + 1)) ⊆ (P n).2 := by
  let A := fun k => (ordinaryMoves σ P k).1
  let B := fun k => (ordinaryMoves σ P k).2
  change (∀ k ≤ n, OrdinaryLegal σ A k ∧ OrdinaryLegal σ B k) ∧ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have old (k : ℕ) (hk : k < n) :
        OrdinaryLegal σ A k ∧ OrdinaryLegal σ B k :=
      (ih k hk (fun i hi => hP i (hi.trans hk.le))).1 k le_rfl
    obtain ⟨hU, hxU, hnest⟩ := hP n le_rfl
    have previous :
        IsOpen (ordinaryReply σ (initialMoves A n)) ∧ IsOpen (ordinaryReply σ (initialMoves B n)) ∧
        (P n).1 ∈ differences (ordinaryReply σ (initialMoves A n))
          (ordinaryReply σ (initialMoves B n)) := by
      cases n with
      | zero => exact ⟨isOpen_univ, isOpen_univ, ⟨1, mem_univ _, mem_univ _⟩⟩
      | succ j =>
        simp only [initialMoves_succ _ j, ordinaryReply_snoc]
        have h₁ := hσ A j fun k hk => (old k (Nat.lt_succ_of_le hk)).1
        have h₂ := hσ B j fun k hk => (old k (Nat.lt_succ_of_le hk)).2
        rw [initialMoves_succ] at h₁ h₂
        refine ⟨h₁.1, h₂.1, ?_⟩
        have hx := hnest j rfl hxU
        rw [strongReply_eq, initialMoves_succ _ j, initialMoves_succ _ j] at hx
        exact hx
    have hfirst :
        A n = firstMove (ordinaryReply σ (initialMoves A n)) (ordinaryReply σ (initialMoves B n))
          (P n).2 (P n).1 := by
      simp only [A, ordinaryMoves, moves]
      rw [histories_eq]
      rfl
    have hsecond :
        B n = (fun b => (P n).1 * b) ⁻¹' σ (initialMoves A (n + 1)) := by
      change (moves σ (histories σ (initialMoves P n).reverse) (P n)).2 = _
      rw [initialMoves_succ]
      change (fun b => (P n).1 * b) ⁻¹'
        σ ((histories σ (initialMoves P n).reverse).1 ++ [A n]) = _
      rw [histories_eq]
    have hW := firstMove_spec previous.1 previous.2.1 hU hxU previous.2.2
    dsimp only at hW
    rw [← hfirst] at hW
    obtain ⟨hWopen, hWne, hWA, hWB, hWU⟩ := hW
    have legalA : OrdinaryLegal σ A n := by
      refine ⟨hWopen, hWne, fun j hj => ?_⟩
      simpa only [hj, initialMoves_succ _ j, ordinaryReply_snoc] using hWA
    have allA (k : ℕ) (hk : k ≤ n) : OrdinaryLegal σ A k :=
      (lt_or_eq_of_le hk).elim (fun h => (old k h).1) (fun h => h ▸ legalA)
    obtain ⟨hAopen, ⟨a, ha⟩, hAsub⟩ := hσ A n allA
    have legalB : OrdinaryLegal σ B n := by
      refine ⟨?_, ?_, fun j hj b hb => ?_⟩
      · rw [hsecond]
        exact hAopen.preimage (continuous_const_mul _)
      · refine ⟨(P n).1⁻¹ * a, ?_⟩
        rw [hsecond, mem_preimage]
        simpa using ha
      · rw [hsecond, mem_preimage] at hb
        have hbPrev := hWB _ (hAsub hb)
        simpa only [inv_mul_cancel_left, hj, initialMoves_succ _ j, ordinaryReply_snoc] using hbPrev
    have allB (k : ℕ) (hk : k ≤ n) : OrdinaryLegal σ B k :=
      (lt_or_eq_of_le hk).elim (fun h => (old k h).2) (fun h => h ▸ legalB)
    obtain ⟨_, ⟨b, hb⟩, hBsub⟩ := hσ B n allB
    have toA {b' : G} (hb' : b' ∈ σ (initialMoves B (n + 1))) :
        (P n).1 * b' ∈ σ (initialMoves A (n + 1)) := by
      have hm := hBsub hb'
      rw [hsecond] at hm
      exact hm
    rw [strongReply_eq]
    refine ⟨fun k hk => ⟨allA k hk, allB k hk⟩, isOpen_differences hAopen,
      ⟨b, hb, toA hb⟩, ?_⟩
    rintro y ⟨c, hc, hyc⟩
    have hy := hWU (y * c) (hAsub hyc) ((P n).1 * c) (hAsub (toA hc))
    simpa using hy

end OMA.S_mo_320096

open OMA.S_mo_320096 in
theorem OMA.solution : type_of% @OMA.S_mo_320096.main := by
  intro G _ _ _ h
  obtain ⟨σ, hσ, hwin⟩ := h
  refine ⟨strongReply σ, ?_, ?_⟩
  · intro P n hP
    exact (simulate σ hσ P n hP).2
  · intro P hP
    have legal (n : ℕ) :=
      (simulate σ hσ P n (fun k _ => hP k)).1 n le_rfl
    obtain ⟨a, ha⟩ := hwin (fun n => (ordinaryMoves σ P n).1) (fun n => (legal n).1)
    obtain ⟨b, hb⟩ := hwin (fun n => (ordinaryMoves σ P n).2) (fun n => (legal n).2)
    refine ⟨a * b⁻¹, mem_iInter.mpr fun n => ?_⟩
    change a * b⁻¹ ∈ strongReply σ (initialMoves P (n + 1))
    rw [strongReply_eq]
    refine ⟨b, mem_iInter.mp hb n, ?_⟩
    rw [inv_mul_cancel_right]
    exact mem_iInter.mp ha n

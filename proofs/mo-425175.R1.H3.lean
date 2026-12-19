import OMAReductions.R_mo_425175_R1

-- Step mo-425175.R1.H3: hypothesis H3 of reduction mo-425175.R1
-- Credit: @bigfish170
-- H3 := ∀ (K : Strict3CatData), IsStrict3Cat K →     (∀ (adj : AdjunctionIn K),       ∃ Phi : Strict2Functor adjLData K,         (Phi.mapObj .zero = adj.A ∧ Phi.mapObj .one = adj.B ∧           HEq (Phi.map1 adjF) adj.F ∧ HEq (Phi.map1 adjG) adj.G ∧           HEq (Phi.map2 adjEta) adj.eta ∧ HEq (Phi.map2 adjEps) adj.eps) ∧         (∀ Phi' : Strict2Functor adjLData K,           Phi'.mapObj .zero = adj.A → Phi'.mapObj .one = adj.B →           HEq (Phi'.map1 adjF) adj.F → HEq (Phi'.map1 adjG) adj.G →           HEq (Phi'.map2 adjEta) adj.eta → HEq (Phi'.map2 adjEps) adj.eps →           Phi' = Phi)) ∧     (∀ (Phi : Strict2Functor adjLData K) (Psi₁ Psi₂ : Strict3Functor adjLData K),       Extends2Functor Phi Psi₁ → Extends2Functor Phi Psi₂ → Strict3FunctorEq Psi₁ Psi₂)

namespace OMA.Proof_mo_425175_R1_H3

open OMA.S_mo_425175 OMA.R_mo_425175_R1

private lemma strict2Functor_ext {C D : Strict3CatData} (F G : Strict2Functor C D)
    (hObj : F.mapObj = G.mapObj)
    (h1 : ∀ A B (f : C.Hom1 A B), HEq (F.map1 f) (G.map1 f))
    (h2 : ∀ A B (f g : C.Hom1 A B) (α : C.Hom2 f g), HEq (F.map2 α) (G.map2 α)) :
    F = G := by
  cases F with
  | mk o1 m11 i11 c11 m21 i21 v21 h21 =>
    cases G with
    | mk o2 m12 i12 c12 m22 i22 v22 h22 =>
      dsimp only at hObj
      cases hObj
      have em1 : @m11 = @m12 := by
        funext A B f
        exact eq_of_heq (h1 A B f)
      cases em1
      have em2 : @m21 = @m22 := by
        funext A B f g α
        exact eq_of_heq (h2 A B f g α)
      cases em2
      rfl

private lemma strict3Functor_ext {C D : Strict3CatData} (F G : Strict3Functor C D)
    (h2f : F.toStrict2Functor = G.toStrict2Functor)
    (h3 : ∀ A B (f g : C.Hom1 A B) (α β : C.Hom2 f g) (θ : C.Hom3 α β),
      HEq (F.map3 θ) (G.map3 θ)) :
    F = G := by
  cases F with
  | mk f2 m31 i31 m3m1 m3v1 m3h1 =>
    cases G with
    | mk g2 m32 i32 m3m2 m3v2 m3h2 =>
      dsimp only at h2f
      cases h2f
      have em3 : @m31 = @m32 := by
        funext A B f g α β θ
        exact eq_of_heq (h3 A B f g α β θ)
      cases em3
      rfl

private lemma retract_adjoint_3cell_unique {K : Strict3CatData} (hK : IsStrict3Cat K)
    {A B : K.Obj} {X Y : K.Hom1 A B}
    {u : K.Hom2 X Y} {r : K.Hom2 Y X}
    (hru : K.vcomp2 r u = K.id2 X)
    (e₁ e₂ : K.Hom3 (K.vcomp2 u r) (K.id2 Y))
    (ht1₁ : HEq (K.vcomp3 e₁ (K.id3 u)) (K.id3 u))
    (ht2₂ : HEq (K.vcomp3 (K.id3 r) e₂) (K.id3 r)) :
    e₁ = e₂ := by
  have heq_mcomp3 : ∀ {α₁ α₂ β₁ β₂ γ₁ γ₂ : K.Hom2 Y Y}
      (hα : α₁ = α₂) (hβ : β₁ = β₂) (hγ : γ₁ = γ₂)
      (f₁ : K.Hom3 β₁ γ₁) (f₂ : K.Hom3 β₂ γ₂)
      (g₁ : K.Hom3 α₁ β₁) (g₂ : K.Hom3 α₂ β₂),
      HEq f₁ f₂ → HEq g₁ g₂ → HEq (K.mcomp3 f₁ g₁) (K.mcomp3 f₂ g₂) := by
    intro α₁ α₂ β₁ β₂ γ₁ γ₂ hα hβ hγ f₁ f₂ g₁ g₂ hf hg
    cases hα; cases hβ; cases hγ; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl
  have heq_vcomp3_left : ∀ {Z₁ Z₂ Z₃ : K.Hom1 A B} {α₁ α₂ : K.Hom2 Z₂ Z₃}
      {β₁ β₂ γ₁ γ₂ : K.Hom2 Z₁ Z₂}
      (hβ : β₁ = β₂) (hγ : γ₁ = γ₂)
      (a : K.Hom3 α₁ α₂) (b : K.Hom3 β₁ γ₁) (b' : K.Hom3 β₂ γ₂),
      HEq b b' → HEq (K.vcomp3 a b) (K.vcomp3 a b') := by
    intro Z₁ Z₂ Z₃ α₁ α₂ β₁ β₂ γ₁ γ₂ hβ hγ a b b' hb
    cases hβ; cases hγ; cases eq_of_heq hb; exact HEq.rfl
  have heq_vcomp3_right : ∀ {Z₁ Z₂ Z₃ : K.Hom1 A B} {α₁ α₂ : K.Hom2 Z₁ Z₂}
      {β₁ β₂ γ₁ γ₂ : K.Hom2 Z₂ Z₃}
      (hβ : β₁ = β₂) (hγ : γ₁ = γ₂)
      (a : K.Hom3 β₁ γ₁) (a' : K.Hom3 β₂ γ₂) (b : K.Hom3 α₁ α₂),
      HEq a a' → HEq (K.vcomp3 a b) (K.vcomp3 a' b) := by
    intro Z₁ Z₂ Z₃ α₁ α₂ β₁ β₂ γ₁ γ₂ hβ hγ a a' b ha
    cases hβ; cases hγ; cases eq_of_heq ha; exact HEq.rfl
  let c : K.Hom2 Y Y := K.vcomp2 u r
  have hcc : K.vcomp2 c c = c := by
    dsimp [c]
    rw [hK.vcomp2_assoc u r (K.vcomp2 u r), ← hK.vcomp2_assoc r u r, hru, hK.vcomp2_id_left]
  have h1 : HEq (K.vcomp3 e₁ e₂) e₁ := by
    have hsplit : K.vcomp3 e₁ e₂ =
        K.mcomp3 (K.vcomp3 e₁ (K.id3 (K.id2 Y))) (K.vcomp3 (K.id3 c) e₂) := by
      calc K.vcomp3 e₁ e₂
          = K.vcomp3 (K.mcomp3 e₁ (K.id3 c)) (K.mcomp3 (K.id3 (K.id2 Y)) e₂) := by
              rw [hK.mcomp3_id_right e₁, hK.mcomp3_id_left e₂]
        _ = K.mcomp3 (K.vcomp3 e₁ (K.id3 (K.id2 Y))) (K.vcomp3 (K.id3 c) e₂) :=
              hK.vcomp3_mcomp3 e₁ (K.id3 c) (K.id3 (K.id2 Y)) e₂
    have hleft : HEq (K.vcomp3 e₁ (K.id3 (K.id2 Y))) e₁ := hK.vcomp3_id2_right e₁
    have hright : HEq (K.vcomp3 (K.id3 c) e₂) (K.id3 c) := by
      have s1 : K.vcomp3 (K.id3 c) e₂ = K.vcomp3 (K.vcomp3 (K.id3 u) (K.id3 r)) e₂ := by
        rw [hK.vcomp3_id3 u r]
      have s2 : HEq (K.vcomp3 (K.vcomp3 (K.id3 u) (K.id3 r)) e₂)
          (K.vcomp3 (K.id3 u) (K.vcomp3 (K.id3 r) e₂)) :=
        hK.vcomp3_assoc (K.id3 u) (K.id3 r) e₂
      have s3 : HEq (K.vcomp3 (K.id3 u) (K.vcomp3 (K.id3 r) e₂))
          (K.vcomp3 (K.id3 u) (K.id3 r)) :=
        heq_vcomp3_left (by rw [← hK.vcomp2_assoc, hru, hK.vcomp2_id_left])
          (hK.vcomp2_id_right r) (K.id3 u) _ (K.id3 r) ht2₂
      have s4 : K.vcomp3 (K.id3 u) (K.id3 r) = K.id3 c := hK.vcomp3_id3 u r
      exact HEq.trans (heq_of_eq s1) (HEq.trans s2 (HEq.trans s3 (heq_of_eq s4)))
    have hm := heq_mcomp3
      hcc (hK.vcomp2_id_right c) (hK.vcomp2_id_right (K.id2 Y))
      _ e₁ _ (K.id3 c) hleft hright
    exact HEq.trans (heq_of_eq hsplit) (HEq.trans hm (heq_of_eq (hK.mcomp3_id_right e₁)))
  have h2 : HEq (K.vcomp3 e₁ e₂) e₂ := by
    have hsplit : K.vcomp3 e₁ e₂ =
        K.mcomp3 (K.vcomp3 (K.id3 (K.id2 Y)) e₂) (K.vcomp3 e₁ (K.id3 c)) := by
      calc K.vcomp3 e₁ e₂
          = K.vcomp3 (K.mcomp3 (K.id3 (K.id2 Y)) e₁) (K.mcomp3 e₂ (K.id3 c)) := by
              rw [hK.mcomp3_id_left e₁, hK.mcomp3_id_right e₂]
        _ = K.mcomp3 (K.vcomp3 (K.id3 (K.id2 Y)) e₂) (K.vcomp3 e₁ (K.id3 c)) :=
              hK.vcomp3_mcomp3 (K.id3 (K.id2 Y)) e₁ e₂ (K.id3 c)
    have hleft : HEq (K.vcomp3 (K.id3 (K.id2 Y)) e₂) e₂ := hK.vcomp3_id2_left e₂
    have hright : HEq (K.vcomp3 e₁ (K.id3 c)) (K.id3 c) := by
      have s1 : K.vcomp3 e₁ (K.id3 c) = K.vcomp3 e₁ (K.vcomp3 (K.id3 u) (K.id3 r)) := by
        rw [hK.vcomp3_id3 u r]
      have s2 : HEq (K.vcomp3 e₁ (K.vcomp3 (K.id3 u) (K.id3 r)))
          (K.vcomp3 (K.vcomp3 e₁ (K.id3 u)) (K.id3 r)) :=
        (hK.vcomp3_assoc e₁ (K.id3 u) (K.id3 r)).symm
      have s3 : HEq (K.vcomp3 (K.vcomp3 e₁ (K.id3 u)) (K.id3 r))
          (K.vcomp3 (K.id3 u) (K.id3 r)) :=
        heq_vcomp3_right (by rw [hK.vcomp2_assoc, hru, hK.vcomp2_id_right])
          (hK.vcomp2_id_left u) _ (K.id3 u) (K.id3 r) ht1₁
      have s4 : K.vcomp3 (K.id3 u) (K.id3 r) = K.id3 c := hK.vcomp3_id3 u r
      exact HEq.trans (heq_of_eq s1) (HEq.trans s2 (HEq.trans s3 (heq_of_eq s4)))
    have hm := heq_mcomp3
      hcc (hK.vcomp2_id_left c) (hK.vcomp2_id_left (K.id2 Y))
      _ e₂ _ (K.id3 c) hleft hright
    exact HEq.trans (heq_of_eq hsplit) (HEq.trans hm (heq_of_eq (hK.mcomp3_id_right e₂)))
  exact eq_of_heq (HEq.trans h1.symm h2)

/-! ### Part 2: Uniqueness of strict 3-functor extensions -/

private lemma adj2_ext {x y : AdjObj} {m n : Nat} {α β : AdjHom2 x y m n}
    (h : ∀ i : Fin (ordSize x y m), (α.toFun i).1 = (β.toFun i).1) : α = β := by
  cases α
  cases β
  have e : _ := funext fun i => Fin.ext (h i)
  cases e
  rfl

private def adjConst00 (c : Nat) : AdjHom2 .zero .zero c 1 where
  toFun := fun _ => ⟨0, by dsimp [ordSize]; omega⟩
  mono := fun _ _ _ => Nat.le_refl 0
  presBot := fun h => nomatch h
  presTop := fun h => nomatch h

private def adjConst01 (c : Nat) : AdjHom2 .zero .one c 0 where
  toFun := fun _ => ⟨0, by dsimp [ordSize]; omega⟩
  mono := fun _ _ _ => Nat.le_refl 0
  presBot := fun _ => rfl
  presTop := fun h => nomatch h

private def adjConst10 (c : Nat) : AdjHom2 .one .zero c 0 where
  toFun := fun _ => ⟨0, by dsimp [ordSize]; omega⟩
  mono := fun _ _ _ => Nat.le_refl 0
  presBot := fun h => nomatch h
  presTop := fun _ => rfl

private def adjMu : AdjHom2 .zero .zero 2 1 := adjConst00 2

private def adjStep0 : AdjHom2 .zero .zero 1 2 where
  toFun := fun _ => ⟨0, by dsimp [ordSize]; omega⟩
  mono := fun _ _ _ => Nat.le_refl 0
  presBot := fun h => nomatch h
  presTop := fun h => nomatch h

private def adjStep1 : AdjHom2 .zero .zero 1 2 where
  toFun := fun _ => ⟨1, by dsimp [ordSize]; omega⟩
  mono := fun _ _ _ => Nat.le_refl 1
  presBot := fun h => nomatch h
  presTop := fun h => nomatch h

private lemma adjStep_eq_comp :
    let mid0 : AdjHom2 .zero .zero 2 2 :=
      adjHcomp2 (adjLData.id2 adjG) (adjLData.vcomp2 adjFEta adjEpsF)
    let mid1 : AdjHom2 .zero .zero 2 2 :=
      adjHcomp2 (adjLData.id2 adjG) (adjLData.id2 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)))
    let pre : AdjHom2 .zero .zero 1 2 :=
      adjHcomp2 adjEta (adjLData.id2 (adjLData.comp1 adjG adjF))
    adjStep0 = adjLData.vcomp2 mid0 pre ∧ adjStep1 = adjLData.vcomp2 mid1 pre := by
  constructor <;> apply adj2_ext <;> intro i <;> fin_cases i <;> decide

private def sumFin : {N : Nat} → (Fin N → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

private lemma sumFin_le {N : Nat} {f g : Fin N → Nat}
    (hle : ∀ i, f i ≤ g i) : sumFin f ≤ sumFin g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    dsimp [sumFin]
    exact Nat.add_le_add (hle 0) (ih (fun i => hle i.succ))

private lemma sumFin_le_and_lt {N : Nat} {f g : Fin N → Nat}
    (hle : ∀ i, f i ≤ g i) (p : Fin N) (hlt : f p < g p) :
    sumFin f < sumFin g := by
  induction N with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    dsimp [sumFin]
    revert hlt
    refine Fin.cases ?_ ?_ p
    · intro hlt0
      have hrest : sumFin (fun i : Fin n => f i.succ) ≤ sumFin (fun i : Fin n => g i.succ) :=
        sumFin_le (fun i => hle i.succ)
      omega
    · intro q hltq
      have hsub := ih (fun i => hle i.succ) q hltq
      have h0 : f 0 ≤ g 0 := hle 0
      omega

private lemma exists_last_lt {N : Nat} (f g : Fin N → Nat)
    (h : ∃ i, f i < g i) :
    ∃ p : Fin N, f p < g p ∧ ∀ j : Fin N, p.1 < j.1 → ¬ (f j < g j) := by
  induction N with
  | zero => rcases h with ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    by_cases hex : ∃ i : Fin n, f i.succ < g i.succ
    · rcases ih (fun i => f i.succ) (fun i => g i.succ) hex with ⟨p, hp, hmax⟩
      refine ⟨p.succ, hp, ?_⟩
      intro j hj
      refine Fin.cases ?_ ?_ j hj
      · intro hlt0; simp at hlt0
      · intro q hltq; exact hmax q (by simpa using hltq)
    · rcases h with ⟨i, hi⟩
      refine Fin.cases ?_ ?_ i hi
      · intro h0
        refine ⟨⟨0, Nat.zero_lt_succ n⟩, h0, ?_⟩
        intro j hj
        refine Fin.cases ?_ ?_ j hj
        · intro hlt0; simp at hlt0
        · intro q _ hltq; exact hex ⟨q, hltq⟩
      · intro q hq; exact absurd ⟨q, hq⟩ hex

private def kCast3 {K : Strict3CatData} {A B : K.Obj} {f g : K.Hom1 A B}
    {α₁ α₂ β₁ β₂ : K.Hom2 f g} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (θ : K.Hom3 α₁ β₁) : K.Hom3 α₂ β₂ :=
  hα ▸ hβ ▸ θ

private lemma kCast3_heq {K : Strict3CatData} {A B : K.Obj} {f g : K.Hom1 A B}
    {α₁ α₂ β₁ β₂ : K.Hom2 f g} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (θ : K.Hom3 α₁ β₁) : HEq (kCast3 hα hβ θ) θ := by
  cases hα; cases hβ; exact HEq.rfl

private def adjCast2 {x y : AdjObj} {m₁ m₂ n₁ n₂ : Nat}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (α : AdjHom2 x y m₁ n₁) : AdjHom2 x y m₂ n₂ :=
  hm ▸ hn ▸ α

private lemma countLt_le {n m : Nat} (g : Fin n → Fin m) (i : Nat) : countLt g i ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n' ih =>
    dsimp only [countLt]
    have := ih (fun t => g ⟨t.1, by omega⟩)
    split <;> omega

private lemma countLt_all_lt {n m : Nat} (g : Fin n → Fin m) (i : Nat)
    (h : ∀ k : Fin n, (g k).1 < i) : countLt g i = n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [countLt]
    rw [ih (fun t => g ⟨t.1, by omega⟩) (fun t => h ⟨t.1, by omega⟩)]
    rw [if_pos (h ⟨n', by omega⟩)]

private lemma countLt_lt_iff_aux {n m : Nat} (g : Fin n → Fin m)
    (hg : ∀ a b : Fin n, a.1 ≤ b.1 → (g a).1 ≤ (g b).1)
    (i : Nat) {k : Nat} (hk : k < n) :
    k < countLt g i ↔ (g ⟨k, hk⟩).1 < i := by
  induction n with
  | zero => omega
  | succ n' ih =>
    dsimp only [countLt]
    let g' : Fin n' → Fin m := fun t => g ⟨t.1, by omega⟩
    have hg' : ∀ a b : Fin n', a.1 ≤ b.1 → (g' a).1 ≤ (g' b).1 := fun a b hab =>
      hg ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    by_cases hlast : (g ⟨n', by omega⟩).1 < i
    · have hall : ∀ t : Fin n', (g' t).1 < i := fun t =>
        Nat.lt_of_le_of_lt (hg ⟨t.1, by omega⟩ ⟨n', by omega⟩ (Nat.le_of_lt t.2)) hlast
      rw [countLt_all_lt g' i hall, if_pos hlast]
      constructor
      · intro _
        exact Nat.lt_of_le_of_lt (hg ⟨k, hk⟩ ⟨n', by omega⟩ (Nat.le_of_lt_succ hk)) hlast
      · intro _; omega
    · rw [if_neg hlast, Nat.add_zero]
      by_cases hkn : k < n'
      · exact ih g' hg' hkn
      · have hle : countLt (fun t : Fin n' => g ⟨t.1, by omega⟩) i ≤ n' := countLt_le _ i
        have hkeq : k = n' := by omega
        subst hkeq
        constructor
        · intro hlt; omega
        · intro hlt; exact absurd hlt hlast

private lemma countLt_lt_iff {n m : Nat} (g : Fin n → Fin m)
    (hg : ∀ a b : Fin n, a.1 ≤ b.1 → (g a).1 ≤ (g b).1) (k : Nat) :
    ∀ i : Fin n, (g i).1 < k ↔ i.1 < countLt g k :=
  fun i => (countLt_lt_iff_aux g hg k i.2).symm

private def adjStep_hom3 : adjLData.Hom3 adjStep0 adjStep1 :=
  ⟨fun i => by dsimp [adjStep0, adjStep1]; omega⟩

private lemma k_vcomp3_congr {K : Strict3CatData} {A B : K.Obj} {f g h : K.Hom1 A B}
    {α₁ α₂ α₃ α₄ : K.Hom2 g h} {β₁ β₂ β₃ β₄ : K.Hom2 f g}
    (h1 : α₁ = α₃) (h2 : α₂ = α₄) (h3 : β₁ = β₃) (h4 : β₂ = β₄)
    (a : K.Hom3 α₁ α₂) (a' : K.Hom3 α₃ α₄) (b : K.Hom3 β₁ β₂) (b' : K.Hom3 β₃ β₄)
    (ha : HEq a a') (hb : HEq b b') : HEq (K.vcomp3 a b) (K.vcomp3 a' b') := by
  cases h1; cases h2; cases h3; cases h4; cases eq_of_heq ha; cases eq_of_heq hb; exact HEq.rfl

private lemma k_hcomp3_congr {K : Strict3CatData} {A B C : K.Obj}
    {f₁ f₂ : K.Hom1 B C} {g₁ g₂ : K.Hom1 A B}
    {α₁ α₂ α₃ α₄ : K.Hom2 f₁ f₂} {β₁ β₂ β₃ β₄ : K.Hom2 g₁ g₂}
    (h1 : α₁ = α₃) (h2 : α₂ = α₄) (h3 : β₁ = β₃) (h4 : β₂ = β₄)
    (a : K.Hom3 α₁ α₂) (a' : K.Hom3 α₃ α₄) (b : K.Hom3 β₁ β₂) (b' : K.Hom3 β₃ β₄)
    (ha : HEq a a') (hb : HEq b b') : HEq (K.hcomp3 a b) (K.hcomp3 a' b') := by
  cases h1; cases h2; cases h3; cases h4; cases eq_of_heq ha; cases eq_of_heq hb; exact HEq.rfl

private def Strict3Agree {K : Strict3CatData} (Psi₁ Psi₂ : Strict3Functor adjLData K)
    {x y : AdjObj} {m n : Nat} (α β : AdjHom2 x y m n) : Prop :=
  ∀ θ : adjLData.Hom3 α β, HEq (Psi₁.map3 θ) (Psi₂.map3 θ)

private lemma adj3_agree_id {K : Strict3CatData} {Phi : Strict2Functor adjLData K}
    {Psi₁ Psi₂ : Strict3Functor adjLData K}
    (h₁ : Psi₁.toStrict2Functor = Phi) (h₂ : Psi₂.toStrict2Functor = Phi)
    {x y : AdjObj} {m n : Nat} (γ : AdjHom2 x y m n) : Strict3Agree Psi₁ Psi₂ γ γ := by
  intro θ
  have hθ : θ = adjLData.id3 (A := x) (B := y) (f := m) (g := n) γ := by cases θ; rfl
  rw [hθ]
  have e1 := Psi₁.map3_id (A := x) (B := y) (f := m) (g := n) γ
  have e2 := Psi₂.map3_id (A := x) (B := y) (f := m) (g := n) γ
  cases Psi₁; cases Psi₂; dsimp at h₁ h₂; cases h₁; cases h₂
  dsimp at e1 e2 ⊢
  rw [e1, e2]

private lemma adj3_agree_mcomp {K : Strict3CatData} {Phi : Strict2Functor adjLData K}
    {Psi₁ Psi₂ : Strict3Functor adjLData K}
    (h₁ : Psi₁.toStrict2Functor = Phi) (h₂ : Psi₂.toStrict2Functor = Phi)
    {x y : AdjObj} {m n : Nat} {α β γ : AdjHom2 x y m n}
    (hαβ : Strict3Agree Psi₁ Psi₂ α β) (hβγ : Strict3Agree Psi₁ Psi₂ β γ)
    (θ₁ : adjLData.Hom3 α β) (θ₂ : adjLData.Hom3 β γ) :
    Strict3Agree Psi₁ Psi₂ α γ := by
  intro θ
  have hθ : θ = adjLData.mcomp3 (A := x) (B := y) (f := m) (g := n) θ₂ θ₁ := by cases θ; rfl
  rw [hθ]
  have s1 := Psi₁.map3_mcomp (A := x) (B := y) (f := m) (g := n) θ₂ θ₁
  have s2 := Psi₂.map3_mcomp (A := x) (B := y) (f := m) (g := n) θ₂ θ₁
  have e1 := hαβ θ₁
  have e2 := hβγ θ₂
  cases Psi₁; cases Psi₂; dsimp at h₁ h₂; cases h₁; cases h₂
  dsimp at s1 s2 e1 e2 ⊢
  rw [s1, s2, eq_of_heq e1, eq_of_heq e2]

private lemma adj3_agree_vcomp {K : Strict3CatData} {Phi : Strict2Functor adjLData K}
    {Psi₁ Psi₂ : Strict3Functor adjLData K}
    (h₁ : Psi₁.toStrict2Functor = Phi) (h₂ : Psi₂.toStrict2Functor = Phi)
    {x y : AdjObj} {f g h : Nat}
    {u₁ u₂ : AdjHom2 x y g h} {w₁ w₂ : AdjHom2 x y f g}
    (hu : Strict3Agree Psi₁ Psi₂ u₁ u₂) (hw : Strict3Agree Psi₁ Psi₂ w₁ w₂)
    (θ₁ : adjLData.Hom3 u₁ u₂) (θ₂ : adjLData.Hom3 w₁ w₂) :
    Strict3Agree Psi₁ Psi₂ (adjLData.vcomp2 u₁ w₁) (adjLData.vcomp2 u₂ w₂) := by
  intro θ
  have hθ : θ = adjLData.vcomp3 θ₁ θ₂ := by cases θ; rfl
  rw [hθ]
  have s1 := Psi₁.map3_vcomp θ₁ θ₂
  have s2 := Psi₂.map3_vcomp θ₁ θ₂
  have e1 := hu θ₁
  have e2 := hw θ₂
  cases Psi₁; cases Psi₂; dsimp at h₁ h₂; cases h₁; cases h₂
  dsimp at s1 s2 e1 e2 ⊢
  rw [eq_of_heq e1, eq_of_heq e2] at s1
  exact HEq.trans s1 s2.symm

private lemma adj3_agree_hcomp {K : Strict3CatData} {Phi : Strict2Functor adjLData K}
    {Psi₁ Psi₂ : Strict3Functor adjLData K}
    (h₁ : Psi₁.toStrict2Functor = Phi) (h₂ : Psi₂.toStrict2Functor = Phi)
    {x y z : AdjObj} {f₁ f₂ : adjLData.Hom1 y z} {g₁ g₂ : adjLData.Hom1 x y}
    {u₁ u₂ : AdjHom2 y z f₁ f₂} {w₁ w₂ : AdjHom2 x y g₁ g₂}
    (hu : Strict3Agree Psi₁ Psi₂ u₁ u₂) (hw : Strict3Agree Psi₁ Psi₂ w₁ w₂)
    (θ₁ : adjLData.Hom3 u₁ u₂) (θ₂ : adjLData.Hom3 w₁ w₂) :
    Strict3Agree Psi₁ Psi₂ (adjLData.hcomp2 u₁ w₁) (adjLData.hcomp2 u₂ w₂) := by
  intro θ
  have hθ : θ = adjLData.hcomp3 θ₁ θ₂ := by cases θ; rfl
  rw [hθ]
  have s1 := Psi₁.map3_hcomp θ₁ θ₂
  have s2 := Psi₂.map3_hcomp θ₁ θ₂
  have e1 := hu θ₁
  have e2 := hw θ₂
  cases Psi₁; cases Psi₂; dsimp at h₁ h₂; cases h₁; cases h₂
  dsimp at s1 s2 e1 e2 ⊢
  rw [eq_of_heq e1, eq_of_heq e2] at s1
  exact HEq.trans s1 s2.symm

private lemma adjCast2_val {x y : AdjObj} {m₁ m₂ n₁ n₂ : Nat}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (α : AdjHom2 x y m₁ n₁) (i : Fin (ordSize x y m₂)) :
    ((adjCast2 hm hn α).toFun i).1 = (α.toFun ⟨i.1, by cases hm; exact i.2⟩).1 := by
  cases hm; cases hn; rfl

private lemma adj3_agree_cast {K : Strict3CatData}
    {Psi₁ Psi₂ : Strict3Functor adjLData K}
    {x y : AdjObj} {m₁ m₂ n₁ n₂ : Nat}
    (hm : m₁ = m₂) (hn : n₁ = n₂) {α β : AdjHom2 x y m₁ n₁}
    (h : Strict3Agree Psi₁ Psi₂ α β) :
    Strict3Agree Psi₁ Psi₂ (adjCast2 hm hn α) (adjCast2 hm hn β) := by
  intro θ'
  cases hm; cases hn; exact h θ'

private lemma adj3_agree_eq {K : Strict3CatData}
    {Psi₁ Psi₂ : Strict3Functor adjLData K}
    {x y : AdjObj} {m n : Nat} {α₁ α₂ β₁ β₂ : AdjHom2 x y m n}
    (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (h : Strict3Agree Psi₁ Psi₂ α₂ β₂) :
    Strict3Agree Psi₁ Psi₂ α₁ β₁ := by
  intro θ
  cases hα; cases hβ; exact h θ

private lemma adj3_agree_e0 {K : Strict3CatData} (hK : IsStrict3Cat K)
    (Phi : Strict2Functor adjLData K) (Psi₁ Psi₂ : Strict3Functor adjLData K)
    (h₁ : Psi₁.toStrict2Functor = Phi) (h₂ : Psi₂.toStrict2Functor = Phi) :
    Strict3Agree Psi₁ Psi₂ (adjLData.vcomp2 adjFEta adjEpsF)
      (adjLData.id2 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF))) := by
  cases Psi₁ with | mk f₁ m3₁ i3₁ mm3₁ mv3₁ mh3₁ =>
  cases Psi₂ with | mk f₂ m3₂ i3₂ mm3₂ mv3₂ mh3₂ =>
  dsimp at h₁ h₂; cases h₁; cases h₂
  intro θ
  have hru : adjLData.vcomp2 adjEpsF adjFEta = adjLData.id2 adjF := by
    apply adj2_ext; intro i; fin_cases i; decide
  have khru : K.vcomp2 (Phi.map2 adjEpsF) (Phi.map2 adjFEta) = K.id2 (Phi.map1 adjF) := by
    have hcmp := Phi.map2_vcomp adjEpsF adjFEta
    have h1 : Phi.map2 (adjLData.vcomp2 adjEpsF adjFEta) = Phi.map2 (adjLData.id2 adjF) := by
      rw [hru]
    exact hcmp.symm.trans (h1.trans (Phi.map2_id adjF))
  have ht1_lhs : adjLData.vcomp2 (adjLData.vcomp2 adjFEta adjEpsF) adjFEta = adjFEta := by
    apply adj2_ext; intro i; fin_cases i; decide
  have ht1_rhs : adjLData.vcomp2 (adjLData.id2 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)))
      adjFEta = adjFEta := by
    apply adj2_ext; intro i; fin_cases i; decide
  have ht2_lhs : adjLData.vcomp2 adjEpsF (adjLData.vcomp2 adjFEta adjEpsF) = adjEpsF := by
    apply adj2_ext; intro i; fin_cases i <;> decide
  have ht2_rhs : adjLData.vcomp2 adjEpsF
      (adjLData.id2 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF))) = adjEpsF := by
    apply adj2_ext; intro i; fin_cases i <;> decide
  have heq_m3 : ∀ (m3 : ∀ {A B : adjLData.Obj} {f g : adjLData.Hom1 A B} {α β : adjLData.Hom2 f g},
      adjLData.Hom3 α β → K.Hom3 (Phi.map2 α) (Phi.map2 β))
      {x y : AdjObj} {f g : Nat} {α₁ α₂ β₁ β₂ : AdjHom2 x y f g}
      (hα : α₁ = α₂) (hβ : β₁ = β₂)
      (a : adjLData.Hom3 α₁ β₁) (b : adjLData.Hom3 α₂ β₂),
      HEq (m3 a) (m3 b) := by
    intro m3 x y f g α₁ α₂ β₁ β₂ hα hβ a b
    cases hα; cases hβ; cases a; cases b; exact HEq.rfl
  let e₁ : K.Hom3 (K.vcomp2 (Phi.map2 adjFEta) (Phi.map2 adjEpsF))
      (K.id2 (Phi.map1 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)))) :=
    kCast3 (Phi.map2_vcomp adjFEta adjEpsF) (Phi.map2_id _) (m3₁ θ)
  let e₂ : K.Hom3 (K.vcomp2 (Phi.map2 adjFEta) (Phi.map2 adjEpsF))
      (K.id2 (Phi.map1 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)))) :=
    kCast3 (Phi.map2_vcomp adjFEta adjEpsF) (Phi.map2_id _) (m3₂ θ)
  have he₁ : HEq e₁ (m3₁ θ) := kCast3_heq _ _ _
  have he₂ : HEq e₂ (m3₂ θ) := kCast3_heq _ _ _
  have kht1₁ : HEq (K.vcomp3 e₁ (K.id3 (Phi.map2 adjFEta))) (K.id3 (Phi.map2 adjFEta)) := by
    have hvc := k_vcomp3_congr (Phi.map2_vcomp adjFEta adjEpsF).symm (Phi.map2_id _).symm
      rfl rfl e₁ (m3₁ θ) (K.id3 (Phi.map2 adjFEta)) (m3₁ (adjLData.id3 adjFEta))
      he₁ (heq_of_eq (i3₁ adjFEta).symm)
    have hm := (mv3₁ θ (adjLData.id3 adjFEta)).symm
    have htr : HEq (m3₁ (adjLData.vcomp3 θ (adjLData.id3 adjFEta)))
        (m3₁ (adjLData.id3 adjFEta)) :=
      heq_m3 m3₁ ht1_lhs ht1_rhs _ _
    exact HEq.trans hvc (HEq.trans hm (HEq.trans htr (heq_of_eq (i3₁ adjFEta))))
  have kht2₂ : HEq (K.vcomp3 (K.id3 (Phi.map2 adjEpsF)) e₂) (K.id3 (Phi.map2 adjEpsF)) := by
    have hvc := k_vcomp3_congr rfl rfl (Phi.map2_vcomp adjFEta adjEpsF).symm (Phi.map2_id _).symm
      (K.id3 (Phi.map2 adjEpsF)) (m3₂ (adjLData.id3 adjEpsF)) e₂ (m3₂ θ)
      (heq_of_eq (i3₂ adjEpsF).symm) he₂
    have hm := (mv3₂ (adjLData.id3 adjEpsF) θ).symm
    have htr : HEq (m3₂ (adjLData.vcomp3 (adjLData.id3 adjEpsF) θ))
        (m3₂ (adjLData.id3 adjEpsF)) :=
      heq_m3 m3₂ ht2_lhs ht2_rhs _ _
    exact HEq.trans hvc (HEq.trans hm (HEq.trans htr (heq_of_eq (i3₂ adjEpsF))))
  have hee := retract_adjoint_3cell_unique hK khru e₁ e₂ kht1₁ kht2₂
  exact HEq.trans he₁.symm (HEq.trans (heq_of_eq hee) he₂)

private lemma adj3_agree_step {K : Strict3CatData} (hK : IsStrict3Cat K)
    {Phi : Strict2Functor adjLData K} {Psi₁ Psi₂ : Strict3Functor adjLData K}
    (h₁ : Psi₁.toStrict2Functor = Phi) (h₂ : Psi₂.toStrict2Functor = Phi) :
    Strict3Agree Psi₁ Psi₂ adjStep0 adjStep1 := by
  rcases adjStep_eq_comp with ⟨hs0, hs1⟩
  have hmid_eq : Strict3Agree Psi₁ Psi₂
      (adjHcomp2 (adjLData.id2 adjG) (adjLData.vcomp2 adjFEta adjEpsF))
      (adjHcomp2 (adjLData.id2 adjG) (adjLData.id2 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)))) :=
    adj3_agree_hcomp h₁ h₂ (adj3_agree_id h₁ h₂ (adjLData.id2 adjG))
      (adj3_agree_e0 hK Phi Psi₁ Psi₂ h₁ h₂) (adjLData.id3 (adjLData.id2 adjG))
      ⟨fun i => by fin_cases i <;> decide⟩
  have hs : Strict3Agree Psi₁ Psi₂
      (adjLData.vcomp2 (adjHcomp2 (adjLData.id2 adjG) (adjLData.vcomp2 adjFEta adjEpsF))
        (adjLData.hcomp2 adjEta (adjLData.id2 (adjLData.comp1 adjG adjF))))
      (adjLData.vcomp2 (adjHcomp2 (adjLData.id2 adjG) (adjLData.id2 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF))))
        (adjLData.hcomp2 adjEta (adjLData.id2 (adjLData.comp1 adjG adjF)))) :=
    adj3_agree_vcomp h₁ h₂ hmid_eq
      (adj3_agree_id h₁ h₂ (adjLData.hcomp2 adjEta (adjLData.id2 (adjLData.comp1 adjG adjF))))
      ⟨fun i => by fin_cases i <;> decide⟩
      (adjLData.id3 (adjLData.hcomp2 adjEta (adjLData.id2 (adjLData.comp1 adjG adjF))))
  exact adj3_agree_eq hs0 hs1 hs

private lemma adj_left_split {x y : AdjObj} {m n : Nat} (α α' : AdjHom2 x y m n)
    (p : Fin (ordSize x y m)) (v : Nat) (hv : v = (α.toFun p).1)
    (hp : ∀ i : Fin (ordSize x y m), (α'.toFun i).1 = if i = p then v + 1 else (α.toFun i).1)
    (mL : Nat) (hmL_iff : ∀ i : Fin (ordSize x y m), (α.toFun i).1 < v ↔ i.1 < mL)
    (hmL_le_p : mL ≤ p.1) (c : Nat) (hc_eq : mL + c = p.1) :
    ∃ (lm1 lm2 ln : Nat) (lp : AdjHom2 .zero y lm1 lm2)
      (lm : AdjHom2 .zero y (lm2 + 1) ln),
      ordSize .zero y lm1 = mL + c ∧
      ordSize .zero y lm2 = v + 1 ∧
      ordSize .zero y ln = v + 1 ∧
      (∀ i : Fin (ordSize .zero y lm1),
        (lp.toFun i).1 = if h : i.1 < mL then (α.toFun ⟨i.1, by omega⟩).1 else v) ∧
      (∀ i : Fin (ordSize .zero y (lm2 + 1)),
        (lm.toFun i).1 = if i.1 < v then i.1 else v) := by
  by_cases hbot : y = .one ∧ v = 0
  · rcases hbot with ⟨hy, hv0⟩
    subst hy; subst hv0
    have hmL0 : mL = 0 := by
      by_contra hpos
      have h0 : 0 < mL := by omega
      have := (hmL_iff ⟨0, by cases x <;> dsimp [ordSize] <;> omega⟩).2 h0
      omega
    have hp0 : p.1 ≠ 0 := by
      intro h0
      have hposm : 0 < ordSize x .one m := by cases x <;> dsimp [ordSize] <;> omega
      have h0' : (⟨0, hposm⟩ : Fin (ordSize x .one m)) = p := Fin.ext h0.symm
      have hbot_a : (α'.toFun ⟨0, hposm⟩).1 = 0 := by convert α'.presBot rfl
      have hbot_v := hp ⟨0, hposm⟩
      rw [if_pos h0'] at hbot_v
      omega
    have hc_pos : 0 < c := by omega
    refine ⟨c - 1, 0, 0, adjConst01 (c - 1), adjEpsF, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [ordSize]; omega
    · rfl
    · rfl
    · intro i
      have hi : ¬ i.1 < mL := by omega
      rw [dif_neg hi]; rfl
    · intro i
      have hi : ¬ i.1 < 0 := by omega
      rw [if_neg hi]
      fin_cases i <;> decide
  · have hnotbot : y = .zero ∨ 0 < v := by
      cases y
      · left; rfl
      · right
        by_contra hle0
        apply hbot
        exact ⟨rfl, by omega⟩
    let v' := if y = .one then v - 1 else v
    have hv' : ordSize .zero y v' = v := by
      cases y <;> dsimp [v', ordSize] <;>
        (cases hnotbot with | inl h => simp_all | inr h => omega)
    let mL' := if y = .one then mL - 1 else mL
    have hmL' : ordSize .zero y mL' = mL := by
      cases y with
      | zero => dsimp [mL', ordSize]
      | one =>
        have hvpos : 0 < v := by cases hnotbot with | inl h => exact nomatch h | inr h => exact h
        have hposm : 0 < ordSize x .one m := by cases x <;> dsimp [ordSize] <;> omega
        have hbot_a : (α.toFun ⟨0, hposm⟩).1 = 0 := by convert α.presBot rfl
        have hmLpos : 0 < mL := (hmL_iff ⟨0, hposm⟩).1 (by rw [hbot_a]; exact hvpos)
        dsimp [mL', ordSize]; omega
    let L : AdjHom2 .zero y mL' v' :=
      { toFun := fun i => ⟨(α.toFun ⟨i.1, by have := Nat.lt_of_lt_of_eq i.2 hmL'; omega⟩).1, by
          have hlt_mL : i.1 < mL := Nat.lt_of_lt_of_eq i.2 hmL'
          have hlt_v := (hmL_iff ⟨i.1, by omega⟩).2 hlt_mL
          rw [hv']; exact hlt_v⟩
        mono := fun a b hab => α.mono _ _ hab
        presBot := fun hy => by
          dsimp only
          convert α.presBot hy
        presTop := fun h => nomatch h }
    refine ⟨mL' + c, v' + 1, v' + 1,
      adjHcomp2 L (adjConst00 c),
      adjHcomp2 (adjLData.id2 v') adjMu, ?_, ?_, ?_, ?_, ?_⟩
    · cases y <;> dsimp [ordSize] at hmL' ⊢ <;> omega
    · cases y <;> dsimp [ordSize] at hv' ⊢ <;> omega
    · cases y <;> dsimp [ordSize] at hv' ⊢ <;> omega
    · intro i
      dsimp only [adjHcomp2]
      split
      · case isTrue h =>
        rw [dif_pos (Nat.lt_of_lt_of_eq h hmL')]
      · case isFalse h =>
        have hnot : ¬ i.1 < mL := fun hlt => h (Nat.lt_of_lt_of_eq hlt hmL'.symm)
        rw [dif_neg hnot]
        dsimp [adjConst00]
        exact hv'
    · intro i
      dsimp only [adjHcomp2]
      split
      · case isTrue h =>
        rw [if_pos (Nat.lt_of_lt_of_eq h hv')]; rfl
      · case isFalse h =>
        have hnot : ¬ i.1 < v := fun hlt => h (Nat.lt_of_lt_of_eq hlt hv'.symm)
        rw [if_neg hnot]
        have hmu_z : ∀ k : Fin (ordSize .zero .zero 2), (adjMu.toFun k).1 = 0 := fun k => by
          dsimp [ordSize] at k; fin_cases k <;> rfl
        dsimp only
        rw [hmu_z, Nat.add_zero]
        exact hv'

private lemma adj_right_tail_arith (a b v : Nat) (ha : a = b) (hv : ¬ a < v + 2) :
    1 + (a - (v + 2)) = b - (v + 1) := by omega

private lemma adj_right_split {x y : AdjObj} {m n : Nat} (α α' : AdjHom2 x y m n)
    (p : Fin (ordSize x y m)) (v : Nat) (hv : v = (α.toFun p).1) (hvn : v + 1 < ordSize x y n)
    (hp : ∀ i : Fin (ordSize x y m), (α'.toFun i).1 = if i = p then v + 1 else (α.toFun i).1)
    (mL c mM r mR : Nat)
    (hmM_iff : ∀ i : Fin (ordSize x y m), (α.toFun i).1 < v + 2 ↔ i.1 < mM)
    (hc_eq : mL + c = p.1) (hr_eq : p.1 + 1 + r = mM) (hmR_eq : mM + mR = ordSize x y m) :
    ∃ (rm1 rm2 rn : Nat) (rp : AdjHom2 x .zero rm1 rm2)
      (rm : AdjHom2 x .zero (rm2 + 1) rn),
      ordSize x .zero rm1 = r + mR ∧
      ordSize x .zero rm2 = ordSize x y n - (v + 1) ∧
      ordSize x .zero rn = ordSize x y n - (v + 1) ∧
      (∀ (i : Fin (ordSize x .zero rm1)) (hi : mL + c + 1 + i.1 < ordSize x y m),
        (rp.toFun i).1 = if i.1 < r then 0 else (α.toFun ⟨mL + c + 1 + i.1, hi⟩).1 - (v + 1)) ∧
      (∀ i : Fin (ordSize x .zero (rm2 + 1)),
        (rm.toFun i).1 = if i.1 < 2 then 0 else i.1 - 1) := by
  by_cases htop : x = .one ∧ v + 2 = ordSize x y n
  · rcases htop with ⟨hx, hvn2⟩
    subst hx
    have htopm : 0 < ordSize .one y m := by cases y <;> dsimp [ordSize] <;> omega
    have hmR0 : mR = 0 := by
      have hlast_lt : (α.toFun ⟨ordSize .one y m - 1, Nat.sub_lt htopm Nat.one_pos⟩).1 < v + 2 := by
        have hlt := (α.toFun ⟨ordSize .one y m - 1, Nat.sub_lt htopm Nat.one_pos⟩).2
        omega
      have hlt_mM := (hmM_iff ⟨ordSize .one y m - 1, Nat.sub_lt htopm Nat.one_pos⟩).1 hlast_lt
      dsimp only at hlt_mM
      omega
    have hr_pos : 0 < r := by
      have hp_ne : p.1 ≠ ordSize .one y m - 1 := by
        intro hlast
        have hlast' : (⟨ordSize .one y m - 1, Nat.sub_lt htopm Nat.one_pos⟩ : Fin (ordSize .one y m)) = p :=
          Fin.ext hlast.symm
        have htop_a : (α.toFun ⟨ordSize .one y m - 1, Nat.sub_lt htopm Nat.one_pos⟩).1 = ordSize .one y n - 1 := by
          convert α.presTop rfl
        have htop_v := hv
        rw [← hlast'] at htop_v
        rw [← htop_v] at htop_a
        omega
      omega
    refine ⟨r - 1, 0, 0, adjConst10 (r - 1), adjGEps, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [ordSize]; omega
    · cases y <;> (have h' := hvn2; dsimp [ordSize] at h' ⊢; omega)
    · cases y <;> (have h' := hvn2; dsimp [ordSize] at h' ⊢; omega)
    · intro i _
      have hi_lt := i.2
      have hi : i.1 < r := by dsimp [ordSize] at hi_lt; omega
      rw [if_pos hi]; rfl
    · intro i
      have hi_lt := i.2
      have hi : i.1 < 2 := by dsimp [ordSize] at hi_lt; omega
      rw [if_pos hi]
      fin_cases i <;> decide
  · have hnottop : x = .zero ∨ v + 2 < ordSize x y n := by
      cases x
      · left; rfl
      · right
        have hne : v + 2 ≠ ordSize .one y n := fun heq => htop ⟨rfl, heq⟩
        omega
    let u' := if x = .one then ordSize x y n - (v + 2) - 1 else ordSize x y n - (v + 2)
    have hu' : ordSize x .zero u' = ordSize x y n - (v + 2) := by
      cases x with
      | zero => dsimp [u', ordSize]
      | one =>
        have hvlt : v + 2 < ordSize .one y n := by
          cases hnottop with | inl h => exact nomatch h | inr h => exact h
        cases y <;> dsimp [u', ordSize] at hvlt ⊢ <;> omega
    let mR' := if x = .one then mR - 1 else mR
    have hmR' : ordSize x .zero mR' = mR := by
      cases x with
      | zero => dsimp [mR', ordSize]
      | one =>
        have hvlt : v + 2 < ordSize .one y n := by
          cases hnottop with | inl h => exact nomatch h | inr h => exact h
        have htopm : 0 < ordSize .one y m := by cases y <;> dsimp [ordSize] <;> omega
        have htop_a : (α.toFun ⟨ordSize .one y m - 1, by omega⟩).1 = ordSize .one y n - 1 := by
          convert α.presTop rfl
        have hmRpos : 0 < mR := by
          have hnot : ¬ (α.toFun ⟨ordSize .one y m - 1, by omega⟩).1 < v + 2 := by
            rw [htop_a]; omega
          have hnot_mM := mt (hmM_iff ⟨ordSize .one y m - 1, by omega⟩).2 hnot
          dsimp only at hnot_mM
          omega
        dsimp [mR', ordSize]; omega
    let R : AdjHom2 x .zero mR' u' :=
      { toFun := fun i => ⟨(α.toFun ⟨mM + i.1, by
          have := Nat.lt_of_lt_of_eq i.2 hmR'; omega⟩).1 - (v + 2), by
          have hi_mr : i.1 < mR := Nat.lt_of_lt_of_eq i.2 hmR'
          have hilt : mM + i.1 < ordSize x y m := by omega
          have hnot : ¬ (α.toFun ⟨mM + i.1, hilt⟩).1 < v + 2 := by
            intro hlt
            have := (hmM_iff ⟨mM + i.1, hilt⟩).1 hlt
            dsimp only at this
            omega
          have hge : v + 2 ≤ (α.toFun ⟨mM + i.1, hilt⟩).1 := Nat.le_of_not_lt hnot
          have hlt := (α.toFun ⟨mM + i.1, hilt⟩).2
          rw [hu']; omega⟩
        mono := fun a b hab => Nat.sub_le_sub_right (α.mono _ _ (by dsimp only; omega)) _
        presBot := fun h => nomatch h
        presTop := fun hx => by
          dsimp only
          subst hx
          have hpostop : 0 < ordSize .one .zero mR' := by dsimp [ordSize]; omega
          have htopm : 0 < ordSize .one y m := by cases y <;> dsimp [ordSize] <;> omega
          have htopIdx : (⟨mM + (ordSize .one .zero mR' - 1), by
              cases y <;> (have h1 := hmR'; have h2 := hmR_eq; dsimp [ordSize] at h1 h2 ⊢; omega)⟩ : Fin (ordSize .one y m)) =
              ⟨ordSize .one y m - 1, Nat.sub_lt htopm Nat.one_pos⟩ := by
            apply Fin.ext; cases y <;> (have h1 := hmR'; have h2 := hmR_eq; dsimp [ordSize] at h1 h2 ⊢; omega)
          have htop_a : (α.toFun ⟨ordSize .one y m - 1, Nat.sub_lt htopm Nat.one_pos⟩).1 = ordSize .one y n - 1 := by
            convert α.presTop rfl
          have heq_idx : (α.toFun ⟨mM + (ordSize .one .zero mR' - 1), by
              cases y <;> (have h1 := hmR'; have h2 := hmR_eq; dsimp [ordSize] at h1 h2 ⊢; omega)⟩).1 =
              (α.toFun ⟨ordSize .one y m - 1, Nat.sub_lt htopm Nat.one_pos⟩).1 :=
            congrArg (fun k => (α.toFun k).1) htopIdx
          rw [heq_idx, htop_a, hu']
          omega }
    have hrm1_eq : adjComp1 x .zero .zero r mR' = r + mR' := by cases x <;> dsimp [adjComp1] <;> omega
    have hu1_eq : adjComp1 x .zero .zero 1 u' = 1 + u' := by cases x <;> dsimp [adjComp1] <;> omega
    have hrm2_eq : adjComp1 x .zero .zero 2 u' = (1 + u') + 1 := by cases x <;> dsimp [adjComp1] <;> omega
    refine ⟨r + mR', 1 + u', 1 + u',
      adjCast2 hrm1_eq hu1_eq (adjHcomp2 (adjConst00 r) R),
      adjCast2 hrm2_eq hu1_eq (adjHcomp2 adjMu (adjLData.id2 (A := x) (B := .zero) u')), ?_, ?_, ?_, ?_, ?_⟩
    · cases x <;> dsimp [ordSize] at hmR' ⊢ <;> omega
    · cases x <;> cases y <;> dsimp [ordSize] at hvn hu' ⊢ <;> omega
    · cases x <;> cases y <;> dsimp [ordSize] at hvn hu' ⊢ <;> omega
    · intro i hi_m
      rw [adjCast2_val hrm1_eq hu1_eq (adjHcomp2 (adjConst00 r) R) i]
      dsimp only [adjHcomp2]
      split
      · case isTrue h =>
        rw [if_pos (by dsimp [adjConst00, ordSize] at h ⊢; omega)]
        rfl
      · case isFalse h =>
        rw [if_neg (by dsimp [adjConst00, ordSize] at h ⊢; omega)]
        dsimp [adjConst00, R, ordSize] at h ⊢
        have hi_mr : i.1 - r < mR := by
          have := i.2
          cases x <;> dsimp [ordSize] at this hmR' h ⊢ <;> omega
        have hilt : mM + (i.1 - r) < ordSize x y m := by omega
        have hnot : ¬ (α.toFun ⟨mM + (i.1 - r), hilt⟩).1 < v + 2 := by
          intro hlt
          have := (hmM_iff ⟨mM + (i.1 - r), hilt⟩).1 hlt
          dsimp only at this
          omega
        have hidx : mL + c + 1 + i.1 = mM + (i.1 - r) := by omega
        have hα_eq : (α.toFun ⟨mM + (i.1 - r), hilt⟩).1 =
            (α.toFun ⟨mL + c + 1 + i.1, hi_m⟩).1 :=
          congrArg (fun k => (α.toFun k).1) (Fin.ext hidx.symm)
        exact adj_right_tail_arith _ _ v hα_eq hnot
    · intro i
      rw [adjCast2_val hrm2_eq hu1_eq (adjHcomp2 adjMu (adjLData.id2 (A := x) (B := .zero) u')) i]
      dsimp only [adjHcomp2]
      split
      · case isTrue h =>
        rw [if_pos (by dsimp [adjMu, adjConst00, ordSize] at h ⊢; omega)]
        rfl
      · case isFalse h =>
        rw [if_neg (by dsimp [adjMu, adjConst00, ordSize] at h ⊢; omega)]
        dsimp [adjMu, adjConst00, adjLData, ordSize] at h ⊢; omega

private lemma adj_inc_val_piece {x y : AdjObj} {m n v mL c r mR mM : Nat}
    (α : AdjHom2 x y m n) (p : Fin (ordSize x y m))
    (hc_eq : mL + c = p.1) (hr_eq : p.1 + 1 + r = mM) (hmR_eq : mM + mR = ordSize x y m)
    {lm1 lm2 rm1 rm2 : Nat}
    (lp : AdjHom2 .zero y lm1 lm2) (rp : AdjHom2 x .zero rm1 rm2)
    (hlm1 : ordSize .zero y lm1 = mL + c) (hlm2 : ordSize .zero y lm2 = v + 1)
    (hrm1 : ordSize x .zero rm1 = r + mR)
    (hm_eq : adjComp1 x .zero y (adjComp1 .zero .zero y lm1 1) rm1 = m)
    (hlp_spec : ∀ i : Fin (ordSize .zero y lm1),
      (lp.toFun i).1 = if h : i.1 < mL then (α.toFun ⟨i.1, by omega⟩).1 else v)
    (hrp_spec : ∀ (i : Fin (ordSize x .zero rm1)) (hi : mL + c + 1 + i.1 < ordSize x y m),
      (rp.toFun i).1 = if i.1 < r then 0 else (α.toFun ⟨mL + c + 1 + i.1, hi⟩).1 - (v + 1))
    (step : AdjHom2 .zero .zero 1 2) (s0 : Nat)
    (hs : ∀ k : Fin (ordSize .zero .zero 1), (step.toFun k).1 = s0)
    (i : Fin (ordSize x y (adjComp1 x .zero y (adjComp1 .zero .zero y lm1 1) rm1))) :
    ((adjHcomp2 (adjHcomp2 lp step) rp).toFun i).1 =
      if h1 : i.1 < mL + c then
        if h2 : i.1 < mL then (α.toFun ⟨i.1, by omega⟩).1 else v
      else if h_eq : i.1 = mL + c then (v + 1) + s0
      else
        let t := i.1 - (mL + c + 1)
        if h3 : t < r then (v + 3)
        else (v + 3) + ((α.toFun ⟨mL + c + 1 + t, by
          have := Nat.lt_of_lt_of_eq i.2 (congrArg (ordSize x y) hm_eq)
          omega⟩).1 - (v + 1)) := by
  have hi_m : i.1 < ordSize x y m := Nat.lt_of_lt_of_eq i.2 (congrArg (ordSize x y) hm_eq)
  dsimp only [adjHcomp2]
  split
  · case isTrue h =>
    dsimp only
    split
    · case isTrue h' =>
      have h'' : i.1 < mL + c := by omega
      rw [dif_pos h'']
      have hlp := hlp_spec ⟨i.1, h'⟩
      by_cases h2 : i.1 < mL
      · rw [dif_pos h2]; rw [dif_pos h2] at hlp; exact hlp
      · rw [dif_neg h2]; rw [dif_neg h2] at hlp; exact hlp
    · case isFalse h' =>
      have h1' : ¬ i.1 < mL + c := by omega
      have heq : i.1 = mL + c := by
        cases y <;> dsimp [adjComp1, ordSize] at h h' hlm1 <;> omega
      rw [dif_neg h1', dif_pos heq]
      dsimp only
      have hk : (⟨i.1 - ordSize .zero y lm1, by
            cases y <;> dsimp [adjComp1, ordSize] at h hlm1 ⊢ <;> omega⟩ :
            Fin (ordSize .zero .zero 1)) = ⟨0, by dsimp [ordSize]; omega⟩ :=
        Fin.ext (by cases y <;> dsimp [adjComp1, ordSize] at h hlm1 ⊢ <;> omega)
      rw [hlm2, hs _]
  · case isFalse h =>
    have h1' : ¬ i.1 < mL + c := by
      cases x <;> cases y <;> dsimp [adjComp1, ordSize] at h hlm1 <;> omega
    have hne : i.1 ≠ mL + c := by
      cases x <;> cases y <;> dsimp [adjComp1, ordSize] at h hlm1 <;> omega
    rw [dif_neg h1', dif_neg hne]
    dsimp only
    have hidx_eq : i.1 - ordSize .zero y (adjComp1 .zero .zero y lm1 1) =
        i.1 - (mL + c + 1) := by
      cases y <;> dsimp [adjComp1, ordSize] at h hlm1 ⊢ <;> omega
    have hbase_eq : ordSize .zero y (adjComp1 .zero .zero y lm2 2) = v + 3 := by
      cases y <;> dsimp [adjComp1, ordSize] at hlm2 ⊢ <;> omega
    have hi_rm1 : i.1 - (mL + c + 1) < ordSize x .zero rm1 := by
      have := i.2
      cases x <;> cases y <;> dsimp [adjComp1, ordSize] at this h hlm1 hrm1 ⊢ <;> omega
    have hi_m2 : mL + c + 1 + (i.1 - (mL + c + 1)) < ordSize x y m := by
      cases y <;> dsimp [adjComp1, ordSize] at h hlm1 hc_eq hr_eq hmR_eq ⊢ <;> omega
    have hk : (⟨i.1 - ordSize .zero y (adjComp1 .zero .zero y lm1 1), by
          have := i.2
          cases x <;> cases y <;> dsimp [adjComp1, ordSize] at this h hlm1 hrm1 ⊢ <;> omega⟩ :
          Fin (ordSize x .zero rm1)) = ⟨i.1 - (mL + c + 1), hi_rm1⟩ := Fin.ext hidx_eq
    have hrp_val : (rp.toFun ⟨i.1 - ordSize .zero y (adjComp1 .zero .zero y lm1 1), by
          have := i.2
          cases x <;> cases y <;> dsimp [adjComp1, ordSize] at this h hlm1 hrm1 ⊢ <;> omega⟩).1 =
        if i.1 - (mL + c + 1) < r then 0
        else (α.toFun ⟨mL + c + 1 + (i.1 - (mL + c + 1)), hi_m2⟩).1 - (v + 1) := by
      rw [congrArg (fun k => (rp.toFun k).1) hk, hrp_spec ⟨i.1 - (mL + c + 1), hi_rm1⟩ hi_m2]
    have hsum := congrArg₂ (· + ·) hbase_eq hrp_val
    by_cases h3 : i.1 - (mL + c + 1) < r
    · rw [dif_pos h3]; rw [if_pos h3] at hsum; exact hsum.trans (by omega)
    · rw [dif_neg h3]; rw [if_neg h3] at hsum; exact hsum

private lemma adj_inc_val_merge {x y : AdjObj} {v lm2 ln rm2 rn : Nat}
    (lm : AdjHom2 .zero y (lm2 + 1) ln) (rm : AdjHom2 x .zero (rm2 + 1) rn)
    (hlm2 : ordSize .zero y lm2 = v + 1) (hln : ordSize .zero y ln = v + 1)
    (hmid_eq : adjComp1 x .zero y (lm2 + 1) (rm2 + 1) =
      adjComp1 x .zero y (adjComp1 .zero .zero y lm2 2) rm2)
    (hlm_spec : ∀ i : Fin (ordSize .zero y (lm2 + 1)),
      (lm.toFun i).1 = if i.1 < v then i.1 else v)
    (hrm_spec : ∀ i : Fin (ordSize x .zero (rm2 + 1)),
      (rm.toFun i).1 = if i.1 < 2 then 0 else i.1 - 1)
    (j : Fin (ordSize x y (adjComp1 x .zero y (adjComp1 .zero .zero y lm2 2) rm2))) :
    ((adjCast2 hmid_eq rfl (adjHcomp2 lm rm)).toFun j).1 =
      if j.1 < v then j.1
      else if j.1 ≤ v + 1 then v
      else if j.1 ≤ v + 3 then v + 1
      else j.1 - 2 := by
  have hq : ((adjCast2 hmid_eq rfl (adjHcomp2 lm rm)).toFun j).1 = ((adjHcomp2 lm rm).toFun
      ⟨j.1, Nat.lt_of_lt_of_eq j.2 (congrArg (ordSize x y) hmid_eq.symm)⟩).1 :=
    adjCast2_val hmid_eq rfl (adjHcomp2 lm rm) j
  rw [hq]
  dsimp only [adjHcomp2]
  split
  · case isTrue h =>
    have hlm := hlm_spec ⟨j.1, h⟩
    have hle : j.1 ≤ v + 1 := by cases y <;> dsimp [ordSize] at h hlm2 ⊢ <;> omega
    rw [hlm]
    by_cases hj : j.1 < v
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, if_pos hle]
  · case isFalse h =>
    have hvnot : ¬ j.1 < v := by cases y <;> dsimp [ordSize] at h hlm2 <;> omega
    have hle1 : ¬ j.1 ≤ v + 1 := by cases y <;> dsimp [ordSize] at h hlm2 <;> omega
    rw [if_neg hvnot, if_neg hle1]
    have hbase : ordSize .zero y ln = v + 1 := hln
    have hsub : j.1 - ordSize .zero y (lm2 + 1) = j.1 - (v + 2) := by
      cases y <;> dsimp [ordSize] at hlm2 ⊢ <;> omega
    have hrm_bound : j.1 - (v + 2) < ordSize x .zero (rm2 + 1) := by
      have := j.2; cases x <;> cases y <;> dsimp [adjComp1, ordSize] at this hlm2 ⊢ <;> omega
    have hk : (⟨j.1 - ordSize .zero y (lm2 + 1), by
          have := j.2; cases x <;> cases y <;> dsimp [adjComp1, ordSize] at this hlm2 ⊢ <;> omega⟩ :
          Fin (ordSize x .zero (rm2 + 1))) = ⟨j.1 - (v + 2), hrm_bound⟩ := Fin.ext hsub
    have hrm_val : (rm.toFun ⟨j.1 - ordSize .zero y (lm2 + 1), by
          have := j.2; cases x <;> cases y <;> dsimp [adjComp1, ordSize] at this hlm2 ⊢ <;> omega⟩).1 =
        if j.1 - (v + 2) < 2 then 0 else j.1 - (v + 2) - 1 := by
      rw [congrArg (fun k => (rm.toFun k).1) hk, hrm_spec ⟨j.1 - (v + 2), hrm_bound⟩]
    have hsum := congrArg₂ (· + ·) hbase hrm_val
    by_cases hj3 : j.1 ≤ v + 3
    · rw [if_pos hj3]; rw [if_pos (by omega : j.1 - (v + 2) < 2)] at hsum
      exact hsum.trans (by omega)
    · rw [if_neg hj3]; rw [if_neg (by omega : ¬ (j.1 - (v + 2) < 2))] at hsum
      exact hsum.trans (by omega)

private lemma adj_inc_C_eq {x y : AdjObj} {m n v mL c r mR mM : Nat}
    (α tgt : AdjHom2 x y m n) (p : Fin (ordSize x y m))
    (hv : v = (α.toFun p).1)
    (hc1 : ∀ i : Fin (ordSize x y m), i.1 ≤ p.1 → (α.toFun i).1 ≤ v)
    (hc2 : ∀ i : Fin (ordSize x y m), p.1 < i.1 → v + 1 ≤ (α.toFun i).1)
    (hmL_iff : ∀ i : Fin (ordSize x y m), (α.toFun i).1 < v ↔ i.1 < mL)
    (hmM_iff : ∀ i : Fin (ordSize x y m), (α.toFun i).1 < v + 2 ↔ i.1 < mM)
    (hc_eq : mL + c = p.1) (hr_eq : p.1 + 1 + r = mM) (hmR_eq : mM + mR = ordSize x y m)
    {lm1 lm2 ln rm1 rm2 rn : Nat}
    (lp : AdjHom2 .zero y lm1 lm2) (lm : AdjHom2 .zero y (lm2 + 1) ln)
    (rp : AdjHom2 x .zero rm1 rm2) (rm : AdjHom2 x .zero (rm2 + 1) rn)
    (hlm1 : ordSize .zero y lm1 = mL + c) (hlm2 : ordSize .zero y lm2 = v + 1)
    (hln : ordSize .zero y ln = v + 1) (hrm1 : ordSize x .zero rm1 = r + mR)
    (hm_eq : adjComp1 x .zero y (adjComp1 .zero .zero y lm1 1) rm1 = m)
    (hn_eq : adjComp1 x .zero y ln rn = n)
    (hmid_eq : adjComp1 x .zero y (lm2 + 1) (rm2 + 1) =
      adjComp1 x .zero y (adjComp1 .zero .zero y lm2 2) rm2)
    (hlp_spec : ∀ i : Fin (ordSize .zero y lm1),
      (lp.toFun i).1 = if h : i.1 < mL then (α.toFun ⟨i.1, by omega⟩).1 else v)
    (hlm_spec : ∀ i : Fin (ordSize .zero y (lm2 + 1)),
      (lm.toFun i).1 = if i.1 < v then i.1 else v)
    (hrp_spec : ∀ (i : Fin (ordSize x .zero rm1)) (hi : mL + c + 1 + i.1 < ordSize x y m),
      (rp.toFun i).1 = if i.1 < r then 0 else (α.toFun ⟨mL + c + 1 + i.1, hi⟩).1 - (v + 1))
    (hrm_spec : ∀ i : Fin (ordSize x .zero (rm2 + 1)),
      (rm.toFun i).1 = if i.1 < 2 then 0 else i.1 - 1)
    (step : AdjHom2 .zero .zero 1 2) (s0 : Nat) (hs0 : s0 ≤ 1)
    (hs : ∀ k : Fin (ordSize .zero .zero 1), (step.toFun k).1 = s0)
    (htgt : ∀ i : Fin (ordSize x y m), (tgt.toFun i).1 = if i = p then v + s0 else (α.toFun i).1) :
    adjCast2 hm_eq hn_eq
      (adjLData.vcomp2 (adjCast2 hmid_eq rfl (adjHcomp2 lm rm))
        (adjHcomp2 (adjHcomp2 lp step) rp)) = tgt := by
  apply adj2_ext; intro i
  let P := adjHcomp2 (adjHcomp2 lp step) rp
  let Q := adjCast2 hmid_eq rfl (adjHcomp2 lm rm)
  have hc_v : ((adjCast2 hm_eq hn_eq (adjLData.vcomp2 Q P)).toFun i).1 =
      (Q.toFun (P.toFun ⟨i.1, Nat.lt_of_lt_of_eq i.2 (congrArg (ordSize x y) hm_eq.symm)⟩)).1 := by
    rw [adjCast2_val hm_eq hn_eq (adjLData.vcomp2 Q P) i]; rfl
  rw [hc_v, adj_inc_val_merge lm rm hlm2 hln hmid_eq hlm_spec hrm_spec]
  rw [adj_inc_val_piece α p hc_eq hr_eq hmR_eq lp rp hlm1 hlm2 hrm1 hm_eq hlp_spec hrp_spec step s0 hs]
  rw [htgt i]
  dsimp only
  by_cases h1 : i.1 < mL + c
  · have hne_p : i ≠ p := fun h => by subst h; omega
    rw [dif_pos h1, if_neg hne_p]
    by_cases h2 : i.1 < mL
    · have hltv : (α.toFun ⟨i.1, by omega⟩).1 < v := (hmL_iff _).2 h2
      rw [dif_pos h2, if_pos hltv]
    · have hge_v : ¬ (α.toFun i).1 < v := fun hlt => h2 ((hmL_iff i).1 hlt)
      have hle_v : (α.toFun i).1 ≤ v := hc1 i (by omega)
      rw [dif_neg h2, if_neg (by omega : ¬ (v < v)), if_pos (by omega : v ≤ v + 1)]
      omega
  · by_cases h_eq : i.1 = mL + c
    · have hip : i = p := Fin.ext (by omega)
      rw [dif_neg h1, dif_pos h_eq, if_pos hip]
      rw [if_neg (by omega : ¬ (v + 1 + s0 < v))]
      by_cases hs0z : s0 = 0
      · rw [if_pos (by omega : v + 1 + s0 ≤ v + 1)]; omega
      · rw [if_neg (by omega : ¬ (v + 1 + s0 ≤ v + 1)), if_pos (by omega : v + 1 + s0 ≤ v + 3)]; omega
    · have hne_p : i ≠ p := fun h => by subst h; omega
      rw [dif_neg h1, dif_neg h_eq, if_neg hne_p]
      have hgt : p.1 < i.1 := by omega
      have hval_ge : v + 1 ≤ (α.toFun i).1 := hc2 i hgt
      by_cases hr : i.1 - (mL + c + 1) < r
      · rw [dif_pos hr]
        rw [if_neg (by omega : ¬ (v + 3 < v)),
          if_neg (by omega : ¬ (v + 3 ≤ v + 1)), if_pos (by omega : v + 3 ≤ v + 3)]
        have hlt2 : (α.toFun i).1 < v + 2 := (hmM_iff i).2 (by omega)
        omega
      · rw [dif_neg hr]
        have him : ¬ i.1 < mM := by omega
        have hge2 : v + 2 ≤ (α.toFun i).1 := Nat.le_of_not_lt (mt (hmM_iff i).1 him)
        have hidx_i : (⟨mL + c + 1 + (i.1 - (mL + c + 1)), by omega⟩ : Fin (ordSize x y m)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx_i]
        rw [if_neg (by omega : ¬ (v + 3 + ((α.toFun i).1 - (v + 1)) < v)),
          if_neg (by omega : ¬ (v + 3 + ((α.toFun i).1 - (v + 1)) ≤ v + 1)),
          if_neg (by omega : ¬ (v + 3 + ((α.toFun i).1 - (v + 1)) ≤ v + 3))]
        omega

private lemma adj3_agree_inc_step {K : Strict3CatData} (hK : IsStrict3Cat K)
    {Phi : Strict2Functor adjLData K} {Psi₁ Psi₂ : Strict3Functor adjLData K}
    (h₁ : Psi₁.toStrict2Functor = Phi) (h₂ : Psi₂.toStrict2Functor = Phi)
    {x y : AdjObj} {m n : Nat} (α α' : AdjHom2 x y m n)
    (p : Fin (ordSize x y m)) (v : Nat)
    (hv : v = (α.toFun p).1) (hvn : v + 1 < ordSize x y n)
    (hc1 : ∀ i : Fin (ordSize x y m), i.1 ≤ p.1 → (α.toFun i).1 ≤ v)
    (hc2 : ∀ i : Fin (ordSize x y m), p.1 < i.1 → v + 1 ≤ (α.toFun i).1)
    (hp : ∀ i : Fin (ordSize x y m), (α'.toFun i).1 = if i = p then v + 1 else (α.toFun i).1) :
    Strict3Agree Psi₁ Psi₂ α α' := by
  let mL := countLt (fun i => α.toFun i) v
  let mM := countLt (fun i => α.toFun i) (v + 2)
  have hmL_iff : ∀ i : Fin (ordSize x y m), (α.toFun i).1 < v ↔ i.1 < mL :=
    countLt_lt_iff (fun i => α.toFun i) α.mono v
  have hmM_iff : ∀ i : Fin (ordSize x y m), (α.toFun i).1 < v + 2 ↔ i.1 < mM :=
    countLt_lt_iff (fun i => α.toFun i) α.mono (v + 2)
  have hmL_le_p : mL ≤ p.1 := by
    by_contra hlt
    have hp' : p.1 < mL := by omega
    have := (hmL_iff p).2 hp'
    omega
  have hp_lt_mM : p.1 < mM := (hmM_iff p).1 (by omega)
  have hmM_le : mM ≤ ordSize x y m := countLt_le _ _
  let c := p.1 - mL
  let r := mM - (p.1 + 1)
  let mR := ordSize x y m - mM
  have hc_eq : mL + c = p.1 := by dsimp [c]; omega
  have hr_eq : p.1 + 1 + r = mM := by dsimp [r]; omega
  have hmR_eq : mM + mR = ordSize x y m := by dsimp [mR]; omega
  have hleft_ex := adj_left_split α α' p v hv hp mL hmL_iff hmL_le_p c hc_eq
  have hright_ex := adj_right_split α α' p v hv hvn hp mL c mM r mR hmM_iff hc_eq hr_eq hmR_eq
  rcases hleft_ex with ⟨lm1, lm2, ln, lp, lm, hlm1, hlm2, hln, hlp_spec, hlm_spec⟩
  rcases hright_ex with ⟨rm1, rm2, rn, rp, rm, hrm1, hrm2, hrn, hrp_spec, hrm_spec⟩
  have hm_eq : adjComp1 x .zero y (adjComp1 .zero .zero y lm1 1) rm1 = m := by
    cases x <;> cases y <;> dsimp [adjComp1, ordSize] at hlm1 hrm1 hc_eq hr_eq hmR_eq ⊢ <;> omega
  have hn_eq : adjComp1 x .zero y ln rn = n := by
    cases x <;> cases y <;> dsimp [adjComp1, ordSize] at hln hrn hvn ⊢ <;> omega
  have hmid_eq : adjComp1 x .zero y (lm2 + 1) (rm2 + 1) =
      adjComp1 x .zero y (adjComp1 .zero .zero y lm2 2) rm2 := by
    cases x <;> cases y <;> dsimp [adjComp1] <;> omega
  let P0 := adjHcomp2 (adjHcomp2 lp adjStep0) rp
  let P1 := adjHcomp2 (adjHcomp2 lp adjStep1) rp
  let Q := adjCast2 hmid_eq rfl (adjHcomp2 lm rm)
  let C0 := adjCast2 hm_eq hn_eq (adjLData.vcomp2 Q P0)
  let C1 := adjCast2 hm_eq hn_eq (adjLData.vcomp2 Q P1)
  have hstep_hom : adjLData.Hom3 adjStep0 adjStep1 := ⟨fun i => by fin_cases i <;> decide⟩
  have hstep_eq : Strict3Agree Psi₁ Psi₂ adjStep0 adjStep1 := adj3_agree_step hK h₁ h₂
  have hP_agree : Strict3Agree Psi₁ Psi₂ P0 P1 :=
    adj3_agree_hcomp h₁ h₂
      (adj3_agree_hcomp h₁ h₂ (adj3_agree_id h₁ h₂ lp) hstep_eq (adjLData.id3 lp) hstep_hom)
      (adj3_agree_id h₁ h₂ rp) (adjLData.hcomp3 (adjLData.id3 lp) hstep_hom) (adjLData.id3 rp)
  have hQ_agree : Strict3Agree Psi₁ Psi₂ Q Q := adj3_agree_id h₁ h₂ Q
  have hC_agree : Strict3Agree Psi₁ Psi₂ C0 C1 :=
    adj3_agree_cast hm_eq hn_eq (adj3_agree_vcomp h₁ h₂ hQ_agree hP_agree (adjLData.id3 Q) ⟨fun i => by
      dsimp [P0, P1, adjHcomp2]
      split
      · split
        · exact Nat.le_refl _
        · dsimp [adjStep0, adjStep1]; omega
      · exact Nat.le_refl _⟩)
  have hC0 : C0 = α :=
    adj_inc_C_eq α α p hv hc1 hc2 hmL_iff hmM_iff hc_eq hr_eq hmR_eq
      lp lm rp rm hlm1 hlm2 hln hrm1 hm_eq hn_eq hmid_eq hlp_spec hlm_spec hrp_spec hrm_spec
      adjStep0 0 (by omega) (fun k => by dsimp [ordSize] at k; fin_cases k; rfl)
      (fun i => by
        split
        · case isTrue h => subst h; exact hv.symm
        · case isFalse => rfl)
  have hC1 : C1 = α' :=
    adj_inc_C_eq α α' p hv hc1 hc2 hmL_iff hmM_iff hc_eq hr_eq hmR_eq
      lp lm rp rm hlm1 hlm2 hln hrm1 hm_eq hn_eq hmid_eq hlp_spec hlm_spec hrp_spec hrm_spec
      adjStep1 1 (by omega) (fun k => by dsimp [ordSize] at k; fin_cases k; rfl) hp
  exact adj3_agree_eq hC0.symm hC1.symm hC_agree

private lemma adj3_agree_diff {K : Strict3CatData} (hK : IsStrict3Cat K)
    {Phi : Strict2Functor adjLData K} {Psi₁ Psi₂ : Strict3Functor adjLData K}
    (h₁ : Psi₁.toStrict2Functor = Phi) (h₂ : Psi₂.toStrict2Functor = Phi) :
    ∀ (d : Nat) {x y : AdjObj} {m n : Nat} (α β : AdjHom2 x y m n),
      sumFin (fun i => (β.toFun i).1) - sumFin (fun i => (α.toFun i).1) ≤ d →
      Strict3Agree Psi₁ Psi₂ α β := by
  intro d
  induction d with
  | zero =>
    intro x y m n α β hle θ
    have hαβ : α = β := by
      apply adj2_ext; intro i
      by_contra hne
      have hlt : (α.toFun i).1 < (β.toFun i).1 := Nat.lt_of_le_of_ne (θ.down i) hne
      have hsum := sumFin_le_and_lt (fun k => θ.down k) i hlt
      omega
    exact adj3_agree_eq hαβ rfl (adj3_agree_id h₁ h₂ β) θ
  | succ d ih =>
    intro x y m n α β hle θ
    by_cases hhex : ∃ i : Fin (ordSize x y m), (α.toFun i).1 < (β.toFun i).1
    · rcases exists_last_lt (fun i => (α.toFun i).1) (fun i => (β.toFun i).1) hhex with
        ⟨p, hp_lt, hp_max⟩
      let v := (α.toFun p).1
      have hvn : v + 1 < ordSize x y n := by
        have := (β.toFun p).2; dsimp [v]; omega
      have hc1 : ∀ i : Fin (ordSize x y m), i.1 ≤ p.1 → (α.toFun i).1 ≤ v :=
        fun i hi => α.mono i p hi
      have hc2 : ∀ i : Fin (ordSize x y m), p.1 < i.1 → v + 1 ≤ (α.toFun i).1 := by
        intro i hi
        have hnot : ¬ (α.toFun i).1 < (β.toFun i).1 := hp_max i hi
        have hge : (β.toFun i).1 ≤ (α.toFun i).1 := Nat.le_of_not_lt hnot
        have hmono : (β.toFun p).1 ≤ (β.toFun i).1 := β.mono p i (Nat.le_of_lt hi)
        dsimp [v]; omega
      let α' : AdjHom2 x y m n :=
        { toFun := fun i => ⟨if i = p then v + 1 else (α.toFun i).1, by
            split
            · exact hvn
            · exact (α.toFun i).2⟩
          mono := fun a b hab => by
            dsimp only
            split <;> split
            · exact Nat.le_refl _
            · case isTrue.isFalse ha hb =>
              subst ha
              exact hc2 b (Nat.lt_of_le_of_ne hab (fun h => hb (Fin.ext h.symm)))
            · case isFalse.isTrue ha hb =>
              subst hb
              exact Nat.le_trans (hc1 a hab) (Nat.le_succ _)
            · exact α.mono a b hab
          presBot := fun hy => by
            dsimp only
            split
            · case isTrue h0 =>
              have ha0 := α.presBot hy
              have hb0 := β.presBot hy
              have h0' : (⟨0, by cases hy; dsimp [ordSize] at *; omega⟩ : Fin (ordSize x y m)) = p := h0
              rw [← h0', ha0, hb0] at hp_lt
              omega
            · exact α.presBot hy
          presTop := fun hx => by
            dsimp only
            split
            · case isTrue htop =>
              have hatop := α.presTop hx
              have hbtop := β.presTop hx
              rw [← htop, hatop, hbtop] at hp_lt
              omega
            · exact α.presTop hx }
      have hp_spec : ∀ i : Fin (ordSize x y m),
          (α'.toFun i).1 = if i = p then v + 1 else (α.toFun i).1 := fun _ => rfl
      have θ₁ : adjLData.Hom3 α α' := ⟨fun i => by
        dsimp [α', v]
        split
        · case isTrue h => subst h; omega
        · exact Nat.le_refl _⟩
      have θ₂ : adjLData.Hom3 α' β := ⟨fun i => by
        dsimp [α', v]
        split
        · case isTrue h => subst h; exact hp_lt
        · exact θ.down i⟩
      have hsum1 : sumFin (fun i => (α.toFun i).1) < sumFin (fun i => (α'.toFun i).1) :=
        sumFin_le_and_lt (fun i => θ₁.down i) p (by dsimp [α', v]; simp)
      have hsum_le : sumFin (fun i => (β.toFun i).1) - sumFin (fun i => (α'.toFun i).1) ≤ d := by
        have hle_b : sumFin (fun i => (α'.toFun i).1) ≤ sumFin (fun i => (β.toFun i).1) :=
          sumFin_le (fun i => θ₂.down i)
        omega
      exact adj3_agree_mcomp h₁ h₂
        (adj3_agree_inc_step hK h₁ h₂ α α' p v rfl hvn hc1 hc2 hp_spec)
        (ih α' β hsum_le) θ₁ θ₂ θ
    · have hαβ : α = β := by
        apply adj2_ext; intro i
        have h1 := θ.down i
        have h2 : ¬ (α.toFun i).1 < (β.toFun i).1 := fun h => hhex ⟨i, h⟩
        omega
      exact adj3_agree_eq hαβ rfl (adj3_agree_id h₁ h₂ β) θ

private lemma strict3_eq_of_extends2 {K : Strict3CatData} (hK : IsStrict3Cat K)
    (Phi : Strict2Functor adjLData K) (Psi₁ Psi₂ : Strict3Functor adjLData K)
    (h₁ : Extends2Functor Phi Psi₁) (h₂ : Extends2Functor Phi Psi₂) :
    Strict3FunctorEq Psi₁ Psi₂ := by
  refine strict3Functor_ext _ _ (h₁.trans h₂.symm) ?_
  intro x y f g α β θ
  exact adj3_agree_diff hK h₁ h₂ _ α β (Nat.le_refl _) θ

/-! ### Part 1: Existence and uniqueness of strict 2-functor from adjunction -/

private def kCast2 {K : Strict3CatData} {A B : K.Obj} {f₁ f₂ g₁ g₂ : K.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : K.Hom2 f₁ g₁) : K.Hom2 f₂ g₂ :=
  hf ▸ hg ▸ α

private lemma kCast2_heq {K : Strict3CatData} {A B : K.Obj} {f₁ f₂ g₁ g₂ : K.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : K.Hom2 f₁ g₁) :
    HEq (kCast2 hf hg α) α := by
  cases hf; cases hg; exact HEq.rfl

private lemma kCast2_eq_of_heq {K : Strict3CatData} {A B : K.Obj} {f₁ f₂ g₁ g₂ : K.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) {α : K.Hom2 f₁ g₁} {β : K.Hom2 f₂ g₂}
    (h : HEq α β) : kCast2 hf hg α = β := by
  cases hf; cases hg; exact eq_of_heq h

private lemma heq_kId2 {K : Strict3CatData} {A B : K.Obj} {f₁ f₂ : K.Hom1 A B}
    (hf : f₁ = f₂) : HEq (K.id2 f₁) (K.id2 f₂) := by
  cases hf; exact HEq.rfl

private lemma heq_kVcomp2 {K : Strict3CatData} {A B : K.Obj}
    {f₁ f₂ g₁ g₂ h₁ h₂ : K.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    {α₁ : K.Hom2 g₁ h₁} {α₂ : K.Hom2 g₂ h₂}
    {β₁ : K.Hom2 f₁ g₁} {β₂ : K.Hom2 f₂ g₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) :
    HEq (K.vcomp2 α₁ β₁) (K.vcomp2 α₂ β₂) := by
  cases hf; cases hg; cases hh; cases eq_of_heq hα; cases eq_of_heq hβ; exact HEq.rfl

private lemma heq_kHcomp2 {K : Strict3CatData} {A B C : K.Obj}
    {f₁ f₁' f₂ f₂' : K.Hom1 B C} {g₁ g₁' g₂ g₂' : K.Hom1 A B}
    (hf1 : f₁ = f₁') (hf2 : f₂ = f₂') (hg1 : g₁ = g₁') (hg2 : g₂ = g₂')
    {α : K.Hom2 f₁ f₂} {α' : K.Hom2 f₁' f₂'}
    {β : K.Hom2 g₁ g₂} {β' : K.Hom2 g₁' g₂'}
    (hα : HEq α α') (hβ : HEq β β') :
    HEq (K.hcomp2 α β) (K.hcomp2 α' β') := by
  cases hf1; cases hf2; cases hg1; cases hg2
  cases eq_of_heq hα; cases eq_of_heq hβ; exact HEq.rfl

private abbrev kMapObj {K : Strict3CatData} (adj : AdjunctionIn K) : AdjObj → K.Obj
  | .zero => adj.A
  | .one => adj.B

private def gfPow {K : Strict3CatData} (adj : AdjunctionIn K) : Nat → K.Hom1 adj.A adj.A
  | 0 => K.id1 adj.A
  | n + 1 => K.comp1 (K.comp1 adj.G adj.F) (gfPow adj n)

private def kMap1 {K : Strict3CatData} (adj : AdjunctionIn K) :
    (x y : AdjObj) → Nat → K.Hom1 (kMapObj adj x) (kMapObj adj y)
  | .zero, .zero, n => gfPow adj n
  | .zero, .one, 0 => adj.F
  | .zero, .one, n + 1 => K.comp1 adj.F (gfPow adj (n + 1))
  | .one, .zero, 0 => adj.G
  | .one, .zero, n + 1 => K.comp1 (gfPow adj (n + 1)) adj.G
  | .one, .one, 0 => K.id1 adj.B
  | .one, .one, n + 1 => K.comp1 adj.F (K.comp1 (gfPow adj n) adj.G)

private lemma kMap1_01_eq {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (n : Nat) : kMap1 adj .zero .one n = K.comp1 adj.F (gfPow adj n) := by
  cases n
  · exact (hK.comp1_id_right adj.F).symm
  · rfl

private lemma kMap1_10_eq {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (n : Nat) : kMap1 adj .one .zero n = K.comp1 (gfPow adj n) adj.G := by
  cases n
  · exact (hK.comp1_id_left adj.G).symm
  · rfl

private lemma gfPow_succ_eq {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (n : Nat) : gfPow adj (n + 1) = K.comp1 (gfPow adj 1) (gfPow adj n) := by
  dsimp [gfPow]
  rw [hK.comp1_id_right (K.comp1 adj.G adj.F)]

private lemma gfPow_add {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (m n : Nat) : gfPow adj (m + n) = K.comp1 (gfPow adj m) (gfPow adj n) := by
  induction m with
  | zero => simp [gfPow, hK.comp1_id_left]
  | succ m ih =>
    rw [Nat.succ_add]
    dsimp [gfPow]
    rw [ih, ← hK.comp1_assoc]

private lemma kMap1_comp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (x y z : AdjObj) (m n : Nat) :
    kMap1 adj x z (adjComp1 x y z m n) = K.comp1 (kMap1 adj y z m) (kMap1 adj x y n) := by
  dsimp only [kMapObj]
  cases x <;> cases y <;> cases z
  · exact gfPow_add hK adj m n
  · rw [kMap1_01_eq hK adj, kMap1_01_eq hK adj]
    dsimp [adjComp1, kMap1]
    rw [gfPow_add hK adj m n, ← hK.comp1_assoc]
  · rw [kMap1_10_eq hK adj m, kMap1_01_eq hK adj n]
    dsimp [adjComp1, kMap1]
    have hadd : m + n + 1 = m + (1 + n) := by omega
    rw [hadd, gfPow_add hK adj m (1 + n), gfPow_add hK adj 1 n]
    dsimp [gfPow]
    rw [hK.comp1_id_right]
    simp only [hK.comp1_assoc]
  · cases m with
    | zero =>
      dsimp [adjComp1]
      rw [Nat.zero_add]
      exact (hK.comp1_id_left _).symm
    | succ m =>
      dsimp [adjComp1]
      rw [kMap1_01_eq hK adj (m + 1 + n), kMap1_01_eq hK adj n]
      dsimp [kMap1]
      have hadd : m + 1 + n = (m + 1) + n := by omega
      rw [hadd, gfPow_add hK adj (m + 1) n, gfPow_add hK adj m 1]
      simp only [gfPow, hK.comp1_id_right, hK.comp1_assoc]
  · rw [kMap1_10_eq hK adj (adjComp1 .one .zero .zero m n), kMap1_10_eq hK adj n]
    dsimp [adjComp1, kMap1]
    rw [gfPow_add hK adj m n, hK.comp1_assoc]
  · rw [kMap1_01_eq hK adj m, kMap1_10_eq hK adj n]
    dsimp [adjComp1, kMap1]
    rw [gfPow_add hK adj m n]
    simp only [hK.comp1_assoc]
  · cases n with
    | zero =>
      dsimp [adjComp1]
      exact (hK.comp1_id_right _).symm
    | succ n =>
      dsimp [adjComp1]
      rw [kMap1_10_eq hK adj (m + (n + 1)), kMap1_10_eq hK adj m]
      dsimp [kMap1]
      have hadd : m + (n + 1) = m + (1 + n) := by omega
      rw [hadd, gfPow_add hK adj m (1 + n), gfPow_add hK adj 1 n]
      simp only [gfPow, hK.comp1_id_right, hK.comp1_assoc]
  · cases m with
    | zero =>
      dsimp [adjComp1]
      rw [Nat.zero_add]
      exact (hK.comp1_id_left _).symm
    | succ m =>
      cases n with
      | zero =>
        dsimp [adjComp1]
        rw [Nat.add_zero]
        exact (hK.comp1_id_right _).symm
      | succ n =>
        dsimp [adjComp1, kMap1]
        rw [gfPow_add hK adj (m + 1) n, gfPow_add hK adj m 1]
        simp only [gfPow, hK.comp1_id_right, hK.comp1_assoc]

private def kEta {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    K.Hom2 (gfPow adj 0) (gfPow adj 1) :=
  kCast2 rfl (hK.comp1_id_right _).symm adj.eta

private def kEpsF {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    K.Hom2 (kMap1 adj .zero .one 1) (kMap1 adj .zero .one 0) :=
  kCast2
    (by dsimp [kMap1, gfPow]; rw [hK.comp1_id_right, hK.comp1_assoc])
    (hK.comp1_id_left adj.F)
    (K.hcomp2 adj.eps (K.id2 adj.F))

private def kGEps {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    K.Hom2 (kMap1 adj .one .zero 1) (kMap1 adj .one .zero 0) :=
  kCast2
    (by dsimp [kMap1, gfPow]; rw [hK.comp1_id_right, ← hK.comp1_assoc])
    (hK.comp1_id_right adj.G)
    (K.hcomp2 (K.id2 adj.G) adj.eps)

private def kMu {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    K.Hom2 (gfPow adj 2) (gfPow adj 1) :=
  kCast2
    (by
      dsimp [gfPow]
      rw [hK.comp1_id_right]
      simp only [hK.comp1_assoc])
    (by dsimp [gfPow]; rw [hK.comp1_id_right, hK.comp1_id_left])
    (K.hcomp2 (K.id2 adj.G) (K.hcomp2 adj.eps (K.id2 adj.F)))

private lemma kEpsF_eta {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2
      (kCast2 (by dsimp [kMap1, gfPow]; rw [hK.comp1_id_right])
        (hK.comp1_id_left adj.F).symm (kEpsF hK adj))
      (K.hcomp2 (K.id2 adj.F) adj.eta)) (K.id2 adj.F) := by
  refine adj.triF _ ?_
  exact HEq.trans (kCast2_heq _ _ _) (kCast2_heq _ _ _)

private lemma kGEps_eta {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2
      (kCast2 (by dsimp [kMap1, gfPow]; rw [hK.comp1_id_right])
        (hK.comp1_id_right adj.G).symm (kGEps hK adj))
      (K.hcomp2 adj.eta (K.id2 adj.G))) (K.id2 adj.G) := by
  refine adj.triG _ ?_
  exact HEq.trans (kCast2_heq _ _ _) (kCast2_heq _ _ _)

private lemma kEps_interchange {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_left _)
        (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G)))))
      (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_right _)
        (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps))) := by
  have hL : HEq (K.hcomp2 adj.eps adj.eps)
      (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_left _)
        (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G))))) := by
    have h1 := hK.hcomp2_vcomp2 (K.id2 (K.id1 adj.B)) adj.eps adj.eps (K.id2 (K.comp1 adj.F adj.G))
    rw [hK.vcomp2_id_left, hK.vcomp2_id_right] at h1
    rw [h1]
    exact heq_kVcomp2 rfl (hK.comp1_id_left _) (hK.comp1_id_left _)
      (hK.hcomp2_id1_left adj.eps) (kCast2_heq _ _ _).symm
  have hR : HEq (K.hcomp2 adj.eps adj.eps)
      (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_right _)
        (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps))) := by
    have h1 := hK.hcomp2_vcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G)) (K.id2 (K.id1 adj.B)) adj.eps
    rw [hK.vcomp2_id_right, hK.vcomp2_id_left] at h1
    rw [h1]
    exact heq_kVcomp2 rfl (hK.comp1_id_right _) (hK.comp1_id_right _)
      (hK.hcomp2_id1_right adj.eps) (kCast2_heq _ _ _).symm
  exact HEq.trans hL.symm hR

private lemma kEpsF_eta_heq {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one 0 0).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (K.id2 adj.F) (kEta hK adj))))
      (K.id2 adj.F) := by
  have h1 : HEq (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one 0 0).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (K.id2 adj.F) (kEta hK adj))))
      (K.vcomp2 (kCast2 (by dsimp [kMap1, gfPow]; rw [hK.comp1_id_right])
        (hK.comp1_id_left adj.F).symm (kEpsF hK adj))
        (K.hcomp2 (K.id2 adj.F) adj.eta)) := by
    refine heq_kVcomp2 (hK.comp1_id_right _).symm (by dsimp [kMap1, gfPow]; rw [hK.comp1_id_right])
      (hK.comp1_id_left adj.F).symm (kCast2_heq _ _ _).symm ?_
    refine HEq.trans (kCast2_heq _ _ _) ?_
    exact heq_kHcomp2 rfl rfl rfl (hK.comp1_id_right _) HEq.rfl (kCast2_heq _ _ _)
  exact HEq.trans h1 (kEpsF_eta hK adj)

private lemma kGEps_eta_heq {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero 0 0).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (kEta hK adj) (K.id2 adj.G))))
      (K.id2 adj.G) := by
  have h1 : HEq (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero 0 0).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (kEta hK adj) (K.id2 adj.G))))
      (K.vcomp2 (kCast2 (by dsimp [kMap1, gfPow]; rw [hK.comp1_id_right])
        (hK.comp1_id_right adj.G).symm (kGEps hK adj))
        (K.hcomp2 adj.eta (K.id2 adj.G))) := by
    refine heq_kVcomp2 (hK.comp1_id_left _).symm (by dsimp [kMap1, gfPow]; rw [hK.comp1_id_right])
      (hK.comp1_id_right adj.G).symm (kCast2_heq _ _ _).symm ?_
    refine HEq.trans (kCast2_heq _ _ _) ?_
    exact heq_kHcomp2 rfl (hK.comp1_id_right _) rfl rfl (kCast2_heq _ _ _) HEq.rfl
  exact HEq.trans h1 (kGEps_eta hK adj)

private lemma kEpsF_core_heq {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kEpsF hK adj) (K.hcomp2 adj.eps (K.id2 adj.F)) := by
  dsimp only [kEpsF]; exact kCast2_heq _ _ _

private lemma kGEps_core_heq {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kGEps hK adj) (K.hcomp2 (K.id2 adj.G) adj.eps) := by
  dsimp only [kGEps]; exact kCast2_heq _ _ _

private lemma kMu_core_heq {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kMu hK adj) (K.hcomp2 (K.id2 adj.G) (K.hcomp2 adj.eps (K.id2 adj.F))) := by
  dsimp only [kMu]; exact kCast2_heq _ _ _

private lemma kMu_heq_gEpsF {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kMu hK adj) (K.hcomp2 (K.id2 adj.G) (kEpsF hK adj)) := by
  refine HEq.trans (kMu_core_heq hK adj) ?_
  refine heq_kHcomp2 rfl rfl ?_ (hK.comp1_id_left adj.F) HEq.rfl (kEpsF_core_heq hK adj).symm
  dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]

private lemma kMu_heq_gEpsF_f {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kMu hK adj) (K.hcomp2 (kGEps hK adj) (K.id2 adj.F)) := by
  refine HEq.trans (kMu_core_heq hK adj) ?_
  refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.G) adj.eps (K.id2 adj.F)).symm ?_
  refine heq_kHcomp2 ?_ (hK.comp1_id_right adj.G) rfl rfl (kGEps_core_heq hK adj).symm HEq.rfl
  dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]

private lemma kMu_eta_left {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 (kMu hK adj)
      (kCast2 (hK.comp1_id_left (gfPow adj 1)) (gfPow_succ_eq hK adj 1).symm
        (K.hcomp2 (kEta hK adj) (K.id2 (gfPow adj 1)))))
      (K.id2 (gfPow adj 1)) := by
  have hmu : HEq (kMu hK adj) (K.hcomp2 (kGEps hK adj) (K.id2 adj.F)) := kMu_heq_gEpsF_f hK adj
  let etaG : K.Hom2 adj.G (kMap1 adj .one .zero 1) :=
    kCast2 (kMap1_comp hK adj .one .zero .zero 0 0).symm
      (kMap1_comp hK adj .one .zero .zero 1 0).symm
      (K.hcomp2 (kEta hK adj) (K.id2 adj.G))
  have h1 : HEq (K.hcomp2 (kEta hK adj) (K.id2 (gfPow adj 1)))
      (K.hcomp2 etaG (K.id2 adj.F)) := by
    have he1 := heq_kHcomp2 rfl rfl (hK.comp1_id_right (K.comp1 adj.G adj.F))
      (hK.comp1_id_right (K.comp1 adj.G adj.F))
      (HEq.rfl : HEq (kEta hK adj) (kEta hK adj))
      (HEq.trans (heq_kId2 (hK.comp1_id_right (K.comp1 adj.G adj.F)))
        (heq_of_eq (hK.hcomp2_id2 adj.G adj.F).symm))
    have he2 := (hK.hcomp2_assoc (kEta hK adj) (K.id2 adj.G) (K.id2 adj.F)).symm
    refine HEq.trans he1 (HEq.trans he2 ?_)
    dsimp only [etaG]
    refine heq_kHcomp2 ?_ ?_ rfl rfl (kCast2_heq _ _ _).symm HEq.rfl
    · exact (kMap1_comp hK adj .one .zero .zero 0 0).symm
    · exact (kMap1_comp hK adj .one .zero .zero 1 0).symm
  have hhi := hK.hcomp2_vcomp2 (kGEps hK adj) etaG (K.id2 adj.F) (K.id2 adj.F)
  rw [hK.vcomp2_id_left] at hhi
  have h2 : HEq (K.vcomp2 (kMu hK adj)
      (kCast2 (hK.comp1_id_left (gfPow adj 1)) (gfPow_succ_eq hK adj 1).symm
        (K.hcomp2 (kEta hK adj) (K.id2 (gfPow adj 1)))))
      (K.hcomp2 (K.vcomp2 (kGEps hK adj) etaG) (K.id2 adj.F)) := by
    have hlhs : HEq (K.vcomp2 (kMu hK adj)
        (kCast2 (hK.comp1_id_left (gfPow adj 1)) (gfPow_succ_eq hK adj 1).symm
          (K.hcomp2 (kEta hK adj) (K.id2 (gfPow adj 1)))))
        (K.vcomp2 (K.hcomp2 (kGEps hK adj) (K.id2 adj.F)) (K.hcomp2 etaG (K.id2 adj.F))) := by
      refine heq_kVcomp2 ?_ ?_ ?_ hmu (HEq.trans (kCast2_heq _ _ _) h1)
      · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right]
      · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
      · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right]
    exact HEq.trans hlhs (heq_of_eq hhi.symm)
  exact HEq.trans h2 (HEq.trans (heq_kHcomp2 rfl rfl rfl rfl (kGEps_eta_heq hK adj) HEq.rfl)
    (HEq.trans (heq_of_eq (hK.hcomp2_id2 adj.G adj.F)) (heq_kId2 (hK.comp1_id_right _).symm)))

private lemma kMu_eta_right {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 (kMu hK adj)
      (kCast2 (hK.comp1_id_right (gfPow adj 1)) (gfPow_succ_eq hK adj 1).symm
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kEta hK adj))))
      (K.id2 (gfPow adj 1)) := by
  have hmu : HEq (kMu hK adj) (K.hcomp2 (K.id2 adj.G) (kEpsF hK adj)) := kMu_heq_gEpsF hK adj
  let fEta : K.Hom2 adj.F (kMap1 adj .zero .one 1) :=
    kCast2 (kMap1_comp hK adj .zero .zero .one 0 0).symm
      (kMap1_comp hK adj .zero .zero .one 0 1).symm
      (K.hcomp2 (K.id2 adj.F) (kEta hK adj))
  have h1 : HEq (K.hcomp2 (K.id2 (gfPow adj 1)) (kEta hK adj))
      (K.hcomp2 (K.id2 adj.G) fEta) := by
    have he1 := heq_kHcomp2 (hK.comp1_id_right _) (hK.comp1_id_right _) rfl rfl
      (HEq.trans (heq_kId2 (hK.comp1_id_right (K.comp1 adj.G adj.F)))
        (heq_of_eq (hK.hcomp2_id2 adj.G adj.F).symm))
      (HEq.rfl : HEq (kEta hK adj) (kEta hK adj))
    have he2 := hK.hcomp2_assoc (K.id2 adj.G) (K.id2 adj.F) (kEta hK adj)
    refine HEq.trans he1 (HEq.trans he2 ?_)
    dsimp only [fEta]
    refine heq_kHcomp2 rfl rfl ?_ ?_ HEq.rfl (kCast2_heq _ _ _).symm
    · exact (kMap1_comp hK adj .zero .zero .one 0 0).symm
    · exact (kMap1_comp hK adj .zero .zero .one 0 1).symm
  have hhi := hK.hcomp2_vcomp2 (K.id2 adj.G) (K.id2 adj.G) (kEpsF hK adj) fEta
  rw [hK.vcomp2_id_left] at hhi
  have h2 : HEq (K.vcomp2 (kMu hK adj)
      (kCast2 (hK.comp1_id_right (gfPow adj 1)) (gfPow_succ_eq hK adj 1).symm
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kEta hK adj))))
      (K.hcomp2 (K.id2 adj.G) (K.vcomp2 (kEpsF hK adj) fEta)) := by
    have hlhs : HEq (K.vcomp2 (kMu hK adj)
        (kCast2 (hK.comp1_id_right (gfPow adj 1)) (gfPow_succ_eq hK adj 1).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kEta hK adj))))
        (K.vcomp2 (K.hcomp2 (K.id2 adj.G) (kEpsF hK adj)) (K.hcomp2 (K.id2 adj.G) fEta)) := by
      refine heq_kVcomp2 ?_ ?_ ?_ hmu (HEq.trans (kCast2_heq _ _ _) h1)
      · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right]
      · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
      · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right]
    exact HEq.trans hlhs (heq_of_eq hhi.symm)
  exact HEq.trans h2 (HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (kEpsF_eta_heq hK adj))
    (HEq.trans (heq_of_eq (hK.hcomp2_id2 adj.G adj.F)) (heq_kId2 (hK.comp1_id_right _).symm)))

private lemma kEps_epsF_gEps {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 adj.eps (kCast2 rfl rfl
        (K.hcomp2 (kEpsF hK adj) (K.id2 adj.G))))
      (K.vcomp2 adj.eps (kCast2 rfl rfl
        (K.hcomp2 (K.id2 adj.F) (kGEps hK adj)))) := by
  have h1 : HEq (K.hcomp2 (kEpsF hK adj) (K.id2 adj.G))
      (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G))) := by
    refine HEq.trans ?_ (HEq.trans (hK.hcomp2_assoc adj.eps (K.id2 adj.F) (K.id2 adj.G))
      (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (heq_of_eq (hK.hcomp2_id2 adj.F adj.G))))
    refine heq_kHcomp2 ?_ ?_ rfl rfl (kEpsF_core_heq hK adj) HEq.rfl
    · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [kMap1]; exact (hK.comp1_id_left adj.F).symm
  have h2 : HEq (K.hcomp2 (K.id2 adj.F) (kGEps hK adj))
      (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps) := by
    refine HEq.trans ?_ (HEq.trans (hK.hcomp2_assoc (K.id2 adj.F) (K.id2 adj.G) adj.eps).symm
      (heq_kHcomp2 rfl rfl rfl rfl (heq_of_eq (hK.hcomp2_id2 adj.F adj.G)) HEq.rfl))
    refine heq_kHcomp2 rfl rfl ?_ ?_ HEq.rfl (kGEps_core_heq hK adj)
    · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [kMap1]; exact (hK.comp1_id_right adj.G).symm
  have hL : HEq (K.vcomp2 adj.eps (kCast2 rfl rfl
      (K.hcomp2 (kEpsF hK adj) (K.id2 adj.G))))
      (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_left _)
        (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G))))) := by
    refine heq_kVcomp2 ?_ rfl rfl HEq.rfl
      (HEq.trans (kCast2_heq _ _ _) (HEq.trans h1 (kCast2_heq _ _ _).symm))
    dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
  have hR : HEq (K.vcomp2 adj.eps (kCast2 rfl rfl
      (K.hcomp2 (K.id2 adj.F) (kGEps hK adj))))
      (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_right _)
        (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps))) := by
    refine heq_kVcomp2 ?_ rfl rfl HEq.rfl
      (HEq.trans (kCast2_heq _ _ _) (HEq.trans h2 (kCast2_heq _ _ _).symm))
    dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
  exact HEq.trans hL (HEq.trans (kEps_interchange hK adj) hR.symm)

private lemma kEpsF_mu {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one 1 1).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (kEpsF hK adj) (K.id2 (gfPow adj 1)))))
      (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one 0 2).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (K.id2 adj.F) (kMu hK adj)))) := by
  have hbase := heq_kHcomp2 rfl rfl rfl rfl (kEps_interchange hK adj) (HEq.rfl : HEq (K.id2 adj.F) (K.id2 adj.F))
  have hi1 := hK.hcomp2_vcomp2 adj.eps
    (kCast2 rfl (hK.comp1_id_left _) (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G))))
    (K.id2 adj.F) (K.id2 adj.F)
  have hi2 := hK.hcomp2_vcomp2 adj.eps
    (kCast2 rfl (hK.comp1_id_right _) (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps))
    (K.id2 adj.F) (K.id2 adj.F)
  rw [hK.vcomp2_id_left] at hi1 hi2
  have h1L : HEq (K.hcomp2 (kCast2 rfl (hK.comp1_id_left _)
      (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G)))) (K.id2 adj.F))
      (K.hcomp2 (kEpsF hK adj) (K.id2 (gfPow adj 1))) := by
    refine HEq.trans (heq_kHcomp2 rfl (hK.comp1_id_left _).symm rfl rfl (kCast2_heq _ _ _) HEq.rfl) ?_
    refine HEq.trans (hK.hcomp2_assoc adj.eps (K.id2 (K.comp1 adj.F adj.G)) (K.id2 adj.F)) ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl
      (heq_of_eq (hK.hcomp2_id2 (K.comp1 adj.F adj.G) adj.F))) ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl ?_ ?_ HEq.rfl
      (heq_kId2 (hK.comp1_assoc adj.F adj.G adj.F))) ?_
    · exact (hK.comp1_assoc adj.F adj.G adj.F)
    · exact (hK.comp1_assoc adj.F adj.G adj.F)
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl
      (heq_of_eq (hK.hcomp2_id2 adj.F (K.comp1 adj.G adj.F))).symm) ?_
    refine HEq.trans (hK.hcomp2_assoc adj.eps (K.id2 adj.F) (K.id2 (K.comp1 adj.G adj.F))).symm ?_
    have hid : HEq (K.id2 (K.comp1 adj.G adj.F)) (K.id2 (gfPow adj 1)) := by
      refine heq_kId2 ?_
      dsimp [gfPow]; exact (hK.comp1_id_right _).symm
    refine heq_kHcomp2 ?_ ?_ ?_ ?_ (kEpsF_core_heq hK adj).symm hid
    · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [kMap1]; exact hK.comp1_id_left _
    · dsimp [gfPow]; exact (hK.comp1_id_right _).symm
    · dsimp [gfPow]; exact (hK.comp1_id_right _).symm
  have h1R : HEq (K.hcomp2 (kCast2 rfl (hK.comp1_id_right _)
      (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps)) (K.id2 adj.F))
      (K.hcomp2 (K.id2 adj.F) (kMu hK adj)) := by
    refine HEq.trans (heq_kHcomp2 rfl (hK.comp1_id_right _).symm rfl rfl (kCast2_heq _ _ _) HEq.rfl) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.id2 (K.comp1 adj.F adj.G)) adj.eps (K.id2 adj.F)) ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl
      (heq_of_eq (hK.hcomp2_id2 adj.F adj.G)).symm HEq.rfl) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.F) (K.id2 adj.G) (K.hcomp2 adj.eps (K.id2 adj.F))) ?_
    refine heq_kHcomp2 rfl rfl ?_ ?_ HEq.rfl (kMu_core_heq hK adj).symm
    · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_id_left]
  have hL : HEq (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one 1 1).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (kEpsF hK adj) (K.id2 (gfPow adj 1)))))
      (K.hcomp2 (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_left _)
        (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G))))) (K.id2 adj.F)) := by
    refine HEq.trans ?_ (heq_of_eq hi1.symm)
    refine heq_kVcomp2 ?_ ?_ ?_ (kEpsF_core_heq hK adj)
      (HEq.trans (kCast2_heq _ _ _) h1L.symm)
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1]; exact (hK.comp1_id_left _).symm
  have hR : HEq (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one 0 2).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (K.id2 adj.F) (kMu hK adj))))
      (K.hcomp2 (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_right _)
        (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps))) (K.id2 adj.F)) := by
    refine HEq.trans ?_ (heq_of_eq hi2.symm)
    refine heq_kVcomp2 ?_ ?_ ?_ (kEpsF_core_heq hK adj)
      (HEq.trans (kCast2_heq _ _ _) h1R.symm)
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1]; exact (hK.comp1_id_left _).symm
  exact HEq.trans hL (HEq.trans hbase hR.symm)

private lemma kGEps_mu {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero 2 0).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (kMu hK adj) (K.id2 adj.G))))
      (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero 1 1).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kGEps hK adj)))) := by
  have hbase := heq_kHcomp2 rfl rfl rfl rfl (HEq.rfl : HEq (K.id2 adj.G) (K.id2 adj.G)) (kEps_interchange hK adj)
  have hi1 := hK.hcomp2_vcomp2 (K.id2 adj.G) (K.id2 adj.G) adj.eps
    (kCast2 rfl (hK.comp1_id_left _) (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G))))
  have hi2 := hK.hcomp2_vcomp2 (K.id2 adj.G) (K.id2 adj.G) adj.eps
    (kCast2 rfl (hK.comp1_id_right _) (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps))
  rw [hK.vcomp2_id_left] at hi1 hi2
  have h1L : HEq (K.hcomp2 (K.id2 adj.G) (kCast2 rfl (hK.comp1_id_left _)
      (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G)))))
      (K.hcomp2 (kMu hK adj) (K.id2 adj.G)) := by
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl (hK.comp1_id_left _).symm HEq.rfl (kCast2_heq _ _ _)) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.G) adj.eps (K.id2 (K.comp1 adj.F adj.G))).symm ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl
      (heq_of_eq (hK.hcomp2_id2 adj.F adj.G)).symm) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.hcomp2 (K.id2 adj.G) adj.eps) (K.id2 adj.F) (K.id2 adj.G)).symm ?_
    refine HEq.trans (heq_kHcomp2 ?_ ?_ rfl rfl (hK.hcomp2_assoc (K.id2 adj.G) adj.eps (K.id2 adj.F)) HEq.rfl) ?_
    · exact (hK.comp1_assoc _ _ _)
    · exact (hK.comp1_assoc _ _ _)
    refine heq_kHcomp2 ?_ ?_ rfl rfl (kMu_core_heq hK adj).symm HEq.rfl
    · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_id_left]
  have h1R : HEq (K.hcomp2 (K.id2 adj.G) (kCast2 rfl (hK.comp1_id_right _)
      (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps)))
      (K.hcomp2 (K.id2 (gfPow adj 1)) (kGEps hK adj)) := by
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl (hK.comp1_id_right _).symm HEq.rfl (kCast2_heq _ _ _)) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.G) (K.id2 (K.comp1 adj.F adj.G)) adj.eps).symm ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl
      (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (heq_of_eq (hK.hcomp2_id2 adj.F adj.G)).symm) HEq.rfl) ?_
    refine HEq.trans (heq_kHcomp2 ?_ ?_ rfl rfl
      (hK.hcomp2_assoc (K.id2 adj.G) (K.id2 adj.F) (K.id2 adj.G)).symm HEq.rfl) ?_
    · exact (hK.comp1_assoc _ _ _).symm
    · exact (hK.comp1_assoc _ _ _).symm
    refine HEq.trans (hK.hcomp2_assoc (K.hcomp2 (K.id2 adj.G) (K.id2 adj.F)) (K.id2 adj.G) adj.eps) ?_
    refine heq_kHcomp2 (hK.comp1_id_right _).symm (hK.comp1_id_right _).symm ?_ ?_
      (HEq.trans (heq_of_eq (hK.hcomp2_id2 adj.G adj.F)) (heq_kId2 (hK.comp1_id_right _).symm))
      (kGEps_core_heq hK adj).symm
    · dsimp [kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [kMap1]; exact hK.comp1_id_right adj.G
  have hL : HEq (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero 2 0).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (kMu hK adj) (K.id2 adj.G))))
      (K.hcomp2 (K.id2 adj.G) (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_left _)
        (K.hcomp2 adj.eps (K.id2 (K.comp1 adj.F adj.G)))))) := by
    refine HEq.trans ?_ (heq_of_eq hi1.symm)
    refine heq_kVcomp2 ?_ ?_ ?_ (kGEps_core_heq hK adj)
      (HEq.trans (kCast2_heq _ _ _) h1L.symm)
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1]; exact (hK.comp1_id_right _).symm
  have hR : HEq (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero 1 1).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kGEps hK adj))))
      (K.hcomp2 (K.id2 adj.G) (K.vcomp2 adj.eps (kCast2 rfl (hK.comp1_id_right _)
        (K.hcomp2 (K.id2 (K.comp1 adj.F adj.G)) adj.eps)))) := by
    refine HEq.trans ?_ (heq_of_eq hi2.symm)
    refine heq_kVcomp2 ?_ ?_ ?_ (kGEps_core_heq hK adj)
      (HEq.trans (kCast2_heq _ _ _) h1R.symm)
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1]; exact (hK.comp1_id_right _).symm
  exact HEq.trans hL (HEq.trans hbase hR.symm)

private lemma kMu_assoc {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (K.vcomp2 (kMu hK adj)
      (kCast2 (gfPow_add hK adj 2 1).symm (gfPow_add hK adj 1 1).symm
        (K.hcomp2 (kMu hK adj) (K.id2 (gfPow adj 1)))))
      (K.vcomp2 (kMu hK adj)
      (kCast2 (gfPow_add hK adj 1 2).symm (gfPow_add hK adj 1 1).symm
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj)))) := by
  have hbase := heq_kHcomp2 rfl rfl rfl rfl (HEq.rfl : HEq (K.id2 adj.G) (K.id2 adj.G)) (kEpsF_mu hK adj)
  have hi1 := hK.hcomp2_vcomp2 (K.id2 adj.G) (K.id2 adj.G) (kEpsF hK adj)
    (kCast2 (kMap1_comp hK adj .zero .zero .one 1 1).symm
      (kMap1_comp hK adj .zero .zero .one 0 1).symm
      (K.hcomp2 (kEpsF hK adj) (K.id2 (gfPow adj 1))))
  have hi2 := hK.hcomp2_vcomp2 (K.id2 adj.G) (K.id2 adj.G) (kEpsF hK adj)
    (kCast2 (kMap1_comp hK adj .zero .zero .one 0 2).symm
      (kMap1_comp hK adj .zero .zero .one 0 1).symm
      (K.hcomp2 (K.id2 adj.F) (kMu hK adj)))
  rw [hK.vcomp2_id_left] at hi1 hi2
  have h1L : HEq (K.hcomp2 (K.id2 adj.G) (kCast2 (kMap1_comp hK adj .zero .zero .one 1 1).symm
      (kMap1_comp hK adj .zero .zero .one 0 1).symm
      (K.hcomp2 (kEpsF hK adj) (K.id2 (gfPow adj 1)))))
      (K.hcomp2 (kMu hK adj) (K.id2 (gfPow adj 1))) := by
    refine HEq.trans (heq_kHcomp2 rfl rfl (kMap1_comp hK adj .zero .zero .one 1 1)
      (kMap1_comp hK adj .zero .zero .one 0 1) HEq.rfl (kCast2_heq _ _ _)) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.G) (kEpsF hK adj) (K.id2 (gfPow adj 1))).symm ?_
    exact heq_kHcomp2
      (by dsimp [kMap1, gfPow]; try simp only [hK.comp1_id_right, hK.comp1_id_left, hK.comp1_assoc])
      (by dsimp [kMap1, gfPow]; try simp only [hK.comp1_id_right, hK.comp1_id_left]) rfl rfl
      (kMu_heq_gEpsF hK adj).symm HEq.rfl
  have h1R : HEq (K.hcomp2 (K.id2 adj.G) (kCast2 (kMap1_comp hK adj .zero .zero .one 0 2).symm
      (kMap1_comp hK adj .zero .zero .one 0 1).symm
      (K.hcomp2 (K.id2 adj.F) (kMu hK adj))))
      (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj)) := by
    refine HEq.trans (heq_kHcomp2 rfl rfl (kMap1_comp hK adj .zero .zero .one 0 2)
      (kMap1_comp hK adj .zero .zero .one 0 1) HEq.rfl (kCast2_heq _ _ _)) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.G) (K.id2 adj.F) (kMu hK adj)).symm ?_
    exact heq_kHcomp2 (hK.comp1_id_right _).symm (hK.comp1_id_right _).symm rfl rfl
      (HEq.trans (heq_of_eq (hK.hcomp2_id2 adj.G adj.F)) (heq_kId2 (hK.comp1_id_right _).symm))
      HEq.rfl
  have hL : HEq (K.vcomp2 (kMu hK adj)
      (kCast2 (gfPow_add hK adj 2 1).symm (gfPow_add hK adj 1 1).symm
        (K.hcomp2 (kMu hK adj) (K.id2 (gfPow adj 1)))))
      (K.hcomp2 (K.id2 adj.G) (K.vcomp2 (kEpsF hK adj)
        (kCast2 (kMap1_comp hK adj .zero .zero .one 1 1).symm
          (kMap1_comp hK adj .zero .zero .one 0 1).symm
          (K.hcomp2 (kEpsF hK adj) (K.id2 (gfPow adj 1)))))) := by
    refine HEq.trans ?_ (heq_of_eq hi1.symm)
    refine heq_kVcomp2 ?_ ?_ ?_ (kMu_heq_gEpsF hK adj) (HEq.trans (kCast2_heq _ _ _) h1L.symm)
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1, gfPow]; exact hK.comp1_id_right _
  have hR : HEq (K.vcomp2 (kMu hK adj)
      (kCast2 (gfPow_add hK adj 1 2).symm (gfPow_add hK adj 1 1).symm
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj))))
      (K.hcomp2 (K.id2 adj.G) (K.vcomp2 (kEpsF hK adj)
        (kCast2 (kMap1_comp hK adj .zero .zero .one 0 2).symm
          (kMap1_comp hK adj .zero .zero .one 0 1).symm
          (K.hcomp2 (K.id2 adj.F) (kMu hK adj))))) := by
    refine HEq.trans ?_ (heq_of_eq hi2.symm)
    refine heq_kVcomp2 ?_ ?_ ?_ (kMu_heq_gEpsF hK adj) (HEq.trans (kCast2_heq _ _ _) h1R.symm)
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1, gfPow]; simp only [hK.comp1_id_right, hK.comp1_assoc]
    · dsimp [adjComp1, kMap1, gfPow]; exact hK.comp1_id_right _
  exact HEq.trans hL (HEq.trans hbase hR.symm)

private def kConst00 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    (c : Nat) → K.Hom2 (gfPow adj c) (gfPow adj 1)
  | 0 => kEta hK adj
  | 1 => K.id2 (gfPow adj 1)
  | c + 2 =>
    K.vcomp2 (kMu hK adj)
      (kCast2 (gfPow_succ_eq hK adj (c + 1)).symm (gfPow_succ_eq hK adj 1).symm
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj (c + 1))))

private lemma kConst00_step {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (c : Nat) :
    HEq (kConst00 hK adj (c + 1))
      (K.vcomp2 (kMu hK adj)
        (kCast2 (gfPow_succ_eq hK adj c).symm (gfPow_succ_eq hK adj 1).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj c)))) := by
  cases c with
  | zero => exact (kMu_eta_right hK adj).symm
  | succ c => exact HEq.rfl

private lemma kConst00_hcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ (a b : Nat),
      HEq (K.vcomp2 (kMu hK adj)
        (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b))))
        (kConst00 hK adj (a + b)) := by
  intro a
  induction a with
  | zero =>
    intro b
    have hhi := hK.hcomp2_vcomp2 (kEta hK adj) (K.id2 (gfPow adj 0)) (K.id2 (gfPow adj 1)) (kConst00 hK adj b)
    rw [hK.vcomp2_id_right, hK.vcomp2_id_left] at hhi
    have h1 : HEq (K.vcomp2 (kMu hK adj)
        (kCast2 (gfPow_add hK adj 0 b).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (kConst00 hK adj 0) (kConst00 hK adj b))))
        (K.vcomp2 (K.vcomp2 (kMu hK adj)
          (kCast2 (hK.comp1_id_left (gfPow adj 1)) (gfPow_succ_eq hK adj 1).symm
            (K.hcomp2 (kEta hK adj) (K.id2 (gfPow adj 1)))))
          (kCast2 (hK.comp1_id_left (gfPow adj b)) (hK.comp1_id_left (gfPow adj 1))
            (K.hcomp2 (K.id2 (gfPow adj 0)) (kConst00 hK adj b)))) := by
      rw [hK.vcomp2_assoc]
      refine heq_kVcomp2 (by rw [Nat.zero_add]) rfl rfl HEq.rfl ?_
      refine HEq.trans (kCast2_heq _ _ _) ?_
      refine HEq.trans (heq_of_eq hhi) ?_
      refine heq_kVcomp2 (hK.comp1_id_left (gfPow adj b)) (hK.comp1_id_left (gfPow adj 1))
        (gfPow_succ_eq hK adj 1).symm (kCast2_heq _ _ _).symm (kCast2_heq _ _ _).symm
    have h2 : HEq (K.vcomp2 (K.id2 (gfPow adj 1))
        (kCast2 (hK.comp1_id_left (gfPow adj b)) (hK.comp1_id_left (gfPow adj 1))
          (K.hcomp2 (K.id2 (gfPow adj 0)) (kConst00 hK adj b))))
        (kConst00 hK adj b) := by
      rw [hK.vcomp2_id_left]
      exact HEq.trans (kCast2_heq _ _ _) (hK.hcomp2_id1_left (kConst00 hK adj b))
    have h12 := HEq.trans h1 (HEq.trans (heq_kVcomp2 rfl rfl rfl (kMu_eta_left hK adj) HEq.rfl) h2)
    have hz : HEq (kConst00 hK adj b) (kConst00 hK adj (0 + b)) := by
      rw [Nat.zero_add]
    exact HEq.trans h12 hz
  | succ a ih =>
    intro b
    have hstep := kConst00_step hK adj a
    let inner : K.Hom2 (K.comp1 (gfPow adj 1) (gfPow adj a)) (gfPow adj 2) :=
      kCast2 rfl (gfPow_succ_eq hK adj 1).symm (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj a))
    have hst : HEq (kConst00 hK adj (a + 1)) (K.vcomp2 (kMu hK adj) (kCast2 (gfPow_succ_eq hK adj a).symm rfl inner)) := by
      refine HEq.trans hstep (heq_kVcomp2 rfl rfl rfl HEq.rfl ?_)
      exact HEq.trans (kCast2_heq _ _ _) (HEq.trans (kCast2_heq _ _ _).symm (kCast2_heq _ _ _).symm)
    have hi1 := hK.hcomp2_vcomp2 (kMu hK adj) (kCast2 (gfPow_succ_eq hK adj a).symm rfl inner)
      (K.id2 (gfPow adj 1)) (kConst00 hK adj b)
    rw [hK.vcomp2_id_left] at hi1
    have hsrc : K.comp1 (gfPow adj 1) (gfPow adj (a + b)) = gfPow adj (a + 1 + b) := by
      rw [show a + 1 + b = a + b + 1 from by omega, gfPow_succ_eq hK adj (a + b)]
    have hdec1 : HEq (K.hcomp2 (kConst00 hK adj (a + 1)) (kConst00 hK adj b))
        (K.vcomp2 (kCast2 (gfPow_add hK adj 2 1).symm (gfPow_add hK adj 1 1).symm
            (K.hcomp2 (kMu hK adj) (K.id2 (gfPow adj 1))))
          (kCast2 hsrc (gfPow_add hK adj 1 2).symm
            (K.hcomp2 (K.id2 (gfPow adj 1))
              (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
                (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b)))))) := by
      have hhi2 := heq_kHcomp2 rfl rfl rfl rfl hst (HEq.rfl : HEq (kConst00 hK adj b) (kConst00 hK adj b))
      refine HEq.trans hhi2 (HEq.trans (heq_of_eq hi1) ?_)
      refine heq_kVcomp2 (gfPow_add hK adj (a + 1) b).symm (gfPow_add hK adj 2 1).symm
        (gfPow_add hK adj 1 1).symm (kCast2_heq _ _ _).symm ?_
      refine HEq.trans (heq_kHcomp2 (gfPow_succ_eq hK adj a) rfl rfl rfl (kCast2_heq _ _ _) HEq.rfl) ?_
      refine HEq.trans (heq_kHcomp2 rfl (gfPow_succ_eq hK adj 1) rfl rfl (kCast2_heq _ _ _) HEq.rfl) ?_
      refine HEq.trans (hK.hcomp2_assoc (K.id2 (gfPow adj 1)) (kConst00 hK adj a) (kConst00 hK adj b)) ?_
      exact HEq.trans (heq_kHcomp2 rfl rfl (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
        HEq.rfl (kCast2_heq _ _ _).symm) (kCast2_heq _ _ _).symm
    have hL : HEq (K.vcomp2 (kMu hK adj)
        (kCast2 (gfPow_add hK adj (a + 1) b).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (kConst00 hK adj (a + 1)) (kConst00 hK adj b))))
        (K.vcomp2 (K.vcomp2 (kMu hK adj)
          (kCast2 (gfPow_add hK adj 2 1).symm (gfPow_add hK adj 1 1).symm
            (K.hcomp2 (kMu hK adj) (K.id2 (gfPow adj 1)))))
          (kCast2 hsrc (gfPow_add hK adj 1 2).symm
            (K.hcomp2 (K.id2 (gfPow adj 1))
              (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
                (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b)))))) := by
      rw [hK.vcomp2_assoc]
      exact heq_kVcomp2 rfl rfl rfl HEq.rfl (HEq.trans (kCast2_heq _ _ _) hdec1)
    have hmid : HEq (K.vcomp2 (K.vcomp2 (kMu hK adj)
        (kCast2 (gfPow_add hK adj 1 2).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj))))
        (kCast2 hsrc (gfPow_add hK adj 1 2).symm
          (K.hcomp2 (K.id2 (gfPow adj 1))
            (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
              (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b))))))
        (kConst00 hK adj (a + 1 + b)) := by
      rw [hK.vcomp2_assoc]
      have hi2 := hK.hcomp2_vcomp2 (K.id2 (gfPow adj 1)) (K.id2 (gfPow adj 1)) (kMu hK adj)
        (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b)))
      rw [hK.vcomp2_id_left] at hi2
      have hvc : HEq (K.vcomp2 (kCast2 (gfPow_add hK adj 1 2).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj)))
          (kCast2 hsrc (gfPow_add hK adj 1 2).symm
            (K.hcomp2 (K.id2 (gfPow adj 1))
              (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
                (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b))))))
          (kCast2 (gfPow_succ_eq hK adj (a + b)).symm (gfPow_succ_eq hK adj 1).symm
            (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj (a + b)))) := by
        refine HEq.trans (heq_kVcomp2 hsrc.symm (gfPow_add hK adj 1 2) (gfPow_succ_eq hK adj 1)
          (kCast2_heq _ _ _) (kCast2_heq _ _ _)) ?_
        refine HEq.trans (heq_of_eq hi2.symm) ?_
        exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (ih b)) (kCast2_heq _ _ _).symm
      refine HEq.trans (heq_kVcomp2 (congrArg (gfPow adj) (by omega)) rfl rfl HEq.rfl hvc) ?_
      have hsw : HEq (kConst00 hK adj (a + b + 1)) (kConst00 hK adj (a + 1 + b)) := by
        rw [show a + 1 + b = a + b + 1 from by omega]
      exact HEq.trans (kConst00_step hK adj (a + b)).symm hsw
    exact HEq.trans hL (HEq.trans (heq_kVcomp2 rfl rfl rfl (kMu_assoc hK adj) HEq.rfl) hmid)

private def kConst01 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (c : Nat) : K.Hom2 (kMap1 adj .zero .one c) (kMap1 adj .zero .one 0) :=
  K.vcomp2 (kEpsF hK adj)
    (kCast2 (kMap1_01_eq hK adj c).symm (kMap1_01_eq hK adj 1).symm
      (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj c)))

private def kConst10 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (d : Nat) : K.Hom2 (kMap1 adj .one .zero d) (kMap1 adj .one .zero 0) :=
  K.vcomp2 (kGEps hK adj)
    (kCast2 (kMap1_10_eq hK adj d).symm (kMap1_10_eq hK adj 1).symm
      (K.hcomp2 (kConst00 hK adj d) (K.id2 adj.G)))

private lemma kConst01_zero {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kConst01 hK adj 0) (K.id2 adj.F) := by
  dsimp only [kConst01, kConst00]
  refine HEq.trans ?_ (kEpsF_eta_heq hK adj)
  refine heq_kVcomp2 ?_ ?_ rfl HEq.rfl ?_
  · exact (kMap1_01_eq hK adj 0).trans (kMap1_comp hK adj .zero .zero .one 0 0).symm
  · rfl
  · exact HEq.trans (kCast2_heq _ _ _) (kCast2_heq _ _ _).symm

private lemma kConst10_zero {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kConst10 hK adj 0) (K.id2 adj.G) := by
  dsimp only [kConst10, kConst00]
  refine HEq.trans ?_ (kGEps_eta_heq hK adj)
  refine heq_kVcomp2 ?_ ?_ rfl HEq.rfl ?_
  · exact (kMap1_10_eq hK adj 0).trans (kMap1_comp hK adj .one .zero .zero 0 0).symm
  · rfl
  · exact HEq.trans (kCast2_heq _ _ _) (kCast2_heq _ _ _).symm

private lemma kConst01_hcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (a b : Nat) :
    HEq (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one a b).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (kConst01 hK adj a) (kConst00 hK adj b))))
      (kConst01 hK adj (a + b)) := by
  let cA : K.Hom2 (kMap1 adj .zero .one a) (kMap1 adj .zero .one 1) :=
    kCast2 (kMap1_01_eq hK adj a).symm (kMap1_01_eq hK adj 1).symm
      (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj a))
  have hcA : kConst01 hK adj a = K.vcomp2 (kEpsF hK adj) cA := rfl
  have hi1 := hK.hcomp2_vcomp2 (kEpsF hK adj) cA (K.id2 (gfPow adj 1)) (kConst00 hK adj b)
  rw [hK.vcomp2_id_left] at hi1
  have h1 : HEq (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one a b).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (kConst01 hK adj a) (kConst00 hK adj b))))
      (K.vcomp2 (K.vcomp2 (kEpsF hK adj)
        (kCast2 (kMap1_comp hK adj .zero .zero .one 1 1).symm
          (kMap1_comp hK adj .zero .zero .one 0 1).symm
          (K.hcomp2 (kEpsF hK adj) (K.id2 (gfPow adj 1)))))
        (kCast2 (kMap1_comp hK adj .zero .zero .one a b).symm
          (kMap1_comp hK adj .zero .zero .one 1 1).symm
          (K.hcomp2 cA (kConst00 hK adj b)))) := by
    rw [hK.vcomp2_assoc]
    refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
    refine HEq.trans (kCast2_heq _ _ _) ?_
    refine HEq.trans (heq_of_eq (hcA ▸ hi1)) ?_
    exact heq_kVcomp2 (kMap1_comp hK adj .zero .zero .one a b).symm
      (kMap1_comp hK adj .zero .zero .one 1 1).symm
      (kMap1_comp hK adj .zero .zero .one 0 1).symm
      (kCast2_heq _ _ _).symm (kCast2_heq _ _ _).symm
  have hmu := heq_kVcomp2 rfl rfl rfl (kEpsF_mu hK adj)
    (HEq.rfl : HEq (kCast2 (kMap1_comp hK adj .zero .zero .one a b).symm
        (kMap1_comp hK adj .zero .zero .one 1 1).symm
        (K.hcomp2 cA (kConst00 hK adj b))) _)
  have h2 := hK.hcomp2_vcomp2 (K.id2 adj.F) (K.id2 adj.F) (kMu hK adj)
    (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
      (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b)))
  rw [hK.vcomp2_id_left] at h2
  have hrhs : HEq (K.vcomp2 (K.vcomp2 (kEpsF hK adj)
      (kCast2 (kMap1_comp hK adj .zero .zero .one 0 2).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (K.id2 adj.F) (kMu hK adj))))
      (kCast2 (kMap1_comp hK adj .zero .zero .one a b).symm
        (kMap1_comp hK adj .zero .zero .one 1 1).symm
        (K.hcomp2 cA (kConst00 hK adj b))))
      (kConst01 hK adj (a + b)) := by
    rw [hK.vcomp2_assoc]
    have hbot : HEq (K.vcomp2
        (kCast2 (kMap1_comp hK adj .zero .zero .one 0 2).symm
          (kMap1_comp hK adj .zero .zero .one 0 1).symm
          (K.hcomp2 (K.id2 adj.F) (kMu hK adj)))
        (kCast2 (kMap1_comp hK adj .zero .zero .one a b).symm
          (kMap1_comp hK adj .zero .zero .one 1 1).symm
          (K.hcomp2 cA (kConst00 hK adj b))))
        (kCast2 (kMap1_01_eq hK adj (a + b)).symm (kMap1_01_eq hK adj 1).symm
          (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj (a + b)))) := by
      have hcA2 : HEq (K.hcomp2 cA (kConst00 hK adj b))
          (K.hcomp2 (K.id2 adj.F) (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
            (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b)))) := by
        refine HEq.trans (heq_kHcomp2 (kMap1_01_eq hK adj a) (kMap1_01_eq hK adj 1) rfl rfl
          (kCast2_heq _ _ _) HEq.rfl) ?_
        refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.F) (kConst00 hK adj a) (kConst00 hK adj b)) ?_
        exact heq_kHcomp2 rfl rfl (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
          HEq.rfl (kCast2_heq _ _ _).symm
      refine HEq.trans (heq_kVcomp2 ?_ ?_ ?_ (kCast2_heq _ _ _) (HEq.trans (kCast2_heq _ _ _) hcA2)) ?_
      · exact kMap1_01_eq hK adj (a + b)
      · exact (kMap1_comp hK adj .zero .zero .one 0 2).symm
      · exact (kMap1_comp hK adj .zero .zero .one 0 1).symm.trans (kMap1_01_eq hK adj 1)
      refine HEq.trans (heq_of_eq h2.symm) ?_
      exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (kConst00_hcomp hK adj a b))
        (kCast2_heq _ _ _).symm
    exact heq_kVcomp2 rfl rfl rfl HEq.rfl hbot
  exact HEq.trans h1 (HEq.trans hmu hrhs)

private lemma kConst10_hcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (a b : Nat) :
    HEq (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero a b).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (kConst00 hK adj a) (kConst10 hK adj b))))
      (kConst10 hK adj (a + b)) := by
  let cB : K.Hom2 (kMap1 adj .one .zero b) (kMap1 adj .one .zero 1) :=
    kCast2 (kMap1_10_eq hK adj b).symm (kMap1_10_eq hK adj 1).symm
      (K.hcomp2 (kConst00 hK adj b) (K.id2 adj.G))
  have hcB : kConst10 hK adj b = K.vcomp2 (kGEps hK adj) cB := rfl
  have hi1 := hK.hcomp2_vcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj a) (kGEps hK adj) cB
  rw [hK.vcomp2_id_left] at hi1
  have h1 : HEq (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero a b).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (kConst00 hK adj a) (kConst10 hK adj b))))
      (K.vcomp2 (K.vcomp2 (kGEps hK adj)
        (kCast2 (kMap1_comp hK adj .one .zero .zero 1 1).symm
          (kMap1_comp hK adj .one .zero .zero 1 0).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kGEps hK adj))))
        (kCast2 (kMap1_comp hK adj .one .zero .zero a b).symm
          (kMap1_comp hK adj .one .zero .zero 1 1).symm
          (K.hcomp2 (kConst00 hK adj a) cB))) := by
    rw [hK.vcomp2_assoc]
    refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
    refine HEq.trans (kCast2_heq _ _ _) ?_
    refine HEq.trans (heq_of_eq (hcB ▸ hi1)) ?_
    exact heq_kVcomp2 (kMap1_comp hK adj .one .zero .zero a b).symm
      (kMap1_comp hK adj .one .zero .zero 1 1).symm
      (kMap1_comp hK adj .one .zero .zero 1 0).symm
      (kCast2_heq _ _ _).symm (kCast2_heq _ _ _).symm
  have hmu := heq_kVcomp2 rfl rfl rfl (kGEps_mu hK adj).symm
    (HEq.rfl : HEq (kCast2 (kMap1_comp hK adj .one .zero .zero a b).symm
        (kMap1_comp hK adj .one .zero .zero 1 1).symm
        (K.hcomp2 (kConst00 hK adj a) cB)) _)
  have h2 := hK.hcomp2_vcomp2 (kMu hK adj)
    (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
      (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b)))
    (K.id2 adj.G) (K.id2 adj.G)
  rw [hK.vcomp2_id_left] at h2
  have hrhs : HEq (K.vcomp2 (K.vcomp2 (kGEps hK adj)
      (kCast2 (kMap1_comp hK adj .one .zero .zero 2 0).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (kMu hK adj) (K.id2 adj.G))))
      (kCast2 (kMap1_comp hK adj .one .zero .zero a b).symm
        (kMap1_comp hK adj .one .zero .zero 1 1).symm
        (K.hcomp2 (kConst00 hK adj a) cB)))
      (kConst10 hK adj (a + b)) := by
    rw [hK.vcomp2_assoc]
    have hbot : HEq (K.vcomp2
        (kCast2 (kMap1_comp hK adj .one .zero .zero 2 0).symm
          (kMap1_comp hK adj .one .zero .zero 1 0).symm
          (K.hcomp2 (kMu hK adj) (K.id2 adj.G)))
        (kCast2 (kMap1_comp hK adj .one .zero .zero a b).symm
          (kMap1_comp hK adj .one .zero .zero 1 1).symm
          (K.hcomp2 (kConst00 hK adj a) cB)))
        (kCast2 (kMap1_10_eq hK adj (a + b)).symm (kMap1_10_eq hK adj 1).symm
          (K.hcomp2 (kConst00 hK adj (a + b)) (K.id2 adj.G))) := by
      have hcB2 : HEq (K.hcomp2 (kConst00 hK adj a) cB)
          (K.hcomp2 (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
            (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b))) (K.id2 adj.G)) := by
        refine HEq.trans (heq_kHcomp2 rfl rfl (kMap1_10_eq hK adj b) (kMap1_10_eq hK adj 1)
          HEq.rfl (kCast2_heq _ _ _)) ?_
        refine HEq.trans (hK.hcomp2_assoc (kConst00 hK adj a) (kConst00 hK adj b) (K.id2 adj.G)).symm ?_
        exact heq_kHcomp2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm rfl rfl
          (kCast2_heq _ _ _).symm HEq.rfl
      refine HEq.trans (heq_kVcomp2 ?_ ?_ ?_ (kCast2_heq _ _ _) (HEq.trans (kCast2_heq _ _ _) hcB2)) ?_
      · exact kMap1_10_eq hK adj (a + b)
      · exact (kMap1_comp hK adj .one .zero .zero 2 0).symm
      · exact (kMap1_comp hK adj .one .zero .zero 1 0).symm.trans (kMap1_10_eq hK adj 1)
      refine HEq.trans (heq_of_eq h2.symm) ?_
      exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl (kConst00_hcomp hK adj a b) HEq.rfl)
        (kCast2_heq _ _ _).symm
    exact heq_kVcomp2 rfl rfl rfl HEq.rfl hbot
  exact HEq.trans h1 (HEq.trans hmu hrhs)

private lemma kConst10_01_hcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (d c : Nat) :
    HEq (K.hcomp2 (kConst10 hK adj d) (kConst01 hK adj c))
      (kConst00 hK adj (d + c + 1)) := by
  let cD : K.Hom2 (kMap1 adj .one .zero d) (kMap1 adj .one .zero 1) :=
    kCast2 (kMap1_10_eq hK adj d).symm (kMap1_10_eq hK adj 1).symm
      (K.hcomp2 (kConst00 hK adj d) (K.id2 adj.G))
  let cC : K.Hom2 (kMap1 adj .zero .one c) (kMap1 adj .zero .one 1) :=
    kCast2 (kMap1_01_eq hK adj c).symm (kMap1_01_eq hK adj 1).symm
      (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj c))
  have hi1 := hK.hcomp2_vcomp2 (kGEps hK adj) cD (kEpsF hK adj) cC
  have hmid : HEq (K.hcomp2 (kGEps hK adj) (kEpsF hK adj))
      (K.vcomp2 (kMu hK adj)
        (kCast2 (gfPow_add hK adj 1 2).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj)))) := by
    have hi2 := hK.hcomp2_vcomp2 (kGEps hK adj) (K.id2 (kMap1 adj .one .zero 1))
      (K.id2 (kMap1 adj .zero .one 0)) (kEpsF hK adj)
    rw [hK.vcomp2_id_right, hK.vcomp2_id_left] at hi2
    refine HEq.trans (heq_of_eq hi2) ?_
    have hid : HEq (K.hcomp2 (K.id2 (kMap1 adj .one .zero 1)) (kEpsF hK adj))
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj)) := by
      have hid1 : HEq (K.id2 (kMap1 adj .one .zero 1))
          (K.hcomp2 (K.id2 (gfPow adj 1)) (K.id2 adj.G)) := by
        refine HEq.trans (heq_kId2 (kMap1_10_eq hK adj 1)) ?_
        exact heq_of_eq (hK.hcomp2_id2 (gfPow adj 1) adj.G).symm
      refine HEq.trans (heq_kHcomp2 ?_ ?_ rfl rfl hid1 HEq.rfl) ?_
      · exact (kMap1_10_eq hK adj 1).symm
      · exact (kMap1_10_eq hK adj 1).symm
      refine HEq.trans (hK.hcomp2_assoc (K.id2 (gfPow adj 1)) (K.id2 adj.G) (kEpsF hK adj)) ?_
      refine heq_kHcomp2 rfl rfl ?_ ?_ HEq.rfl (kMu_heq_gEpsF hK adj).symm
      · exact (kMap1_comp hK adj .zero .one .zero 0 1).symm.trans (by dsimp [adjComp1]; rfl)
      · exact (kMap1_comp hK adj .zero .one .zero 0 0).symm
    refine heq_kVcomp2 ?_ ?_ ?_ (kMu_heq_gEpsF_f hK adj).symm (HEq.trans hid (kCast2_heq _ _ _).symm)
    · exact (kMap1_comp hK adj .zero .one .zero 1 1).symm
    · exact (kMap1_comp hK adj .zero .one .zero 1 0).symm
    · exact (kMap1_comp hK adj .zero .one .zero 0 0).symm.trans (by dsimp [adjComp1]; rfl)
  have hbot : HEq (K.hcomp2 cD cC)
      (K.hcomp2 (kConst00 hK adj d)
        (kCast2 (gfPow_succ_eq hK adj c).symm (gfPow_succ_eq hK adj 1).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj c)))) := by
    refine HEq.trans (heq_kHcomp2 (kMap1_10_eq hK adj d) (kMap1_10_eq hK adj 1)
      (kMap1_01_eq hK adj c) (kMap1_01_eq hK adj 1)
      (kCast2_heq _ _ _) (kCast2_heq _ _ _)) ?_
    refine HEq.trans (hK.hcomp2_assoc (kConst00 hK adj d) (K.id2 adj.G)
      (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj c))) ?_
    have hr : HEq (K.hcomp2 (K.id2 adj.G) (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj c)))
        (kCast2 (gfPow_succ_eq hK adj c).symm (gfPow_succ_eq hK adj 1).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj c))) := by
      refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.G) (K.id2 adj.F) (kConst00 hK adj c)).symm ?_
      refine HEq.trans (heq_kHcomp2 (hK.comp1_id_right _).symm (hK.comp1_id_right _).symm rfl rfl
        (HEq.trans (heq_of_eq (hK.hcomp2_id2 adj.G adj.F))
          (heq_kId2 (hK.comp1_id_right (K.comp1 adj.G adj.F)).symm))
        HEq.rfl) ?_
      exact (kCast2_heq _ _ _).symm
    refine heq_kHcomp2 rfl rfl ?_ ?_ HEq.rfl hr
    · dsimp [gfPow]; rw [hK.comp1_assoc]
    · dsimp [gfPow]; rw [hK.comp1_assoc, hK.comp1_id_right]; exact (hK.comp1_assoc _ _ _).symm
  have hcomb : HEq (K.hcomp2 (kConst10 hK adj d) (kConst01 hK adj c))
      (K.vcomp2 (kMu hK adj)
        (kCast2 (gfPow_add hK adj d (c + 1)).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (kConst00 hK adj d) (kConst00 hK adj (c + 1))))) := by
    have h1 : HEq (K.hcomp2 (kConst10 hK adj d) (kConst01 hK adj c))
        (K.vcomp2 (K.vcomp2 (kMu hK adj)
            (kCast2 (gfPow_add hK adj 1 2).symm (gfPow_add hK adj 1 1).symm
              (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj))))
          (kCast2 (gfPow_add hK adj d (c + 1)).symm (gfPow_add hK adj 1 2).symm
            (K.hcomp2 (kConst00 hK adj d)
              (kCast2 (gfPow_succ_eq hK adj c).symm (gfPow_succ_eq hK adj 1).symm
                (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj c)))))) := by
      refine HEq.trans (heq_of_eq hi1) ?_
      refine heq_kVcomp2 ?_ ?_ ?_ hmid (HEq.trans hbot (kCast2_heq _ _ _).symm)
      · exact (kMap1_comp hK adj .zero .one .zero d c).symm.trans (congrArg (gfPow adj) (by dsimp [adjComp1]; omega))
      · exact (kMap1_comp hK adj .zero .one .zero 1 1).symm
      · exact (kMap1_comp hK adj .zero .one .zero 0 0).symm
    have hi2 := hK.hcomp2_vcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj d) (kMu hK adj)
      (kCast2 (gfPow_succ_eq hK adj c).symm (gfPow_succ_eq hK adj 1).symm
        (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj c)))
    rw [hK.vcomp2_id_left] at hi2
    refine HEq.trans h1 ?_
    rw [hK.vcomp2_assoc]
    refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
    have hbot2 : HEq (K.vcomp2
        (kCast2 (gfPow_add hK adj 1 2).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (K.id2 (gfPow adj 1)) (kMu hK adj)))
        (kCast2 (gfPow_add hK adj d (c + 1)).symm (gfPow_add hK adj 1 2).symm
          (K.hcomp2 (kConst00 hK adj d)
            (kCast2 (gfPow_succ_eq hK adj c).symm (gfPow_succ_eq hK adj 1).symm
              (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj c))))))
        (kCast2 (gfPow_add hK adj d (c + 1)).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (kConst00 hK adj d) (kConst00 hK adj (c + 1)))) := by
      refine HEq.trans (heq_kVcomp2 ?_ ?_ ?_ (kCast2_heq _ _ _) (kCast2_heq _ _ _)) ?_
      · exact gfPow_add hK adj d (c + 1)
      · exact gfPow_add hK adj 1 2
      · exact gfPow_add hK adj 1 1
      refine HEq.trans (heq_of_eq hi2.symm) ?_
      exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (kConst00_step hK adj c).symm)
        (kCast2_heq _ _ _).symm
    exact hbot2
  have hadd : HEq (kConst00 hK adj (d + (c + 1))) (kConst00 hK adj (d + c + 1)) := by
    rw [Nat.add_assoc]
  exact HEq.trans hcomb (HEq.trans (kConst00_hcomp hK adj d (c + 1)) hadd)

private def kConst11_zero {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (m' : Nat) : K.Hom2 (kMap1 adj .one .one (m' + 1)) (kMap1 adj .one .one 0) :=
  K.vcomp2 adj.eps
    (kCast2 (congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj m')) rfl
      (K.hcomp2 (K.id2 adj.F) (kConst10 hK adj m')))

private lemma kEps_const01_const10 {K : Strict3CatData} (hK : IsStrict3Cat K)
    (adj : AdjunctionIn K) (a b : Nat) :
    HEq (K.vcomp2 adj.eps
      (kCast2 (kMap1_comp hK adj .one .zero .one a b).symm rfl
        (K.hcomp2 (kConst01 hK adj a) (kConst10 hK adj b))))
      (kConst11_zero hK adj (a + b)) := by
  let cA : K.Hom2 (kMap1 adj .zero .one a) (kMap1 adj .zero .one 1) :=
    kCast2 (kMap1_01_eq hK adj a).symm (kMap1_01_eq hK adj 1).symm
      (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj a))
  let cB : K.Hom2 (kMap1 adj .one .zero b) (kMap1 adj .one .zero 1) :=
    kCast2 (kMap1_10_eq hK adj b).symm (kMap1_10_eq hK adj 1).symm
      (K.hcomp2 (kConst00 hK adj b) (K.id2 adj.G))
  have hcA : kConst01 hK adj a = K.vcomp2 (kEpsF hK adj) cA := rfl
  have hcB : kConst10 hK adj b = K.vcomp2 (kGEps hK adj) cB := rfl
  have hi1 := hK.hcomp2_vcomp2 (kEpsF hK adj) cA (kGEps hK adj) cB
  have hi2 := hK.hcomp2_vcomp2 (kEpsF hK adj) (K.id2 (kMap1 adj .zero .one 1))
    (K.id2 (kMap1 adj .one .zero 0)) (kGEps hK adj)
  rw [hK.vcomp2_id_right, hK.vcomp2_id_left] at hi2
  let kCastGEps : K.Hom2 (kMap1 adj .one .zero 2) (kMap1 adj .one .zero 1) :=
    kCast2 (kMap1_comp hK adj .one .zero .zero 1 1).symm
      (kMap1_comp hK adj .one .zero .zero 1 0).symm
      (K.hcomp2 (K.id2 (gfPow adj 1)) (kGEps hK adj))
  have hfg2 : K.comp1 adj.F (kMap1 adj .one .zero 1) = K.comp1 (kMap1 adj .zero .one 1) adj.G := by
    rw [kMap1_10_eq hK adj 1, kMap1_01_eq hK adj 1, hK.comp1_assoc]
  have hfg3 : K.comp1 adj.F (kMap1 adj .one .zero 2) = kMap1 adj .one .one 3 :=
    congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj 2)
  have hfg3_11 : K.comp1 adj.F (kMap1 adj .one .zero 2) =
      K.comp1 (kMap1 adj .zero .one 1) (kMap1 adj .one .zero 1) :=
    hfg3.trans (kMap1_comp hK adj .one .zero .one 1 1)
  have hmid : HEq (K.vcomp2 adj.eps (kCast2 (kMap1_comp hK adj .one .zero .one 1 1).symm rfl
      (K.hcomp2 (kEpsF hK adj) (kGEps hK adj))))
      (K.vcomp2 adj.eps (kCast2 hfg3 rfl
        (K.hcomp2 (K.id2 adj.F) (K.vcomp2 (kGEps hK adj)
          (kCast2 (kMap1_10_eq hK adj 2).symm (kMap1_10_eq hK adj 1).symm
            (K.hcomp2 (kMu hK adj) (K.id2 adj.G))))))) := by
    have hsplit : HEq (K.hcomp2 (kEpsF hK adj) (kGEps hK adj))
        (K.vcomp2 (K.hcomp2 (kEpsF hK adj) (K.id2 adj.G))
          (kCast2 hfg3_11 hfg2 (K.hcomp2 (K.id2 adj.F) kCastGEps))) := by
      refine HEq.trans (heq_of_eq hi2) ?_
      refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
      have hid1 : HEq (K.id2 (kMap1 adj .zero .one 1))
          (K.hcomp2 (K.id2 adj.F) (K.id2 (gfPow adj 1))) :=
        heq_of_eq (hK.hcomp2_id2 adj.F (gfPow adj 1)).symm
      refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl hid1 HEq.rfl) ?_
      refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.F) (K.id2 (gfPow adj 1)) (kGEps hK adj)) ?_
      dsimp only [kCastGEps]
      refine HEq.trans (heq_kHcomp2 rfl rfl ?_ ?_ HEq.rfl (kCast2_heq _ _ _).symm)
        (kCast2_heq _ _ _).symm
      · exact (kMap1_comp hK adj .one .zero .zero 1 1).symm
      · exact (kMap1_comp hK adj .one .zero .zero 1 0).symm
    have hL1 : HEq (K.vcomp2 adj.eps (kCast2 (kMap1_comp hK adj .one .zero .one 1 1).symm rfl
        (K.hcomp2 (kEpsF hK adj) (kGEps hK adj))))
        (K.vcomp2 (K.vcomp2 adj.eps (kCast2 rfl rfl (K.hcomp2 (kEpsF hK adj) (K.id2 adj.G))))
          (kCast2 (kMap1_comp hK adj .one .zero .one 1 1).symm rfl
            (kCast2 hfg3_11 hfg2 (K.hcomp2 (K.id2 adj.F) kCastGEps)))) := by
      rw [hK.vcomp2_assoc]
      refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
      refine HEq.trans (kCast2_heq _ _ _) (HEq.trans hsplit ?_)
      exact heq_kVcomp2 (kMap1_comp hK adj .one .zero .one 1 1).symm rfl rfl
        (kCast2_heq _ _ _).symm (kCast2_heq _ _ _).symm
    let innerMid : K.Hom2 (kMap1 adj .one .one 3) (K.comp1 adj.F (kMap1 adj .one .zero 1)) :=
      kCast2 hfg3 rfl (K.hcomp2 (K.id2 adj.F) kCastGEps)
    have hsw : HEq (K.vcomp2 (K.vcomp2 adj.eps (kCast2 rfl rfl (K.hcomp2 (kEpsF hK adj) (K.id2 adj.G))))
          (kCast2 (kMap1_comp hK adj .one .zero .one 1 1).symm rfl
            (kCast2 hfg3_11 hfg2 (K.hcomp2 (K.id2 adj.F) kCastGEps))))
        (K.vcomp2 (K.vcomp2 adj.eps (kCast2 rfl rfl (K.hcomp2 (K.id2 adj.F) (kGEps hK adj))))
          innerMid) :=
      heq_kVcomp2 rfl hfg2.symm rfl (kEps_epsF_gEps hK adj)
        (HEq.trans (kCast2_heq _ _ _) (HEq.trans (kCast2_heq _ _ _) (kCast2_heq _ _ _).symm))
    have hi3 := hK.hcomp2_vcomp2 (K.id2 adj.F) (K.id2 adj.F) (kGEps hK adj) kCastGEps
    rw [hK.vcomp2_id_left] at hi3
    have hR1 : HEq (K.vcomp2 (K.vcomp2 adj.eps (kCast2 rfl rfl (K.hcomp2 (K.id2 adj.F) (kGEps hK adj))))
          innerMid)
        (K.vcomp2 adj.eps (kCast2 hfg3 rfl
          (K.hcomp2 (K.id2 adj.F) (K.vcomp2 (kGEps hK adj)
            (kCast2 (kMap1_10_eq hK adj 2).symm (kMap1_10_eq hK adj 1).symm
              (K.hcomp2 (kMu hK adj) (K.id2 adj.G))))))) := by
      rw [hK.vcomp2_assoc]
      refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
      have hv : HEq (K.vcomp2 (kCast2 rfl rfl (K.hcomp2 (K.id2 adj.F) (kGEps hK adj))) innerMid)
          (K.hcomp2 (K.id2 adj.F) (K.vcomp2 (kGEps hK adj) kCastGEps)) := by
        refine HEq.trans (heq_kVcomp2 hfg3.symm rfl rfl (kCast2_heq _ _ _) (kCast2_heq _ _ _))
          (heq_of_eq hi3.symm)
      refine HEq.trans hv ?_
      refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl ?_) (kCast2_heq _ _ _).symm
      refine HEq.trans (kGEps_mu hK adj).symm ?_
      exact heq_kVcomp2 rfl rfl rfl HEq.rfl
        (HEq.trans (kCast2_heq _ _ _) (kCast2_heq _ _ _).symm)
    exact HEq.trans hL1 (HEq.trans hsw hR1)
  have hL : HEq (K.vcomp2 adj.eps
      (kCast2 (kMap1_comp hK adj .one .zero .one a b).symm rfl
        (K.hcomp2 (kConst01 hK adj a) (kConst10 hK adj b))))
      (K.vcomp2 (K.vcomp2 adj.eps (kCast2 (kMap1_comp hK adj .one .zero .one 1 1).symm rfl
          (K.hcomp2 (kEpsF hK adj) (kGEps hK adj))))
        (kCast2 (kMap1_comp hK adj .one .zero .one a b).symm
          (kMap1_comp hK adj .one .zero .one 1 1).symm
          (K.hcomp2 cA cB))) := by
    rw [hK.vcomp2_assoc]
    refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
    refine HEq.trans (kCast2_heq _ _ _) ?_
    refine HEq.trans (heq_of_eq (hcA ▸ hcB ▸ hi1)) ?_
    exact heq_kVcomp2 (kMap1_comp hK adj .one .zero .one a b).symm
      (kMap1_comp hK adj .one .zero .one 1 1).symm rfl
      (kCast2_heq _ _ _).symm (kCast2_heq _ _ _).symm
  have hAB1 : K.comp1 (gfPow adj a) (K.comp1 (gfPow adj b) adj.G) = kMap1 adj .one .zero (a + b) :=
    (hK.comp1_assoc _ _ _).symm.trans (congrArg (fun z => K.comp1 z adj.G) (gfPow_add hK adj a b).symm) |>.trans
      (kMap1_10_eq hK adj (a + b)).symm
  have hAB2 : K.comp1 (gfPow adj 1) (K.comp1 (gfPow adj 1) adj.G) = kMap1 adj .one .zero 2 :=
    (hK.comp1_assoc _ _ _).symm.trans (congrArg (fun z => K.comp1 z adj.G) (gfPow_add hK adj 1 1).symm) |>.trans
      (kMap1_10_eq hK adj 2).symm
  have hcAB : HEq (K.hcomp2 cA cB)
      (K.hcomp2 (K.id2 adj.F)
        (kCast2 (kMap1_10_eq hK adj (a + b)).symm (kMap1_10_eq hK adj 2).symm
          (K.hcomp2 (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
            (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b))) (K.id2 adj.G)))) := by
    refine HEq.trans (heq_kHcomp2 (kMap1_01_eq hK adj a) (kMap1_01_eq hK adj 1)
      (kMap1_10_eq hK adj b) (kMap1_10_eq hK adj 1)
      (kCast2_heq _ _ _) (kCast2_heq _ _ _)) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.F) (kConst00 hK adj a)
      (K.hcomp2 (kConst00 hK adj b) (K.id2 adj.G))) ?_
    refine heq_kHcomp2 rfl rfl ?_ ?_ HEq.rfl ?_
    · rw [← hK.comp1_assoc, ← gfPow_add hK adj a b, kMap1_10_eq hK adj (a + b)]
    · rw [← hK.comp1_assoc, ← gfPow_add hK adj 1 1, kMap1_10_eq hK adj 2]
    refine HEq.trans (hK.hcomp2_assoc (kConst00 hK adj a) (kConst00 hK adj b) (K.id2 adj.G)).symm ?_
    exact HEq.trans (heq_kHcomp2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm rfl rfl
      (kCast2_heq _ _ _).symm HEq.rfl) (kCast2_heq _ _ _).symm
  have hcomb : HEq (K.vcomp2 (K.vcomp2 adj.eps (kCast2 hfg3 rfl
        (K.hcomp2 (K.id2 adj.F) (K.vcomp2 (kGEps hK adj)
          (kCast2 (kMap1_10_eq hK adj 2).symm (kMap1_10_eq hK adj 1).symm
            (K.hcomp2 (kMu hK adj) (K.id2 adj.G)))))))
      (kCast2 (kMap1_comp hK adj .one .zero .one a b).symm
        (kMap1_comp hK adj .one .zero .one 1 1).symm
        (K.hcomp2 cA cB)))
      (kConst11_zero hK adj (a + b)) := by
    rw [hK.vcomp2_assoc]
    dsimp only [kConst11_zero]
    refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
    have hi4 := hK.hcomp2_vcomp2 (K.id2 adj.F) (K.id2 adj.F)
      (K.vcomp2 (kGEps hK adj)
        (kCast2 (kMap1_10_eq hK adj 2).symm (kMap1_10_eq hK adj 1).symm
          (K.hcomp2 (kMu hK adj) (K.id2 adj.G))))
      (kCast2 (kMap1_10_eq hK adj (a + b)).symm (kMap1_10_eq hK adj 2).symm
        (K.hcomp2 (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b))) (K.id2 adj.G)))
    rw [hK.vcomp2_id_left] at hi4
    have hbot : HEq (K.vcomp2
        (kCast2 hfg3 rfl
          (K.hcomp2 (K.id2 adj.F) (K.vcomp2 (kGEps hK adj)
            (kCast2 (kMap1_10_eq hK adj 2).symm (kMap1_10_eq hK adj 1).symm
              (K.hcomp2 (kMu hK adj) (K.id2 adj.G))))))
        (kCast2 (kMap1_comp hK adj .one .zero .one a b).symm
          (kMap1_comp hK adj .one .zero .one 1 1).symm
          (K.hcomp2 cA cB)))
        (kCast2 (congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj (a + b))) rfl
          (K.hcomp2 (K.id2 adj.F) (kConst10 hK adj (a + b)))) := by
      refine HEq.trans (heq_kVcomp2 ?_ ?_ rfl (kCast2_heq _ _ _) (HEq.trans (kCast2_heq _ _ _) hcAB)) ?_
      · exact (congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj (a + b))).symm
      · exact hfg3
      refine HEq.trans (heq_of_eq hi4.symm) ?_
      have hgeps : HEq (K.vcomp2 (K.vcomp2 (kGEps hK adj)
            (kCast2 (kMap1_10_eq hK adj 2).symm (kMap1_10_eq hK adj 1).symm
              (K.hcomp2 (kMu hK adj) (K.id2 adj.G))))
            (kCast2 (kMap1_10_eq hK adj (a + b)).symm (kMap1_10_eq hK adj 2).symm
              (K.hcomp2 (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
                (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b))) (K.id2 adj.G))))
          (kConst10 hK adj (a + b)) := by
        rw [hK.vcomp2_assoc]
        dsimp only [kConst10]
        refine heq_kVcomp2 rfl rfl rfl HEq.rfl ?_
        have hi5 := hK.hcomp2_vcomp2 (kMu hK adj)
          (kCast2 (gfPow_add hK adj a b).symm (gfPow_add hK adj 1 1).symm
            (K.hcomp2 (kConst00 hK adj a) (kConst00 hK adj b)))
          (K.id2 adj.G) (K.id2 adj.G)
        rw [hK.vcomp2_id_left] at hi5
        refine HEq.trans (heq_kVcomp2 (kMap1_10_eq hK adj (a + b)) (kMap1_10_eq hK adj 2)
          (kMap1_10_eq hK adj 1) (kCast2_heq _ _ _) (kCast2_heq _ _ _)) ?_
        refine HEq.trans (heq_of_eq hi5.symm) ?_
        exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl (kConst00_hcomp hK adj a b) HEq.rfl)
          (kCast2_heq _ _ _).symm
      exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl hgeps) (kCast2_heq _ _ _).symm
    exact hbot
  exact HEq.trans hL (HEq.trans (heq_kVcomp2 rfl rfl rfl hmid HEq.rfl) hcomb)

private lemma kConst11_zero_const01 {K : Strict3CatData} (hK : IsStrict3Cat K)
    (adj : AdjunctionIn K) (m' c : Nat) :
    HEq (K.hcomp2 (kConst11_zero hK adj m') (kConst01 hK adj c))
      (kConst01 hK adj (m' + 1 + c)) := by
  let cM : K.Hom2 (kMap1 adj .one .one (m' + 1)) (K.comp1 adj.F (kMap1 adj .one .zero 0)) :=
    kCast2 (congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj m')) rfl
      (K.hcomp2 (K.id2 adj.F) (kConst10 hK adj m'))
  have hi := hK.hcomp2_vcomp2 adj.eps cM (K.id2 (kMap1 adj .zero .one 0)) (kConst01 hK adj c)
  rw [hK.vcomp2_id_left] at hi
  have hmid : K.comp1 (K.comp1 adj.F adj.G) (kMap1 adj .zero .one 0) = kMap1 adj .zero .one 1 := by
    rw [kMap1_01_eq hK adj 1]; dsimp [kMap1, gfPow]; rw [hK.comp1_id_right, hK.comp1_assoc]
  refine HEq.trans (heq_of_eq hi) ?_
  dsimp only [kConst01]
  refine heq_kVcomp2 (kMap1_comp hK adj .zero .one .one (m' + 1) c).symm hmid
    (kMap1_comp hK adj .zero .one .one 0 0).symm (kEpsF_core_heq hK adj).symm ?_
  · refine HEq.trans (heq_kHcomp2 (congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj m')).symm rfl rfl rfl
      (kCast2_heq _ _ _) HEq.rfl) ?_
    refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.F) (kConst10 hK adj m') (kConst01 hK adj c)) ?_
    have hadd : HEq (kConst00 hK adj (m' + c + 1)) (kConst00 hK adj (m' + 1 + c)) := by
      rw [show m' + c + 1 = m' + 1 + c from by omega]
    have hgf1 : K.comp1 adj.G adj.F = gfPow adj 1 := (hK.comp1_id_right _).symm
    have hg1 : K.comp1 (kMap1 adj .one .zero m') (kMap1 adj .zero .one c) = gfPow adj (m' + 1 + c) := by
      rw [kMap1_10_eq hK adj m', kMap1_01_eq hK adj c, ← hK.comp1_assoc,
        hK.comp1_assoc (gfPow adj m') adj.G adj.F, hgf1, ← gfPow_add hK adj m' 1,
        ← gfPow_add hK adj (m' + 1) c]
    refine HEq.trans (heq_kHcomp2 rfl rfl hg1 (hK.comp1_id_right _).symm HEq.rfl
      (HEq.trans (kConst10_01_hcomp hK adj m' c) hadd))
      (kCast2_heq (kMap1_01_eq hK adj (m' + 1 + c)).symm (kMap1_01_eq hK adj 1).symm
        (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj (m' + 1 + c)))).symm

private lemma kConst10_const11_zero {K : Strict3CatData} (hK : IsStrict3Cat K)
    (adj : AdjunctionIn K) (d m' : Nat) :
    HEq (K.hcomp2 (kConst10 hK adj d) (kConst11_zero hK adj m'))
      (kConst10 hK adj (d + m' + 1)) := by
  let cB : K.Hom2 (kMap1 adj .one .one (0 + m' + 1)) (K.comp1 adj.F adj.G) :=
    kCast2 (kMap1_comp hK adj .one .zero .one 0 m').symm rfl
      (K.hcomp2 (kConst01 hK adj 0) (kConst10 hK adj m'))
  have h11 : HEq (kConst11_zero hK adj m') (K.vcomp2 adj.eps cB) := by
    have hz : HEq (kConst11_zero hK adj m') (kConst11_zero hK adj (0 + m')) := by
      rw [Nat.zero_add]
    exact HEq.trans hz (kEps_const01_const10 hK adj 0 m').symm
  have hcast : HEq (K.hcomp2 (kConst10 hK adj d) (kConst11_zero hK adj m'))
      (K.hcomp2 (kConst10 hK adj d) (K.vcomp2 adj.eps cB)) :=
    heq_kHcomp2 rfl rfl (by rw [Nat.zero_add]) rfl HEq.rfl h11
  have hi := hK.hcomp2_vcomp2 (K.id2 (kMap1 adj .one .zero 0)) (kConst10 hK adj d) adj.eps cB
  rw [hK.vcomp2_id_left] at hi
  refine HEq.trans hcast (HEq.trans (heq_of_eq hi) ?_)
  have hfin : HEq (kConst10 hK adj (d + 0 + 1 + m')) (kConst10 hK adj (d + m' + 1)) := by
    rw [show d + 0 + 1 + m' = d + m' + 1 from by omega]
  have hf : K.comp1 (kMap1 adj .one .zero d) (kMap1 adj .one .one (0 + m' + 1)) =
      kMap1 adj .one .zero (d + 0 + 1 + m') := by
    rw [← kMap1_comp hK adj .one .one .zero d (0 + m' + 1)]
    congr 1; dsimp [adjComp1]; omega
  have hg : K.comp1 (kMap1 adj .one .zero 0) (K.comp1 adj.F adj.G) = kMap1 adj .one .zero 1 := by
    rw [kMap1_10_eq hK adj 1]; dsimp [kMap1, gfPow]; rw [hK.comp1_id_right, hK.comp1_assoc]
  refine HEq.trans ?_ (HEq.trans (kConst10_hcomp hK adj (d + 0 + 1) m') hfin)
  refine heq_kVcomp2 hf hg (kMap1_comp hK adj .one .one .zero 0 0).symm ?_ ?_
  · exact (kGEps_core_heq hK adj).symm
  · refine HEq.trans (heq_kHcomp2 rfl rfl (kMap1_comp hK adj .one .zero .one 0 m') rfl HEq.rfl (kCast2_heq _ _ _)) ?_
    refine HEq.trans (hK.hcomp2_assoc (kConst10 hK adj d) (kConst01 hK adj 0) (kConst10 hK adj m')).symm ?_
    have hl1 : K.comp1 (kMap1 adj .one .zero d) (kMap1 adj .zero .one 0) =
        gfPow adj (d + 0 + 1) := by
      rw [← kMap1_comp hK adj .zero .one .zero d 0]; rfl
    have hl2 : K.comp1 (kMap1 adj .one .zero 0) (kMap1 adj .zero .one 0) = gfPow adj 1 := by
      rw [← kMap1_comp hK adj .zero .one .zero 0 0]; rfl
    exact HEq.trans (heq_kHcomp2 hl1 hl2 rfl rfl (kConst10_01_hcomp hK adj d 0) HEq.rfl)
      (kCast2_heq _ _ _).symm

private lemma kConst11_zero_hcomp {K : Strict3CatData} (hK : IsStrict3Cat K)
    (adj : AdjunctionIn K) (m1' m2' : Nat) :
    HEq (K.hcomp2 (kConst11_zero hK adj m1') (kConst11_zero hK adj m2'))
      (kConst11_zero hK adj (m1' + m2' + 1)) := by
  let cM1 : K.Hom2 (kMap1 adj .one .one (m1' + 1)) (K.comp1 adj.F (kMap1 adj .one .zero 0)) :=
    kCast2 (congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj m1')) rfl
      (K.hcomp2 (K.id2 adj.F) (kConst10 hK adj m1'))
  have hi := hK.hcomp2_vcomp2 adj.eps cM1 (K.id2 (kMap1 adj .one .one 0)) (kConst11_zero hK adj m2')
  rw [hK.vcomp2_id_left] at hi
  have hg : K.comp1 (K.comp1 adj.F adj.G) (kMap1 adj .one .one 0) = K.comp1 adj.F adj.G :=
    hK.comp1_id_right (K.comp1 adj.F adj.G)
  have hf : K.comp1 (kMap1 adj .one .one (m1' + 1)) (kMap1 adj .one .one (m2' + 1)) =
      kMap1 adj .one .one (m1' + m2' + 1 + 1) := by
    rw [← kMap1_comp hK adj .one .one .one (m1' + 1) (m2' + 1)]
    congr 1; dsimp [adjComp1]; omega
  refine HEq.trans (heq_of_eq hi) ?_
  dsimp only [kConst11_zero]
  refine heq_kVcomp2 hf hg (kMap1_comp hK adj .one .one .one 0 0).symm
    (hK.hcomp2_id1_right adj.eps) ?_
  refine HEq.trans (heq_kHcomp2 (congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj m1')).symm rfl rfl rfl (kCast2_heq _ _ _) HEq.rfl) ?_
  refine HEq.trans (hK.hcomp2_assoc (K.id2 adj.F) (kConst10 hK adj m1') (kConst11_zero hK adj m2')) ?_
  have hr : K.comp1 (kMap1 adj .one .zero m1') (kMap1 adj .one .one (m2' + 1)) =
      kMap1 adj .one .zero (m1' + m2' + 1) := by
    rw [← kMap1_comp hK adj .one .one .zero m1' (m2' + 1)]
    congr 1
  have hr2 : K.comp1 (kMap1 adj .one .zero 0) (kMap1 adj .one .one 0) = kMap1 adj .one .zero 0 :=
    (kMap1_comp hK adj .one .one .zero 0 0).symm
  exact HEq.trans (heq_kHcomp2 rfl rfl hr hr2 HEq.rfl (kConst10_const11_zero hK adj m1' m2'))
    (kCast2_heq _ _ _).symm

/-! ### Splitting helpers for `AdjHom2` -/

private lemma ordSize_00 (n : Nat) : ordSize .zero .zero n = n := rfl
private lemma ordSize_01 (n : Nat) : ordSize .zero .one n = n + 1 := rfl
private lemma ordSize_10 (n : Nat) : ordSize .one .zero n = n + 1 := rfl
private lemma ordSize_11 (n : Nat) : ordSize .one .one n = n + 1 := rfl

private lemma adj2_cast_ext {x y : AdjObj} {m₁ m₂ n₁ n₂ : Nat}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (α : AdjHom2 x y m₁ n₁) (β : AdjHom2 x y m₂ n₂)
    (h : ∀ (i : Fin (ordSize x y m₂)) (j : Fin (ordSize x y m₁)),
      i.1 = j.1 → (α.toFun j).1 = (β.toFun i).1) :
    adjCast2 hm hn α = β := by
  subst hm; subst hn
  exact adj2_ext (fun i => h i i rfl)

private lemma emptyHom00 {m : Nat} (α : AdjHom2 .zero .zero m 0) : m = 0 := by
  cases m with
  | zero => rfl
  | succ m' => exact nomatch (α.toFun ⟨0, Nat.zero_lt_succ m'⟩).isLt

private def split00L {m n₁ n₂ : Nat} (α : AdjHom2 .zero .zero m (n₁ + n₂)) :
    AdjHom2 .zero .zero (countLt α.toFun n₁) n₁ where
  toFun i := ⟨(α.toFun ⟨i.1, Nat.lt_of_lt_of_le i.isLt (countLt_le α.toFun n₁)⟩).1,
    (countLt_lt_iff α.toFun α.mono n₁ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (countLt_le α.toFun n₁)⟩).mpr i.isLt⟩
  mono i j hij := α.mono _ _ hij
  presBot h := nomatch h
  presTop h := nomatch h

private def split00R {m n₁ n₂ : Nat} (α : AdjHom2 .zero .zero m (n₁ + n₂)) :
    AdjHom2 .zero .zero (m - countLt α.toFun n₁) n₂ where
  toFun j :=
    have hle : countLt α.toFun n₁ ≤ m := countLt_le α.toFun n₁
    have hj : j.1 < m - countLt α.toFun n₁ := j.isLt
    let idx : Fin (ordSize .zero .zero m) := ⟨countLt α.toFun n₁ + j.1, by change _ < m; omega⟩
    have hge : n₁ ≤ (α.toFun idx).1 := by
      have := (countLt_lt_iff α.toFun α.mono n₁ idx).mp
      by_contra hlt
      exact absurd (this (Nat.lt_of_not_le hlt)) (by dsimp [idx]; omega)
    ⟨(α.toFun idx).1 - n₁, by
      have hlt : (α.toFun idx).1 < n₁ + n₂ := (α.toFun idx).isLt
      change _ < n₂; omega⟩
  mono i j hij := Nat.sub_le_sub_right (α.mono _ _ (Nat.add_le_add_left hij _)) n₁
  presBot h := nomatch h
  presTop h := nomatch h

private def tail00 {m n' : Nat} (α : AdjHom2 .zero .zero m (n' + 1)) :
    AdjHom2 .zero .zero (m - countLt α.toFun 1) n' where
  toFun j :=
    have hle : countLt α.toFun 1 ≤ m := countLt_le α.toFun 1
    have hj : j.1 < m - countLt α.toFun 1 := j.isLt
    let idx : Fin (ordSize .zero .zero m) := ⟨countLt α.toFun 1 + j.1, by change _ < m; omega⟩
    have hge : 1 ≤ (α.toFun idx).1 := by
      have := (countLt_lt_iff α.toFun α.mono 1 idx).mp
      by_contra hlt
      exact absurd (this (Nat.lt_of_not_le hlt)) (by dsimp [idx]; omega)
    ⟨(α.toFun idx).1 - 1, by
      have hlt : (α.toFun idx).1 < n' + 1 := (α.toFun idx).isLt
      change _ < n'; omega⟩
  mono i j hij := Nat.sub_le_sub_right (α.mono _ _ (Nat.add_le_add_left hij _)) 1
  presBot h := nomatch h
  presTop h := nomatch h

private lemma split00L_one {m n : Nat} (α : AdjHom2 .zero .zero m (1 + n)) :
    split00L α = adjConst00 (countLt α.toFun 1) := by
  apply adj2_ext
  intro i
  have h : ((split00L α).toFun i).1 < 1 := (split00L α).toFun i |>.isLt
  have h2 : ((adjConst00 (countLt α.toFun 1)).toFun i).1 = 0 := rfl
  omega

private lemma split00_hcomp {m n₁ n₂ : Nat} (α : AdjHom2 .zero .zero m (n₁ + n₂)) :
    adjCast2 (Nat.add_sub_of_le (countLt_le α.toFun n₁)) rfl
      (adjHcomp2 (split00L α) (split00R α)) = α := by
  have hle : countLt α.toFun n₁ ≤ m := countLt_le α.toFun n₁
  apply adj2_cast_ext
  intro i j hij
  dsimp only [adjHcomp2]
  by_cases hlt : j.1 < ordSize .zero .zero (countLt α.toFun n₁)
  · rw [dif_pos hlt]
    exact congrArg (fun u : Fin (ordSize .zero .zero m) => (α.toFun u).1) (Fin.ext hij.symm)
  · rw [dif_neg hlt]
    have hlt' : ¬ (j.1 < countLt α.toFun n₁) := hlt
    have idx_ge : n₁ ≤ (α.toFun i).1 := by
      have := (countLt_lt_iff α.toFun α.mono n₁ i).mp
      by_contra hn
      exact hlt' (hij ▸ this (Nat.lt_of_not_le hn))
    let idx' : Fin (ordSize .zero .zero m) :=
      ⟨countLt α.toFun n₁ + (j.1 - ordSize .zero .zero (countLt α.toFun n₁)), by
        change countLt α.toFun n₁ + (j.1 - countLt α.toFun n₁) < m
        have hj : j.1 < countLt α.toFun n₁ + (m - countLt α.toFun n₁) := j.isLt
        omega⟩
    have hidx : idx' = i :=
      Fin.ext (by change countLt α.toFun n₁ + (j.1 - countLt α.toFun n₁) = i.1; omega)
    change ordSize .zero .zero n₁ + ((α.toFun idx').1 - n₁) = (α.toFun i).1
    rw [hidx]
    change n₁ + ((α.toFun i).1 - n₁) = (α.toFun i).1
    omega

private lemma countLt_01_pos {m n : Nat} (α : AdjHom2 .zero .one m n) :
    1 ≤ countLt α.toFun 1 := by
  have hbot := α.presBot rfl
  have hlt : (α.toFun ⟨0, Nat.zero_lt_succ m⟩).1 < 1 := by omega
  exact (countLt_lt_iff α.toFun α.mono 1 ⟨0, Nat.zero_lt_succ m⟩).mp hlt

private lemma countLt_01_le {m n : Nat} (α : AdjHom2 .zero .one m n) (k : Nat) :
    countLt α.toFun k - 1 ≤ m := by
  have hle : countLt α.toFun k ≤ m + 1 := countLt_le α.toFun k
  omega

private def split01L {m p : Nat} (α : AdjHom2 .zero .one m p) (k : Nat) :
    AdjHom2 .zero .one (countLt α.toFun (k + 1) - 1) k where
  toFun i :=
    have hpos : 1 ≤ countLt α.toFun (k + 1) := by
      have hbot := α.presBot rfl
      exact (countLt_lt_iff α.toFun α.mono (k + 1) ⟨0, Nat.zero_lt_succ m⟩).mp (by omega)
    have hle : countLt α.toFun (k + 1) ≤ m + 1 := countLt_le α.toFun (k + 1)
    have hi0 : i.1 < countLt α.toFun (k + 1) - 1 + 1 := i.isLt
    have hi : i.1 < countLt α.toFun (k + 1) := by omega
    ⟨(α.toFun ⟨i.1, Nat.lt_of_lt_of_le hi hle⟩).1,
      (countLt_lt_iff α.toFun α.mono (k + 1) ⟨i.1, Nat.lt_of_lt_of_le hi hle⟩).mpr hi⟩
  mono i j hij := α.mono _ _ hij
  presBot _ := α.presBot rfl
  presTop h := nomatch h

private def split01R {m k n : Nat} (α : AdjHom2 .zero .one m (k + n)) :
    AdjHom2 .zero .zero (m - (countLt α.toFun (k + 1) - 1)) n where
  toFun j :=
    have hpos : 1 ≤ countLt α.toFun (k + 1) := by
      have hbot := α.presBot rfl
      exact (countLt_lt_iff α.toFun α.mono (k + 1) ⟨0, Nat.zero_lt_succ m⟩).mp (by omega)
    have hle : countLt α.toFun (k + 1) ≤ m + 1 := countLt_le α.toFun (k + 1)
    have hj : j.1 < m - (countLt α.toFun (k + 1) - 1) := j.isLt
    let idx : Fin (ordSize .zero .one m) := ⟨countLt α.toFun (k + 1) + j.1, by
      change _ < m + 1; omega⟩
    have hge : k + 1 ≤ (α.toFun idx).1 := by
      have := (countLt_lt_iff α.toFun α.mono (k + 1) idx).mp
      by_contra hlt
      exact absurd (this (Nat.lt_of_not_le hlt)) (by dsimp [idx]; omega)
    ⟨(α.toFun idx).1 - (k + 1), by
      have hlt : (α.toFun idx).1 < k + n + 1 := (α.toFun idx).isLt
      change _ < n; omega⟩
  mono i j hij := Nat.sub_le_sub_right (α.mono _ _ (Nat.add_le_add_left hij _)) (k + 1)
  presBot h := nomatch h
  presTop h := nomatch h

private def tail01 {m n : Nat} (α : AdjHom2 .zero .one m n) :
    AdjHom2 .zero .zero (m - (countLt α.toFun 1 - 1)) n where
  toFun j :=
    have hpos : 1 ≤ countLt α.toFun 1 := countLt_01_pos α
    have hle : countLt α.toFun 1 ≤ m + 1 := countLt_le α.toFun 1
    have hj : j.1 < m - (countLt α.toFun 1 - 1) := j.isLt
    let idx : Fin (ordSize .zero .one m) := ⟨countLt α.toFun 1 + j.1, by
      change _ < m + 1; omega⟩
    have hge : 1 ≤ (α.toFun idx).1 := by
      have := (countLt_lt_iff α.toFun α.mono 1 idx).mp
      by_contra hlt
      exact absurd (this (Nat.lt_of_not_le hlt)) (by dsimp [idx]; omega)
    ⟨(α.toFun idx).1 - 1, by
      have hlt : (α.toFun idx).1 < n + 1 := (α.toFun idx).isLt
      change _ < n; omega⟩
  mono i j hij := Nat.sub_le_sub_right (α.mono _ _ (Nat.add_le_add_left hij _)) 1
  presBot h := nomatch h
  presTop h := nomatch h

private lemma split01L_zero {m n : Nat} (α : AdjHom2 .zero .one m n) :
    split01L α 0 = adjConst01 (countLt α.toFun 1 - 1) := by
  apply adj2_ext
  intro i
  have h : ((split01L α 0).toFun i).1 < 1 := (split01L α 0).toFun i |>.isLt
  have h2 : ((adjConst01 (countLt α.toFun 1 - 1)).toFun i).1 = 0 := rfl
  omega

private lemma split01_hcomp {m k n : Nat} (α : AdjHom2 .zero .one m (k + n)) :
    adjCast2 (Nat.add_sub_of_le (countLt_01_le α (k + 1))) rfl
      (adjHcomp2 (split01L α k) (split01R α)) = α := by
  have hpos : 1 ≤ countLt α.toFun (k + 1) := by
    have hbot := α.presBot rfl
    exact (countLt_lt_iff α.toFun α.mono (k + 1) ⟨0, Nat.zero_lt_succ m⟩).mp (by omega)
  have hle : countLt α.toFun (k + 1) ≤ m + 1 := countLt_le α.toFun (k + 1)
  apply adj2_cast_ext
  intro i j hij
  dsimp only [adjHcomp2]
  by_cases hlt : j.1 < ordSize .zero .one (countLt α.toFun (k + 1) - 1)
  · rw [dif_pos hlt]
    exact congrArg (fun u : Fin (ordSize .zero .one m) => (α.toFun u).1) (Fin.ext hij.symm)
  · rw [dif_neg hlt]
    have hlt' : ¬ (j.1 < countLt α.toFun (k + 1) - 1 + 1) := hlt
    have hge' : countLt α.toFun (k + 1) ≤ i.1 := by omega
    have hval : k + 1 ≤ (α.toFun i).1 := by
      have := (countLt_lt_iff α.toFun α.mono (k + 1) i).mp
      by_contra hn
      exact absurd (this (Nat.lt_of_not_le hn)) (by omega)
    let idx' : Fin (ordSize .zero .one m) :=
      ⟨countLt α.toFun (k + 1) + (j.1 - ordSize .zero .one (countLt α.toFun (k + 1) - 1)), by
        have hj : j.1 < countLt α.toFun (k + 1) - 1 + (m - (countLt α.toFun (k + 1) - 1)) + 1 := j.isLt
        change countLt α.toFun (k + 1) + (j.1 - (countLt α.toFun (k + 1) - 1 + 1)) < m + 1
        omega⟩
    have hidx : idx' = i :=
      Fin.ext (by change countLt α.toFun (k + 1) + (j.1 - (countLt α.toFun (k + 1) - 1 + 1)) = i.1; omega)
    change ordSize .zero .one k + ((α.toFun idx').1 - (k + 1)) = (α.toFun i).1
    rw [hidx]
    change (k + 1) + ((α.toFun i).1 - (k + 1)) = (α.toFun i).1
    omega

private lemma countLt_10_le {m n : Nat} (α : AdjHom2 .one .zero m n) (k : Nat) (hk : k ≤ n) :
    countLt α.toFun k ≤ m := by
  have htop : (α.toFun ⟨m, Nat.lt_succ_self m⟩).1 = n := α.presTop rfl
  by_contra hgt
  have hle : countLt α.toFun k ≤ m + 1 := countLt_le α.toFun k
  have hlt : m < countLt α.toFun k := by omega
  have hval := (countLt_lt_iff α.toFun α.mono k ⟨m, Nat.lt_succ_self m⟩).mpr hlt
  omega

private def split10L {m p : Nat} (α : AdjHom2 .one .zero m p) (k : Nat) (hk : k ≤ p) :
    AdjHom2 .zero .zero (countLt α.toFun k) k where
  toFun i :=
    have hle := countLt_10_le α k hk
    have hi : i.1 < ordSize .one .zero m := by
      have hi0 : i.1 < countLt α.toFun k := i.isLt
      change _ < m + 1; omega
    ⟨(α.toFun ⟨i.1, hi⟩).1,
      (countLt_lt_iff α.toFun α.mono k ⟨i.1, hi⟩).mpr i.isLt⟩
  mono i j hij := α.mono _ _ hij
  presBot h := nomatch h
  presTop h := nomatch h

private def split10R {m k n : Nat} (α : AdjHom2 .one .zero m (k + n)) :
    AdjHom2 .one .zero (m - countLt α.toFun k) n where
  toFun j :=
    have hle := countLt_10_le α k (Nat.le_add_right k n)
    have hj : j.1 < m - countLt α.toFun k + 1 := j.isLt
    let idx : Fin (ordSize .one .zero m) := ⟨countLt α.toFun k + j.1, by
      change _ < m + 1; omega⟩
    have hge : k ≤ (α.toFun idx).1 := by
      have := (countLt_lt_iff α.toFun α.mono k idx).mp
      by_contra hlt
      exact absurd (this (Nat.lt_of_not_le hlt)) (by dsimp [idx]; omega)
    ⟨(α.toFun idx).1 - k, by
      have hlt : (α.toFun idx).1 < k + n + 1 := (α.toFun idx).isLt
      change _ < n + 1; omega⟩
  mono i j hij := Nat.sub_le_sub_right (α.mono _ _ (Nat.add_le_add_left hij _)) k
  presBot h := nomatch h
  presTop _ := by
    let last : Fin (ordSize .one .zero m) := ⟨m, Nat.lt_succ_self m⟩
    have htop : (α.toFun last).1 = k + n := α.presTop rfl
    have hle := countLt_10_le α k (Nat.le_add_right k n)
    have heq : (⟨countLt α.toFun k + (ordSize .one .zero (m - countLt α.toFun k) - 1), by
        change countLt α.toFun k + (m - countLt α.toFun k) < m + 1; omega⟩ : Fin (ordSize .one .zero m)) = last :=
      Fin.ext (by change countLt α.toFun k + (m - countLt α.toFun k) = m; omega)
    change (α.toFun ⟨countLt α.toFun k + (ordSize .one .zero (m - countLt α.toFun k) - 1), _⟩).1 - k = n
    rw [heq, htop]; omega

private lemma split10R_zero {m n : Nat} (α : AdjHom2 .one .zero m (n + 0)) :
    split10R α = adjConst10 (m - countLt α.toFun n) := by
  apply adj2_ext
  intro i
  have h : ((split10R α).toFun i).1 < 1 := (split10R α).toFun i |>.isLt
  have h2 : ((adjConst10 (m - countLt α.toFun n)).toFun i).1 = 0 := rfl
  omega

private lemma split10_hcomp {m k n : Nat} (α : AdjHom2 .one .zero m (k + n)) :
    adjCast2 (Nat.add_sub_of_le (countLt_10_le α k (Nat.le_add_right k n))) rfl
      (adjHcomp2 (split10L α k (Nat.le_add_right k n)) (split10R α)) = α := by
  have hle := countLt_10_le α k (Nat.le_add_right k n)
  apply adj2_cast_ext
  intro i j hij
  dsimp only [adjHcomp2]
  by_cases hlt : j.1 < ordSize .zero .zero (countLt α.toFun k)
  · rw [dif_pos hlt]
    exact congrArg (fun u : Fin (ordSize .one .zero m) => (α.toFun u).1) (Fin.ext hij.symm)
  · rw [dif_neg hlt]
    have hlt' : ¬ (j.1 < countLt α.toFun k) := hlt
    have hval : k ≤ (α.toFun i).1 := by
      have := (countLt_lt_iff α.toFun α.mono k i).mp
      by_contra hn
      exact hlt' (hij ▸ this (Nat.lt_of_not_le hn))
    let idx' : Fin (ordSize .one .zero m) :=
      ⟨countLt α.toFun k + (j.1 - ordSize .zero .zero (countLt α.toFun k)), by
        have hj : j.1 < countLt α.toFun k + (m - countLt α.toFun k) + 1 := j.isLt
        change countLt α.toFun k + (j.1 - countLt α.toFun k) < m + 1; omega⟩
    have hidx : idx' = i :=
      Fin.ext (by change countLt α.toFun k + (j.1 - countLt α.toFun k) = i.1; omega)
    change ordSize .zero .zero k + ((α.toFun idx').1 - k) = (α.toFun i).1
    rw [hidx]
    change k + ((α.toFun i).1 - k) = (α.toFun i).1
    omega

private lemma adj11_dom_pos {m n' : Nat} (α : AdjHom2 .one .one m (n' + 1)) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have hbot : (α.toFun ⟨0, Nat.zero_lt_succ 0⟩).1 = 0 := α.presBot rfl
  have htop : (α.toFun ⟨0, Nat.zero_lt_succ 0⟩).1 = n' + 1 := α.presTop rfl
  omega

private lemma countLt_11_bounds {m' n' : Nat} (α : AdjHom2 .one .one (m' + 1) (n' + 1))
    (k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n' + 1) :
    1 ≤ countLt α.toFun k ∧ countLt α.toFun k ≤ m' + 1 := by
  let first : Fin (ordSize .one .one (m' + 1)) := ⟨0, Nat.zero_lt_succ (m' + 1)⟩
  let last : Fin (ordSize .one .one (m' + 1)) := ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩
  have hbot : (α.toFun first).1 = 0 := α.presBot rfl
  have htop : (α.toFun last).1 = n' + 1 := α.presTop rfl
  constructor
  · exact (countLt_lt_iff α.toFun α.mono k first).mp (by omega)
  · by_contra hgt
    have hle : countLt α.toFun k ≤ m' + 2 := countLt_le α.toFun k
    have hlt : last.1 < countLt α.toFun k := by change m' + 1 < countLt α.toFun k; omega
    have hval := (countLt_lt_iff α.toFun α.mono k last).mpr hlt
    omega

private def split11L {m' n' : Nat} (α : AdjHom2 .one .one (m' + 1) (n' + 1)) (k : Nat)
    (hk : k ≤ n') :
    AdjHom2 .zero .one (countLt α.toFun (k + 1) - 1) k where
  toFun i :=
    have hb := countLt_11_bounds α (k + 1) (by omega) (by omega)
    have hi0 : i.1 < countLt α.toFun (k + 1) - 1 + 1 := i.isLt
    have hi : i.1 < countLt α.toFun (k + 1) := by omega
    ⟨(α.toFun ⟨i.1, by change _ < m' + 2; omega⟩).1,
      (countLt_lt_iff α.toFun α.mono (k + 1) ⟨i.1, by change _ < m' + 2; omega⟩).mpr hi⟩
  mono i j hij := α.mono _ _ hij
  presBot _ := α.presBot rfl
  presTop h := nomatch h

private def split11R {m' k n'' : Nat} (α : AdjHom2 .one .one (m' + 1) (k + n'' + 1)) :
    AdjHom2 .one .zero (m' - (countLt α.toFun (k + 1) - 1)) n'' where
  toFun j :=
    have hb := countLt_11_bounds α (k + 1) (by omega) (by omega)
    have hj : j.1 < m' - (countLt α.toFun (k + 1) - 1) + 1 := j.isLt
    let idx : Fin (ordSize .one .one (m' + 1)) := ⟨countLt α.toFun (k + 1) + j.1, by
      change _ < m' + 2; omega⟩
    have hge : k + 1 ≤ (α.toFun idx).1 := by
      have := (countLt_lt_iff α.toFun α.mono (k + 1) idx).mp
      by_contra hlt
      exact absurd (this (Nat.lt_of_not_le hlt)) (by dsimp [idx]; omega)
    ⟨(α.toFun idx).1 - (k + 1), by
      have hlt : (α.toFun idx).1 < k + n'' + 2 := (α.toFun idx).isLt
      change _ < n'' + 1; omega⟩
  mono i j hij := Nat.sub_le_sub_right (α.mono _ _ (Nat.add_le_add_left hij _)) (k + 1)
  presBot h := nomatch h
  presTop _ := by
    let last : Fin (ordSize .one .one (m' + 1)) := ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩
    have htop : (α.toFun last).1 = k + n'' + 1 := α.presTop rfl
    have hb := countLt_11_bounds α (k + 1) (by omega) (by omega)
    have heq : (⟨countLt α.toFun (k + 1) +
        (ordSize .one .zero (m' - (countLt α.toFun (k + 1) - 1)) - 1), by
        change countLt α.toFun (k + 1) + (m' - (countLt α.toFun (k + 1) - 1)) < m' + 2; omega⟩ : Fin (ordSize .one .one (m' + 1))) = last :=
      Fin.ext (by change countLt α.toFun (k + 1) + (m' - (countLt α.toFun (k + 1) - 1)) = m' + 1; omega)
    change (α.toFun ⟨countLt α.toFun (k + 1) +
        (ordSize .one .zero (m' - (countLt α.toFun (k + 1) - 1)) - 1), _⟩).1 - (k + 1) = n''
    rw [heq, htop]; omega

private lemma split11L_zero {m' n' : Nat} (α : AdjHom2 .one .one (m' + 1) (n' + 1)) :
    split11L α 0 (Nat.zero_le n') = adjConst01 (countLt α.toFun 1 - 1) := by
  apply adj2_ext
  intro i
  have h : ((split11L α 0 (Nat.zero_le n')).toFun i).1 < 1 :=
    (split11L α 0 (Nat.zero_le n')).toFun i |>.isLt
  have h2 : ((adjConst01 (countLt α.toFun 1 - 1)).toFun i).1 = 0 := rfl
  omega

private def tail11 {m' n' : Nat} (α : AdjHom2 .one .one (m' + 1) (n' + 1)) :
    AdjHom2 .one .zero (m' - (countLt α.toFun 1 - 1)) n' where
  toFun j :=
    have hb := countLt_11_bounds α 1 (Nat.le_refl 1) (Nat.le_add_left 1 n')
    have hj : j.1 < m' - (countLt α.toFun 1 - 1) + 1 := j.isLt
    let idx : Fin (ordSize .one .one (m' + 1)) := ⟨countLt α.toFun 1 + j.1, by
      change _ < m' + 2; omega⟩
    have hge : 1 ≤ (α.toFun idx).1 := by
      have := (countLt_lt_iff α.toFun α.mono 1 idx).mp
      by_contra hlt
      exact absurd (this (Nat.lt_of_not_le hlt)) (by dsimp [idx]; omega)
    ⟨(α.toFun idx).1 - 1, by
      have hlt : (α.toFun idx).1 < n' + 2 := (α.toFun idx).isLt
      change _ < n' + 1; omega⟩
  mono i j hij := Nat.sub_le_sub_right (α.mono _ _ (Nat.add_le_add_left hij _)) 1
  presBot h := nomatch h
  presTop _ := by
    let last : Fin (ordSize .one .one (m' + 1)) := ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩
    have htop : (α.toFun last).1 = n' + 1 := α.presTop rfl
    have hb := countLt_11_bounds α 1 (Nat.le_refl 1) (Nat.le_add_left 1 n')
    have heq : (⟨countLt α.toFun 1 +
        (ordSize .one .zero (m' - (countLt α.toFun 1 - 1)) - 1), by
        change countLt α.toFun 1 + (m' - (countLt α.toFun 1 - 1)) < m' + 2; omega⟩ : Fin (ordSize .one .one (m' + 1))) = last :=
      Fin.ext (by change countLt α.toFun 1 + (m' - (countLt α.toFun 1 - 1)) = m' + 1; omega)
    change (α.toFun ⟨countLt α.toFun 1 +
        (ordSize .one .zero (m' - (countLt α.toFun 1 - 1)) - 1), _⟩).1 - 1 = n'
    rw [heq, htop]; omega

private lemma split11_hcomp {m' k n'' : Nat} (α : AdjHom2 .one .one (m' + 1) (k + n'' + 1)) :
    adjCast2 (show adjComp1 .one .zero .one (countLt α.toFun (k + 1) - 1)
        (m' - (countLt α.toFun (k + 1) - 1)) = m' + 1 by
        have hb := countLt_11_bounds α (k + 1) (by omega) (by omega)
        have hb1 := hb.1; have hb2 := hb.2
        change (countLt α.toFun (k + 1) - 1) + (m' - (countLt α.toFun (k + 1) - 1)) + 1 = m' + 1
        omega)
      rfl
      (adjHcomp2 (split11L α k (by omega)) (split11R α)) = α := by
  have hb := countLt_11_bounds α (k + 1) (by omega) (by omega)
  apply adj2_cast_ext
  intro i j hij
  dsimp only [adjHcomp2]
  by_cases hlt : j.1 < ordSize .zero .one (countLt α.toFun (k + 1) - 1)
  · rw [dif_pos hlt]
    exact congrArg (fun u : Fin (ordSize .one .one (m' + 1)) => (α.toFun u).1) (Fin.ext hij.symm)
  · rw [dif_neg hlt]
    have hlt' : ¬ (j.1 < countLt α.toFun (k + 1) - 1 + 1) := hlt
    have hval : k + 1 ≤ (α.toFun i).1 := by
      have := (countLt_lt_iff α.toFun α.mono (k + 1) i).mp
      by_contra hn
      exact absurd (this (Nat.lt_of_not_le hn)) (by omega)
    let idx' : Fin (ordSize .one .one (m' + 1)) :=
      ⟨countLt α.toFun (k + 1) + (j.1 - ordSize .zero .one (countLt α.toFun (k + 1) - 1)), by
        have hj : j.1 < adjComp1 .one .zero .one (countLt α.toFun (k + 1) - 1)
            (m' - (countLt α.toFun (k + 1) - 1)) + 1 := j.isLt
        dsimp [adjComp1] at hj
        change countLt α.toFun (k + 1) + (j.1 - (countLt α.toFun (k + 1) - 1 + 1)) < m' + 2
        omega⟩
    have hidx : idx' = i :=
      Fin.ext (by change countLt α.toFun (k + 1) + (j.1 - (countLt α.toFun (k + 1) - 1 + 1)) = i.1; omega)
    change ordSize .zero .one k + ((α.toFun idx').1 - (k + 1)) = (α.toFun i).1
    rw [hidx]
    change (k + 1) + ((α.toFun i).1 - (k + 1)) = (α.toFun i).1
    omega

/-! ### Canonical 2-cell mapping and functoriality -/

private def kMap00 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    {m n : Nat} → AdjHom2 .zero .zero m n → K.Hom2 (gfPow adj m) (gfPow adj n)
  | m, 0, α => kCast2 (congrArg (gfPow adj) (emptyHom00 α)).symm rfl (K.id2 (gfPow adj 0))
  | m, n' + 1, α =>
    let c := countLt α.toFun 1
    have hle : c ≤ m := countLt_le α.toFun 1
    kCast2
      ((gfPow_add hK adj c (m - c)).symm.trans
        (congrArg (gfPow adj) (Nat.add_sub_of_le hle)))
      (gfPow_succ_eq hK adj n').symm
      (K.hcomp2 (kConst00 hK adj c) (kMap00 hK adj (tail00 α)))

private def kMap01 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m n : Nat} (α : AdjHom2 .zero .one m n) :
    K.Hom2 (kMap1 adj .zero .one m) (kMap1 adj .zero .one n) :=
  let c := countLt α.toFun 1 - 1
  kCast2
    ((kMap1_comp hK adj .zero .zero .one c (m - c)).symm.trans (by
      dsimp [adjComp1]
      exact congrArg (kMap1 adj .zero .one) (Nat.add_sub_of_le (countLt_01_le α 1))))
    ((kMap1_comp hK adj .zero .zero .one 0 n).symm.trans (by dsimp [adjComp1]; rw [Nat.zero_add]))
    (K.hcomp2 (kConst01 hK adj c) (kMap00 hK adj (tail01 α)))

private def kMap10 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m n : Nat} (α : AdjHom2 .one .zero m n) :
    K.Hom2 (kMap1 adj .one .zero m) (kMap1 adj .one .zero n) :=
  let m' := countLt α.toFun n
  kCast2
    ((kMap1_comp hK adj .one .zero .zero m' (m - m')).symm.trans (by
      dsimp [adjComp1]
      exact congrArg (kMap1 adj .one .zero) (Nat.add_sub_of_le (countLt_10_le α n (Nat.le_refl n)))))
    ((kMap1_comp hK adj .one .zero .zero n 0).symm.trans (by dsimp [adjComp1]))
    (K.hcomp2 (kMap00 hK adj (split10L α n (Nat.le_refl n))) (kConst10 hK adj (m - m')))

private def kMap11 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    {m n : Nat} → AdjHom2 .one .one m n →
      K.Hom2 (kMap1 adj .one .one m) (kMap1 adj .one .one n)
  | 0, 0, _ => K.id2 (kMap1 adj .one .one 0)
  | m' + 1, 0, _ => kConst11_zero hK adj m'
  | 0, n' + 1, α => nomatch (Nat.not_succ_le_zero 0 (adj11_dom_pos α))
  | m' + 1, n' + 1, α =>
    let a₀ := countLt α.toFun 1 - 1
    kCast2
      ((kMap1_comp hK adj .one .zero .one a₀ (m' - a₀)).symm.trans (by
        have hb := countLt_11_bounds α 1 (Nat.le_refl 1) (Nat.le_add_left 1 n')
        dsimp [adjComp1]
        rw [show a₀ + (m' - a₀) + 1 = m' + 1 from by omega]))
      ((kMap1_comp hK adj .one .zero .one 0 n').symm.trans (by dsimp [adjComp1]; rw [Nat.zero_add]))
      (K.hcomp2 (kConst01 hK adj a₀) (kMap10 hK adj (tail11 α)))

private lemma kMap00_const00 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (c : Nat) :
    HEq (kMap00 hK adj (adjConst00 c)) (kConst00 hK adj c) := by
  dsimp only [kMap00]
  have hcnt : countLt (adjConst00 c).toFun 1 = c :=
    countLt_all_lt _ 1 (fun _ => by dsimp [adjConst00]; omega)
  refine HEq.trans (kCast2_heq _ _ _) ?_
  have hr : HEq (kMap00 hK adj (tail00 (adjConst00 c))) (K.id2 (gfPow adj 0)) := by
    dsimp only [kMap00]; exact kCast2_heq _ _ _
  have hc : HEq (kConst00 hK adj (countLt (adjConst00 c).toFun 1)) (kConst00 hK adj c) := by
    rw [hcnt]
  refine HEq.trans (heq_kHcomp2 (by rw [hcnt]) rfl (by rw [hcnt, Nat.sub_self]) rfl hc hr) ?_
  exact hK.hcomp2_id1_right (kConst00 hK adj c)

private lemma kConst00_vcomp_map00 {K : Strict3CatData} (hK : IsStrict3Cat K)
    (adj : AdjunctionIn K) :
    ∀ {m p : Nat} (β : AdjHom2 .zero .zero m p),
      HEq (K.vcomp2 (kConst00 hK adj p) (kMap00 hK adj β)) (kConst00 hK adj m)
  | m, 0, β => by
    have hm : m = 0 := emptyHom00 β
    subst hm
    dsimp only [kMap00]
    refine HEq.trans (heq_kVcomp2 rfl rfl rfl HEq.rfl (kCast2_heq _ _ _)) ?_
    rw [hK.vcomp2_id_right]
  | m, p' + 1, β => by
    dsimp only [kMap00]
    have ih := kConst00_vcomp_map00 hK adj (tail00 β)
    let c := countLt β.toFun 1
    have hle : c ≤ m := countLt_le β.toFun 1
    have hcm : c + (m - c) = m := Nat.add_sub_of_le hle
    have hsrc : K.comp1 (gfPow adj c) (gfPow adj (m - c)) = gfPow adj m :=
      (gfPow_add hK adj c (m - c)).symm.trans (congrArg (gfPow adj) hcm)
    have hi := hK.hcomp2_vcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj c)
      (kConst00 hK adj p') (kMap00 hK adj (tail00 β))
    rw [hK.vcomp2_id_left] at hi
    have hinner : HEq (K.vcomp2
          (kCast2 (gfPow_succ_eq hK adj p').symm (gfPow_succ_eq hK adj 1).symm
            (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj p')))
          (kCast2 hsrc (gfPow_succ_eq hK adj p').symm
            (K.hcomp2 (kConst00 hK adj c) (kMap00 hK adj (tail00 β)))))
        (kCast2 (gfPow_add hK adj c (m - c)).symm (gfPow_add hK adj 1 1).symm
          (K.hcomp2 (kConst00 hK adj c) (kConst00 hK adj (m - c)))) := by
      refine HEq.trans (heq_kVcomp2 hsrc.symm (gfPow_succ_eq hK adj p')
        (gfPow_succ_eq hK adj 1) (kCast2_heq _ _ _) (kCast2_heq _ _ _)) ?_
      refine HEq.trans (heq_of_eq hi.symm) ?_
      exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl ih) (kCast2_heq _ _ _).symm
    have hadd := kConst00_hcomp hK adj c (m - c)
    refine HEq.trans (heq_kVcomp2 rfl rfl rfl (kConst00_step hK adj p') HEq.rfl) ?_
    rw [hK.vcomp2_assoc]
    refine HEq.trans (heq_kVcomp2 (congrArg (gfPow adj) hcm.symm) rfl rfl HEq.rfl hinner) ?_
    refine HEq.trans hadd ?_
    rw [hcm]

private lemma adjCast2_heq {x y : AdjObj} {m₁ m₂ n₁ n₂ : Nat}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (α : AdjHom2 x y m₁ n₁) :
    HEq (adjCast2 hm hn α) α := by
  cases hm; cases hn; exact HEq.rfl

private lemma countLt_eq_of_iff {n m : Nat} (f : Fin n → Fin m)
    (hf : ∀ a b : Fin n, a.1 ≤ b.1 → (f a).1 ≤ (f b).1)
    (k c : Nat) (hc : c ≤ n) (hiff : ∀ i : Fin n, (f i).1 < k ↔ i.1 < c) :
    countLt f k = c := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := (countLt_lt_iff f hf k ⟨countLt f k, Nat.lt_of_lt_of_le hlt hc⟩).mp
    have h2 := (hiff ⟨countLt f k, Nat.lt_of_lt_of_le hlt hc⟩).mpr hlt
    exact absurd (h1 h2) (Nat.lt_irrefl _)
  · have hle := countLt_le f k
    have h1 := (countLt_lt_iff f hf k ⟨c, Nat.lt_of_lt_of_le hgt hle⟩).mpr hgt
    have h2 := (hiff ⟨c, Nat.lt_of_lt_of_le hgt hle⟩).mp h1
    exact absurd h2 (Nat.lt_irrefl _)

private lemma adjCast2_toFun {x y : AdjObj} {m₁ m₂ n₁ n₂ : Nat}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (α : AdjHom2 x y m₁ n₁)
    (i : Fin (ordSize x y m₂)) (j : Fin (ordSize x y m₁)) (hij : i.1 = j.1) :
    ((adjCast2 hm hn α).toFun i).1 = (α.toFun j).1 := by
  subst hm; subst hn; rw [Fin.ext hij]; rfl

private lemma heq_kMap00 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m₁ m₂ n₁ n₂ : Nat} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {α : AdjHom2 .zero .zero m₁ n₁} {β : AdjHom2 .zero .zero m₂ n₂} (h : HEq α β) :
    HEq (kMap00 hK adj α) (kMap00 hK adj β) := by
  subst hm; subst hn; cases eq_of_heq h; exact HEq.rfl

private lemma kMap00_id {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ (n : Nat), HEq (kMap00 hK adj (adjLData.id2 (A := .zero) (B := .zero) n))
      (K.id2 (gfPow adj n))
  | 0 => by dsimp only [kMap00]; exact kCast2_heq _ _ _
  | n' + 1 => by
    dsimp only [kMap00]
    let idn := adjLData.id2 (A := .zero) (B := .zero) (n' + 1)
    have hcnt : countLt idn.toFun 1 = 1 :=
      countLt_eq_of_iff idn.toFun idn.mono 1 1 (Nat.succ_le_succ (Nat.zero_le n'))
        (fun i => by dsimp [idn, adjLData]; rfl)
    have hcnt2 : countLt (adjCast2 rfl (Nat.add_comm n' 1) idn).toFun 1 = 1 := by
      refine countLt_eq_of_iff _ (adjCast2 rfl (Nat.add_comm n' 1) idn).mono 1 1
        (Nat.succ_le_succ (Nat.zero_le n')) ?_
      intro u
      rw [adjCast2_toFun rfl (Nat.add_comm n' 1) idn u u rfl]
      rfl
    have htail : HEq (tail00 idn) (adjLData.id2 (A := .zero) (B := .zero) n') := by
      refine HEq.trans (adjCast2_heq (show n' + 1 - countLt idn.toFun 1 = n' by rw [hcnt]; omega)
        rfl (tail00 idn)).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      have hjbd : countLt idn.toFun 1 + j.1 < n' + 1 := by
        have hj := j.isLt; change j.1 < n' + 1 - countLt idn.toFun 1 at hj; rw [hcnt] at *; omega
      have hidn : (idn.toFun ⟨countLt idn.toFun 1 + j.1, hjbd⟩).1 = countLt idn.toFun 1 + j.1 := rfl
      change ((idn.toFun ⟨countLt idn.toFun 1 + j.1, hjbd⟩).1 - 1) =
        ((adjLData.id2 (A := .zero) (B := .zero) n').toFun i).1
      rw [hidn]
      have hij' : countLt idn.toFun 1 + j.1 = 1 + i.1 := by omega
      rw [hij']; dsimp [adjLData]; omega
    have hrec : HEq (kMap00 hK adj (tail00 idn)) (K.id2 (gfPow adj n')) :=
      HEq.trans (heq_kMap00 hK adj (by rw [hcnt]; omega) rfl htail) (kMap00_id hK adj n')
    have hc : HEq (kConst00 hK adj (countLt idn.toFun 1)) (K.id2 (gfPow adj 1)) := by
      rw [hcnt]; exact HEq.rfl
    refine HEq.trans (kCast2_heq _ _ _) ?_
    refine HEq.trans (heq_kHcomp2 (by rw [hcnt]) rfl
      (by rw [hcnt, show n' + 1 - 1 = n' from by omega]) rfl hc hrec) ?_
    exact HEq.trans (heq_of_eq (hK.hcomp2_id2 (gfPow adj 1) (gfPow adj n')))
      (heq_kId2 (gfPow_succ_eq hK adj n').symm)

private lemma kMap00_hcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ {m₁ n₁ m₂ n₂ : Nat} (α : AdjHom2 .zero .zero m₁ n₁) (β : AdjHom2 .zero .zero m₂ n₂),
      HEq (kMap00 hK adj (adjHcomp2 α β : AdjHom2 .zero .zero (m₁ + m₂) (n₁ + n₂)))
        (K.hcomp2 (kMap00 hK adj α) (kMap00 hK adj β))
  | m₁, 0, m₂, n₂, α, β => by
    have hm1 : m₁ = 0 := emptyHom00 α
    subst hm1
    have hc1 : HEq (adjHcomp2 α β : AdjHom2 .zero .zero (0 + m₂) (0 + n₂)) β := by
      refine HEq.trans (adjCast2_heq (Nat.zero_add m₂) (Nat.zero_add n₂) _).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      dsimp only [adjHcomp2]
      by_cases hlt : j.1 < ordSize .zero .zero 0
      · exact absurd hlt (Nat.not_lt_zero _)
      · rw [dif_neg hlt]
        change 0 + (β.toFun ⟨j.1 - 0, _⟩).1 = (β.toFun i).1
        simp only [Nat.sub_zero, Nat.zero_add]
        exact congrArg (fun u : Fin (ordSize .zero .zero m₂) => (β.toFun u).1) (Fin.ext hij.symm)
    have hl : HEq (kMap00 hK adj (adjHcomp2 α β : AdjHom2 .zero .zero (0 + m₂) (0 + n₂)))
        (kMap00 hK adj β) :=
      heq_kMap00 hK adj (Nat.zero_add m₂) (Nat.zero_add n₂) hc1
    have halpha : HEq (kMap00 hK adj α) (K.id2 (gfPow adj 0)) := by
      dsimp only [kMap00]; exact kCast2_heq _ _ _
    have hr : HEq (K.hcomp2 (kMap00 hK adj α) (kMap00 hK adj β)) (kMap00 hK adj β) := by
      refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl halpha HEq.rfl) ?_
      exact hK.hcomp2_id1_left (kMap00 hK adj β)
    exact HEq.trans hl hr.symm
  | m₁, n₁' + 1, m₂, n₂, α, β => by
    have hm_sz : adjComp1 .zero .zero .zero m₁ m₂ = m₁ + m₂ := rfl
    have hsz : adjComp1 .zero .zero .zero (n₁' + 1) n₂ = (n₁' + n₂) + 1 := by
      dsimp [adjComp1]; omega
    let γ : AdjHom2 .zero .zero (m₁ + m₂) ((n₁' + n₂) + 1) :=
      adjCast2 hm_sz hsz (adjHcomp2 α β)
    have hγ : HEq (kMap00 hK adj (adjHcomp2 α β : AdjHom2 .zero .zero (m₁ + m₂) (n₁' + 1 + n₂)))
        (kMap00 hK adj γ) :=
      heq_kMap00 hK adj rfl hsz (adjCast2_heq _ _ _).symm
    let c := countLt α.toFun 1
    have hcle : c ≤ m₁ := countLt_le α.toFun 1
    have hcnt : countLt γ.toFun 1 = c := by
      refine countLt_eq_of_iff γ.toFun γ.mono 1 c (by change c ≤ m₁ + m₂; omega) ?_
      intro i
      change ((adjCast2 hm_sz hsz (adjHcomp2 α β)).toFun i).1 < 1 ↔ i.1 < c
      rw [adjCast2_toFun hm_sz hsz _ i ⟨i.1, i.isLt⟩ rfl]
      dsimp only [adjHcomp2]
      by_cases hlt : i.1 < ordSize .zero .zero m₁
      · rw [dif_pos hlt]
        exact countLt_lt_iff α.toFun α.mono 1 ⟨i.1, hlt⟩
      · rw [dif_neg hlt]
        have hlt' : ¬ (i.1 < m₁) := hlt
        change ordSize .zero .zero (n₁' + 1) + _ < 1 ↔ i.1 < c
        change (n₁' + 1) + _ < 1 ↔ i.1 < c
        constructor <;> intro h <;> omega
    have htail : HEq (tail00 γ)
        (adjHcomp2 (tail00 α) β : AdjHom2 .zero .zero ((m₁ - c) + m₂) (n₁' + n₂)) := by
      refine HEq.trans (adjCast2_heq (show m₁ + m₂ - countLt γ.toFun 1 = m₁ - c + m₂ by rw [hcnt]; omega)
        rfl (tail00 γ)).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      dsimp only [tail00]
      have hj : j.1 < m₁ + m₂ - countLt γ.toFun 1 := j.isLt
      have hjbd : countLt γ.toFun 1 + j.1 < ordSize .zero .zero (m₁ + m₂) := by
        change countLt γ.toFun 1 + j.1 < m₁ + m₂; rw [hcnt] at *; omega
      have hjbd2 : countLt γ.toFun 1 + j.1 < ordSize .zero .zero (adjComp1 .zero .zero .zero m₁ m₂) :=
        hjbd
      change ((adjCast2 hm_sz hsz (adjHcomp2 α β)).toFun ⟨countLt γ.toFun 1 + j.1, hjbd⟩).1 - 1 = _
      rw [adjCast2_toFun hm_sz hsz (adjHcomp2 α β) ⟨countLt γ.toFun 1 + j.1, hjbd⟩ ⟨countLt γ.toFun 1 + j.1, hjbd2⟩ rfl]
      dsimp only [adjHcomp2]
      by_cases hlt : countLt γ.toFun 1 + j.1 < ordSize .zero .zero m₁
      · rw [dif_pos hlt]
        have hlt' : countLt γ.toFun 1 + j.1 < m₁ := hlt
        have hlt2 : i.1 < ordSize .zero .zero (m₁ - countLt α.toFun 1) := by
          change i.1 < m₁ - c; rw [hij, ← hcnt]; omega
        rw [dif_pos hlt2]
        dsimp [tail00]
        have heqIdx : (⟨countLt α.toFun 1 + i.1, by change c + i.1 < m₁; omega⟩ :
            Fin (ordSize .zero .zero m₁)) = ⟨countLt γ.toFun 1 + j.1, hlt⟩ :=
          Fin.ext (by change c + i.1 = countLt γ.toFun 1 + j.1; omega)
        rw [heqIdx]
      · rw [dif_neg hlt]
        have hlt' : ¬ (countLt γ.toFun 1 + j.1 < m₁) := hlt
        have hge2 : ¬ (i.1 < ordSize .zero .zero (m₁ - countLt α.toFun 1)) := by
          change ¬ (i.1 < m₁ - c); rw [hij, ← hcnt]; omega
        rw [dif_neg hge2]
        have heqIdx : (⟨i.1 - ordSize .zero .zero (m₁ - countLt α.toFun 1), by
            have hi : i.1 < adjComp1 .zero .zero .zero (m₁ - c) m₂ := i.isLt
            dsimp [adjComp1] at hi; change i.1 - (m₁ - c) < m₂; omega⟩ :
            Fin (ordSize .zero .zero m₂)) =
            ⟨countLt γ.toFun 1 + j.1 - m₁, by change _ < m₂; omega⟩ :=
          Fin.ext (by change i.1 - (m₁ - c) = countLt γ.toFun 1 + j.1 - m₁; omega)
        have hβeq : (β.toFun ⟨i.1 - ordSize .zero .zero (m₁ - countLt α.toFun 1), by
            have hi : i.1 < adjComp1 .zero .zero .zero (m₁ - c) m₂ := i.isLt
            dsimp [adjComp1] at hi; change i.1 - (m₁ - c) < m₂; omega⟩).1 =
            (β.toFun ⟨countLt γ.toFun 1 + j.1 - m₁, by change _ < m₂; omega⟩).1 :=
          congrArg (fun u => (β.toFun u).1) heqIdx
        change (ordSize .zero .zero (n₁' + 1) + (β.toFun ⟨countLt γ.toFun 1 + j.1 - m₁, by change _ < m₂; omega⟩).1 - 1) =
          ordSize .zero .zero n₁' + (β.toFun ⟨i.1 - ordSize .zero .zero (m₁ - countLt α.toFun 1), _⟩).1
        rw [hβeq]
        change (n₁' + 1 + _ - 1) = n₁' + _
        omega
    have hrec : HEq (kMap00 hK adj (tail00 γ))
        (K.hcomp2 (kMap00 hK adj (tail00 α)) (kMap00 hK adj β)) :=
      HEq.trans (heq_kMap00 hK adj (by rw [hcnt]; dsimp [adjComp1]; omega) rfl htail)
        (kMap00_hcomp hK adj (tail00 α) β)
    refine HEq.trans hγ ?_
    dsimp only [kMap00]
    refine HEq.trans (kCast2_heq _ _ _) ?_
    have hc : HEq (kConst00 hK adj (countLt γ.toFun 1)) (kConst00 hK adj c) := by
      rw [hcnt]
    have hsrcR : gfPow adj (m₁ + m₂ - countLt γ.toFun 1) =
        K.comp1 (gfPow adj (m₁ - c)) (gfPow adj m₂) :=
      (congrArg (gfPow adj) (by rw [hcnt]; omega)).trans (gfPow_add hK adj (m₁ - c) m₂)
    refine HEq.trans (heq_kHcomp2 (by rw [hcnt]) rfl hsrcR
      (gfPow_add hK adj n₁' n₂) hc hrec) ?_
    refine HEq.trans (hK.hcomp2_assoc (kConst00 hK adj c) (kMap00 hK adj (tail00 α))
      (kMap00 hK adj β)).symm ?_
    exact heq_kHcomp2
      ((gfPow_add hK adj c (m₁ - c)).symm.trans (congrArg (gfPow adj) (Nat.add_sub_of_le hcle)))
      (gfPow_succ_eq hK adj n₁').symm rfl rfl (kCast2_heq _ _ _).symm HEq.rfl

private lemma kMap00_vcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ {m p n : Nat} (α : AdjHom2 .zero .zero p n) (β : AdjHom2 .zero .zero m p),
      HEq (kMap00 hK adj (adjVcomp2 α β)) (K.vcomp2 (kMap00 hK adj α) (kMap00 hK adj β))
  | m, p, 0, α, β => by
    have hp : p = 0 := emptyHom00 α
    subst hp
    have hm : m = 0 := emptyHom00 β
    subst hm
    have hα : HEq (kMap00 hK adj α) (K.id2 (gfPow adj 0)) := by dsimp only [kMap00]; exact kCast2_heq _ _ _
    have hβ : HEq (kMap00 hK adj β) (K.id2 (gfPow adj 0)) := by dsimp only [kMap00]; exact kCast2_heq _ _ _
    have hl : HEq (kMap00 hK adj (adjVcomp2 α β)) (K.id2 (gfPow adj 0)) := by
      dsimp only [kMap00]; exact kCast2_heq _ _ _
    have hr : HEq (K.vcomp2 (kMap00 hK adj α) (kMap00 hK adj β)) (K.id2 (gfPow adj 0)) := by
      refine HEq.trans (heq_kVcomp2 rfl rfl rfl hα hβ) ?_
      rw [hK.vcomp2_id_left]
    exact HEq.trans hl hr.symm
  | m, p, n' + 1, α, β => by
    let cα := countLt α.toFun 1
    have hcle : cα ≤ p := countLt_le α.toFun 1
    have hp : p = cα + (p - cα) := (Nat.add_sub_of_le hcle).symm
    let βc : AdjHom2 .zero .zero m (cα + (p - cα)) := adjCast2 rfl hp β
    have hβc : HEq β βc := (adjCast2_heq rfl hp β).symm
    let c := countLt βc.toFun cα
    have hcle2 : c ≤ m := countLt_le βc.toFun cα
    have hcnt : countLt (adjVcomp2 α β).toFun 1 = c := by
      refine countLt_eq_of_iff (adjVcomp2 α β).toFun (adjVcomp2 α β).mono 1 c hcle2 ?_
      intro i
      dsimp only [adjVcomp2]
      refine Iff.trans (countLt_lt_iff α.toFun α.mono 1 (β.toFun i)) ?_
      rw [← adjCast2_toFun rfl hp β i i rfl]
      exact countLt_lt_iff βc.toFun βc.mono cα i
    have hβsplit : HEq (kMap00 hK adj β)
        (K.hcomp2 (kMap00 hK adj (split00L βc)) (kMap00 hK adj (split00R βc))) := by
      refine HEq.trans (heq_kMap00 hK adj rfl hp hβc) ?_
      have hsp := split00_hcomp βc
      have hsp2 : HEq βc (adjHcomp2 (split00L βc) (split00R βc) :
          AdjHom2 .zero .zero (c + (m - c)) (cα + (p - cα))) :=
        HEq.trans (heq_of_eq hsp.symm) (adjCast2_heq _ rfl _)
      exact HEq.trans (heq_kMap00 hK adj (Nat.add_sub_of_le hcle2).symm rfl hsp2)
        (kMap00_hcomp hK adj (split00L βc) (split00R βc))
    have hi := hK.hcomp2_vcomp2 (kConst00 hK adj cα) (kMap00 hK adj (split00L βc))
      (kMap00 hK adj (tail00 α)) (kMap00 hK adj (split00R βc))
    have hL : HEq (K.vcomp2 (kConst00 hK adj cα) (kMap00 hK adj (split00L βc))) (kConst00 hK adj c) :=
      kConst00_vcomp_map00 hK adj (split00L βc)
    have htail : HEq (tail00 (adjVcomp2 α β))
        (adjVcomp2 (tail00 α) (split00R βc)) := by
      refine HEq.trans (adjCast2_heq (show m - countLt (adjVcomp2 α β).toFun 1 = m - c by rw [hcnt])
        rfl (tail00 (adjVcomp2 α β))).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      have hj : j.1 < m - countLt (adjVcomp2 α β).toFun 1 := j.isLt
      have hjbd : countLt (adjVcomp2 α β).toFun 1 + j.1 < m := by rw [hcnt] at *; omega
      have hidx : (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 =
          cα + ((split00R βc).toFun i).1 := by
        have hi2 : i.1 < m - c := i.isLt
        have hic : c + i.1 < ordSize .zero .zero m := by change c + i.1 < m; omega
        let idx' : Fin (ordSize .zero .zero m) := ⟨c + i.1, hic⟩
        have hcEq : (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 = (βc.toFun idx').1 :=
          (adjCast2_toFun rfl hp β idx' _ (by change c + i.1 = countLt (adjVcomp2 α β).toFun 1 + j.1; omega)).symm
        have hge : cα ≤ (βc.toFun idx').1 := by
          have := (countLt_lt_iff βc.toFun βc.mono cα idx').mp
          by_contra hn
          exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (c + i.1 < c); omega)
        change (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 = cα + ((βc.toFun idx').1 - cα)
        rw [hcEq]; omega
      have hlti : cα + ((split00R βc).toFun i).1 < p := by
        have hbi : ((split00R βc).toFun i).1 < p - cα := ((split00R βc).toFun i).isLt
        omega
      change ((α.toFun (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩)).1 - 1) =
        ((α.toFun ⟨cα + ((split00R βc).toFun i).1, hlti⟩).1 - 1)
      have hfin : β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩ =
          ⟨cα + ((split00R βc).toFun i).1, hlti⟩ := Fin.ext hidx
      rw [hfin]
    have hR : HEq (K.vcomp2 (kMap00 hK adj (tail00 α)) (kMap00 hK adj (split00R βc)))
        (kMap00 hK adj (tail00 (adjVcomp2 α β))) := by
      have ih := kMap00_vcomp hK adj (tail00 α) (split00R βc)
      exact HEq.trans ih.symm (heq_kMap00 hK adj (by rw [hcnt]) rfl htail.symm)
    have hrhs : HEq (K.vcomp2 (kMap00 hK adj α) (kMap00 hK adj β))
        (K.hcomp2 (kConst00 hK adj c) (kMap00 hK adj (tail00 (adjVcomp2 α β)))) := by
      have hsrc : K.comp1 (gfPow adj c) (gfPow adj (m - c)) = gfPow adj m :=
        (gfPow_add hK adj c (m - c)).symm.trans (congrArg (gfPow adj) (Nat.add_sub_of_le hcle2))
      have hmid : K.comp1 (gfPow adj cα) (gfPow adj (p - cα)) = gfPow adj p :=
        (gfPow_add hK adj cα (p - cα)).symm.trans (congrArg (gfPow adj) (Nat.add_sub_of_le hcle))
      have hαcast : HEq (kMap00 hK adj α)
          (K.hcomp2 (kConst00 hK adj cα) (kMap00 hK adj (tail00 α))) := by
        dsimp only [kMap00]; exact kCast2_heq _ _ _
      refine HEq.trans (heq_kVcomp2 hsrc.symm hmid.symm (gfPow_succ_eq hK adj n') hαcast hβsplit) ?_
      refine HEq.trans (heq_of_eq hi.symm) ?_
      exact heq_kHcomp2 rfl rfl (by rw [hcnt]) rfl hL hR
    have hlhs : HEq (kMap00 hK adj (adjVcomp2 α β))
        (K.hcomp2 (kConst00 hK adj c) (kMap00 hK adj (tail00 (adjVcomp2 α β)))) := by
      dsimp only [kMap00]
      refine HEq.trans (kCast2_heq _ _ _) ?_
      exact heq_kHcomp2 (by rw [hcnt]) rfl (by rw [hcnt]) rfl (by rw [hcnt]) HEq.rfl
    exact HEq.trans hlhs hrhs.symm

private lemma kMap1_00_eq {K : Strict3CatData} (adj : AdjunctionIn K) (n : Nat) :
    kMap1 adj .zero .zero n = gfPow adj n := rfl

private lemma heq_kMap01 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m₁ m₂ n₁ n₂ : Nat} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {α : AdjHom2 .zero .one m₁ n₁} {β : AdjHom2 .zero .one m₂ n₂} (h : HEq α β) :
    HEq (kMap01 hK adj α) (kMap01 hK adj β) := by
  subst hm; subst hn; cases eq_of_heq h; exact HEq.rfl

private lemma heq_kMap10 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m₁ m₂ n₁ n₂ : Nat} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {α : AdjHom2 .one .zero m₁ n₁} {β : AdjHom2 .one .zero m₂ n₂} (h : HEq α β) :
    HEq (kMap10 hK adj α) (kMap10 hK adj β) := by
  subst hm; subst hn; cases eq_of_heq h; exact HEq.rfl

private lemma heq_kMap11 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m₁ m₂ n₁ n₂ : Nat} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {α : AdjHom2 .one .one m₁ n₁} {β : AdjHom2 .one .one m₂ n₂} (h : HEq α β) :
    HEq (kMap11 hK adj α) (kMap11 hK adj β) := by
  subst hm; subst hn; cases eq_of_heq h; exact HEq.rfl

private lemma kMap01_hcomp00 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m₁ n₁ m₂ n₂ : Nat} (u : AdjHom2 .zero .one m₁ n₁) (v : AdjHom2 .zero .zero m₂ n₂) :
    HEq (kMap01 hK adj (adjHcomp2 u v : AdjHom2 .zero .one (m₁ + m₂) (n₁ + n₂)))
      (K.hcomp2 (kMap01 hK adj u) (kMap00 hK adj v)) := by
  let γ : AdjHom2 .zero .one (m₁ + m₂) (n₁ + n₂) := adjHcomp2 u v
  change HEq (kMap01 hK adj γ) (K.hcomp2 (kMap01 hK adj u) (kMap00 hK adj v))
  let cu := countLt u.toFun 1
  have hupos : 1 ≤ cu := countLt_01_pos u
  have hule : cu - 1 ≤ m₁ := countLt_01_le u 1
  have hγ_lt : ∀ (idx : Fin (ordSize .zero .one (m₁ + m₂))) (h : idx.1 < ordSize .zero .one m₁),
      (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
    dsimp only [γ, adjHcomp2]; rw [dif_pos h]
  have hγ_ge : ∀ (idx : Fin (ordSize .zero .one (m₁ + m₂))) (h : ¬ idx.1 < ordSize .zero .one m₁),
      (γ.toFun idx).1 = ordSize .zero .one n₁ + (v.toFun ⟨idx.1 - ordSize .zero .one m₁, by
        have hi := idx.isLt; change idx.1 < m₁ + m₂ + 1 at hi; change ¬ (idx.1 < m₁ + 1) at h
        change idx.1 - (m₁ + 1) < m₂; omega⟩).1 := fun idx h => by
    dsimp only [γ, adjHcomp2]; rw [dif_neg h]
  have hcnt : countLt γ.toFun 1 = cu := by
    refine countLt_eq_of_iff γ.toFun γ.mono 1 cu (by change cu ≤ m₁ + m₂ + 1; omega) ?_
    intro i
    by_cases hlt : i.1 < ordSize .zero .one m₁
    · rw [hγ_lt i hlt]
      exact countLt_lt_iff u.toFun u.mono 1 ⟨i.1, hlt⟩
    · rw [hγ_ge i hlt]
      have hlt' : ¬ (i.1 < m₁ + 1) := hlt
      change n₁ + 1 + _ < 1 ↔ i.1 < cu
      constructor <;> intro h <;> omega
  let c := cu - 1
  have htail : HEq (tail01 γ)
      (adjHcomp2 (tail01 u) v : AdjHom2 .zero .zero ((m₁ - c) + m₂) (n₁ + n₂)) := by
    refine HEq.trans (adjCast2_heq (show m₁ + m₂ - (countLt γ.toFun 1 - 1) = m₁ - c + m₂ by
        change m₁ + m₂ - (countLt γ.toFun 1 - 1) = m₁ - (cu - 1) + m₂; rw [hcnt]; omega)
      rfl (tail01 γ)).symm (heq_of_eq ?_)
    apply adj2_cast_ext
    intro i j hij
    have hj : j.1 < m₁ + m₂ - (countLt γ.toFun 1 - 1) := j.isLt
    have hγpos : 1 ≤ countLt γ.toFun 1 := countLt_01_pos γ
    have hjbd : countLt γ.toFun 1 + j.1 < ordSize .zero .one (m₁ + m₂) := by
      change countLt γ.toFun 1 + j.1 < m₁ + m₂ + 1; omega
    let gidx : Fin (ordSize .zero .one (m₁ + m₂)) := ⟨countLt γ.toFun 1 + j.1, hjbd⟩
    change (γ.toFun gidx).1 - 1 = _
    by_cases hlt : gidx.1 < ordSize .zero .one m₁
    · rw [hγ_lt gidx hlt]
      have hlt' : countLt γ.toFun 1 + j.1 < m₁ + 1 := hlt
      have hlt2 : i.1 < ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1)) := by
        change i.1 < m₁ - c
        have hsum : cu + j.1 < m₁ + 1 := by rw [← hcnt]; exact hlt'
        omega
      dsimp only [adjHcomp2]
      rw [dif_pos hlt2]
      have heqIdx : (⟨countLt u.toFun 1 + i.1, by change cu + i.1 < m₁ + 1; omega⟩ :
          Fin (ordSize .zero .one m₁)) = ⟨gidx.1, hlt⟩ :=
        Fin.ext (by change cu + i.1 = countLt γ.toFun 1 + j.1; omega)
      change (u.toFun ⟨gidx.1, hlt⟩).1 - 1 = (u.toFun ⟨countLt u.toFun 1 + i.1, _⟩).1 - 1
      rw [heqIdx]
    · rw [hγ_ge gidx hlt]
      have hlt' : ¬ (countLt γ.toFun 1 + j.1 < m₁ + 1) := hlt
      have hge2 : ¬ (i.1 < ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1))) := by
        change ¬ (i.1 < m₁ - c); omega
      dsimp only [adjHcomp2]
      rw [dif_neg hge2]
      have heqIdx : (⟨i.1 - ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1)), by
          have hi : i.1 < adjComp1 .zero .zero .zero (m₁ - c) m₂ := i.isLt
          dsimp [adjComp1] at hi; change i.1 - (m₁ - c) < m₂; omega⟩ :
          Fin (ordSize .zero .zero m₂)) =
          ⟨gidx.1 - ordSize .zero .one m₁, by change countLt γ.toFun 1 + j.1 - (m₁ + 1) < m₂; omega⟩ :=
        Fin.ext (by change i.1 - (m₁ - c) = countLt γ.toFun 1 + j.1 - (m₁ + 1); omega)
      have hveq : (v.toFun ⟨i.1 - ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1)), by
          have hi : i.1 < adjComp1 .zero .zero .zero (m₁ - c) m₂ := i.isLt
          dsimp [adjComp1] at hi; change i.1 - (m₁ - c) < m₂; omega⟩).1 =
          (v.toFun ⟨gidx.1 - ordSize .zero .one m₁, by
            change countLt γ.toFun 1 + j.1 - (m₁ + 1) < m₂; omega⟩).1 :=
        congrArg (fun x => (v.toFun x).1) heqIdx
      change (ordSize .zero .one n₁ + (v.toFun ⟨gidx.1 - ordSize .zero .one m₁, _⟩).1 - 1) =
        ordSize .zero .zero n₁ + (v.toFun ⟨i.1 - ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1)), _⟩).1
      rw [hveq]
      change (n₁ + 1 + _ - 1) = n₁ + _
      omega
  have hrec : HEq (kMap00 hK adj (tail01 γ))
      (K.hcomp2 (kMap00 hK adj (tail01 u)) (kMap00 hK adj v)) :=
    HEq.trans (heq_kMap00 hK adj (by change m₁ + m₂ - (countLt γ.toFun 1 - 1) = m₁ - c + m₂; rw [hcnt]; omega)
      rfl htail) (kMap00_hcomp hK adj (tail01 u) v)
  dsimp only [kMap01]
  refine HEq.trans (kCast2_heq _ _ _) ?_
  have hc : HEq (kConst01 hK adj (countLt γ.toFun 1 - 1)) (kConst01 hK adj c) := by
    change HEq (kConst01 hK adj (countLt γ.toFun 1 - 1)) (kConst01 hK adj (cu - 1))
    rw [hcnt]
  have hsrcR : gfPow adj (m₁ + m₂ - (countLt γ.toFun 1 - 1)) =
      K.comp1 (gfPow adj (m₁ - c)) (gfPow adj m₂) :=
    (congrArg (gfPow adj) (by change m₁ + m₂ - (countLt γ.toFun 1 - 1) = m₁ - c + m₂; rw [hcnt]; omega)).trans
      (gfPow_add hK adj (m₁ - c) m₂)
  refine HEq.trans (heq_kHcomp2 (by change kMap1 adj .zero .one (countLt γ.toFun 1 - 1) = kMap1 adj .zero .one c; rw [hcnt])
    rfl hsrcR (gfPow_add hK adj n₁ n₂) hc hrec) ?_
  refine HEq.trans (hK.hcomp2_assoc (kConst01 hK adj c) (kMap00 hK adj (tail01 u))
    (kMap00 hK adj v)).symm ?_
  have hsrcL : K.comp1 (kMap1 adj .zero .one c) (gfPow adj (m₁ - c)) = kMap1 adj .zero .one m₁ :=
    (kMap1_comp hK adj .zero .zero .one c (m₁ - c)).symm.trans
      (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; exact Nat.add_sub_of_le hule))
  have htgtL : K.comp1 (kMap1 adj .zero .one 0) (gfPow adj n₁) = kMap1 adj .zero .one n₁ :=
    (kMap1_comp hK adj .zero .zero .one 0 n₁).symm.trans
      (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
  exact heq_kHcomp2 hsrcL htgtL rfl rfl (kCast2_heq _ _ _).symm HEq.rfl

private lemma kConst01_vcomp_map01 {K : Strict3CatData} (hK : IsStrict3Cat K)
    (adj : AdjunctionIn K) {m p : Nat} (u : AdjHom2 .zero .one m p) :
    HEq (K.vcomp2 (kConst01 hK adj p) (kMap01 hK adj u)) (kConst01 hK adj m) := by
  let c := countLt u.toFun 1 - 1
  have hle : c ≤ m := countLt_01_le u 1
  have hcm : c + (m - c) = m := Nat.add_sub_of_le hle
  have h0p : kMap1 adj .zero .one (adjComp1 .zero .zero .one 0 p) = kMap1 adj .zero .one p := by
    dsimp [adjComp1]; rw [Nat.zero_add]
  have htop : HEq (kConst01 hK adj p)
      (K.vcomp2 (kEpsF hK adj)
        (kCast2 ((kMap1_comp hK adj .zero .zero .one 0 p).symm.trans h0p)
          (kMap1_comp hK adj .zero .zero .one 0 1).symm
          (K.hcomp2 (K.id2 (kMap1 adj .zero .one 0)) (kConst00 hK adj p)))) := by
    have hz : HEq (kConst01 hK adj p) (kConst01 hK adj (0 + p)) := by rw [Nat.zero_add]
    refine HEq.trans hz (HEq.trans (kConst01_hcomp hK adj 0 p).symm ?_)
    refine heq_kVcomp2 h0p rfl rfl HEq.rfl ?_
    refine HEq.trans (kCast2_heq _ _ _) ?_
    exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl (kConst01_zero hK adj) HEq.rfl)
      (kCast2_heq _ _ _).symm
  have hi := hK.hcomp2_vcomp2 (K.id2 (kMap1 adj .zero .one 0)) (kConst01 hK adj c)
    (kConst00 hK adj p) (kMap00 hK adj (tail01 u))
  rw [hK.vcomp2_id_left] at hi
  have hu : HEq (kMap01 hK adj u) (K.hcomp2 (kConst01 hK adj c) (kMap00 hK adj (tail01 u))) := by
    dsimp only [kMap01]; exact kCast2_heq _ _ _
  have hsrc : K.comp1 (kMap1 adj .zero .one c) (gfPow adj (m - c)) = kMap1 adj .zero .one m :=
    (kMap1_comp hK adj .zero .zero .one c (m - c)).symm.trans
      (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; exact hcm))
  have hmid : K.comp1 (kMap1 adj .zero .one 0) (gfPow adj p) = kMap1 adj .zero .one p :=
    (kMap1_comp hK adj .zero .zero .one 0 p).symm.trans h0p
  refine HEq.trans (heq_kVcomp2 rfl rfl rfl htop HEq.rfl) ?_
  rw [hK.vcomp2_assoc]
  have hbot : HEq (K.vcomp2
        (kCast2 ((kMap1_comp hK adj .zero .zero .one 0 p).symm.trans h0p)
          (kMap1_comp hK adj .zero .zero .one 0 1).symm
          (K.hcomp2 (K.id2 (kMap1 adj .zero .one 0)) (kConst00 hK adj p)))
        (kMap01 hK adj u))
      (kCast2 (kMap1_comp hK adj .zero .zero .one c (m - c)).symm
        (kMap1_comp hK adj .zero .zero .one 0 1).symm
        (K.hcomp2 (kConst01 hK adj c) (kConst00 hK adj (m - c)))) := by
    refine HEq.trans (heq_kVcomp2 hsrc.symm hmid.symm
      (kMap1_comp hK adj .zero .zero .one 0 1) (kCast2_heq _ _ _) hu) ?_
    refine HEq.trans (heq_of_eq hi.symm) ?_
    exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (kConst00_vcomp_map00 hK adj (tail01 u)))
      (kCast2_heq _ _ _).symm
  refine HEq.trans (heq_kVcomp2 (congrArg (kMap1 adj .zero .one) hcm.symm) rfl rfl HEq.rfl hbot) ?_
  refine HEq.trans (kConst01_hcomp hK adj c (m - c)) ?_
  rw [hcm]

private lemma kMap01_id {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (n : Nat) :
    HEq (kMap01 hK adj (adjLData.id2 (A := .zero) (B := .one) n)) (K.id2 (kMap1 adj .zero .one n)) := by
  let idn := adjLData.id2 (A := .zero) (B := .one) n
  have hcnt : countLt idn.toFun 1 = 1 :=
    countLt_eq_of_iff idn.toFun idn.mono 1 1 (Nat.succ_le_succ (Nat.zero_le n))
      (fun i => by dsimp [idn, adjLData]; rfl)
  have htail : HEq (tail01 idn) (adjLData.id2 (A := .zero) (B := .zero) n) := by
    refine HEq.trans (adjCast2_heq (show n - (countLt idn.toFun 1 - 1) = n by rw [hcnt]; omega)
      rfl (tail01 idn)).symm (heq_of_eq ?_)
    apply adj2_cast_ext
    intro i j hij
    have hjbd : countLt idn.toFun 1 + j.1 < n + 1 := by
      have hj := j.isLt; change j.1 < n - (countLt idn.toFun 1 - 1) at hj; rw [hcnt] at *; omega
    have hidn : (idn.toFun ⟨countLt idn.toFun 1 + j.1, hjbd⟩).1 = countLt idn.toFun 1 + j.1 := rfl
    change (idn.toFun ⟨countLt idn.toFun 1 + j.1, hjbd⟩).1 - 1 =
      ((adjLData.id2 (A := .zero) (B := .zero) n).toFun i).1
    rw [hidn]
    have hij' : countLt idn.toFun 1 + j.1 = 1 + i.1 := by omega
    rw [hij']; dsimp [adjLData]; omega
  have hrec : HEq (kMap00 hK adj (tail01 idn)) (K.id2 (gfPow adj n)) :=
    HEq.trans (heq_kMap00 hK adj (by rw [hcnt]; omega) rfl htail) (kMap00_id hK adj n)
  have hc : HEq (kConst01 hK adj (countLt idn.toFun 1 - 1)) (K.id2 adj.F) := by
    rw [hcnt, Nat.sub_self]; exact kConst01_zero hK adj
  dsimp only [kMap01]
  refine HEq.trans (kCast2_heq _ _ _) ?_
  refine HEq.trans (heq_kHcomp2 (by rw [hcnt, Nat.sub_self]; rfl) rfl
    (by rw [hcnt, Nat.sub_self, Nat.sub_zero]; exact kMap1_00_eq adj n) rfl hc hrec) ?_
  exact HEq.trans (heq_of_eq (hK.hcomp2_id2 adj.F (gfPow adj n)))
    (heq_kId2 (kMap1_01_eq hK adj n).symm)

private lemma kMap01_vcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m p n : Nat} (α : AdjHom2 .zero .one p n) (β : AdjHom2 .zero .one m p) :
    HEq (kMap01 hK adj (adjVcomp2 α β)) (K.vcomp2 (kMap01 hK adj α) (kMap01 hK adj β)) := by
  let cα := countLt α.toFun 1
  have hαpos : 1 ≤ cα := countLt_01_pos α
  let k := cα - 1
  have hkle : k ≤ p := countLt_01_le α 1
  have hp : p = k + (p - k) := (Nat.add_sub_of_le hkle).symm
  let βc : AdjHom2 .zero .one m (k + (p - k)) := adjCast2 rfl hp β
  have hβc : HEq β βc := (adjCast2_heq rfl hp β).symm
  let c := countLt βc.toFun (k + 1)
  have hβpos : 1 ≤ c := by
    have hbot := βc.presBot rfl
    exact (countLt_lt_iff βc.toFun βc.mono (k + 1) ⟨0, Nat.zero_lt_succ m⟩).mp (by omega)
  have hcle : c - 1 ≤ m := countLt_01_le βc (k + 1)
  have hcnt : countLt (adjVcomp2 α β).toFun 1 = c := by
    refine countLt_eq_of_iff (adjVcomp2 α β).toFun (adjVcomp2 α β).mono 1 c (countLt_le βc.toFun (k + 1)) ?_
    intro i
    dsimp only [adjVcomp2]
    refine Iff.trans (countLt_lt_iff α.toFun α.mono 1 (β.toFun i)) ?_
    have hck : countLt α.toFun 1 = k + 1 := by omega
    rw [← adjCast2_toFun rfl hp β i i rfl, hck]
    exact countLt_lt_iff βc.toFun βc.mono (k + 1) i
  have hβsplit : HEq (kMap01 hK adj β)
      (K.hcomp2 (kMap01 hK adj (split01L βc k)) (kMap00 hK adj (split01R βc))) := by
    refine HEq.trans (heq_kMap01 hK adj rfl hp hβc) ?_
    have hsp := split01_hcomp βc
    have hsp2 : HEq βc (adjHcomp2 (split01L βc k) (split01R βc) :
        AdjHom2 .zero .one ((c - 1) + (m - (c - 1))) (k + (p - k))) :=
      HEq.trans (heq_of_eq hsp.symm) (adjCast2_heq _ rfl _)
    exact HEq.trans (heq_kMap01 hK adj (Nat.add_sub_of_le hcle).symm rfl hsp2)
      (kMap01_hcomp00 hK adj (split01L βc k) (split01R βc))
  have hi := hK.hcomp2_vcomp2 (kConst01 hK adj k) (kMap01 hK adj (split01L βc k))
    (kMap00 hK adj (tail01 α)) (kMap00 hK adj (split01R βc))
  have hL : HEq (K.vcomp2 (kConst01 hK adj k) (kMap01 hK adj (split01L βc k)))
      (kConst01 hK adj (c - 1)) :=
    kConst01_vcomp_map01 hK adj (split01L βc k)
  have htail : HEq (tail01 (adjVcomp2 α β)) (adjVcomp2 (tail01 α) (split01R βc)) := by
    refine HEq.trans (adjCast2_heq (show m - (countLt (adjVcomp2 α β).toFun 1 - 1) = m - (c - 1) by
        rw [hcnt]) rfl (tail01 (adjVcomp2 α β))).symm (heq_of_eq ?_)
    apply adj2_cast_ext
    intro i j hij
    have hj : j.1 < m - (countLt (adjVcomp2 α β).toFun 1 - 1) := j.isLt
    have hposv : 1 ≤ countLt (adjVcomp2 α β).toFun 1 := countLt_01_pos (adjVcomp2 α β)
    have hjbd : countLt (adjVcomp2 α β).toFun 1 + j.1 < ordSize .zero .one m := by
      change countLt (adjVcomp2 α β).toFun 1 + j.1 < m + 1; omega
    have hi2 : i.1 < m - (c - 1) := i.isLt
    have hic : c + i.1 < ordSize .zero .one m := by change c + i.1 < m + 1; omega
    let idx' : Fin (ordSize .zero .one m) := ⟨c + i.1, hic⟩
    have hcEq : (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 = (βc.toFun idx').1 :=
      (adjCast2_toFun rfl hp β idx' _ (by change c + i.1 = countLt (adjVcomp2 α β).toFun 1 + j.1; omega)).symm
    have hge : k + 1 ≤ (βc.toFun idx').1 := by
      have := (countLt_lt_iff βc.toFun βc.mono (k + 1) idx').mp
      by_contra hn
      exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (c + i.1 < c); omega)
    have hidx : (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 =
        (k + 1) + ((split01R βc).toFun i).1 := by
      change (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 =
        (k + 1) + ((βc.toFun idx').1 - (k + 1))
      rw [hcEq]; omega
    have hlti : cα + ((split01R βc).toFun i).1 < ordSize .zero .one p := by
      have hbi : ((split01R βc).toFun i).1 < p - k := ((split01R βc).toFun i).isLt
      change cα + ((split01R βc).toFun i).1 < p + 1; omega
    have hidx2 : (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 =
        cα + ((split01R βc).toFun i).1 := by
      have hck : cα = k + 1 := by omega
      rw [hidx, hck]
    have hfin : β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩ =
        ⟨cα + ((split01R βc).toFun i).1, hlti⟩ := Fin.ext hidx2
    change ((α.toFun (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩)).1 - 1) =
      ((α.toFun ⟨countLt α.toFun 1 + ((split01R βc).toFun i).1, _⟩).1 - 1)
    rw [hfin]
  have hR : HEq (K.vcomp2 (kMap00 hK adj (tail01 α)) (kMap00 hK adj (split01R βc)))
      (kMap00 hK adj (tail01 (adjVcomp2 α β))) :=
    HEq.trans (kMap00_vcomp hK adj (tail01 α) (split01R βc)).symm
      (heq_kMap00 hK adj (by rw [hcnt]) rfl htail.symm)
  have hrhs : HEq (K.vcomp2 (kMap01 hK adj α) (kMap01 hK adj β))
      (K.hcomp2 (kConst01 hK adj (c - 1)) (kMap00 hK adj (tail01 (adjVcomp2 α β)))) := by
    have hsrc : K.comp1 (kMap1 adj .zero .one (c - 1)) (gfPow adj (m - (c - 1))) =
        kMap1 adj .zero .one m :=
      (kMap1_comp hK adj .zero .zero .one (c - 1) (m - (c - 1))).symm.trans
        (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; exact Nat.add_sub_of_le hcle))
    have hmid : K.comp1 (kMap1 adj .zero .one k) (gfPow adj (p - k)) = kMap1 adj .zero .one p :=
      (kMap1_comp hK adj .zero .zero .one k (p - k)).symm.trans
        (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; exact Nat.add_sub_of_le hkle))
    have htgt : K.comp1 (kMap1 adj .zero .one 0) (gfPow adj n) = kMap1 adj .zero .one n :=
      (kMap1_comp hK adj .zero .zero .one 0 n).symm.trans
        (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
    have hαcast : HEq (kMap01 hK adj α)
        (K.hcomp2 (kConst01 hK adj k) (kMap00 hK adj (tail01 α))) := by
      dsimp only [kMap01]; exact kCast2_heq _ _ _
    refine HEq.trans (heq_kVcomp2 hsrc.symm hmid.symm htgt.symm hαcast hβsplit) ?_
    refine HEq.trans (heq_of_eq hi.symm) ?_
    exact heq_kHcomp2 rfl rfl (by rw [hcnt]) rfl hL hR
  have hlhs : HEq (kMap01 hK adj (adjVcomp2 α β))
      (K.hcomp2 (kConst01 hK adj (c - 1)) (kMap00 hK adj (tail01 (adjVcomp2 α β)))) := by
    dsimp only [kMap01]
    refine HEq.trans (kCast2_heq _ _ _) ?_
    exact heq_kHcomp2 (by rw [hcnt]) rfl (by rw [hcnt]; exact kMap1_00_eq adj _) rfl (by rw [hcnt]) HEq.rfl
  exact HEq.trans hlhs hrhs.symm

private lemma kMap10_hcomp00 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m₁ n₁ m₂ n₂ : Nat} (u : AdjHom2 .zero .zero m₁ n₁) (v : AdjHom2 .one .zero m₂ n₂) :
    HEq (kMap10 hK adj (adjHcomp2 u v : AdjHom2 .one .zero (m₁ + m₂) (n₁ + n₂)))
      (K.hcomp2 (kMap00 hK adj u) (kMap10 hK adj v)) := by
  let γ : AdjHom2 .one .zero (m₁ + m₂) (n₁ + n₂) := adjHcomp2 u v
  change HEq (kMap10 hK adj γ) (K.hcomp2 (kMap00 hK adj u) (kMap10 hK adj v))
  let cv := countLt v.toFun n₂
  have hvle : cv ≤ m₂ := countLt_10_le v n₂ (Nat.le_refl n₂)
  have hγ_lt : ∀ (idx : Fin (ordSize .one .zero (m₁ + m₂))) (h : idx.1 < ordSize .zero .zero m₁),
      (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
    dsimp only [γ, adjHcomp2]; rw [dif_pos h]
  have hγ_ge : ∀ (idx : Fin (ordSize .one .zero (m₁ + m₂))) (h : ¬ idx.1 < ordSize .zero .zero m₁),
      (γ.toFun idx).1 = ordSize .zero .zero n₁ + (v.toFun ⟨idx.1 - ordSize .zero .zero m₁, by
        have hi := idx.isLt; change idx.1 < m₁ + m₂ + 1 at hi; change ¬ (idx.1 < m₁) at h
        change idx.1 - m₁ < m₂ + 1; omega⟩).1 := fun idx h => by
    dsimp only [γ, adjHcomp2]; rw [dif_neg h]
  have hcnt : countLt γ.toFun (n₁ + n₂) = m₁ + cv := by
    refine countLt_eq_of_iff γ.toFun γ.mono (n₁ + n₂) (m₁ + cv) (by change m₁ + cv ≤ m₁ + m₂ + 1; omega) ?_
    intro i
    by_cases hlt : i.1 < ordSize .zero .zero m₁
    · rw [hγ_lt i hlt]
      have hu : (u.toFun ⟨i.1, hlt⟩).1 < n₁ := (u.toFun ⟨i.1, hlt⟩).isLt
      change (u.toFun ⟨i.1, hlt⟩).1 < n₁ + n₂ ↔ i.1 < m₁ + cv
      have hlt' : i.1 < m₁ := hlt
      constructor <;> intro _ <;> omega
    · rw [hγ_ge i hlt]
      have hlt' : ¬ (i.1 < m₁) := hlt
      have hvlt := countLt_lt_iff v.toFun v.mono n₂ ⟨i.1 - ordSize .zero .zero m₁, by
        have hi := i.isLt; change i.1 < m₁ + m₂ + 1 at hi; change i.1 - m₁ < m₂ + 1; omega⟩
      change n₁ + (v.toFun ⟨i.1 - ordSize .zero .zero m₁, _⟩).1 < n₁ + n₂ ↔ i.1 < m₁ + cv
      constructor
      · intro h
        have h1 : i.1 - m₁ < cv := hvlt.mp (by omega)
        omega
      · intro h
        have hsub : i.1 - m₁ < cv := by omega
        have := hvlt.mpr hsub
        omega
  have hsplit : HEq (split10L γ (n₁ + n₂) (Nat.le_refl _))
      (adjHcomp2 u (split10L v n₂ (Nat.le_refl n₂)) :
        AdjHom2 .zero .zero (m₁ + cv) (n₁ + n₂)) := by
    refine HEq.trans (adjCast2_heq (show countLt γ.toFun (n₁ + n₂) = m₁ + cv from hcnt) rfl
      (split10L γ (n₁ + n₂) (Nat.le_refl _))).symm (heq_of_eq ?_)
    apply adj2_cast_ext
    intro i j hij
    have hj : j.1 < countLt γ.toFun (n₁ + n₂) := j.isLt
    have hjbd : j.1 < ordSize .one .zero (m₁ + m₂) := by
      have hle := countLt_10_le γ (n₁ + n₂) (Nat.le_refl _)
      change j.1 < m₁ + m₂ + 1; omega
    let gidx : Fin (ordSize .one .zero (m₁ + m₂)) := ⟨j.1, hjbd⟩
    change (γ.toFun gidx).1 = _
    by_cases hlt : gidx.1 < ordSize .zero .zero m₁
    · rw [hγ_lt gidx hlt]
      have hlt2 : i.1 < ordSize .zero .zero m₁ := by change i.1 < m₁; change j.1 < m₁ at hlt; omega
      dsimp only [adjHcomp2]
      rw [dif_pos hlt2]
      exact congrArg (fun x => (u.toFun x).1) (Fin.ext hij.symm)
    · rw [hγ_ge gidx hlt]
      have hlt' : ¬ (j.1 < m₁) := hlt
      have hge2 : ¬ (i.1 < ordSize .zero .zero m₁) := by change ¬ (i.1 < m₁); omega
      dsimp only [adjHcomp2]
      rw [dif_neg hge2]
      dsimp [split10L]
      have heqIdx : (⟨i.1 - ordSize .zero .zero m₁, by
          have hi : i.1 < adjComp1 .zero .zero .zero m₁ cv := i.isLt
          dsimp [adjComp1] at hi; change i.1 - m₁ < m₂ + 1; omega⟩ :
          Fin (ordSize .one .zero m₂)) = ⟨gidx.1 - ordSize .zero .zero m₁, by
          change j.1 - m₁ < m₂ + 1; omega⟩ :=
        Fin.ext (by change i.1 - m₁ = j.1 - m₁; omega)
      have hveq : (v.toFun ⟨i.1 - ordSize .zero .zero m₁, by
          have hi : i.1 < adjComp1 .zero .zero .zero m₁ cv := i.isLt
          dsimp [adjComp1] at hi; change i.1 - m₁ < m₂ + 1; omega⟩).1 =
          (v.toFun ⟨gidx.1 - ordSize .zero .zero m₁, by change j.1 - m₁ < m₂ + 1; omega⟩).1 :=
        congrArg (fun x => (v.toFun x).1) heqIdx
      change ordSize .zero .zero n₁ + (v.toFun ⟨gidx.1 - ordSize .zero .zero m₁, _⟩).1 =
        ordSize .zero .zero n₁ + (v.toFun ⟨i.1 - ordSize .zero .zero m₁, _⟩).1
      rw [hveq]
  have hrec : HEq (kMap00 hK adj (split10L γ (n₁ + n₂) (Nat.le_refl _)))
      (K.hcomp2 (kMap00 hK adj u) (kMap00 hK adj (split10L v n₂ (Nat.le_refl n₂)))) :=
    HEq.trans (heq_kMap00 hK adj hcnt rfl hsplit)
      (kMap00_hcomp hK adj u (split10L v n₂ (Nat.le_refl n₂)))
  dsimp only [kMap10]
  refine HEq.trans (kCast2_heq _ _ _) ?_
  have hc : HEq (kConst10 hK adj (m₁ + m₂ - countLt γ.toFun (n₁ + n₂))) (kConst10 hK adj (m₂ - cv)) := by
    rw [show m₁ + m₂ - countLt γ.toFun (n₁ + n₂) = m₂ - cv by rw [hcnt]; omega]
  have hcsrc : kMap1 adj .one .zero (m₁ + m₂ - countLt γ.toFun (n₁ + n₂)) =
      kMap1 adj .one .zero (m₂ - cv) := by
    rw [show m₁ + m₂ - countLt γ.toFun (n₁ + n₂) = m₂ - cv by rw [hcnt]; omega]
  refine HEq.trans (heq_kHcomp2 ((congrArg (gfPow adj) hcnt).trans (gfPow_add hK adj m₁ cv))
    (gfPow_add hK adj n₁ n₂) hcsrc rfl hrec hc) ?_
  refine HEq.trans (hK.hcomp2_assoc (kMap00 hK adj u)
    (kMap00 hK adj (split10L v n₂ (Nat.le_refl n₂))) (kConst10 hK adj (m₂ - cv))) ?_
  have htgtR : K.comp1 (gfPow adj n₂) (kMap1 adj .one .zero 0) = kMap1 adj .one .zero n₂ :=
    (kMap1_comp hK adj .one .zero .zero n₂ 0).symm.trans (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]))
  have hsrcR : K.comp1 (gfPow adj cv) (kMap1 adj .one .zero (m₂ - cv)) = kMap1 adj .one .zero m₂ :=
    (kMap1_comp hK adj .one .zero .zero cv (m₂ - cv)).symm.trans
      (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]; exact Nat.add_sub_of_le hvle))
  exact heq_kHcomp2 rfl rfl hsrcR htgtR HEq.rfl (kCast2_heq _ _ _).symm

private lemma kConst10_vcomp_map10 {K : Strict3CatData} (hK : IsStrict3Cat K)
    (adj : AdjunctionIn K) {m p : Nat} (v : AdjHom2 .one .zero m p) :
    HEq (K.vcomp2 (kConst10 hK adj p) (kMap10 hK adj v)) (kConst10 hK adj m) := by
  let m' := countLt v.toFun p
  have hle : m' ≤ m := countLt_10_le v p (Nat.le_refl p)
  have hm : m' + (m - m') = m := Nat.add_sub_of_le hle
  have hp0 : kMap1 adj .one .zero (adjComp1 .one .zero .zero p 0) = kMap1 adj .one .zero p := by
    dsimp [adjComp1]
  have htop : HEq (kConst10 hK adj p)
      (K.vcomp2 (kGEps hK adj)
        (kCast2 ((kMap1_comp hK adj .one .zero .zero p 0).symm.trans hp0)
          (kMap1_comp hK adj .one .zero .zero 1 0).symm
          (K.hcomp2 (kConst00 hK adj p) (K.id2 (kMap1 adj .one .zero 0))))) := by
    have hz : HEq (kConst10 hK adj p) (kConst10 hK adj (p + 0)) := HEq.rfl
    refine HEq.trans hz (HEq.trans (kConst10_hcomp hK adj p 0).symm ?_)
    refine heq_kVcomp2 hp0 rfl rfl HEq.rfl ?_
    refine HEq.trans (kCast2_heq _ _ _) ?_
    exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (kConst10_zero hK adj))
      (kCast2_heq _ _ _).symm
  have hi := hK.hcomp2_vcomp2 (kConst00 hK adj p) (kMap00 hK adj (split10L v p (Nat.le_refl p)))
    (K.id2 (kMap1 adj .one .zero 0)) (kConst10 hK adj (m - m'))
  rw [hK.vcomp2_id_left] at hi
  have hv : HEq (kMap10 hK adj v)
      (K.hcomp2 (kMap00 hK adj (split10L v p (Nat.le_refl p))) (kConst10 hK adj (m - m'))) := by
    dsimp only [kMap10]; exact kCast2_heq _ _ _
  have hsrc : K.comp1 (gfPow adj m') (kMap1 adj .one .zero (m - m')) = kMap1 adj .one .zero m :=
    (kMap1_comp hK adj .one .zero .zero m' (m - m')).symm.trans
      (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]; exact hm))
  have hmid : K.comp1 (gfPow adj p) (kMap1 adj .one .zero 0) = kMap1 adj .one .zero p :=
    (kMap1_comp hK adj .one .zero .zero p 0).symm.trans hp0
  refine HEq.trans (heq_kVcomp2 rfl rfl rfl htop HEq.rfl) ?_
  rw [hK.vcomp2_assoc]
  have hbot : HEq (K.vcomp2
        (kCast2 ((kMap1_comp hK adj .one .zero .zero p 0).symm.trans hp0)
          (kMap1_comp hK adj .one .zero .zero 1 0).symm
          (K.hcomp2 (kConst00 hK adj p) (K.id2 (kMap1 adj .one .zero 0))))
        (kMap10 hK adj v))
      (kCast2 (kMap1_comp hK adj .one .zero .zero m' (m - m')).symm
        (kMap1_comp hK adj .one .zero .zero 1 0).symm
        (K.hcomp2 (kConst00 hK adj m') (kConst10 hK adj (m - m')))) := by
    refine HEq.trans (heq_kVcomp2 hsrc.symm hmid.symm
      (kMap1_comp hK adj .one .zero .zero 1 0) (kCast2_heq _ _ _) hv) ?_
    refine HEq.trans (heq_of_eq hi.symm) ?_
    exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl
      (kConst00_vcomp_map00 hK adj (split10L v p (Nat.le_refl p))) HEq.rfl)
      (kCast2_heq _ _ _).symm
  refine HEq.trans (heq_kVcomp2 (congrArg (kMap1 adj .one .zero) hm.symm) rfl rfl HEq.rfl hbot) ?_
  refine HEq.trans (kConst10_hcomp hK adj m' (m - m')) ?_
  rw [hm]

private lemma kMap10_id {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (n : Nat) :
    HEq (kMap10 hK adj (adjLData.id2 (A := .one) (B := .zero) n)) (K.id2 (kMap1 adj .one .zero n)) := by
  let idn := adjLData.id2 (A := .one) (B := .zero) n
  have hcnt : countLt idn.toFun n = n :=
    countLt_eq_of_iff idn.toFun idn.mono n n (Nat.le_succ n)
      (fun i => by dsimp [idn, adjLData]; rfl)
  have hsplit : HEq (split10L idn n (Nat.le_refl n)) (adjLData.id2 (A := .zero) (B := .zero) n) := by
    refine HEq.trans (adjCast2_heq hcnt rfl (split10L idn n (Nat.le_refl n))).symm (heq_of_eq ?_)
    apply adj2_cast_ext
    intro i j hij
    dsimp [split10L, idn, adjLData]; exact hij.symm
  have hrec : HEq (kMap00 hK adj (split10L idn n (Nat.le_refl n))) (K.id2 (gfPow adj n)) :=
    HEq.trans (heq_kMap00 hK adj hcnt rfl hsplit) (kMap00_id hK adj n)
  have hc : HEq (kConst10 hK adj (n - countLt idn.toFun n)) (K.id2 adj.G) := by
    rw [hcnt, Nat.sub_self]; exact kConst10_zero hK adj
  dsimp only [kMap10]
  refine HEq.trans (kCast2_heq _ _ _) ?_
  refine HEq.trans (heq_kHcomp2 (by rw [hcnt]; exact kMap1_00_eq adj n) rfl
    (by rw [hcnt, Nat.sub_self]; rfl) rfl hrec hc) ?_
  exact HEq.trans (heq_of_eq (hK.hcomp2_id2 (gfPow adj n) adj.G))
    (heq_kId2 (kMap1_10_eq hK adj n).symm)

private lemma kMap10_vcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m p n : Nat} (α : AdjHom2 .one .zero p n) (β : AdjHom2 .one .zero m p) :
    HEq (kMap10 hK adj (adjVcomp2 α β)) (K.vcomp2 (kMap10 hK adj α) (kMap10 hK adj β)) := by
  let k := countLt α.toFun n
  have hkle : k ≤ p := countLt_10_le α n (Nat.le_refl n)
  have hp : p = k + (p - k) := (Nat.add_sub_of_le hkle).symm
  let βc : AdjHom2 .one .zero m (k + (p - k)) := adjCast2 rfl hp β
  have hβc : HEq β βc := (adjCast2_heq rfl hp β).symm
  let c := countLt βc.toFun k
  have hcle : c ≤ m := countLt_10_le βc k (Nat.le_add_right k (p - k))
  have hcnt : countLt (adjVcomp2 α β).toFun n = c := by
    refine countLt_eq_of_iff (adjVcomp2 α β).toFun (adjVcomp2 α β).mono n c (Nat.le_trans hcle (Nat.le_succ m)) ?_
    intro i
    dsimp only [adjVcomp2]
    refine Iff.trans (countLt_lt_iff α.toFun α.mono n (β.toFun i)) ?_
    rw [← adjCast2_toFun rfl hp β i i rfl]
    exact countLt_lt_iff βc.toFun βc.mono k i
  have hβsplit : HEq (kMap10 hK adj β)
      (K.hcomp2 (kMap00 hK adj (split10L βc k (Nat.le_add_right k (p - k))))
        (kMap10 hK adj (split10R βc))) := by
    refine HEq.trans (heq_kMap10 hK adj rfl hp hβc) ?_
    have hsp := split10_hcomp βc
    have hsp2 : HEq βc (adjHcomp2 (split10L βc k (Nat.le_add_right k (p - k))) (split10R βc) :
        AdjHom2 .one .zero (c + (m - c)) (k + (p - k))) :=
      HEq.trans (heq_of_eq hsp.symm) (adjCast2_heq _ rfl _)
    exact HEq.trans (heq_kMap10 hK adj (Nat.add_sub_of_le hcle).symm rfl hsp2)
      (kMap10_hcomp00 hK adj (split10L βc k (Nat.le_add_right k (p - k))) (split10R βc))
  have hi := hK.hcomp2_vcomp2 (kMap00 hK adj (split10L α n (Nat.le_refl n)))
    (kMap00 hK adj (split10L βc k (Nat.le_add_right k (p - k))))
    (kConst10 hK adj (p - k)) (kMap10 hK adj (split10R βc))
  have hR : HEq (K.vcomp2 (kConst10 hK adj (p - k)) (kMap10 hK adj (split10R βc)))
      (kConst10 hK adj (m - c)) :=
    kConst10_vcomp_map10 hK adj (split10R βc)
  have hsplitL : HEq (split10L (adjVcomp2 α β) n (Nat.le_refl n))
      (adjVcomp2 (split10L α n (Nat.le_refl n)) (split10L βc k (Nat.le_add_right k (p - k)))) := by
    refine HEq.trans (adjCast2_heq hcnt rfl (split10L (adjVcomp2 α β) n (Nat.le_refl n))).symm
      (heq_of_eq ?_)
    apply adj2_cast_ext
    intro i j hij
    dsimp [split10L, adjVcomp2]
    have hle1 : countLt (adjVcomp2 α β).toFun n ≤ m := by rw [hcnt]; exact hcle
    have hj : j.1 < countLt (adjVcomp2 α β).toFun n := j.isLt
    have hjbd : j.1 < ordSize .one .zero m := by change j.1 < m + 1; omega
    have hi : i.1 < c := i.isLt
    have hibd : i.1 < ordSize .one .zero m := by change i.1 < m + 1; omega
    have hiβ : (β.toFun ⟨j.1, hjbd⟩).1 = (βc.toFun ⟨i.1, hibd⟩).1 :=
      (adjCast2_toFun rfl hp β ⟨i.1, hibd⟩ ⟨j.1, hjbd⟩ hij).symm
    exact congrArg (fun x => (α.toFun x).1) (Fin.ext hiβ)
  have hL : HEq (K.vcomp2 (kMap00 hK adj (split10L α n (Nat.le_refl n)))
        (kMap00 hK adj (split10L βc k (Nat.le_add_right k (p - k)))))
      (kMap00 hK adj (split10L (adjVcomp2 α β) n (Nat.le_refl n))) :=
    HEq.trans (kMap00_vcomp hK adj (split10L α n (Nat.le_refl n))
        (split10L βc k (Nat.le_add_right k (p - k)))).symm
      (heq_kMap00 hK adj hcnt.symm rfl hsplitL.symm)
  have hrhs : HEq (K.vcomp2 (kMap10 hK adj α) (kMap10 hK adj β))
      (K.hcomp2 (kMap00 hK adj (split10L (adjVcomp2 α β) n (Nat.le_refl n)))
        (kConst10 hK adj (m - c))) := by
    have hsrc : K.comp1 (gfPow adj c) (kMap1 adj .one .zero (m - c)) = kMap1 adj .one .zero m :=
      (kMap1_comp hK adj .one .zero .zero c (m - c)).symm.trans
        (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]; exact Nat.add_sub_of_le hcle))
    have hmid : K.comp1 (gfPow adj k) (kMap1 adj .one .zero (p - k)) = kMap1 adj .one .zero p :=
      (kMap1_comp hK adj .one .zero .zero k (p - k)).symm.trans
        (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]; exact Nat.add_sub_of_le hkle))
    have htgt : K.comp1 (gfPow adj n) (kMap1 adj .one .zero 0) = kMap1 adj .one .zero n :=
      (kMap1_comp hK adj .one .zero .zero n 0).symm.trans (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]))
    have hαcast : HEq (kMap10 hK adj α)
        (K.hcomp2 (kMap00 hK adj (split10L α n (Nat.le_refl n))) (kConst10 hK adj (p - k))) := by
      dsimp only [kMap10]; exact kCast2_heq _ _ _
    refine HEq.trans (heq_kVcomp2 hsrc.symm hmid.symm htgt.symm hαcast hβsplit) ?_
    refine HEq.trans (heq_of_eq hi.symm) ?_
    exact heq_kHcomp2 (by rw [hcnt]) rfl rfl rfl hL hR
  have hlhs : HEq (kMap10 hK adj (adjVcomp2 α β))
      (K.hcomp2 (kMap00 hK adj (split10L (adjVcomp2 α β) n (Nat.le_refl n)))
        (kConst10 hK adj (m - c))) := by
    dsimp only [kMap10]
    refine HEq.trans (kCast2_heq _ _ _) ?_
    exact heq_kHcomp2 rfl rfl (by rw [hcnt]) rfl HEq.rfl (by rw [hcnt])
  exact HEq.trans hlhs hrhs.symm

private lemma kMap11_hcomp01_10 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m₁ n₁ m₂ n₂ : Nat} (u : AdjHom2 .zero .one m₁ n₁) (v : AdjHom2 .one .zero m₂ n₂) :
    HEq (kMap11 hK adj (adjHcomp2 u v : AdjHom2 .one .one (m₁ + m₂ + 1) (n₁ + n₂ + 1)))
      (K.hcomp2 (kMap01 hK adj u) (kMap10 hK adj v)) := by
  let γ : AdjHom2 .one .one (m₁ + m₂ + 1) (n₁ + n₂ + 1) := adjHcomp2 u v
  change HEq (kMap11 hK adj γ) (K.hcomp2 (kMap01 hK adj u) (kMap10 hK adj v))
  let cu := countLt u.toFun 1
  have hupos : 1 ≤ cu := countLt_01_pos u
  have hule : cu - 1 ≤ m₁ := countLt_01_le u 1
  let a₀ := cu - 1
  have hγ_lt : ∀ (idx : Fin (ordSize .one .one (m₁ + m₂ + 1))) (h : idx.1 < ordSize .zero .one m₁),
      (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
    dsimp only [γ, adjHcomp2]; rw [dif_pos h]
  have hγ_ge : ∀ (idx : Fin (ordSize .one .one (m₁ + m₂ + 1))) (h : ¬ idx.1 < ordSize .zero .one m₁),
      (γ.toFun idx).1 = ordSize .zero .one n₁ + (v.toFun ⟨idx.1 - ordSize .zero .one m₁, by
        have hi := idx.isLt; change idx.1 < m₁ + m₂ + 2 at hi; change ¬ (idx.1 < m₁ + 1) at h
        change idx.1 - (m₁ + 1) < m₂ + 1; omega⟩).1 := fun idx h => by
    dsimp only [γ, adjHcomp2]; rw [dif_neg h]
  have hcnt : countLt γ.toFun 1 = cu := by
    refine countLt_eq_of_iff γ.toFun γ.mono 1 cu (by change cu ≤ m₁ + m₂ + 2; omega) ?_
    intro i
    by_cases hlt : i.1 < ordSize .zero .one m₁
    · rw [hγ_lt i hlt]
      exact countLt_lt_iff u.toFun u.mono 1 ⟨i.1, hlt⟩
    · rw [hγ_ge i hlt]
      have hlt' : ¬ (i.1 < m₁ + 1) := hlt
      change n₁ + 1 + _ < 1 ↔ i.1 < cu
      constructor <;> intro h <;> omega
  have htail : HEq (tail11 γ)
      (adjHcomp2 (tail01 u) v : AdjHom2 .one .zero ((m₁ - a₀) + m₂) (n₁ + n₂)) := by
    refine HEq.trans (adjCast2_heq (show m₁ + m₂ - (countLt γ.toFun 1 - 1) = m₁ - a₀ + m₂ by
        change m₁ + m₂ - (countLt γ.toFun 1 - 1) = m₁ - (cu - 1) + m₂; rw [hcnt]; omega)
      rfl (tail11 γ)).symm (heq_of_eq ?_)
    apply adj2_cast_ext
    intro i j hij
    have hj : j.1 < m₁ + m₂ - (countLt γ.toFun 1 - 1) + 1 := j.isLt
    have hγb := countLt_11_bounds γ 1 (Nat.le_refl 1) (Nat.le_add_left 1 (n₁ + n₂))
    have hjbd : countLt γ.toFun 1 + j.1 < ordSize .one .one (m₁ + m₂ + 1) := by
      change countLt γ.toFun 1 + j.1 < m₁ + m₂ + 2; omega
    let gidx : Fin (ordSize .one .one (m₁ + m₂ + 1)) := ⟨countLt γ.toFun 1 + j.1, hjbd⟩
    change (γ.toFun gidx).1 - 1 = _
    by_cases hlt : gidx.1 < ordSize .zero .one m₁
    · rw [hγ_lt gidx hlt]
      have hlt' : countLt γ.toFun 1 + j.1 < m₁ + 1 := hlt
      have hlt2 : i.1 < ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1)) := by
        change i.1 < m₁ - a₀
        have hsum : cu + j.1 < m₁ + 1 := by rw [← hcnt]; exact hlt'
        omega
      dsimp only [adjHcomp2]
      rw [dif_pos hlt2]
      have heqIdx : (⟨countLt u.toFun 1 + i.1, by change cu + i.1 < m₁ + 1; omega⟩ :
          Fin (ordSize .zero .one m₁)) = ⟨gidx.1, hlt⟩ :=
        Fin.ext (by change cu + i.1 = countLt γ.toFun 1 + j.1; omega)
      change (u.toFun ⟨gidx.1, hlt⟩).1 - 1 = (u.toFun ⟨countLt u.toFun 1 + i.1, _⟩).1 - 1
      rw [heqIdx]
    · rw [hγ_ge gidx hlt]
      have hlt' : ¬ (countLt γ.toFun 1 + j.1 < m₁ + 1) := hlt
      have hge2 : ¬ (i.1 < ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1))) := by
        change ¬ (i.1 < m₁ - a₀); omega
      dsimp only [adjHcomp2]
      rw [dif_neg hge2]
      have heqIdx : (⟨i.1 - ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1)), by
          have hi : i.1 < ordSize .one .zero (adjComp1 .zero .zero .zero (m₁ - a₀) m₂) := i.isLt
          dsimp [adjComp1] at hi; change i.1 - (m₁ - a₀) < m₂ + 1; omega⟩ :
          Fin (ordSize .one .zero m₂)) =
          ⟨gidx.1 - ordSize .zero .one m₁, by change countLt γ.toFun 1 + j.1 - (m₁ + 1) < m₂ + 1; omega⟩ :=
        Fin.ext (by change i.1 - (m₁ - a₀) = countLt γ.toFun 1 + j.1 - (m₁ + 1); omega)
      have hveq : (v.toFun ⟨i.1 - ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1)), by
          have hi : i.1 < ordSize .one .zero (adjComp1 .zero .zero .zero (m₁ - a₀) m₂) := i.isLt
          dsimp [adjComp1] at hi; change i.1 - (m₁ - a₀) < m₂ + 1; omega⟩).1 =
          (v.toFun ⟨gidx.1 - ordSize .zero .one m₁, by
            change countLt γ.toFun 1 + j.1 - (m₁ + 1) < m₂ + 1; omega⟩).1 :=
        congrArg (fun x => (v.toFun x).1) heqIdx
      change (ordSize .zero .one n₁ + (v.toFun ⟨gidx.1 - ordSize .zero .one m₁, _⟩).1 - 1) =
        ordSize .zero .zero n₁ + (v.toFun ⟨i.1 - ordSize .zero .zero (m₁ - (countLt u.toFun 1 - 1)), _⟩).1
      rw [hveq]
      change (n₁ + 1 + _ - 1) = n₁ + _
      omega
  have hrec : HEq (kMap10 hK adj (tail11 γ))
      (K.hcomp2 (kMap00 hK adj (tail01 u)) (kMap10 hK adj v)) :=
    HEq.trans (heq_kMap10 hK adj (by change m₁ + m₂ - (countLt γ.toFun 1 - 1) = m₁ - a₀ + m₂; rw [hcnt]; omega)
      rfl htail) (kMap10_hcomp00 hK adj (tail01 u) v)
  dsimp only [kMap11]
  refine HEq.trans (kCast2_heq _ _ _) ?_
  have hc : HEq (kConst01 hK adj (countLt γ.toFun 1 - 1)) (kConst01 hK adj a₀) := by
    change HEq (kConst01 hK adj (countLt γ.toFun 1 - 1)) (kConst01 hK adj (cu - 1))
    rw [hcnt]
  have hsrcR : kMap1 adj .one .zero (m₁ + m₂ - (countLt γ.toFun 1 - 1)) =
      K.comp1 (gfPow adj (m₁ - a₀)) (kMap1 adj .one .zero m₂) :=
    (congrArg (kMap1 adj .one .zero) (by change m₁ + m₂ - (countLt γ.toFun 1 - 1) = m₁ - a₀ + m₂; rw [hcnt]; omega)).trans
      (kMap1_comp hK adj .one .zero .zero (m₁ - a₀) m₂)
  refine HEq.trans (heq_kHcomp2 (by change kMap1 adj .zero .one (countLt γ.toFun 1 - 1) = kMap1 adj .zero .one a₀; rw [hcnt])
    rfl hsrcR (kMap1_comp hK adj .one .zero .zero n₁ n₂) hc hrec) ?_
  refine HEq.trans (hK.hcomp2_assoc (kConst01 hK adj a₀) (kMap00 hK adj (tail01 u))
    (kMap10 hK adj v)).symm ?_
  have hsrcL : K.comp1 (kMap1 adj .zero .one a₀) (gfPow adj (m₁ - a₀)) = kMap1 adj .zero .one m₁ :=
    (kMap1_comp hK adj .zero .zero .one a₀ (m₁ - a₀)).symm.trans
      (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; exact Nat.add_sub_of_le hule))
  have htgtL : K.comp1 (kMap1 adj .zero .one 0) (gfPow adj n₁) = kMap1 adj .zero .one n₁ :=
    (kMap1_comp hK adj .zero .zero .one 0 n₁).symm.trans
      (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
  exact heq_kHcomp2 hsrcL htgtL rfl rfl (kCast2_heq _ _ _).symm HEq.rfl

private lemma kMap11_id {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ (n : Nat), HEq (kMap11 hK adj (adjLData.id2 (A := .one) (B := .one) n))
      (K.id2 (kMap1 adj .one .one n))
  | 0 => HEq.rfl
  | n' + 1 => by
    let idn := adjLData.id2 (A := .one) (B := .one) (n' + 1)
    have hcnt : countLt idn.toFun 1 = 1 :=
      countLt_eq_of_iff idn.toFun idn.mono 1 1 (Nat.succ_le_succ (Nat.zero_le (n' + 1)))
        (fun i => by dsimp [idn, adjLData]; rfl)
    have htail : HEq (tail11 idn) (adjLData.id2 (A := .one) (B := .zero) n') := by
      refine HEq.trans (adjCast2_heq (show n' - (countLt idn.toFun 1 - 1) = n' by rw [hcnt]; omega)
        rfl (tail11 idn)).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      have hjbd : countLt idn.toFun 1 + j.1 < n' + 2 := by
        have hj : j.1 < n' - (countLt idn.toFun 1 - 1) + 1 := j.isLt
        have h1 : countLt idn.toFun 1 = 1 := hcnt
        omega
      have hidn : (idn.toFun ⟨countLt idn.toFun 1 + j.1, hjbd⟩).1 = countLt idn.toFun 1 + j.1 := rfl
      change (idn.toFun ⟨countLt idn.toFun 1 + j.1, hjbd⟩).1 - 1 =
        ((adjLData.id2 (A := .one) (B := .zero) n').toFun i).1
      rw [hidn]
      have hij' : countLt idn.toFun 1 + j.1 = 1 + i.1 := by omega
      rw [hij']; dsimp [adjLData]; omega
    have hrec : HEq (kMap10 hK adj (tail11 idn)) (K.id2 (kMap1 adj .one .zero n')) :=
      HEq.trans (heq_kMap10 hK adj (by rw [hcnt]; omega) rfl htail) (kMap10_id hK adj n')
    have hc : HEq (kConst01 hK adj (countLt idn.toFun 1 - 1)) (K.id2 adj.F) := by
      rw [hcnt, Nat.sub_self]; exact kConst01_zero hK adj
    dsimp only [kMap11]
    refine HEq.trans (kCast2_heq _ _ _) ?_
    refine HEq.trans (heq_kHcomp2 (by rw [hcnt, Nat.sub_self]; rfl) rfl
      (by rw [hcnt, Nat.sub_self, Nat.sub_zero]) rfl hc hrec) ?_
    have hf0 : kMap1 adj .zero .one 0 = adj.F :=
      (kMap1_01_eq hK adj 0).trans (hK.comp1_id_right adj.F)
    have hp0 : kMap1 adj .one .one (adjComp1 .one .zero .one 0 n') = kMap1 adj .one .one (n' + 1) :=
      congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; rw [Nat.zero_add])
    exact HEq.trans (heq_of_eq (hK.hcomp2_id2 adj.F (kMap1 adj .one .zero n')))
      (heq_kId2 ((congrArg (fun u => K.comp1 u (kMap1 adj .one .zero n')) hf0.symm).trans
        ((kMap1_comp hK adj .one .zero .one 0 n').symm.trans hp0)))

private lemma kMap11_vcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ {m p n : Nat} (α : AdjHom2 .one .one p n) (β : AdjHom2 .one .one m p),
      HEq (kMap11 hK adj (adjVcomp2 α β)) (K.vcomp2 (kMap11 hK adj α) (kMap11 hK adj β))
  | m, 0, 0, α, β => by
    cases m with
    | zero =>
      dsimp only [kMap11]
      rw [hK.vcomp2_id_left]
    | succ m' =>
      dsimp only [kMap11]
      rw [hK.vcomp2_id_left]
  | m, p' + 1, 0, α, β => by
    have hmpos : 1 ≤ m := adj11_dom_pos β
    cases m with
    | zero => exact absurd hmpos (Nat.not_succ_le_zero 0)
    | succ m' =>
    let a₀ := countLt β.toFun 1 - 1
    have hb := countLt_11_bounds β 1 (Nat.le_refl 1) (Nat.le_add_left 1 p')
    have hb1 := hb.1; have hb2 := hb.2
    have ham : a₀ + (m' - a₀) = m' := by omega
    have hm_eq : kMap1 adj .one .one (adjComp1 .one .zero .one a₀ (m' - a₀)) = kMap1 adj .one .one (m' + 1) :=
      congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; omega)
    have hp0 : kMap1 adj .one .one (adjComp1 .one .zero .one 0 p') = kMap1 adj .one .one (p' + 1) :=
      congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; rw [Nat.zero_add])
    let inner : K.Hom2 (kMap1 adj .one .one (m' + 1)) (kMap1 adj .one .one (p' + 1)) :=
      kCast2
        ((kMap1_comp hK adj .one .zero .one a₀ (m' - a₀)).symm.trans hm_eq)
        ((kMap1_comp hK adj .one .zero .one 0 p').symm.trans hp0)
        (K.hcomp2 (kConst01 hK adj a₀) (kMap10 hK adj (tail11 β)))
    have hβ : kMap11 hK adj β = inner := rfl
    have hα : HEq (kMap11 hK adj α)
        (K.vcomp2 adj.eps
          (kCast2 ((kMap1_comp hK adj .one .zero .one 0 p').symm.trans hp0) rfl
            (K.hcomp2 (kConst01 hK adj 0) (kConst10 hK adj p')))) := by
      have hz : HEq (kConst11_zero hK adj p') (kConst11_zero hK adj (0 + p')) := by rw [Nat.zero_add]
      refine HEq.trans hz (HEq.trans (kEps_const01_const10 hK adj 0 p').symm ?_)
      exact heq_kVcomp2 hp0 rfl rfl HEq.rfl (HEq.trans (kCast2_heq _ _ _) (kCast2_heq _ _ _).symm)
    have hi := hK.hcomp2_vcomp2 (kConst01 hK adj 0) (kConst01 hK adj a₀)
      (kConst10 hK adj p') (kMap10 hK adj (tail11 β))
    have hF : kMap1 adj .zero .one 0 = adj.F :=
      (kMap1_01_eq hK adj 0).trans (hK.comp1_id_right adj.F)
    have hL : HEq (K.vcomp2 (kConst01 hK adj 0) (kConst01 hK adj a₀)) (kConst01 hK adj a₀) := by
      refine HEq.trans (heq_kVcomp2 rfl rfl rfl ((kConst01_zero hK adj).trans (heq_kId2 hF.symm)) HEq.rfl) ?_
      rw [hK.vcomp2_id_left]
    have hR : HEq (K.vcomp2 (kConst10 hK adj p') (kMap10 hK adj (tail11 β)))
        (kConst10 hK adj (m' - a₀)) :=
      kConst10_vcomp_map10 hK adj (tail11 β)
    have hrhs : HEq (K.vcomp2 (kMap11 hK adj α) (kMap11 hK adj β)) (kConst11_zero hK adj m') := by
      refine HEq.trans (heq_kVcomp2 rfl rfl rfl hα (heq_of_eq hβ)) ?_
      refine HEq.trans (heq_of_eq (hK.vcomp2_assoc adj.eps _ inner)) ?_
      have hbot : HEq (K.vcomp2
            (kCast2 ((kMap1_comp hK adj .one .zero .one 0 p').symm.trans hp0) rfl
              (K.hcomp2 (kConst01 hK adj 0) (kConst10 hK adj p')))
            inner)
          (kCast2 (kMap1_comp hK adj .one .zero .one a₀ (m' - a₀)).symm rfl
            (K.hcomp2 (kConst01 hK adj a₀) (kConst10 hK adj (m' - a₀)))) := by
        refine HEq.trans (heq_kVcomp2 (hm_eq.symm.trans (kMap1_comp hK adj .one .zero .one a₀ (m' - a₀)))
          (hp0.symm.trans (kMap1_comp hK adj .one .zero .one 0 p')) rfl
          (kCast2_heq _ _ _) (by dsimp only [inner]; exact kCast2_heq _ _ _)) ?_
        refine HEq.trans (heq_of_eq hi.symm) ?_
        exact HEq.trans (heq_kHcomp2 rfl rfl rfl rfl hL hR) (kCast2_heq _ _ _).symm
      have hmcast : kMap1 adj .one .one (m' + 1) = kMap1 adj .one .one (a₀ + (m' - a₀) + 1) :=
        congrArg (kMap1 adj .one .one) (by omega)
      refine HEq.trans (heq_kVcomp2 hmcast rfl rfl HEq.rfl hbot) ?_
      refine HEq.trans (kEps_const01_const10 hK adj a₀ (m' - a₀)) ?_
      rw [ham]
    exact hrhs.symm
  | m, 0, n' + 1, α, _ => nomatch (Nat.not_succ_le_zero 0 (adj11_dom_pos α))
  | m, p' + 1, n' + 1, α, β => by
    have hmpos : 1 ≤ m := adj11_dom_pos β
    cases m with
    | zero => exact absurd hmpos (Nat.not_succ_le_zero 0)
    | succ m' =>
    let cα := countLt α.toFun 1
    have hαb := countLt_11_bounds α 1 (Nat.le_refl 1) (Nat.le_add_left 1 n')
    let k := cα - 1
    have hkle : k ≤ p' := by omega
    have hp : p' + 1 = k + (p' - k) + 1 := by omega
    let βc : AdjHom2 .one .one (m' + 1) (k + (p' - k) + 1) := adjCast2 rfl hp β
    have hβc : HEq β βc := (adjCast2_heq rfl hp β).symm
    let c := countLt βc.toFun (k + 1)
    have hβb := countLt_11_bounds βc (k + 1) (by omega) (by omega)
    have hβ1 := hβb.1; have hβ2 := hβb.2
    have hcnt : countLt (adjVcomp2 α β).toFun 1 = c := by
      refine countLt_eq_of_iff (adjVcomp2 α β).toFun (adjVcomp2 α β).mono 1 c (by change c ≤ m' + 2; omega) ?_
      intro i
      dsimp only [adjVcomp2]
      refine Iff.trans (countLt_lt_iff α.toFun α.mono 1 (β.toFun i)) ?_
      have hck : countLt α.toFun 1 = k + 1 := by omega
      rw [← adjCast2_toFun rfl hp β i i rfl, hck]
      exact countLt_lt_iff βc.toFun βc.mono (k + 1) i
    have hβsplit : HEq (kMap11 hK adj β)
        (K.hcomp2 (kMap01 hK adj (split11L βc k (Nat.le_add_right k (p' - k)))) (kMap10 hK adj (split11R βc))) := by
      refine HEq.trans (heq_kMap11 hK adj rfl hp hβc) ?_
      have hsp := split11_hcomp βc
      have hmsp : (c - 1) + (m' - (c - 1)) + 1 = m' + 1 := by omega
      have hsp2 : HEq βc (adjHcomp2 (split11L βc k (Nat.le_add_right k (p' - k))) (split11R βc) :
          AdjHom2 .one .one ((c - 1) + (m' - (c - 1)) + 1) (k + (p' - k) + 1)) :=
        HEq.trans (heq_of_eq hsp.symm) (adjCast2_heq _ rfl _)
      exact HEq.trans (heq_kMap11 hK adj hmsp.symm rfl hsp2)
        (kMap11_hcomp01_10 hK adj (split11L βc k (Nat.le_add_right k (p' - k))) (split11R βc))
    have hi := hK.hcomp2_vcomp2 (kConst01 hK adj k) (kMap01 hK adj (split11L βc k (Nat.le_add_right k (p' - k))))
      (kMap10 hK adj (tail11 α)) (kMap10 hK adj (split11R βc))
    have hL : HEq (K.vcomp2 (kConst01 hK adj k) (kMap01 hK adj (split11L βc k (Nat.le_add_right k (p' - k)))))
        (kConst01 hK adj (c - 1)) :=
      kConst01_vcomp_map01 hK adj (split11L βc k (Nat.le_add_right k (p' - k)))
    have htail : HEq (tail11 (adjVcomp2 α β)) (adjVcomp2 (tail11 α) (split11R βc)) := by
      refine HEq.trans (adjCast2_heq (show m' - (countLt (adjVcomp2 α β).toFun 1 - 1) = m' - (c - 1) by
          rw [hcnt]) rfl (tail11 (adjVcomp2 α β))).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      have hj : j.1 < m' - (countLt (adjVcomp2 α β).toFun 1 - 1) + 1 := j.isLt
      have hvb := countLt_11_bounds (adjVcomp2 α β) 1 (Nat.le_refl 1) (Nat.le_add_left 1 n')
      have hjbd : countLt (adjVcomp2 α β).toFun 1 + j.1 < ordSize .one .one (m' + 1) := by
        change countLt (adjVcomp2 α β).toFun 1 + j.1 < m' + 2; omega
      have hi2 : i.1 < m' - (c - 1) + 1 := i.isLt
      have hic : c + i.1 < ordSize .one .one (m' + 1) := by change c + i.1 < m' + 2; omega
      let idx' : Fin (ordSize .one .one (m' + 1)) := ⟨c + i.1, hic⟩
      have hcEq : (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 = (βc.toFun idx').1 :=
        (adjCast2_toFun rfl hp β idx' _ (by change c + i.1 = countLt (adjVcomp2 α β).toFun 1 + j.1; omega)).symm
      have hge : k + 1 ≤ (βc.toFun idx').1 := by
        have := (countLt_lt_iff βc.toFun βc.mono (k + 1) idx').mp
        by_contra hn
        exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (c + i.1 < c); omega)
      have hidx : (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 =
          (k + 1) + ((split11R βc).toFun i).1 := by
        change (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 =
          (k + 1) + ((βc.toFun idx').1 - (k + 1))
        rw [hcEq]; omega
      have hlti : cα + ((split11R βc).toFun i).1 < ordSize .one .one (p' + 1) := by
        have hbi : ((split11R βc).toFun i).1 < p' - k + 1 := ((split11R βc).toFun i).isLt
        change cα + ((split11R βc).toFun i).1 < p' + 2; omega
      have hidx2 : (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩).1 =
          cα + ((split11R βc).toFun i).1 := by
        have hck : cα = k + 1 := by omega
        rw [hidx, hck]
      have hfin : β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩ =
          ⟨cα + ((split11R βc).toFun i).1, hlti⟩ := Fin.ext hidx2
      change ((α.toFun (β.toFun ⟨countLt (adjVcomp2 α β).toFun 1 + j.1, hjbd⟩)).1 - 1) =
        ((α.toFun ⟨countLt α.toFun 1 + ((split11R βc).toFun i).1, _⟩).1 - 1)
      rw [hfin]
    have hR : HEq (K.vcomp2 (kMap10 hK adj (tail11 α)) (kMap10 hK adj (split11R βc)))
        (kMap10 hK adj (tail11 (adjVcomp2 α β))) :=
      HEq.trans (kMap10_vcomp hK adj (tail11 α) (split11R βc)).symm
        (heq_kMap10 hK adj (by rw [hcnt]) rfl htail.symm)
    have hrhs : HEq (K.vcomp2 (kMap11 hK adj α) (kMap11 hK adj β))
        (K.hcomp2 (kConst01 hK adj (c - 1)) (kMap10 hK adj (tail11 (adjVcomp2 α β)))) := by
      have hsrc : K.comp1 (kMap1 adj .zero .one (c - 1)) (kMap1 adj .one .zero (m' - (c - 1))) =
          kMap1 adj .one .one (m' + 1) :=
        (kMap1_comp hK adj .one .zero .one (c - 1) (m' - (c - 1))).symm.trans
          (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; omega))
      have hmid : K.comp1 (kMap1 adj .zero .one k) (kMap1 adj .one .zero (p' - k)) =
          kMap1 adj .one .one (p' + 1) :=
        (kMap1_comp hK adj .one .zero .one k (p' - k)).symm.trans
          (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; omega))
      have htgt : K.comp1 (kMap1 adj .zero .one 0) (kMap1 adj .one .zero n') =
          kMap1 adj .one .one (n' + 1) :=
        (kMap1_comp hK adj .one .zero .one 0 n').symm.trans
          (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
      have hαcast : HEq (kMap11 hK adj α)
          (K.hcomp2 (kConst01 hK adj k) (kMap10 hK adj (tail11 α))) := by
        dsimp only [kMap11]; exact kCast2_heq _ _ _
      refine HEq.trans (heq_kVcomp2 hsrc.symm hmid.symm htgt.symm hαcast hβsplit) ?_
      refine HEq.trans (heq_of_eq hi.symm) ?_
      exact heq_kHcomp2 rfl rfl (by rw [hcnt]) rfl hL hR
    have hlhs : HEq (kMap11 hK adj (adjVcomp2 α β))
        (K.hcomp2 (kConst01 hK adj (c - 1)) (kMap10 hK adj (tail11 (adjVcomp2 α β)))) := by
      dsimp only [kMap11]
      refine HEq.trans (kCast2_heq _ _ _) ?_
      exact heq_kHcomp2 (by rw [hcnt]) rfl (by rw [hcnt]) rfl (by rw [hcnt]) HEq.rfl
    exact HEq.trans hlhs hrhs.symm

private lemma kMap01_const01 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (c : Nat) : HEq (kMap01 hK adj (adjConst01 c)) (kConst01 hK adj c) := by
  dsimp only [kMap01]
  have hcnt : countLt (adjConst01 c).toFun 1 = c + 1 :=
    countLt_all_lt _ 1 (fun _ => by dsimp [adjConst01]; omega)
  refine HEq.trans (kCast2_heq _ _ _) ?_
  have hr : HEq (kMap00 hK adj (tail01 (adjConst01 c))) (K.id2 (gfPow adj 0)) := by
    dsimp only [kMap00]; exact kCast2_heq _ _ _
  have hc : HEq (kConst01 hK adj (countLt (adjConst01 c).toFun 1 - 1)) (kConst01 hK adj c) := by
    rw [hcnt]; rfl
  refine HEq.trans (heq_kHcomp2 (by rw [hcnt]; rfl) rfl
    (by rw [hcnt]; simp only [Nat.add_sub_cancel, Nat.sub_self]; rfl) rfl hc hr) ?_
  exact hK.hcomp2_id1_right (kConst01 hK adj c)

private lemma kMap10_const10 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    (d : Nat) : HEq (kMap10 hK adj (adjConst10 d)) (kConst10 hK adj d) := by
  dsimp only [kMap10]
  have hcnt : countLt (adjConst10 d).toFun 0 = 0 :=
    countLt_eq_of_iff (adjConst10 d).toFun (adjConst10 d).mono 0 0 (Nat.zero_le _)
      (fun i => by dsimp [adjConst10]; constructor <;> intro h <;> omega)
  refine HEq.trans (kCast2_heq _ _ _) ?_
  have hl : HEq (kMap00 hK adj (split10L (adjConst10 d) 0 (Nat.zero_le 0))) (K.id2 (gfPow adj 0)) := by
    dsimp only [kMap00]; exact kCast2_heq _ _ _
  have hc : HEq (kConst10 hK adj (d - countLt (adjConst10 d).toFun 0)) (kConst10 hK adj d) := by
    rw [hcnt, Nat.sub_zero]
  refine HEq.trans (heq_kHcomp2 (by rw [hcnt]; rfl) rfl (by rw [hcnt, Nat.sub_zero]) rfl hl hc) ?_
  exact hK.hcomp2_id1_left (kConst10 hK adj d)

private lemma kMap00_hcomp10_01 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {m₁ n₁ m₂ n₂ : Nat} (u : AdjHom2 .one .zero m₁ n₁) (v : AdjHom2 .zero .one m₂ n₂) :
    HEq (kMap00 hK adj (adjHcomp2 u v : AdjHom2 .zero .zero (m₁ + m₂ + 1) (n₁ + n₂ + 1)))
      (K.hcomp2 (kMap10 hK adj u) (kMap01 hK adj v)) := by
  let p₁ := countLt u.toFun n₁
  have hp1 : p₁ ≤ m₁ := countLt_10_le u n₁ (Nat.le_refl n₁)
  let d := m₁ - p₁
  let cv := countLt v.toFun 1
  have hvpos : 1 ≤ cv := countLt_01_pos v
  let c := cv - 1
  have hcle : c ≤ m₂ := countLt_01_le v 1
  let γ : AdjHom2 .zero .zero (m₁ + m₂ + 1) (n₁ + n₂ + 1) := adjHcomp2 u v
  change HEq (kMap00 hK adj γ) (K.hcomp2 (kMap10 hK adj u) (kMap01 hK adj v))
  have hm_eq : p₁ + (d + c + 1 + (m₂ - c)) = m₁ + m₂ + 1 := by
    change p₁ + (m₁ - p₁ + (cv - 1) + 1 + (m₂ - (cv - 1))) = m₁ + m₂ + 1; omega
  have hn_eq : n₁ + (1 + n₂) = n₁ + n₂ + 1 := by omega
  let midH : AdjHom2 .zero .zero (d + c + 1 + (m₂ - c)) (1 + n₂) :=
    adjHcomp2 (adjConst00 (d + c + 1)) (tail01 v)
  let rhsHom : AdjHom2 .zero .zero (p₁ + (d + c + 1 + (m₂ - c))) (n₁ + (1 + n₂)) :=
    adjHcomp2 (split10L u n₁ (Nat.le_refl n₁)) midH
  have hγ_lt : ∀ (idx : Fin (ordSize .zero .zero (m₁ + m₂ + 1))) (h : idx.1 < ordSize .one .zero m₁),
      (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
    dsimp only [γ, adjHcomp2]; rw [dif_pos h]
  have hγ_ge : ∀ (idx : Fin (ordSize .zero .zero (m₁ + m₂ + 1))) (h : ¬ idx.1 < ordSize .one .zero m₁),
      (γ.toFun idx).1 = ordSize .one .zero n₁ - 1 + (v.toFun ⟨idx.1 - (ordSize .one .zero m₁ - 1), by
        have hi := idx.isLt; change idx.1 < m₁ + m₂ + 1 at hi; change ¬ (idx.1 < m₁ + 1) at h
        change idx.1 - m₁ < m₂ + 1; omega⟩).1 := fun idx h => by
    dsimp only [γ, adjHcomp2]; rw [dif_neg h]
  have hhom : HEq γ rhsHom := by
    refine HEq.trans (adjCast2_heq hm_eq.symm hn_eq.symm γ).symm (heq_of_eq ?_)
    apply adj2_cast_ext
    intro i j hij
    have hR_lt : ∀ (k : Fin (ordSize .zero .zero (p₁ + (d + c + 1 + (m₂ - c)))))
        (h : k.1 < ordSize .zero .zero p₁),
        (rhsHom.toFun k).1 = ((split10L u n₁ (Nat.le_refl n₁)).toFun ⟨k.1, h⟩).1 := fun k h => by
      dsimp only [rhsHom, adjHcomp2]; rw [dif_pos h]
    have hR_ge : ∀ (k : Fin (ordSize .zero .zero (p₁ + (d + c + 1 + (m₂ - c)))))
        (h : ¬ k.1 < ordSize .zero .zero p₁),
        (rhsHom.toFun k).1 = ordSize .zero .zero n₁ + (midH.toFun ⟨k.1 - ordSize .zero .zero p₁, by
          have hk := k.isLt; change k.1 < p₁ + (d + c + 1 + (m₂ - c)) at hk
          change ¬ (k.1 < p₁) at h
          change k.1 - p₁ < d + c + 1 + (m₂ - c); omega⟩).1 := fun k h => by
      dsimp only [rhsHom, adjHcomp2]; rw [dif_neg h]
    have hM_lt : ∀ (k : Fin (ordSize .zero .zero (d + c + 1 + (m₂ - c))))
        (h : k.1 < ordSize .zero .zero (d + c + 1)),
        (midH.toFun k).1 = 0 := fun k h => by
      dsimp only [midH, adjHcomp2]; rw [dif_pos h]; rfl
    have hM_ge : ∀ (k : Fin (ordSize .zero .zero (d + c + 1 + (m₂ - c))))
        (h : ¬ k.1 < ordSize .zero .zero (d + c + 1)),
        (midH.toFun k).1 = 1 + ((tail01 v).toFun ⟨k.1 - ordSize .zero .zero (d + c + 1), by
          have hk := k.isLt; change k.1 < d + c + 1 + (m₂ - c) at hk
          change ¬ (k.1 < d + c + 1) at h
          change k.1 - (d + c + 1) < m₂ - c; omega⟩).1 := fun k h => by
      dsimp only [midH, adjHcomp2]; rw [dif_neg h]; rfl
    by_cases hlt1 : i.1 < ordSize .zero .zero p₁
    · rw [hR_lt i hlt1]
      have hlt1' : i.1 < p₁ := hlt1
      have hju : j.1 < ordSize .one .zero m₁ := by change j.1 < m₁ + 1; omega
      rw [hγ_lt j hju]
      exact congrArg (fun x => (u.toFun x).1) (Fin.ext hij.symm)
    · rw [hR_ge i hlt1]
      have hge1 : ¬ (i.1 < p₁) := hlt1
      let mi : Fin (ordSize .zero .zero (d + c + 1 + (m₂ - c))) := ⟨i.1 - ordSize .zero .zero p₁, by
        have hi := i.isLt; change i.1 < p₁ + (d + c + 1 + (m₂ - c)) at hi
        change i.1 - p₁ < d + c + 1 + (m₂ - c); omega⟩
      by_cases hlt2 : mi.1 < ordSize .zero .zero (d + c + 1)
      · rw [hM_lt mi hlt2]
        have hlt2' : i.1 - p₁ < d + c + 1 := hlt2
        by_cases hju : j.1 < ordSize .one .zero m₁
        · rw [hγ_lt j hju]
          have hu_top : (u.toFun ⟨m₁, Nat.lt_succ_self m₁⟩).1 = n₁ := u.presTop rfl
          have hju' : j.1 ≤ m₁ := by change j.1 < m₁ + 1 at hju; omega
          have hu_le : (u.toFun ⟨j.1, hju⟩).1 ≤ n₁ := by
            have hm1 := u.mono ⟨j.1, hju⟩ ⟨m₁, Nat.lt_succ_self m₁⟩ hju'
            rw [hu_top] at hm1; exact hm1
          have hu_ge : n₁ ≤ (u.toFun ⟨j.1, hju⟩).1 := by
            have := (countLt_lt_iff u.toFun u.mono n₁ ⟨j.1, hju⟩).mp
            by_contra hn
            exact hge1 (by rw [hij]; exact this (Nat.lt_of_not_le hn))
          change (u.toFun ⟨j.1, hju⟩).1 = n₁ + 0
          omega
        · rw [hγ_ge j hju]
          have hju' : ¬ (j.1 < m₁ + 1) := hju
          have hvlt : (v.toFun ⟨j.1 - (ordSize .one .zero m₁ - 1), by
              have hj := j.isLt; change j.1 < m₁ + m₂ + 1 at hj; change j.1 - m₁ < m₂ + 1; omega⟩).1 < 1 :=
            (countLt_lt_iff v.toFun v.mono 1 _).mpr (by change j.1 - m₁ < cv; omega)
          change n₁ + (v.toFun _).1 = n₁ + 0
          omega
      · rw [hM_ge mi hlt2]
        have hge2 : ¬ (i.1 - p₁ < d + c + 1) := hlt2
        have hjge : ¬ (j.1 < ordSize .one .zero m₁) := by change ¬ (j.1 < m₁ + 1); omega
        rw [hγ_ge j hjge]
        let vidx : Fin (ordSize .zero .one m₂) :=
          ⟨countLt v.toFun 1 + (i.1 - p₁ - (d + c + 1)), by
            have hi := i.isLt; change i.1 < p₁ + (d + c + 1 + (m₂ - c)) at hi
            change cv + (i.1 - p₁ - (d + c + 1)) < m₂ + 1; omega⟩
        have heqIdx : (⟨j.1 - (ordSize .one .zero m₁ - 1), by
            have hj := j.isLt; change j.1 < m₁ + m₂ + 1 at hj; change j.1 - m₁ < m₂ + 1; omega⟩ :
            Fin (ordSize .zero .one m₂)) = vidx :=
          Fin.ext (by change j.1 - m₁ = cv + (i.1 - p₁ - (d + c + 1)); omega)
        have hv_rhs : ∀ h1 h2,
            (v.toFun ⟨countLt v.toFun 1 + (⟨mi.1 - ordSize .zero .zero (d + c + 1), h1⟩ :
              Fin (ordSize .zero .zero (m₂ - c))).1, h2⟩).1 = (v.toFun vidx).1 := fun _ _ =>
          congrArg (fun x => (v.toFun x).1) (Fin.ext (by change cv + (i.1 - p₁ - (d + c + 1)) = cv + (i.1 - p₁ - (d + c + 1)); omega))
        have hveq : (v.toFun ⟨j.1 - (ordSize .one .zero m₁ - 1), by
            have hj := j.isLt; change j.1 < m₁ + m₂ + 1 at hj; change j.1 - m₁ < m₂ + 1; omega⟩).1 =
            (v.toFun vidx).1 :=
          congrArg (fun x => (v.toFun x).1) heqIdx
        have hv1 : 1 ≤ (v.toFun vidx).1 := by
          have := (countLt_lt_iff v.toFun v.mono 1 vidx).mp
          by_contra hn
          exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (cv + _ < cv); omega)
        change ordSize .one .zero n₁ - 1 + (v.toFun _).1 =
          ordSize .zero .zero n₁ + (1 + ((v.toFun _).1 - 1))
        rw [hveq, hv_rhs]
        change n₁ + (v.toFun vidx).1 = n₁ + (1 + ((v.toFun vidx).1 - 1))
        omega
  have hL_map : HEq (kMap00 hK adj γ) (kMap00 hK adj rhsHom) :=
    heq_kMap00 hK adj hm_eq.symm hn_eq.symm hhom
  refine HEq.trans hL_map ?_
  have hr1 := kMap00_hcomp hK adj (split10L u n₁ (Nat.le_refl n₁)) midH
  have hr2 := kMap00_hcomp hK adj (adjConst00 (d + c + 1)) (tail01 v)
  have hr2' : HEq (kMap00 hK adj midH)
      (K.hcomp2 (kConst00 hK adj (d + c + 1)) (kMap00 hK adj (tail01 v))) :=
    HEq.trans hr2 (heq_kHcomp2 rfl rfl rfl rfl (kMap00_const00 hK adj (d + c + 1)) HEq.rfl)
  have hr3 : HEq (kConst00 hK adj (d + c + 1)) (K.hcomp2 (kConst10 hK adj d) (kConst01 hK adj c)) :=
    (kConst10_01_hcomp hK adj d c).symm
  have hsrc : gfPow adj (d + c + 1) = K.comp1 (kMap1 adj .one .zero d) (kMap1 adj .zero .one c) := by
    rw [kMap1_10_eq hK adj d, kMap1_01_eq hK adj c, ← hK.comp1_assoc,
      hK.comp1_assoc (gfPow adj d) adj.G adj.F]
    have hgf1 : K.comp1 adj.G adj.F = gfPow adj 1 := (hK.comp1_id_right _).symm
    rw [hgf1, ← gfPow_add hK adj d 1, ← gfPow_add hK adj (d + 1) c]
    exact congrArg (gfPow adj) (by omega)
  have htgt : gfPow adj 1 = K.comp1 (kMap1 adj .one .zero 0) (kMap1 adj .zero .one 0) := by
    have hL : gfPow adj 1 = K.comp1 adj.G adj.F := hK.comp1_id_right (K.comp1 adj.G adj.F)
    rw [hL, kMap1_10_eq hK adj 0, kMap1_01_eq hK adj 0]
    dsimp only [gfPow]
    rw [hK.comp1_id_left adj.G, hK.comp1_id_right adj.F]
  have hr4 : HEq (K.hcomp2 (kMap00 hK adj (split10L u n₁ (Nat.le_refl n₁)))
        (K.hcomp2 (K.hcomp2 (kConst10 hK adj d) (kConst01 hK adj c)) (kMap00 hK adj (tail01 v))))
      (K.hcomp2 (K.hcomp2 (kMap00 hK adj (split10L u n₁ (Nat.le_refl n₁))) (kConst10 hK adj d))
        (K.hcomp2 (kConst01 hK adj c) (kMap00 hK adj (tail01 v)))) := by
    refine HEq.trans (heq_kHcomp2 rfl rfl
      (hK.comp1_assoc (kMap1 adj .one .zero d) (kMap1 adj .zero .one c) (gfPow adj (m₂ - c)))
      (hK.comp1_assoc (kMap1 adj .one .zero 0) (kMap1 adj .zero .one 0) (gfPow adj n₂))
      HEq.rfl (hK.hcomp2_assoc (kConst10 hK adj d) (kConst01 hK adj c) (kMap00 hK adj (tail01 v)))) ?_
    exact (hK.hcomp2_assoc (kMap00 hK adj (split10L u n₁ (Nat.le_refl n₁)))
      (kConst10 hK adj d) (K.hcomp2 (kConst01 hK adj c) (kMap00 hK adj (tail01 v)))).symm
  refine HEq.trans hr1 ?_
  refine HEq.trans (heq_kHcomp2 rfl rfl (gfPow_add hK adj (d + c + 1) (m₂ - c)) (gfPow_add hK adj 1 n₂) HEq.rfl hr2') ?_
  refine HEq.trans (heq_kHcomp2 rfl rfl
    (congrArg (fun x => K.comp1 x (gfPow adj (m₂ - c))) hsrc)
    (congrArg (fun x => K.comp1 x (gfPow adj n₂)) htgt)
    HEq.rfl (heq_kHcomp2 hsrc htgt rfl rfl hr3 HEq.rfl)) ?_
  refine HEq.trans hr4 ?_
  have hu : HEq (K.hcomp2 (kMap00 hK adj (split10L u n₁ (Nat.le_refl n₁))) (kConst10 hK adj d))
      (kMap10 hK adj u) := by
    dsimp only [kMap10]; exact (kCast2_heq _ _ _).symm
  have hv : HEq (K.hcomp2 (kConst01 hK adj c) (kMap00 hK adj (tail01 v)))
      (kMap01 hK adj v) := by
    dsimp only [kMap01]; exact (kCast2_heq _ _ _).symm
  have husrc : K.comp1 (gfPow adj p₁) (kMap1 adj .one .zero d) = kMap1 adj .one .zero m₁ :=
    (kMap1_comp hK adj .one .zero .zero p₁ d).symm.trans (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]; omega))
  have hutgt : K.comp1 (gfPow adj n₁) (kMap1 adj .one .zero 0) = kMap1 adj .one .zero n₁ :=
    (kMap1_comp hK adj .one .zero .zero n₁ 0).symm.trans (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]))
  have hvsrc : K.comp1 (kMap1 adj .zero .one c) (gfPow adj (m₂ - c)) = kMap1 adj .zero .one m₂ :=
    (kMap1_comp hK adj .zero .zero .one c (m₂ - c)).symm.trans (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; omega))
  have hvtgt : K.comp1 (kMap1 adj .zero .one 0) (gfPow adj n₂) = kMap1 adj .zero .one n₂ :=
    (kMap1_comp hK adj .zero .zero .one 0 n₂).symm.trans (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
  exact heq_kHcomp2 husrc hutgt hvsrc hvtgt hu hv

private lemma kMap01_hcomp11_01 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ {m₁ n₁ m₂ n₂ : Nat} (u : AdjHom2 .one .one m₁ n₁) (v : AdjHom2 .zero .one m₂ n₂),
      HEq (kMap01 hK adj (adjHcomp2 u v : AdjHom2 .zero .one (adjComp1 .zero .one .one m₁ m₂) (adjComp1 .zero .one .one n₁ n₂)))
        (K.hcomp2 (kMap11 hK adj u) (kMap01 hK adj v))
  | 0, 0, m₂, n₂, u, v => by
    have hm_eq : adjComp1 .zero .one .one 0 m₂ = m₂ := by dsimp [adjComp1]; rw [Nat.zero_add]
    have hn_eq : adjComp1 .zero .one .one 0 n₂ = n₂ := by dsimp [adjComp1]; rw [Nat.zero_add]
    let γ := (adjHcomp2 u v : AdjHom2 .zero .one (adjComp1 .zero .one .one 0 m₂) (adjComp1 .zero .one .one 0 n₂))
    have hγ_lt : ∀ (idx : Fin (ordSize .zero .one (adjComp1 .zero .one .one 0 m₂)))
        (h : idx.1 < ordSize .one .one 0), (γ.toFun idx).1 = 0 := fun idx h => by
      have h0 : idx.1 = 0 := by change idx.1 < 1 at h; omega
      have hbot := u.presBot rfl
      have hidx : (⟨idx.1, h⟩ : Fin (ordSize .one .one 0)) = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext h0
      have hu0 : (u.toFun ⟨idx.1, h⟩).1 = 0 := by rw [hidx, hbot]
      dsimp only [γ, adjHcomp2]; rw [dif_pos h]; exact hu0
    have hγ_ge : ∀ (idx : Fin (ordSize .zero .one (adjComp1 .zero .one .one 0 m₂)))
        (h : ¬ idx.1 < ordSize .one .one 0),
        (γ.toFun idx).1 = (v.toFun ⟨idx.1, by
          have hi := idx.isLt; change idx.1 < adjComp1 .zero .one .one 0 m₂ + 1 at hi
          dsimp [adjComp1] at hi; change idx.1 < m₂ + 1; omega⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_neg h]
      have h0 : ordSize .one .one 0 - 1 = 0 := rfl
      have hf : (⟨idx.1 - (ordSize .one .one 0 - 1), by
          have hi := idx.isLt; change idx.1 < adjComp1 .zero .one .one 0 m₂ + 1 at hi
          dsimp [adjComp1, ordSize] at hi ⊢; omega⟩ : Fin (ordSize .zero .one m₂)) =
          ⟨idx.1, by
            have hi := idx.isLt; change idx.1 < adjComp1 .zero .one .one 0 m₂ + 1 at hi
            dsimp [adjComp1] at hi; change idx.1 < m₂ + 1; omega⟩ := Fin.ext (by (dsimp [ordSize]) <;> omega)
      change ordSize .one .one 0 - 1 + (v.toFun _).1 = (v.toFun _).1
      rw [hf, h0, Nat.zero_add]
    have heqV : HEq γ v := by
      refine HEq.trans (adjCast2_heq hm_eq hn_eq γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      by_cases hlt : j.1 < ordSize .one .one 0
      · rw [hγ_lt j hlt]
        have hj0 : j.1 = 0 := by change j.1 < 1 at hlt; omega
        have hi0 : i.1 = 0 := by omega
        have hbot := v.presBot rfl
        have : i = ⟨0, Nat.zero_lt_succ m₂⟩ := Fin.ext hi0
        rw [this, hbot]
      · rw [hγ_ge j hlt]
        exact congrArg (fun x => (v.toFun x).1) (Fin.ext hij.symm)
    refine HEq.trans (heq_kMap01 hK adj hm_eq hn_eq heqV) ?_
    have h1 : kMap11 hK adj u = K.id2 (kMap1 adj .one .one 0) := rfl
    rw [h1]
    exact (hK.hcomp2_id1_left (kMap01 hK adj v)).symm
  | m₁' + 1, 0, m₂, n₂, u, v => by
    let γ : AdjHom2 .zero .one (adjComp1 .zero .one .one (m₁' + 1) m₂) (adjComp1 .zero .one .one 0 n₂) :=
      adjHcomp2 u v
    have hm_eq : adjComp1 .zero .one .one (m₁' + 1) m₂ = m₁' + 1 + m₂ := by dsimp [adjComp1]
    have hn_eq : adjComp1 .zero .one .one 0 n₂ = n₂ := by dsimp [adjComp1]; rw [Nat.zero_add]
    let cv := countLt v.toFun 1
    have hvpos : 1 ≤ cv := countLt_01_pos v
    let c := cv - 1
    have hcle : c ≤ m₂ := countLt_01_le v 1
    have hm2 : m₁' + 1 + c + (m₂ - c) = adjComp1 .zero .one .one (m₁' + 1) m₂ := by
      dsimp [adjComp1]; omega
    let rhsHom : AdjHom2 .zero .one (m₁' + 1 + c + (m₂ - c)) (0 + n₂) :=
      adjHcomp2 (adjConst01 (m₁' + 1 + c)) (tail01 v)
    have hγ_lt : ∀ (idx : Fin (ordSize .zero .one (adjComp1 .zero .one .one (m₁' + 1) m₂)))
        (h : idx.1 < ordSize .one .one (m₁' + 1)), (γ.toFun idx).1 = 0 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_pos h]
      have hlt1 : (u.toFun ⟨idx.1, h⟩).1 < 1 := (u.toFun ⟨idx.1, h⟩).isLt
      change (u.toFun ⟨idx.1, h⟩).1 < 1 at hlt1
      change (u.toFun ⟨idx.1, h⟩).1 = 0
      omega
    have hγ_ge : ∀ (idx : Fin (ordSize .zero .one (adjComp1 .zero .one .one (m₁' + 1) m₂)))
        (h : ¬ idx.1 < ordSize .one .one (m₁' + 1)),
        (γ.toFun idx).1 = (v.toFun ⟨idx.1 - (m₁' + 1), by
          have hi := idx.isLt; change idx.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hi
          dsimp [adjComp1] at hi; change ¬ (idx.1 < m₁' + 2) at h; change idx.1 - (m₁' + 1) < m₂ + 1; omega⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_neg h]
      have h0 : ordSize .one .one 0 - 1 = 0 := rfl
      have h1 : ordSize .one .one (m₁' + 1) - 1 = m₁' + 1 := rfl
      have hf : (⟨idx.1 - (ordSize .one .one (m₁' + 1) - 1), by
          have hi := idx.isLt; change idx.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hi
          dsimp [adjComp1, ordSize] at hi h ⊢; omega⟩ :
          Fin (ordSize .zero .one m₂)) =
          ⟨idx.1 - (m₁' + 1), by
            have hi := idx.isLt; change idx.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hi
            dsimp [adjComp1] at hi; change ¬ (idx.1 < m₁' + 2) at h; change idx.1 - (m₁' + 1) < m₂ + 1; omega⟩ :=
        Fin.ext (by (dsimp [ordSize]) <;> omega)
      change ordSize .one .one 0 - 1 + (v.toFun _).1 = (v.toFun _).1
      rw [hf, h0, Nat.zero_add]
    have heqHom : HEq γ rhsHom := by
      refine HEq.trans (adjCast2_heq hm2.symm rfl γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      dsimp only [rhsHom, adjHcomp2]
      by_cases hlt : i.1 < ordSize .zero .one (m₁' + 1 + c)
      · rw [dif_pos hlt]
        have hlt' : i.1 < m₁' + 1 + c + 1 := hlt
        by_cases hju : j.1 < ordSize .one .one (m₁' + 1)
        · rw [hγ_lt j hju]; rfl
        · rw [hγ_ge j hju]
          have hju' : ¬ (j.1 < m₁' + 2) := hju
          have hvlt : (v.toFun ⟨j.1 - (m₁' + 1), by
              have hj := j.isLt; change j.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hj
              dsimp [adjComp1] at hj; change j.1 - (m₁' + 1) < m₂ + 1; omega⟩).1 < 1 :=
            (countLt_lt_iff v.toFun v.mono 1 _).mpr (by change j.1 - (m₁' + 1) < cv; omega)
          change (v.toFun _).1 = 0; omega
      · rw [dif_neg hlt]
        have hge' : ¬ (i.1 < m₁' + 1 + c + 1) := hlt
        have hjge : ¬ (j.1 < ordSize .one .one (m₁' + 1)) := by change ¬ (j.1 < m₁' + 2); omega
        rw [hγ_ge j hjge]
        let vidx : Fin (ordSize .zero .one m₂) := ⟨countLt v.toFun 1 + (i.1 - (m₁' + 1 + c + 1)), by
          have hi := i.isLt; change i.1 < m₁' + 1 + c + (m₂ - c) + 1 at hi
          change cv + (i.1 - (m₁' + 1 + c + 1)) < m₂ + 1; omega⟩
        have heqIdx : (⟨j.1 - (m₁' + 1), by
            have hj := j.isLt; change j.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hj
            dsimp [adjComp1] at hj; change j.1 - (m₁' + 1) < m₂ + 1; omega⟩ :
            Fin (ordSize .zero .one m₂)) = vidx :=
          Fin.ext (by change j.1 - (m₁' + 1) = cv + (i.1 - (m₁' + 1 + c + 1)); omega)
        have hRidx : (⟨countLt v.toFun 1 + (i.1 - ordSize .zero .one (m₁' + 1 + c)), by
            have hi := i.isLt; change i.1 < m₁' + 1 + c + (m₂ - c) + 1 at hi
            change cv + (i.1 - (m₁' + 1 + c + 1)) < m₂ + 1; omega⟩ : Fin (ordSize .zero .one m₂)) = vidx :=
          Fin.ext rfl
        have hveq : (v.toFun ⟨j.1 - (m₁' + 1), by
            have hj := j.isLt; change j.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hj
            dsimp [adjComp1] at hj; change j.1 - (m₁' + 1) < m₂ + 1; omega⟩).1 = (v.toFun vidx).1 :=
          congrArg (fun x => (v.toFun x).1) heqIdx
        have hv1 : 1 ≤ (v.toFun vidx).1 := by
          have := (countLt_lt_iff v.toFun v.mono 1 vidx).mp
          by_contra hn
          exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (cv + _ < cv); omega)
        change (v.toFun _).1 = ordSize .zero .one 0 + ((v.toFun _).1 - 1)
        rw [hveq, hRidx]
        change (v.toFun vidx).1 = 1 + ((v.toFun vidx).1 - 1)
        omega
    refine HEq.trans (heq_kMap01 hK adj hm2.symm rfl heqHom) ?_
    refine HEq.trans (kMap01_hcomp00 hK adj (adjConst01 (m₁' + 1 + c)) (tail01 v)) ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl (kMap01_const01 hK adj (m₁' + 1 + c)) HEq.rfl) ?_
    have husrc : kMap1 adj .zero .one (m₁' + 1 + c) = K.comp1 (kMap1 adj .one .one (m₁' + 1)) (kMap1 adj .zero .one c) :=
      (congrArg (kMap1 adj .zero .one) (rfl : m₁' + 1 + c = adjComp1 .zero .one .one (m₁' + 1) c)).trans
        (kMap1_comp hK adj .zero .one .one (m₁' + 1) c)
    have hutgt : kMap1 adj .zero .one 0 = K.comp1 (kMap1 adj .one .one 0) (kMap1 adj .zero .one 0) :=
      (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1])).trans (kMap1_comp hK adj .zero .one .one 0 0)
    refine HEq.trans (heq_kHcomp2 husrc hutgt rfl rfl (kConst11_zero_const01 hK adj m₁' c).symm HEq.rfl) ?_
    refine HEq.trans (hK.hcomp2_assoc (kConst11_zero hK adj m₁') (kConst01 hK adj c) (kMap00 hK adj (tail01 v))) ?_
    have hv : HEq (K.hcomp2 (kConst01 hK adj c) (kMap00 hK adj (tail01 v))) (kMap01 hK adj v) := by
      dsimp only [kMap01]; exact (kCast2_heq _ _ _).symm
    have hvsrc : K.comp1 (kMap1 adj .zero .one c) (gfPow adj (m₂ - c)) = kMap1 adj .zero .one m₂ :=
      (kMap1_comp hK adj .zero .zero .one c (m₂ - c)).symm.trans (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; omega))
    have hvtgt : K.comp1 (kMap1 adj .zero .one 0) (gfPow adj n₂) = kMap1 adj .zero .one n₂ :=
      (kMap1_comp hK adj .zero .zero .one 0 n₂).symm.trans (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
    exact heq_kHcomp2 rfl rfl hvsrc hvtgt HEq.rfl hv
  | 0, n₁' + 1, _, _, u, _ => nomatch (Nat.not_succ_le_zero 0 (adj11_dom_pos u))
  | m₁' + 1, n₁' + 1, m₂, n₂, u, v => by
    let γ : AdjHom2 .zero .one (adjComp1 .zero .one .one (m₁' + 1) m₂) (adjComp1 .zero .one .one (n₁' + 1) n₂) :=
      adjHcomp2 u v
    let cu := countLt u.toFun 1
    have hub := countLt_11_bounds u 1 (Nat.le_refl 1) (Nat.le_add_left 1 n₁')
    have hu1 := hub.1; have hu2 := hub.2
    let a₀ := cu - 1
    have hm_eq : adjComp1 .zero .zero .one a₀ (m₁' - a₀ + m₂ + 1) =
        adjComp1 .zero .one .one (m₁' + 1) m₂ := by dsimp [adjComp1]; omega
    have hn_eq : adjComp1 .zero .zero .one 0 (n₁' + n₂ + 1) =
        adjComp1 .zero .one .one (n₁' + 1) n₂ := by dsimp [adjComp1]; omega
    let w : AdjHom2 .zero .zero (m₁' - a₀ + m₂ + 1) (n₁' + n₂ + 1) := adjHcomp2 (tail11 u) v
    let rhsHom : AdjHom2 .zero .one (a₀ + (m₁' - a₀ + m₂ + 1)) (0 + (n₁' + n₂ + 1)) :=
      adjHcomp2 (adjConst01 a₀) w
    have hγ_lt : ∀ (idx : Fin (ordSize .zero .one (adjComp1 .zero .one .one (m₁' + 1) m₂)))
        (h : idx.1 < ordSize .one .one (m₁' + 1)), (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_pos h]
    have hγ_ge : ∀ (idx : Fin (ordSize .zero .one (adjComp1 .zero .one .one (m₁' + 1) m₂)))
        (h : ¬ idx.1 < ordSize .one .one (m₁' + 1)),
        (γ.toFun idx).1 = (n₁' + 1) + (v.toFun ⟨idx.1 - (m₁' + 1), by
          have hi := idx.isLt; change idx.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hi
          dsimp [adjComp1] at hi; change idx.1 - (m₁' + 1) < m₂ + 1; omega⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_neg h]; rfl
    have heqHom : HEq γ rhsHom := by
      refine HEq.trans (adjCast2_heq hm_eq.symm hn_eq.symm γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      have hR_lt : ∀ (k : Fin (ordSize .zero .one (a₀ + (m₁' - a₀ + m₂ + 1))))
          (h : k.1 < ordSize .zero .one a₀), (rhsHom.toFun k).1 = 0 := fun k h => by
        dsimp only [rhsHom, adjHcomp2]; rw [dif_pos h]; rfl
      have hR_ge : ∀ (k : Fin (ordSize .zero .one (a₀ + (m₁' - a₀ + m₂ + 1))))
          (h : ¬ k.1 < ordSize .zero .one a₀),
          (rhsHom.toFun k).1 = 1 + (w.toFun ⟨k.1 - ordSize .zero .one a₀, by
            have hk := k.isLt; change k.1 < a₀ + (m₁' - a₀ + m₂ + 1) + 1 at hk
            change ¬ (k.1 < a₀ + 1) at h; change k.1 - (a₀ + 1) < m₁' - a₀ + m₂ + 1; omega⟩).1 := fun k h => by
        dsimp only [rhsHom, adjHcomp2]; rw [dif_neg h]; rfl
      have hW_lt : ∀ (k : Fin (ordSize .zero .zero (m₁' - a₀ + m₂ + 1)))
          (h : k.1 < ordSize .one .zero (m₁' - a₀)),
          (w.toFun k).1 = ((tail11 u).toFun ⟨k.1, h⟩).1 := fun k h => by
        dsimp only [w, adjHcomp2]; rw [dif_pos h]
      have hW_ge : ∀ (k : Fin (ordSize .zero .zero (m₁' - a₀ + m₂ + 1)))
          (h : ¬ k.1 < ordSize .one .zero (m₁' - a₀)),
          (w.toFun k).1 = n₁' + (v.toFun ⟨k.1 - (m₁' - a₀), by
            have hk := k.isLt; change k.1 < m₁' - a₀ + m₂ + 1 at hk
            change ¬ (k.1 < m₁' - a₀ + 1) at h; change k.1 - (m₁' - a₀) < m₂ + 1; omega⟩).1 := fun k h => by
        dsimp only [w, adjHcomp2]; rw [dif_neg h]; rfl
      by_cases hlt1 : i.1 < ordSize .zero .one a₀
      · rw [hR_lt i hlt1]
        have hlt1' : i.1 < a₀ + 1 := hlt1
        have hju : j.1 < ordSize .one .one (m₁' + 1) := by change j.1 < m₁' + 2; omega
        rw [hγ_lt j hju]
        have hult : (u.toFun ⟨j.1, hju⟩).1 < 1 :=
          (countLt_lt_iff u.toFun u.mono 1 ⟨j.1, hju⟩).mpr (by change j.1 < cu; omega)
        omega
      · rw [hR_ge i hlt1]
        have hge1 : ¬ (i.1 < a₀ + 1) := hlt1
        let wi : Fin (ordSize .zero .zero (m₁' - a₀ + m₂ + 1)) := ⟨i.1 - ordSize .zero .one a₀, by
          have hi := i.isLt; change i.1 < a₀ + (m₁' - a₀ + m₂ + 1) + 1 at hi
          change i.1 - (a₀ + 1) < m₁' - a₀ + m₂ + 1; omega⟩
        by_cases hlt2 : wi.1 < ordSize .one .zero (m₁' - a₀)
        · rw [hW_lt wi hlt2]
          have hlt2' : i.1 - (a₀ + 1) < m₁' - a₀ + 1 := hlt2
          have hju : j.1 < ordSize .one .one (m₁' + 1) := by change j.1 < m₁' + 2; omega
          rw [hγ_lt j hju]
          have heqIdx : (⟨countLt u.toFun 1 + wi.1, by change cu + (i.1 - (a₀ + 1)) < m₁' + 2; omega⟩ :
              Fin (ordSize .one .one (m₁' + 1))) = ⟨j.1, hju⟩ :=
            Fin.ext (by change cu + (i.1 - (a₀ + 1)) = j.1; omega)
          have hueq : (u.toFun ⟨countLt u.toFun 1 + wi.1, by change cu + (i.1 - (a₀ + 1)) < m₁' + 2; omega⟩).1 =
              (u.toFun ⟨j.1, hju⟩).1 := congrArg (fun x => (u.toFun x).1) heqIdx
          have hu_ge : 1 ≤ (u.toFun ⟨j.1, hju⟩).1 := by
            have := (countLt_lt_iff u.toFun u.mono 1 ⟨j.1, hju⟩).mp
            by_contra hn
            exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (j.1 < cu); omega)
          change (u.toFun ⟨j.1, hju⟩).1 = 1 + ((u.toFun ⟨countLt u.toFun 1 + wi.1, _⟩).1 - 1)
          rw [hueq]; omega
        · rw [hW_ge wi hlt2]
          have hge2 : ¬ (i.1 - (a₀ + 1) < m₁' - a₀ + 1) := hlt2
          have hjge : ¬ (j.1 < ordSize .one .one (m₁' + 1)) := by change ¬ (j.1 < m₁' + 2); omega
          rw [hγ_ge j hjge]
          have heqIdx : (⟨j.1 - (m₁' + 1), by
              have hj := j.isLt; change j.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hj
              dsimp [adjComp1] at hj; change j.1 - (m₁' + 1) < m₂ + 1; omega⟩ :
              Fin (ordSize .zero .one m₂)) = ⟨wi.1 - (m₁' - a₀), by
              have hi := i.isLt; change i.1 < a₀ + (m₁' - a₀ + m₂ + 1) + 1 at hi
              change i.1 - (a₀ + 1) - (m₁' - a₀) < m₂ + 1; omega⟩ :=
            Fin.ext (by change j.1 - (m₁' + 1) = i.1 - (a₀ + 1) - (m₁' - a₀); omega)
          have hveq : (v.toFun ⟨j.1 - (m₁' + 1), by
              have hj := j.isLt; change j.1 < adjComp1 .zero .one .one (m₁' + 1) m₂ + 1 at hj
              dsimp [adjComp1] at hj; change j.1 - (m₁' + 1) < m₂ + 1; omega⟩).1 =
              (v.toFun ⟨wi.1 - (m₁' - a₀), by
              have hi := i.isLt; change i.1 < a₀ + (m₁' - a₀ + m₂ + 1) + 1 at hi
              change i.1 - (a₀ + 1) - (m₁' - a₀) < m₂ + 1; omega⟩).1 :=
            congrArg (fun x => (v.toFun x).1) heqIdx
          change (n₁' + 1) + (v.toFun _).1 = 1 + (n₁' + (v.toFun _).1)
          rw [hveq]; omega
    refine HEq.trans (heq_kMap01 hK adj hm_eq.symm hn_eq.symm heqHom) ?_
    refine HEq.trans (kMap01_hcomp00 hK adj (adjConst01 a₀) w) ?_
    have hw : HEq (kMap00 hK adj w) (K.hcomp2 (kMap10 hK adj (tail11 u)) (kMap01 hK adj v)) :=
      kMap00_hcomp10_01 hK adj (tail11 u) v
    refine HEq.trans (heq_kHcomp2 rfl rfl
      (kMap1_comp hK adj .zero .one .zero (m₁' - a₀) m₂)
      (kMap1_comp hK adj .zero .one .zero n₁' n₂) (kMap01_const01 hK adj a₀) hw) ?_
    refine HEq.trans (hK.hcomp2_assoc (kConst01 hK adj a₀) (kMap10 hK adj (tail11 u)) (kMap01 hK adj v)).symm ?_
    have hu : HEq (K.hcomp2 (kConst01 hK adj a₀) (kMap10 hK adj (tail11 u))) (kMap11 hK adj u) := by
      dsimp only [kMap11]; exact (kCast2_heq _ _ _).symm
    have husrc : K.comp1 (kMap1 adj .zero .one a₀) (kMap1 adj .one .zero (m₁' - a₀)) =
        kMap1 adj .one .one (m₁' + 1) :=
      (kMap1_comp hK adj .one .zero .one a₀ (m₁' - a₀)).symm.trans
        (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; omega))
    have hutgt : K.comp1 (kMap1 adj .zero .one 0) (kMap1 adj .one .zero n₁') =
        kMap1 adj .one .one (n₁' + 1) :=
      (kMap1_comp hK adj .one .zero .one 0 n₁').symm.trans
        (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
    exact heq_kHcomp2 husrc hutgt rfl rfl hu HEq.rfl

private lemma kMap10_hcomp10_11 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ {m₁ n₁ m₂ n₂ : Nat} (u : AdjHom2 .one .zero m₁ n₁) (v : AdjHom2 .one .one m₂ n₂),
      HEq (kMap10 hK adj (adjHcomp2 u v : AdjHom2 .one .zero (adjComp1 .one .one .zero m₁ m₂) (adjComp1 .one .one .zero n₁ n₂)))
        (K.hcomp2 (kMap10 hK adj u) (kMap11 hK adj v))
  | m₁, n₁, 0, 0, u, v => by
    have hm_eq : adjComp1 .one .one .zero m₁ 0 = m₁ := by dsimp [adjComp1]
    have hn_eq : adjComp1 .one .one .zero n₁ 0 = n₁ := by dsimp [adjComp1]
    let γ := (adjHcomp2 u v : AdjHom2 .one .zero (adjComp1 .one .one .zero m₁ 0) (adjComp1 .one .one .zero n₁ 0))
    have hγ_lt : ∀ (idx : Fin (ordSize .one .zero (adjComp1 .one .one .zero m₁ 0)))
        (h : idx.1 < ordSize .one .zero m₁), (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_pos h]
    have hγ_ge : ∀ (idx : Fin (ordSize .one .zero (adjComp1 .one .one .zero m₁ 0)))
        (h : ¬ idx.1 < ordSize .one .zero m₁), False := fun idx h => by
      have hi := idx.isLt; change idx.1 < adjComp1 .one .one .zero m₁ 0 + 1 at hi
      dsimp [adjComp1] at hi; change ¬ (idx.1 < m₁ + 1) at h; omega
    have heqU : HEq γ u := by
      refine HEq.trans (adjCast2_heq hm_eq hn_eq γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      by_cases hlt : j.1 < ordSize .one .zero m₁
      · rw [hγ_lt j hlt]
        exact congrArg (fun x => (u.toFun x).1) (Fin.ext hij.symm)
      · exact False.elim (hγ_ge j hlt)
    refine HEq.trans (heq_kMap10 hK adj hm_eq hn_eq heqU) ?_
    have h1 : kMap11 hK adj v = K.id2 (kMap1 adj .one .one 0) := rfl
    rw [h1]
    exact (hK.hcomp2_id1_right (kMap10 hK adj u)).symm
  | m₁, n₁, m₂' + 1, 0, u, v => by
    let γ : AdjHom2 .one .zero (adjComp1 .one .one .zero m₁ (m₂' + 1)) (adjComp1 .one .one .zero n₁ 0) :=
      adjHcomp2 u v
    have hm_eq : adjComp1 .one .one .zero m₁ (m₂' + 1) = m₁ + m₂' + 1 := by dsimp [adjComp1]; omega
    have hn_eq : adjComp1 .one .one .zero n₁ 0 = n₁ := by dsimp [adjComp1]
    let p₁ := countLt u.toFun n₁
    have hp1 : p₁ ≤ m₁ := countLt_10_le u n₁ (Nat.le_refl n₁)
    let d := m₁ - p₁
    have hm2 : adjComp1 .one .zero .zero p₁ (d + m₂' + 1) = adjComp1 .one .one .zero m₁ (m₂' + 1) := by
      dsimp [adjComp1]; omega
    let rhsHom : AdjHom2 .one .zero (p₁ + (d + m₂' + 1)) (n₁ + 0) :=
      adjHcomp2 (split10L u n₁ (Nat.le_refl n₁)) (adjConst10 (d + m₂' + 1))
    have hγ_lt : ∀ (idx : Fin (ordSize .one .zero (adjComp1 .one .one .zero m₁ (m₂' + 1))))
        (h : idx.1 < ordSize .one .zero m₁), (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_pos h]
    have hγ_ge : ∀ (idx : Fin (ordSize .one .zero (adjComp1 .one .one .zero m₁ (m₂' + 1))))
        (h : ¬ idx.1 < ordSize .one .zero m₁), (γ.toFun idx).1 = n₁ := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_neg h]
      have hv_zero : ∀ k : Fin (ordSize .one .one (m₂' + 1)), (v.toFun k).1 = 0 :=
        fun k => Nat.lt_one_iff.mp (v.toFun k).isLt
      have hn0 : ordSize .one .zero n₁ - 1 = n₁ := rfl
      change (ordSize .one .zero n₁ - 1) + (v.toFun _).1 = n₁
      rw [hv_zero, hn0, Nat.add_zero]
    have heqHom : HEq γ rhsHom := by
      refine HEq.trans (adjCast2_heq hm2.symm (by dsimp [adjComp1]) γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      dsimp only [rhsHom, adjHcomp2]
      by_cases hlt : i.1 < ordSize .zero .zero p₁
      · rw [dif_pos hlt]
        have hlt' : i.1 < p₁ := hlt
        have hju : j.1 < ordSize .one .zero m₁ := by change j.1 < m₁ + 1; omega
        rw [hγ_lt j hju]
        exact congrArg (fun x => (u.toFun x).1) (Fin.ext hij.symm)
      · rw [dif_neg hlt]
        have hge' : ¬ (i.1 < p₁) := hlt
        change _ = ordSize .zero .zero n₁ + 0
        by_cases hju : j.1 < ordSize .one .zero m₁
        · rw [hγ_lt j hju]
          have hu_top : (u.toFun ⟨m₁, Nat.lt_succ_self m₁⟩).1 = n₁ := u.presTop rfl
          have hj_le : j.1 ≤ m₁ := by change j.1 < m₁ + 1 at hju; omega
          have hu_le : (u.toFun ⟨j.1, hju⟩).1 ≤ n₁ := by
            have hm1 := u.mono ⟨j.1, hju⟩ ⟨m₁, Nat.lt_succ_self m₁⟩ hj_le
            rw [hu_top] at hm1; exact hm1
          have hu_ge : n₁ ≤ (u.toFun ⟨j.1, hju⟩).1 := by
            have := (countLt_lt_iff u.toFun u.mono n₁ ⟨j.1, hju⟩).mp
            by_contra hn
            exact hge' (by rw [hij]; exact this (Nat.lt_of_not_le hn))
          change (u.toFun ⟨j.1, hju⟩).1 = n₁ + 0; omega
        · rw [hγ_ge j hju]; rfl
    refine HEq.trans (heq_kMap10 hK adj hm2.symm (by dsimp [adjComp1]) heqHom) ?_
    refine HEq.trans (kMap10_hcomp00 hK adj (split10L u n₁ (Nat.le_refl n₁)) (adjConst10 (d + m₂' + 1))) ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (kMap10_const10 hK adj (d + m₂' + 1))) ?_
    have hvsrc : kMap1 adj .one .zero (d + m₂' + 1) = K.comp1 (kMap1 adj .one .zero d) (kMap1 adj .one .one (m₂' + 1)) :=
      (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]; omega : d + m₂' + 1 = adjComp1 .one .one .zero d (m₂' + 1))).trans
        (kMap1_comp hK adj .one .one .zero d (m₂' + 1))
    have hvtgt : kMap1 adj .one .zero 0 = K.comp1 (kMap1 adj .one .zero 0) (kMap1 adj .one .one 0) :=
      (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1])).trans (kMap1_comp hK adj .one .one .zero 0 0)
    refine HEq.trans (heq_kHcomp2 rfl rfl hvsrc hvtgt HEq.rfl (kConst10_const11_zero hK adj d m₂').symm) ?_
    refine HEq.trans (hK.hcomp2_assoc (kMap00 hK adj (split10L u n₁ (Nat.le_refl n₁)))
      (kConst10 hK adj d) (kConst11_zero hK adj m₂')).symm ?_
    have hu : HEq (K.hcomp2 (kMap00 hK adj (split10L u n₁ (Nat.le_refl n₁))) (kConst10 hK adj d)) (kMap10 hK adj u) := by
      dsimp only [kMap10]; exact (kCast2_heq _ _ _).symm
    have husrc : K.comp1 (gfPow adj p₁) (kMap1 adj .one .zero d) = kMap1 adj .one .zero m₁ :=
      (kMap1_comp hK adj .one .zero .zero p₁ d).symm.trans (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]; omega))
    have hutgt : K.comp1 (gfPow adj n₁) (kMap1 adj .one .zero 0) = kMap1 adj .one .zero n₁ :=
      (kMap1_comp hK adj .one .zero .zero n₁ 0).symm.trans (congrArg (kMap1 adj .one .zero) (by dsimp [adjComp1]))
    exact heq_kHcomp2 husrc hutgt rfl rfl hu HEq.rfl
  | _, _, 0, n₂' + 1, _, v => nomatch (Nat.not_succ_le_zero 0 (adj11_dom_pos v))
  | m₁, n₁, m₂' + 1, n₂' + 1, u, v => by
    let γ : AdjHom2 .one .zero (adjComp1 .one .one .zero m₁ (m₂' + 1)) (adjComp1 .one .one .zero n₁ (n₂' + 1)) :=
      adjHcomp2 u v
    have hvb := countLt_11_bounds v (n₂' + 1) (Nat.le_add_left 1 n₂') (Nat.le_refl (n₂' + 1))
    have hv1 := hvb.1; have hv2 := hvb.2
    let k := countLt v.toFun (n₂' + 1) - 1
    have hm_eq : adjComp1 .one .zero .zero (m₁ + k + 1) (m₂' - k) =
        adjComp1 .one .one .zero m₁ (m₂' + 1) := by dsimp [adjComp1]; omega
    have hn_eq : adjComp1 .one .zero .zero (n₁ + n₂' + 1) 0 =
        adjComp1 .one .one .zero n₁ (n₂' + 1) := by dsimp [adjComp1]; omega
    let vL : AdjHom2 .zero .one k n₂' := split11L v n₂' (Nat.le_refl n₂')
    let vR : AdjHom2 .one .zero (m₂' - k) 0 := split11R (k := n₂') (n'' := 0) v
    let w : AdjHom2 .zero .zero (m₁ + k + 1) (n₁ + n₂' + 1) := adjHcomp2 u vL
    let rhsHom : AdjHom2 .one .zero ((m₁ + k + 1) + (m₂' - k)) ((n₁ + n₂' + 1) + 0) :=
      adjHcomp2 w vR
    have hγ_lt : ∀ (idx : Fin (ordSize .one .zero (adjComp1 .one .one .zero m₁ (m₂' + 1))))
        (h : idx.1 < ordSize .one .zero m₁), (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_pos h]
    have hγ_ge : ∀ (idx : Fin (ordSize .one .zero (adjComp1 .one .one .zero m₁ (m₂' + 1))))
        (h : ¬ idx.1 < ordSize .one .zero m₁),
        (γ.toFun idx).1 = n₁ + (v.toFun ⟨idx.1 - m₁, by
          have hi := idx.isLt; change idx.1 < adjComp1 .one .one .zero m₁ (m₂' + 1) + 1 at hi
          dsimp [adjComp1] at hi; change ¬ (idx.1 < m₁ + 1) at h; change idx.1 - m₁ < m₂' + 2; omega⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_neg h]; rfl
    have heqHom : HEq γ rhsHom := by
      refine HEq.trans (adjCast2_heq hm_eq.symm hn_eq.symm γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      have hR_lt : ∀ (idx : Fin (ordSize .one .zero ((m₁ + k + 1) + (m₂' - k))))
          (h : idx.1 < ordSize .zero .zero (m₁ + k + 1)),
          (rhsHom.toFun idx).1 = (w.toFun ⟨idx.1, h⟩).1 := fun idx h => by
        dsimp only [rhsHom, adjHcomp2]; rw [dif_pos h]
      have hR_ge : ∀ (idx : Fin (ordSize .one .zero ((m₁ + k + 1) + (m₂' - k))))
          (h : ¬ idx.1 < ordSize .zero .zero (m₁ + k + 1)),
          (rhsHom.toFun idx).1 = (n₁ + n₂' + 1) + (vR.toFun ⟨idx.1 - (m₁ + k + 1), by
            have hi := idx.isLt; change idx.1 < (m₁ + k + 1) + (m₂' - k) + 1 at hi
            change ¬ (idx.1 < m₁ + k + 1) at h; change idx.1 - (m₁ + k + 1) < m₂' - k + 1; omega⟩).1 := fun idx h => by
        dsimp only [rhsHom, adjHcomp2]; rw [dif_neg h]; rfl
      have hW_lt : ∀ (idx : Fin (ordSize .zero .zero (m₁ + k + 1)))
          (h : idx.1 < ordSize .one .zero m₁),
          (w.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
        dsimp only [w, adjHcomp2]; rw [dif_pos h]
      have hW_ge : ∀ (idx : Fin (ordSize .zero .zero (m₁ + k + 1)))
          (h : ¬ idx.1 < ordSize .one .zero m₁),
          (w.toFun idx).1 = n₁ + (vL.toFun ⟨idx.1 - m₁, by
            have hi := idx.isLt; change idx.1 < m₁ + k + 1 at hi
            change ¬ (idx.1 < m₁ + 1) at h; change idx.1 - m₁ < k + 1; omega⟩).1 := fun idx h => by
        dsimp only [w, adjHcomp2]; rw [dif_neg h]; rfl
      by_cases hlt1 : i.1 < ordSize .zero .zero (m₁ + k + 1)
      · rw [hR_lt i hlt1]
        let wi : Fin (ordSize .zero .zero (m₁ + k + 1)) := ⟨i.1, hlt1⟩
        by_cases hlt2 : wi.1 < ordSize .one .zero m₁
        · rw [hW_lt wi hlt2]
          have hju : j.1 < ordSize .one .zero m₁ := by change j.1 < m₁ + 1; change i.1 < m₁ + 1 at hlt2; omega
          rw [hγ_lt j hju]
          exact congrArg (fun x => (u.toFun x).1) (Fin.ext hij.symm)
        · rw [hW_ge wi hlt2]
          have hjge : ¬ (j.1 < ordSize .one .zero m₁) := by change ¬ (j.1 < m₁ + 1); change ¬ (i.1 < m₁ + 1) at hlt2; omega
          rw [hγ_ge j hjge]
          have heqIdx : (⟨j.1 - m₁, by
              have hj := j.isLt; change j.1 < adjComp1 .one .one .zero m₁ (m₂' + 1) + 1 at hj
              dsimp [adjComp1] at hj; change j.1 - m₁ < m₂' + 2; omega⟩ :
              Fin (ordSize .one .one (m₂' + 1))) = ⟨wi.1 - m₁, by
              have hlt1' : i.1 < m₁ + k + 1 := hlt1
              change i.1 - m₁ < m₂' + 2; omega⟩ :=
            Fin.ext (by change j.1 - m₁ = i.1 - m₁; omega)
          have hveq : (v.toFun ⟨j.1 - m₁, by
              have hj := j.isLt; change j.1 < adjComp1 .one .one .zero m₁ (m₂' + 1) + 1 at hj
              dsimp [adjComp1] at hj; change j.1 - m₁ < m₂' + 2; omega⟩).1 =
              (v.toFun ⟨wi.1 - m₁, by
              have hlt1' : i.1 < m₁ + k + 1 := hlt1
              change i.1 - m₁ < m₂' + 2; omega⟩).1 :=
            congrArg (fun x => (v.toFun x).1) heqIdx
          change n₁ + (v.toFun _).1 = n₁ + (v.toFun _).1
          rw [hveq]
      · rw [hR_ge i hlt1]
        have hge1 : ¬ (i.1 < m₁ + k + 1) := hlt1
        have hjge : ¬ (j.1 < ordSize .one .zero m₁) := by change ¬ (j.1 < m₁ + 1); omega
        rw [hγ_ge j hjge]
        let vidx : Fin (ordSize .one .one (m₂' + 1)) :=
          ⟨countLt v.toFun (n₂' + 1) + (i.1 - (m₁ + k + 1)), by
            have hi := i.isLt; change i.1 < m₁ + k + 1 + (m₂' - k) + 1 at hi
            change countLt v.toFun (n₂' + 1) + (i.1 - (m₁ + k + 1)) < m₂' + 2; omega⟩
        have heqIdx : (⟨j.1 - m₁, by
            have hj := j.isLt; change j.1 < adjComp1 .one .one .zero m₁ (m₂' + 1) + 1 at hj
            dsimp [adjComp1] at hj; change j.1 - m₁ < m₂' + 2; omega⟩ :
            Fin (ordSize .one .one (m₂' + 1))) = vidx :=
          Fin.ext (by change j.1 - m₁ = countLt v.toFun (n₂' + 1) + (i.1 - (m₁ + k + 1)); omega)
        have hRidx : (⟨countLt v.toFun (n₂' + 1) + (i.1 - (m₁ + k + 1)), by
            have hi := i.isLt; change i.1 < m₁ + k + 1 + (m₂' - k) + 1 at hi
            change countLt v.toFun (n₂' + 1) + (i.1 - (m₁ + k + 1)) < m₂' + 2; omega⟩ :
            Fin (ordSize .one .one (m₂' + 1))) = vidx :=
          Fin.ext rfl
        have hveq : (v.toFun ⟨j.1 - m₁, by
            have hj := j.isLt; change j.1 < adjComp1 .one .one .zero m₁ (m₂' + 1) + 1 at hj
            dsimp [adjComp1] at hj; change j.1 - m₁ < m₂' + 2; omega⟩).1 = (v.toFun vidx).1 :=
          congrArg (fun x => (v.toFun x).1) heqIdx
        have hv_ge : n₂' + 1 ≤ (v.toFun vidx).1 := by
          have := (countLt_lt_iff v.toFun v.mono (n₂' + 1) vidx).mp
          by_contra hn
          exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (countLt v.toFun (n₂' + 1) + _ < countLt v.toFun (n₂' + 1)); omega)
        change n₁ + (v.toFun _).1 = (n₁ + n₂' + 1) + ((v.toFun _).1 - (n₂' + 1))
        rw [hveq, hRidx]; omega
    refine HEq.trans (heq_kMap10 hK adj hm_eq.symm hn_eq.symm heqHom) ?_
    refine HEq.trans (kMap10_hcomp00 hK adj w vR) ?_
    have hw : HEq (kMap00 hK adj w) (K.hcomp2 (kMap10 hK adj u) (kMap01 hK adj vL)) :=
      kMap00_hcomp10_01 hK adj u vL
    refine HEq.trans (heq_kHcomp2
      (kMap1_comp hK adj .zero .one .zero m₁ k)
      (kMap1_comp hK adj .zero .one .zero n₁ n₂') rfl rfl hw HEq.rfl) ?_
    refine HEq.trans (hK.hcomp2_assoc (kMap10 hK adj u) (kMap01 hK adj vL) (kMap10 hK adj vR)) ?_
    have hvsplit : HEq (K.hcomp2 (kMap01 hK adj vL) (kMap10 hK adj vR)) (kMap11 hK adj v) := by
      have hsp := split11_hcomp (k := n₂') (n'' := 0) v
      have hmsp : k + (m₂' - k) + 1 = m₂' + 1 := by omega
      have hsp2 : HEq (adjHcomp2 vL vR : AdjHom2 .one .one (k + (m₂' - k) + 1) (n₂' + 0 + 1)) v :=
        HEq.trans (adjCast2_heq _ rfl _).symm (heq_of_eq hsp)
      exact HEq.trans (kMap11_hcomp01_10 hK adj vL vR).symm
        (heq_kMap11 hK adj hmsp (by (dsimp [adjComp1]) <;> omega) hsp2)
    have hvsrc : K.comp1 (kMap1 adj .zero .one k) (kMap1 adj .one .zero (m₂' - k)) =
        kMap1 adj .one .one (m₂' + 1) :=
      (kMap1_comp hK adj .one .zero .one k (m₂' - k)).symm.trans
        (congrArg (kMap1 adj .one .one) (by (dsimp [adjComp1]) <;> omega))
    have hvtgt : K.comp1 (kMap1 adj .zero .one n₂') (kMap1 adj .one .zero 0) =
        kMap1 adj .one .one (n₂' + 1) :=
      (kMap1_comp hK adj .one .zero .one n₂' 0).symm.trans
        (congrArg (kMap1 adj .one .one) (by (dsimp [adjComp1]) <;> omega))
    exact heq_kHcomp2 rfl rfl hvsrc hvtgt HEq.rfl hvsplit

private lemma kMap11_hcomp11_11 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    ∀ {m₁ n₁ m₂ n₂ : Nat} (u : AdjHom2 .one .one m₁ n₁) (v : AdjHom2 .one .one m₂ n₂),
      HEq (kMap11 hK adj (adjHcomp2 u v : AdjHom2 .one .one (adjComp1 .one .one .one m₁ m₂) (adjComp1 .one .one .one n₁ n₂)))
        (K.hcomp2 (kMap11 hK adj u) (kMap11 hK adj v))
  | 0, 0, m₂, n₂, u, v => by
    have hm_eq : adjComp1 .one .one .one 0 m₂ = m₂ := by dsimp [adjComp1]; rw [Nat.zero_add]
    have hn_eq : adjComp1 .one .one .one 0 n₂ = n₂ := by dsimp [adjComp1]; rw [Nat.zero_add]
    let γ := (adjHcomp2 u v : AdjHom2 .one .one (adjComp1 .one .one .one 0 m₂) (adjComp1 .one .one .one 0 n₂))
    have heqV : HEq γ v := by
      refine HEq.trans (adjCast2_heq hm_eq hn_eq γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      dsimp only [γ, adjHcomp2]
      by_cases hlt : j.1 < ordSize .one .one 0
      · rw [dif_pos hlt]
        have hj0 : j.1 = 0 := by change j.1 < 1 at hlt; omega
        have hi0 : i.1 = 0 := by omega
        have hbu := u.presBot rfl
        have hbv := v.presBot rfl
        have hu0 : (⟨j.1, hlt⟩ : Fin (ordSize .one .one 0)) = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext hj0
        have hv0 : i = ⟨0, Nat.zero_lt_succ m₂⟩ := Fin.ext hi0
        have hbu' : (u.toFun ⟨j.1, hlt⟩).1 = 0 := by rw [hu0, hbu]
        have hbv' : (v.toFun i).1 = 0 := by rw [hv0, hbv]
        change (u.toFun ⟨j.1, hlt⟩).1 = (v.toFun i).1
        rw [hbu', hbv']
      · rw [dif_neg hlt]
        have h0 : ordSize .one .one 0 - 1 = 0 := rfl
        have hf : (⟨j.1 - (ordSize .one .one 0 - 1), by
            have hj := j.isLt; change j.1 < adjComp1 .one .one .one 0 m₂ + 1 at hj
            dsimp [adjComp1, ordSize] at hj ⊢; omega⟩ : Fin (ordSize .one .one m₂)) = i :=
          Fin.ext (by (dsimp [ordSize]) <;> omega)
        change (ordSize .one .one 0 - 1) + (v.toFun _).1 = (v.toFun i).1
        rw [hf, h0, Nat.zero_add]
    refine HEq.trans (heq_kMap11 hK adj hm_eq hn_eq heqV) ?_
    have h1 : kMap11 hK adj u = K.id2 (kMap1 adj .one .one 0) := rfl
    rw [h1]
    exact (hK.hcomp2_id1_left (kMap11 hK adj v)).symm
  | m₁' + 1, 0, 0, 0, u, v => by
    have hm_eq : adjComp1 .one .one .one (m₁' + 1) 0 = m₁' + 1 := by dsimp [adjComp1]
    have hn_eq : adjComp1 .one .one .one 0 0 = 0 := by dsimp [adjComp1]
    refine HEq.trans (heq_kMap11 hK adj hm_eq hn_eq (adjCast2_heq hm_eq hn_eq _).symm) ?_
    have hu : kMap11 hK adj u = kConst11_zero hK adj m₁' := rfl
    have hv : kMap11 hK adj v = K.id2 (kMap1 adj .one .one 0) := rfl
    rw [hu, hv]
    have hl : kMap11 hK adj (adjCast2 hm_eq hn_eq (adjHcomp2 u v)) = kConst11_zero hK adj m₁' := rfl
    rw [hl]
    exact (hK.hcomp2_id1_right (kConst11_zero hK adj m₁')).symm
  | m₁' + 1, 0, m₂' + 1, 0, u, v => by
    have hm_eq : adjComp1 .one .one .one (m₁' + 1) (m₂' + 1) = (m₁' + m₂' + 1) + 1 := by dsimp [adjComp1]; omega
    have hn_eq : adjComp1 .one .one .one 0 0 = 0 := by dsimp [adjComp1]
    refine HEq.trans (heq_kMap11 hK adj hm_eq hn_eq (adjCast2_heq hm_eq hn_eq _).symm) ?_
    exact kConst11_zero_hcomp hK adj m₁' m₂' |>.symm
  | m₁' + 1, 0, 0, n₂' + 1, _, v => nomatch (Nat.not_succ_le_zero 0 (adj11_dom_pos v))
  | m₁' + 1, 0, m₂' + 1, n₂' + 1, u, v => by
    let γ : AdjHom2 .one .one (adjComp1 .one .one .one (m₁' + 1) (m₂' + 1)) (adjComp1 .one .one .one 0 (n₂' + 1)) :=
      adjHcomp2 u v
    have hvb := countLt_11_bounds v 1 (Nat.le_refl 1) (Nat.le_add_left 1 n₂')
    have hv1 := hvb.1; have hv2 := hvb.2
    let a₂ := countLt v.toFun 1 - 1
    have hm_eq : adjComp1 .one .zero .one (m₁' + 1 + a₂) (m₂' - a₂) =
        adjComp1 .one .one .one (m₁' + 1) (m₂' + 1) := by dsimp [adjComp1]; omega
    have hn_eq : adjComp1 .one .zero .one 0 n₂' =
        adjComp1 .one .one .one 0 (n₂' + 1) := by dsimp [adjComp1]; omega
    let rhsHom : AdjHom2 .one .one ((m₁' + 1 + a₂) + (m₂' - a₂) + 1) (0 + n₂' + 1) :=
      adjHcomp2 (adjConst01 (m₁' + 1 + a₂)) (tail11 v)
    have hγ_lt : ∀ (idx : Fin (ordSize .one .one (adjComp1 .one .one .one (m₁' + 1) (m₂' + 1))))
        (h : idx.1 < ordSize .one .one (m₁' + 1)), (γ.toFun idx).1 = 0 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_pos h]
      have hlt : (u.toFun ⟨idx.1, h⟩).1 < 1 := (u.toFun ⟨idx.1, h⟩).isLt
      change (u.toFun ⟨idx.1, h⟩).1 < 1 at hlt
      change (u.toFun ⟨idx.1, h⟩).1 = 0
      omega
    have hγ_ge : ∀ (idx : Fin (ordSize .one .one (adjComp1 .one .one .one (m₁' + 1) (m₂' + 1))))
        (h : ¬ idx.1 < ordSize .one .one (m₁' + 1)),
        (γ.toFun idx).1 = (v.toFun ⟨idx.1 - (m₁' + 1), by
          have hi := idx.isLt; change idx.1 < adjComp1 .one .one .one (m₁' + 1) (m₂' + 1) + 1 at hi
          dsimp [adjComp1] at hi; change ¬ (idx.1 < m₁' + 2) at h; change idx.1 - (m₁' + 1) < m₂' + 2; omega⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_neg h]
      have h0 : ordSize .one .one 0 - 1 = 0 := rfl
      have h1 : ordSize .one .one (m₁' + 1) - 1 = m₁' + 1 := rfl
      have hf : (⟨idx.1 - (ordSize .one .one (m₁' + 1) - 1), by
          have hi := idx.isLt; change idx.1 < adjComp1 .one .one .one (m₁' + 1) m₂' + 1 + 1 at hi
          dsimp [adjComp1, ordSize] at hi h ⊢; omega⟩ :
          Fin (ordSize .one .one (m₂' + 1))) =
          ⟨idx.1 - (m₁' + 1), by
            have hi := idx.isLt; change idx.1 < adjComp1 .one .one .one (m₁' + 1) (m₂' + 1) + 1 at hi
            dsimp [adjComp1] at hi; change ¬ (idx.1 < m₁' + 2) at h; change idx.1 - (m₁' + 1) < m₂' + 2; omega⟩ :=
        Fin.ext (by (dsimp [ordSize]) <;> omega)
      change ordSize .one .one 0 - 1 + (v.toFun _).1 = (v.toFun _).1
      rw [hf, h0, Nat.zero_add]
    have heqHom : HEq γ rhsHom := by
      refine HEq.trans (adjCast2_heq hm_eq.symm hn_eq.symm γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      dsimp only [rhsHom, adjHcomp2]
      by_cases hlt : i.1 < ordSize .zero .one (m₁' + 1 + a₂)
      · rw [dif_pos hlt]
        have hlt' : i.1 < m₁' + 1 + a₂ + 1 := hlt
        by_cases hju : j.1 < ordSize .one .one (m₁' + 1)
        · rw [hγ_lt j hju]; rfl
        · rw [hγ_ge j hju]
          have hjge : ¬ (j.1 < m₁' + 2) := hju
          have hvlt : (v.toFun ⟨j.1 - (m₁' + 1), by
              have hj := j.isLt; change j.1 < adjComp1 .one .one .one (m₁' + 1) (m₂' + 1) + 1 at hj
              dsimp [adjComp1] at hj; change j.1 - (m₁' + 1) < m₂' + 2; omega⟩).1 < 1 :=
            (countLt_lt_iff v.toFun v.mono 1 _).mpr (by change j.1 - (m₁' + 1) < countLt v.toFun 1; omega)
          change (v.toFun _).1 = 0; omega
      · rw [dif_neg hlt]
        have hge' : ¬ (i.1 < m₁' + 1 + a₂ + 1) := hlt
        have hjge : ¬ (j.1 < ordSize .one .one (m₁' + 1)) := by change ¬ (j.1 < m₁' + 2); omega
        rw [hγ_ge j hjge]
        let vidx : Fin (ordSize .one .one (m₂' + 1)) :=
          ⟨countLt v.toFun 1 + (i.1 - (m₁' + 1 + a₂ + 1)), by
            have hi := i.isLt; change i.1 < (m₁' + 1 + a₂) + (m₂' - a₂) + 2 at hi
            change countLt v.toFun 1 + (i.1 - (m₁' + 1 + a₂ + 1)) < m₂' + 2; omega⟩
        have heqIdx : (⟨j.1 - (m₁' + 1), by
            have hj := j.isLt; change j.1 < adjComp1 .one .one .one (m₁' + 1) (m₂' + 1) + 1 at hj
            dsimp [adjComp1] at hj; change j.1 - (m₁' + 1) < m₂' + 2; omega⟩ :
            Fin (ordSize .one .one (m₂' + 1))) = vidx :=
          Fin.ext (by change j.1 - (m₁' + 1) = countLt v.toFun 1 + (i.1 - (m₁' + 1 + a₂ + 1)); omega)
        have hv_rhs : ∀ h1 h2,
            (v.toFun ⟨countLt v.toFun 1 + (⟨i.1 - ordSize .zero .one (m₁' + 1 + a₂), h1⟩ :
              Fin (ordSize .one .zero (m₂' - a₂))).1, h2⟩).1 = (v.toFun vidx).1 := fun _ _ =>
          congrArg (fun x => (v.toFun x).1) (Fin.ext (by dsimp [ordSize]; rfl))
        have hveq : (v.toFun ⟨j.1 - (m₁' + 1), by
            have hj := j.isLt; change j.1 < adjComp1 .one .one .one (m₁' + 1) (m₂' + 1) + 1 at hj
            dsimp [adjComp1] at hj; change j.1 - (m₁' + 1) < m₂' + 2; omega⟩).1 = (v.toFun vidx).1 :=
          congrArg (fun x => (v.toFun x).1) heqIdx
        have hv_ge : 1 ≤ (v.toFun vidx).1 := by
          have := (countLt_lt_iff v.toFun v.mono 1 vidx).mp
          by_contra hn
          exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (countLt v.toFun 1 + _ < countLt v.toFun 1); omega)
        change (v.toFun _).1 = ordSize .zero .one 0 + ((v.toFun _).1 - 1)
        rw [hveq, hv_rhs]; change (v.toFun vidx).1 = 1 + ((v.toFun vidx).1 - 1); omega
    refine HEq.trans (heq_kMap11 hK adj hm_eq.symm hn_eq.symm heqHom) ?_
    refine HEq.trans (kMap11_hcomp01_10 hK adj (adjConst01 (m₁' + 1 + a₂)) (tail11 v)) ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl (kMap01_const01 hK adj (m₁' + 1 + a₂)) HEq.rfl) ?_
    have husrc : kMap1 adj .zero .one (m₁' + 1 + a₂) = K.comp1 (kMap1 adj .one .one (m₁' + 1)) (kMap1 adj .zero .one a₂) :=
      (congrArg (kMap1 adj .zero .one) (rfl : m₁' + 1 + a₂ = adjComp1 .zero .one .one (m₁' + 1) a₂)).trans
        (kMap1_comp hK adj .zero .one .one (m₁' + 1) a₂)
    have hutgt : kMap1 adj .zero .one 0 = K.comp1 (kMap1 adj .one .one 0) (kMap1 adj .zero .one 0) :=
      (congrArg (kMap1 adj .zero .one) (by dsimp [adjComp1])).trans (kMap1_comp hK adj .zero .one .one 0 0)
    refine HEq.trans (heq_kHcomp2 husrc hutgt rfl rfl (kConst11_zero_const01 hK adj m₁' a₂).symm HEq.rfl) ?_
    refine HEq.trans (hK.hcomp2_assoc (kConst11_zero hK adj m₁') (kConst01 hK adj a₂) (kMap10 hK adj (tail11 v))) ?_
    have hv : HEq (K.hcomp2 (kConst01 hK adj a₂) (kMap10 hK adj (tail11 v))) (kMap11 hK adj v) := by
      dsimp only [kMap11]; exact (kCast2_heq _ _ _).symm
    have hvsrc : K.comp1 (kMap1 adj .zero .one a₂) (kMap1 adj .one .zero (m₂' - a₂)) =
        kMap1 adj .one .one (m₂' + 1) :=
      (kMap1_comp hK adj .one .zero .one a₂ (m₂' - a₂)).symm.trans
        (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; omega))
    have hvtgt : K.comp1 (kMap1 adj .zero .one 0) (kMap1 adj .one .zero n₂') =
        kMap1 adj .one .one (n₂' + 1) :=
      (kMap1_comp hK adj .one .zero .one 0 n₂').symm.trans
        (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
    exact heq_kHcomp2 rfl rfl hvsrc hvtgt HEq.rfl hv
  | 0, n₁' + 1, _, _, u, _ => nomatch (Nat.not_succ_le_zero 0 (adj11_dom_pos u))
  | m₁' + 1, n₁' + 1, m₂, n₂, u, v => by
    let γ : AdjHom2 .one .one (adjComp1 .one .one .one (m₁' + 1) m₂) (adjComp1 .one .one .one (n₁' + 1) n₂) :=
      adjHcomp2 u v
    have hub := countLt_11_bounds u 1 (Nat.le_refl 1) (Nat.le_add_left 1 n₁')
    have hu1 := hub.1; have hu2 := hub.2
    let a₁ := countLt u.toFun 1 - 1
    have hm_eq : adjComp1 .one .zero .one a₁ (adjComp1 .one .one .zero (m₁' - a₁) m₂) =
        adjComp1 .one .one .one (m₁' + 1) m₂ := by
      cases m₂ <;> dsimp [adjComp1] <;> omega
    have hn_eq : adjComp1 .one .zero .one 0 (adjComp1 .one .one .zero n₁' n₂) =
        adjComp1 .one .one .one (n₁' + 1) n₂ := by
      cases n₂ <;> dsimp [adjComp1] <;> omega
    let w : AdjHom2 .one .zero (adjComp1 .one .one .zero (m₁' - a₁) m₂) (adjComp1 .one .one .zero n₁' n₂) :=
      adjHcomp2 (tail11 u) v
    let rhsHom : AdjHom2 .one .one (a₁ + adjComp1 .one .one .zero (m₁' - a₁) m₂ + 1)
        (0 + adjComp1 .one .one .zero n₁' n₂ + 1) :=
      adjHcomp2 (adjConst01 a₁) w
    have hm2c : adjComp1 .one .one .zero (m₁' - a₁) m₂ = (m₁' - a₁) + m₂ := by
      cases m₂ <;> dsimp [adjComp1] <;> omega
    have hm12c : adjComp1 .one .one .one (m₁' + 1) m₂ = (m₁' + 1) + m₂ := by
      cases m₂ <;> dsimp [adjComp1] <;> omega
    have hordm2 : ordSize .one .one m₂ = m₂ + 1 := by cases m₂ <;> rfl
    have hγ_lt : ∀ (idx : Fin (ordSize .one .one (adjComp1 .one .one .one (m₁' + 1) m₂)))
        (h : idx.1 < ordSize .one .one (m₁' + 1)), (γ.toFun idx).1 = (u.toFun ⟨idx.1, h⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_pos h]
    have hγ_ge : ∀ (idx : Fin (ordSize .one .one (adjComp1 .one .one .one (m₁' + 1) m₂)))
        (h : ¬ idx.1 < ordSize .one .one (m₁' + 1)),
        (γ.toFun idx).1 = (n₁' + 1) + (v.toFun ⟨idx.1 - (m₁' + 1), by
          have hi := Nat.lt_of_lt_of_eq idx.isLt (congrArg (· + 1) hm12c)
          change ¬ (idx.1 < m₁' + 2) at h
          exact Nat.lt_of_lt_of_eq (by omega) hordm2.symm⟩).1 := fun idx h => by
      dsimp only [γ, adjHcomp2]; rw [dif_neg h]; rfl
    have heqHom : HEq γ rhsHom := by
      refine HEq.trans (adjCast2_heq hm_eq.symm hn_eq.symm γ).symm (heq_of_eq ?_)
      apply adj2_cast_ext
      intro i j hij
      have hR_lt : ∀ (k : Fin (ordSize .one .one (a₁ + adjComp1 .one .one .zero (m₁' - a₁) m₂ + 1)))
          (h : k.1 < ordSize .zero .one a₁), (rhsHom.toFun k).1 = 0 := fun k h => by
        dsimp only [rhsHom, adjHcomp2]; rw [dif_pos h]; rfl
      have hR_ge : ∀ (k : Fin (ordSize .one .one (a₁ + adjComp1 .one .one .zero (m₁' - a₁) m₂ + 1)))
          (h : ¬ k.1 < ordSize .zero .one a₁),
          (rhsHom.toFun k).1 = 1 + (w.toFun ⟨k.1 - ordSize .zero .one a₁, by
            have hk := k.isLt; change k.1 < a₁ + adjComp1 .one .one .zero (m₁' - a₁) m₂ + 2 at hk
            change ¬ (k.1 < a₁ + 1) at h; change k.1 - (a₁ + 1) < adjComp1 .one .one .zero (m₁' - a₁) m₂ + 1; omega⟩).1 := fun k h => by
        dsimp only [rhsHom, adjHcomp2]; rw [dif_neg h]; rfl
      have hW_lt : ∀ (k : Fin (ordSize .one .zero (adjComp1 .one .one .zero (m₁' - a₁) m₂)))
          (h : k.1 < ordSize .one .zero (m₁' - a₁)),
          (w.toFun k).1 = ((tail11 u).toFun ⟨k.1, h⟩).1 := fun k h => by
        dsimp only [w, adjHcomp2]; rw [dif_pos h]
      have hW_ge : ∀ (k : Fin (ordSize .one .zero (adjComp1 .one .one .zero (m₁' - a₁) m₂)))
          (h : ¬ k.1 < ordSize .one .zero (m₁' - a₁)),
          (w.toFun k).1 = n₁' + (v.toFun ⟨k.1 - (m₁' - a₁), by
            have hk := Nat.lt_of_lt_of_eq k.isLt (congrArg (· + 1) hm2c)
            change ¬ (k.1 < m₁' - a₁ + 1) at h
            exact Nat.lt_of_lt_of_eq (by omega) hordm2.symm⟩).1 := fun k h => by
        dsimp only [w, adjHcomp2]; rw [dif_neg h]; rfl
      by_cases hlt1 : i.1 < ordSize .zero .one a₁
      · rw [hR_lt i hlt1]
        have hlt1' : i.1 < a₁ + 1 := hlt1
        have hju : j.1 < ordSize .one .one (m₁' + 1) := by change j.1 < m₁' + 2; omega
        rw [hγ_lt j hju]
        have hult : (u.toFun ⟨j.1, hju⟩).1 < 1 :=
          (countLt_lt_iff u.toFun u.mono 1 ⟨j.1, hju⟩).mpr (by change j.1 < countLt u.toFun 1; omega)
        omega
      · rw [hR_ge i hlt1]
        have hge1 : ¬ (i.1 < a₁ + 1) := hlt1
        let wi : Fin (ordSize .one .zero (adjComp1 .one .one .zero (m₁' - a₁) m₂)) :=
          ⟨i.1 - ordSize .zero .one a₁, by
            have hi := i.isLt; change i.1 < a₁ + adjComp1 .one .one .zero (m₁' - a₁) m₂ + 2 at hi
            change i.1 - (a₁ + 1) < adjComp1 .one .one .zero (m₁' - a₁) m₂ + 1; omega⟩
        by_cases hlt2 : wi.1 < ordSize .one .zero (m₁' - a₁)
        · rw [hW_lt wi hlt2]
          have hlt2' : i.1 - (a₁ + 1) < m₁' - a₁ + 1 := hlt2
          have hju : j.1 < ordSize .one .one (m₁' + 1) := by change j.1 < m₁' + 2; omega
          rw [hγ_lt j hju]
          have heqIdx : (⟨countLt u.toFun 1 + wi.1, by change countLt u.toFun 1 + (i.1 - (a₁ + 1)) < m₁' + 2; omega⟩ :
              Fin (ordSize .one .one (m₁' + 1))) = ⟨j.1, hju⟩ :=
            Fin.ext (by change countLt u.toFun 1 + (i.1 - (a₁ + 1)) = j.1; omega)
          have hueq : (u.toFun ⟨countLt u.toFun 1 + wi.1, by change countLt u.toFun 1 + (i.1 - (a₁ + 1)) < m₁' + 2; omega⟩).1 =
              (u.toFun ⟨j.1, hju⟩).1 := congrArg (fun x => (u.toFun x).1) heqIdx
          have hu_ge : 1 ≤ (u.toFun ⟨j.1, hju⟩).1 := by
            have := (countLt_lt_iff u.toFun u.mono 1 ⟨j.1, hju⟩).mp
            by_contra hn
            exact absurd (this (Nat.lt_of_not_le hn)) (by change ¬ (j.1 < countLt u.toFun 1); omega)
          change (u.toFun ⟨j.1, hju⟩).1 = 1 + ((u.toFun ⟨countLt u.toFun 1 + wi.1, _⟩).1 - 1)
          rw [hueq]; omega
        · rw [hW_ge wi hlt2]
          have hge2 : ¬ (i.1 - (a₁ + 1) < m₁' - a₁ + 1) := hlt2
          have hjge : ¬ (j.1 < ordSize .one .one (m₁' + 1)) := by change ¬ (j.1 < m₁' + 2); omega
          rw [hγ_ge j hjge]
          have hj_lt : j.1 < (m₁' + 1) + m₂ + 1 :=
            Nat.lt_of_lt_of_eq j.isLt (congrArg (· + 1) hm12c)
          have hi_lt : i.1 < a₁ + ((m₁' - a₁) + m₂) + 2 :=
            Nat.lt_of_lt_of_eq i.isLt (congrArg (fun z => a₁ + z + 2) hm2c)
          have heqIdx : (⟨j.1 - (m₁' + 1), Nat.lt_of_lt_of_eq (by omega) hordm2.symm⟩ :
              Fin (ordSize .one .one m₂)) =
              ⟨wi.1 - (m₁' - a₁), Nat.lt_of_lt_of_eq (by change i.1 - (a₁ + 1) - (m₁' - a₁) < m₂ + 1; omega) hordm2.symm⟩ :=
            Fin.ext (by change j.1 - (m₁' + 1) = i.1 - (a₁ + 1) - (m₁' - a₁); omega)
          have hveq : (v.toFun ⟨j.1 - (m₁' + 1), Nat.lt_of_lt_of_eq (by omega) hordm2.symm⟩).1 =
              (v.toFun ⟨wi.1 - (m₁' - a₁),
                Nat.lt_of_lt_of_eq (by change i.1 - (a₁ + 1) - (m₁' - a₁) < m₂ + 1; omega) hordm2.symm⟩).1 :=
            congrArg (fun x => (v.toFun x).1) heqIdx
          change (n₁' + 1) + (v.toFun _).1 = 1 + (n₁' + (v.toFun _).1)
          rw [hveq]; omega
    refine HEq.trans (heq_kMap11 hK adj hm_eq.symm hn_eq.symm heqHom) ?_
    refine HEq.trans (kMap11_hcomp01_10 hK adj (adjConst01 a₁) w) ?_
    have hw : HEq (kMap10 hK adj w) (K.hcomp2 (kMap10 hK adj (tail11 u)) (kMap11 hK adj v)) :=
      kMap10_hcomp10_11 hK adj (tail11 u) v
    refine HEq.trans (heq_kHcomp2 rfl rfl
      (kMap1_comp hK adj .one .one .zero (m₁' - a₁) m₂)
      (kMap1_comp hK adj .one .one .zero n₁' n₂) (kMap01_const01 hK adj a₁) hw) ?_
    refine HEq.trans (hK.hcomp2_assoc (kConst01 hK adj a₁) (kMap10 hK adj (tail11 u)) (kMap11 hK adj v)).symm ?_
    have hu : HEq (K.hcomp2 (kConst01 hK adj a₁) (kMap10 hK adj (tail11 u))) (kMap11 hK adj u) := by
      dsimp only [kMap11]; exact (kCast2_heq _ _ _).symm
    have husrc : K.comp1 (kMap1 adj .zero .one a₁) (kMap1 adj .one .zero (m₁' - a₁)) =
        kMap1 adj .one .one (m₁' + 1) :=
      (kMap1_comp hK adj .one .zero .one a₁ (m₁' - a₁)).symm.trans
        (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; omega))
    have hutgt : K.comp1 (kMap1 adj .zero .one 0) (kMap1 adj .one .zero n₁') =
        kMap1 adj .one .one (n₁' + 1) :=
      (kMap1_comp hK adj .one .zero .one 0 n₁').symm.trans
        (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; rw [Nat.zero_add]))
    exact heq_kHcomp2 husrc hutgt rfl rfl hu HEq.rfl

private def kMap2 {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    {x y : AdjObj} → {m n : Nat} → AdjHom2 x y m n → K.Hom2 (kMap1 adj x y m) (kMap1 adj x y n)
  | .zero, .zero, _, _, α => kMap00 hK adj α
  | .zero, .one, _, _, α => kMap01 hK adj α
  | .one, .zero, _, _, α => kMap10 hK adj α
  | .one, .one, _, _, α => kMap11 hK adj α

private lemma kMap2_id {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {x y : AdjObj} (n : Nat) :
    kMap2 hK adj (adjLData.id2 (A := x) (B := y) n) = K.id2 (kMap1 adj x y n) := by
  cases x <;> cases y
  · exact eq_of_heq (kMap00_id hK adj n)
  · exact eq_of_heq (kMap01_id hK adj n)
  · exact eq_of_heq (kMap10_id hK adj n)
  · exact eq_of_heq (kMap11_id hK adj n)

private lemma kMap2_vcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {x y : AdjObj} {m p n : Nat} (α : AdjHom2 x y p n) (β : AdjHom2 x y m p) :
    kMap2 hK adj (adjLData.vcomp2 α β) = K.vcomp2 (kMap2 hK adj α) (kMap2 hK adj β) := by
  cases x <;> cases y
  · exact eq_of_heq (kMap00_vcomp hK adj α β)
  · exact eq_of_heq (kMap01_vcomp hK adj α β)
  · exact eq_of_heq (kMap10_vcomp hK adj α β)
  · exact eq_of_heq (kMap11_vcomp hK adj α β)

private lemma kMap2_hcomp {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K)
    {x y z : AdjObj} {m₁ n₁ m₂ n₂ : Nat} (α : AdjHom2 y z m₁ n₁) (β : AdjHom2 x y m₂ n₂) :
    HEq (kMap2 hK adj (adjLData.hcomp2 α β)) (K.hcomp2 (kMap2 hK adj α) (kMap2 hK adj β)) := by
  cases x <;> cases y <;> cases z
  · exact kMap00_hcomp hK adj α β
  · exact kMap01_hcomp00 hK adj α β
  · exact kMap00_hcomp10_01 hK adj α β
  · exact kMap01_hcomp11_01 hK adj α β
  · exact kMap10_hcomp00 hK adj α β
  · exact kMap11_hcomp01_10 hK adj α β
  · exact kMap10_hcomp10_11 hK adj α β
  · exact kMap11_hcomp11_11 hK adj α β

private lemma kMap2_adjEta {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kMap2 hK adj adjEta) adj.eta := by
  have heqEta : adjEta = adjConst00 0 := by
    apply adj2_ext; intro i; exact Fin.elim0 i
  change HEq (kMap00 hK adj adjEta) adj.eta
  rw [heqEta]
  refine HEq.trans (kMap00_const00 hK adj 0) ?_
  dsimp only [kConst00, kEta]
  exact kCast2_heq _ _ _

private lemma kMap2_adjEps {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    HEq (kMap2 hK adj adjEps) adj.eps := by
  change HEq (kMap11 hK adj adjEps) adj.eps
  dsimp only [kMap11, kConst11_zero]
  have hid : HEq (kCast2 (congrArg (K.comp1 adj.F) (kMap1_10_eq hK adj 0)) rfl
      (K.hcomp2 (K.id2 adj.F) (kConst10 hK adj 0))) (K.id2 (K.comp1 adj.F adj.G)) := by
    refine HEq.trans (kCast2_heq _ _ _) ?_
    refine HEq.trans (heq_kHcomp2 rfl rfl rfl rfl HEq.rfl (kConst10_zero hK adj)) ?_
    exact heq_of_eq (hK.hcomp2_id2 adj.F adj.G)
  refine HEq.trans (heq_kVcomp2 (congrArg (K.comp1 adj.F) (hK.comp1_id_left adj.G)) rfl rfl HEq.rfl hid) ?_
  exact heq_of_eq (hK.vcomp2_id_right adj.eps)

private def adj2Functor {K : Strict3CatData} (hK : IsStrict3Cat K) (adj : AdjunctionIn K) :
    Strict2Functor adjLData K where
  mapObj := kMapObj adj
  map1 := @kMap1 K adj
  map1_id x := by cases x <;> rfl
  map1_comp {x y z} f g := kMap1_comp hK adj x y z f g
  map2 := @kMap2 K hK adj
  map2_id {_ _} f := kMap2_id hK adj f
  map2_vcomp {_ _ _ _ _} α β := kMap2_vcomp hK adj α β
  map2_hcomp {_ _ _ _ _ _ _} α β := kMap2_hcomp hK adj α β

private lemma adj2Functor_unique {K : Strict3CatData} (hK : IsStrict3Cat K)
    (adj : AdjunctionIn K) (Phi' : Strict2Functor adjLData K)
    (ho0 : Phi'.mapObj .zero = adj.A) (ho1 : Phi'.mapObj .one = adj.B)
    (hF : HEq (Phi'.map1 adjF) adj.F) (hG : HEq (Phi'.map1 adjG) adj.G)
    (hEta : HEq (Phi'.map2 adjEta) adj.eta) (hEps : HEq (Phi'.map2 adjEps) adj.eps) :
    Phi' = adj2Functor hK adj := by
  have hObj : Phi'.mapObj = kMapObj adj := by
    funext x; cases x <;> [exact ho0; exact ho1]
  have ho : ∀ (x : AdjObj), Phi'.mapObj x = kMapObj adj x
    | .zero => ho0
    | .one => ho1
  have hadjF : @Eq Nat adjF 0 := rfl
  have hadjG : @Eq Nat adjG 0 := rfl
  have heq_kId1 : ∀ {A₁ A₂ : K.Obj} (hA : A₁ = A₂), HEq (K.id1 A₁) (K.id1 A₂) := by
    intro A₁ A₂ hA; cases hA; exact HEq.rfl
  have heq_kComp1 : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : K.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
      {f₁ : K.Hom1 B₁ C₁} {f₂ : K.Hom1 B₂ C₂} {g₁ : K.Hom1 A₁ B₁} {g₂ : K.Hom1 A₂ B₂},
      HEq f₁ f₂ → HEq g₁ g₂ → HEq (K.comp1 f₁ g₁) (K.comp1 f₂ g₂) := by
    intro _ _ _ _ _ _ hA hB hC _ _ _ _ hf hg
    cases hA; cases hB; cases hC; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl
  have heq_kId2_dep : ∀ {A₁ A₂ B₁ B₂ : K.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
      {f₁ : K.Hom1 A₁ B₁} {f₂ : K.Hom1 A₂ B₂}, HEq f₁ f₂ → HEq (K.id2 f₁) (K.id2 f₂) := by
    intro _ _ _ _ hA hB _ _ hf; cases hA; cases hB; cases eq_of_heq hf; exact HEq.rfl
  have heq_kVcomp2_dep : ∀ {A₁ A₂ B₁ B₂ : K.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
      {f₁ g₁ h₁ : K.Hom1 A₁ B₁} {f₂ g₂ h₂ : K.Hom1 A₂ B₂}
      (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂)
      {α₁ : K.Hom2 g₁ h₁} {α₂ : K.Hom2 g₂ h₂} {β₁ : K.Hom2 f₁ g₁} {β₂ : K.Hom2 f₂ g₂},
      HEq α₁ α₂ → HEq β₁ β₂ → HEq (K.vcomp2 α₁ β₁) (K.vcomp2 α₂ β₂) := by
    intro _ _ _ _ hA hB _ _ _ _ _ _ hf hg hh _ _ _ _ hα hβ
    cases hA; cases hB; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hh
    cases eq_of_heq hα; cases eq_of_heq hβ; exact HEq.rfl
  have heq_kHcomp2_dep : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : K.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
      {f₁ f₂ : K.Hom1 B₁ C₁} {f₁' f₂' : K.Hom1 B₂ C₂} {g₁ g₂ : K.Hom1 A₁ B₁} {g₁' g₂' : K.Hom1 A₂ B₂}
      (hf₁ : HEq f₁ f₁') (hf₂ : HEq f₂ f₂') (hg₁ : HEq g₁ g₁') (hg₂ : HEq g₂ g₂')
      {α₁ : K.Hom2 f₁ f₂} {α₂ : K.Hom2 f₁' f₂'} {β₁ : K.Hom2 g₁ g₂} {β₂ : K.Hom2 g₁' g₂'},
      HEq α₁ α₂ → HEq β₁ β₂ → HEq (K.hcomp2 α₁ β₁) (K.hcomp2 α₂ β₂) := by
    intro _ _ _ _ _ _ hA hB hC _ _ _ _ _ _ _ _ hf₁ hf₂ hg₁ hg₂ _ _ _ _ hα hβ
    cases hA; cases hB; cases hC
    cases eq_of_heq hf₁; cases eq_of_heq hf₂; cases eq_of_heq hg₁; cases eq_of_heq hg₂
    cases eq_of_heq hα; cases eq_of_heq hβ; exact HEq.rfl
  have heq_map1_00 : ∀ (n : Nat), HEq (Phi'.map1 (A := .zero) (B := .zero) n) (gfPow adj n) := by
    intro n
    induction n with
    | zero =>
      exact HEq.trans (heq_of_eq (Phi'.map1_id .zero)) (heq_kId1 ho0)
    | succ n' ih =>
      have h1 : Phi'.map1 (A := .zero) (B := .zero) (1 : Nat) =
          K.comp1 (Phi'.map1 adjG) (Phi'.map1 adjF) :=
        Phi'.map1_comp adjG adjF
      have hgf1 : HEq (Phi'.map1 (A := .zero) (B := .zero) (1 : Nat)) (K.comp1 adj.G adj.F) :=
        HEq.trans (heq_of_eq h1) (heq_kComp1 ho0 ho1 ho0 hG hF)
      have h2 := @Strict2Functor.map1_comp adjLData K Phi' .zero .zero .zero (1 : Nat) n'
      have hstep : (n' + 1 : Nat) = adjLData.comp1 (A := .zero) (B := .zero) (C := .zero) (1 : Nat) n' := by
        dsimp [adjLData, adjComp1]; omega
      have hL : HEq (Phi'.map1 (A := .zero) (B := .zero) (n' + 1))
          (K.comp1 (Phi'.map1 (A := .zero) (B := .zero) (1 : Nat))
            (Phi'.map1 (A := .zero) (B := .zero) n')) :=
        HEq.trans (heq_of_eq (congrArg (Phi'.map1 (A := .zero) (B := .zero)) hstep)) (heq_of_eq h2)
      have hR : HEq (K.comp1 (Phi'.map1 (A := .zero) (B := .zero) (1 : Nat))
            (Phi'.map1 (A := .zero) (B := .zero) n'))
          (K.comp1 (K.comp1 adj.G adj.F) (gfPow adj n')) :=
        heq_kComp1 ho0 ho0 ho0 hgf1 ih
      have hgf : K.comp1 (K.comp1 adj.G adj.F) (gfPow adj n') = gfPow adj (n' + 1) :=
        ((gfPow_succ_eq hK adj n').trans
          (congrArg (fun u => K.comp1 u (gfPow adj n')) (hK.comp1_id_right (K.comp1 adj.G adj.F)))).symm
      exact HEq.trans hL (HEq.trans hR (heq_of_eq hgf))
  have h1 : ∀ (x y : AdjObj) (f : adjLData.Hom1 x y), HEq (Phi'.map1 f) (kMap1 adj x y f) := by
    intro x y f
    cases x <;> cases y
    · exact heq_map1_00 f
    · have hc : f = adjLData.comp1 adjF (f : Nat) := by
        dsimp [adjLData, adjComp1, adjF]; omega
      have hm := @Strict2Functor.map1_comp adjLData K Phi' .zero .zero .one adjF (f : Nat)
      have hL : HEq (Phi'.map1 f) (K.comp1 (Phi'.map1 adjF) (Phi'.map1 (A := .zero) (B := .zero) f)) :=
        HEq.trans (heq_of_eq (congrArg (Phi'.map1 (A := .zero) (B := .one)) hc)) (heq_of_eq hm)
      exact HEq.trans hL (HEq.trans (heq_kComp1 ho0 ho0 ho1 hF (heq_map1_00 f)) (heq_of_eq (kMap1_01_eq hK adj f).symm))
    · have hc : f = adjLData.comp1 (f : Nat) adjG := by
        dsimp [adjLData, adjComp1, adjG]; omega
      have hm := @Strict2Functor.map1_comp adjLData K Phi' .one .zero .zero (f : Nat) adjG
      have hL : HEq (Phi'.map1 f) (K.comp1 (Phi'.map1 (A := .zero) (B := .zero) f) (Phi'.map1 adjG)) :=
        HEq.trans (heq_of_eq (congrArg (Phi'.map1 (A := .one) (B := .zero)) hc)) (heq_of_eq hm)
      exact HEq.trans hL (HEq.trans (heq_kComp1 ho1 ho0 ho0 (heq_map1_00 f) hG) (heq_of_eq (kMap1_10_eq hK adj f).symm))
    · cases f with
      | zero =>
        exact HEq.trans (heq_of_eq (Phi'.map1_id .one)) (heq_kId1 ho1)
      | succ n' =>
        have hc : (n' + 1 : Nat) = adjLData.comp1 (A := .one) (B := .zero) (C := .one) adjF n' := by
          dsimp [adjLData, adjComp1]; rw [hadjF]; omega
        have hm := @Strict2Functor.map1_comp adjLData K Phi' .one .zero .one adjF (n' : Nat)
        have hL : HEq (Phi'.map1 (A := .one) (B := .one) (n' + 1))
            (K.comp1 (Phi'.map1 adjF) (Phi'.map1 (A := .one) (B := .zero) n')) :=
          HEq.trans (heq_of_eq (congrArg (Phi'.map1 (A := .one) (B := .one)) hc)) (heq_of_eq hm)
        have h10 : HEq (Phi'.map1 (A := .one) (B := .zero) n') (kMap1 adj .one .zero n') := by
          have hc10 : (n' : Nat) = adjLData.comp1 (A := .one) (B := .zero) (C := .zero) (n' : Nat) adjG := by
            dsimp [adjLData, adjComp1]; rw [hadjG]; omega
          have hm10 := @Strict2Functor.map1_comp adjLData K Phi' .one .zero .zero (n' : Nat) adjG
          have hL10 : HEq (Phi'.map1 (A := .one) (B := .zero) n')
              (K.comp1 (Phi'.map1 (A := .zero) (B := .zero) n') (Phi'.map1 adjG)) :=
            HEq.trans (heq_of_eq (congrArg (Phi'.map1 (A := .one) (B := .zero)) hc10)) (heq_of_eq hm10)
          exact HEq.trans hL10 (HEq.trans (heq_kComp1 ho1 ho0 ho0 (heq_map1_00 n') hG)
            (heq_of_eq (kMap1_10_eq hK adj n').symm))
        have hp : K.comp1 adj.F (kMap1 adj .one .zero n') = kMap1 adj .one .one (n' + 1) := by
          have := (kMap1_comp hK adj .one .zero .one 0 n').symm
          have h0 : kMap1 adj .zero .one 0 = adj.F := (kMap1_01_eq hK adj 0).trans (hK.comp1_id_right adj.F)
          dsimp [adjComp1] at this; rw [Nat.zero_add] at this
          rw [← this, h0]
        exact HEq.trans hL (HEq.trans (heq_kComp1 ho1 ho0 ho1 hF h10) (heq_of_eq hp))
  have heq_Phi_id : ∀ {x y : AdjObj} (f : adjLData.Hom1 x y),
      HEq (Phi'.map2 (adjLData.id2 f)) (K.id2 (kMap1 adj x y f)) := by
    intro x y f
    exact HEq.trans (heq_of_eq (Phi'.map2_id f)) (heq_kId2_dep (ho x) (ho y) (h1 x y f))
  have heq_Phi_vcomp_eq : ∀ {x y : AdjObj} {f g h : adjLData.Hom1 x y}
      {f' g' h' : K.Hom1 (kMapObj adj x) (kMapObj adj y)}
      (hf : kMap1 adj x y f = f') (hg : kMap1 adj x y g = g') (hh : kMap1 adj x y h = h')
      (α : adjLData.Hom2 g h) (β : adjLData.Hom2 f g)
      {α' : K.Hom2 g' h'} {β' : K.Hom2 f' g'},
      HEq (Phi'.map2 α) α' → HEq (Phi'.map2 β) β' →
      HEq (Phi'.map2 (adjLData.vcomp2 α β)) (K.vcomp2 α' β') := by
    intro x y f g h f' g' h' hf hg hh α β α' β' hα hβ
    exact HEq.trans (heq_of_eq (Phi'.map2_vcomp α β))
      (heq_kVcomp2_dep (ho x) (ho y) (HEq.trans (h1 x y f) (heq_of_eq hf))
        (HEq.trans (h1 x y g) (heq_of_eq hg)) (HEq.trans (h1 x y h) (heq_of_eq hh)) hα hβ)
  have heq_Phi_vcomp : ∀ {x y : AdjObj} {f g h : adjLData.Hom1 x y}
      (α : adjLData.Hom2 g h) (β : adjLData.Hom2 f g)
      {α' : K.Hom2 (kMap1 adj x y g) (kMap1 adj x y h)}
      {β' : K.Hom2 (kMap1 adj x y f) (kMap1 adj x y g)},
      HEq (Phi'.map2 α) α' → HEq (Phi'.map2 β) β' →
      HEq (Phi'.map2 (adjLData.vcomp2 α β)) (K.vcomp2 α' β') := by
    intro x y f g h α β α' β' hα hβ
    exact heq_Phi_vcomp_eq rfl rfl rfl α β hα hβ
  have heq_Phi_hcomp_eq : ∀ {x y z : AdjObj} {f₁ f₂ : adjLData.Hom1 y z} {g₁ g₂ : adjLData.Hom1 x y}
      {f₁' f₂' : K.Hom1 (kMapObj adj y) (kMapObj adj z)}
      {g₁' g₂' : K.Hom1 (kMapObj adj x) (kMapObj adj y)}
      (hf₁ : kMap1 adj y z f₁ = f₁') (hf₂ : kMap1 adj y z f₂ = f₂')
      (hg₁ : kMap1 adj x y g₁ = g₁') (hg₂ : kMap1 adj x y g₂ = g₂')
      (α : adjLData.Hom2 f₁ f₂) (β : adjLData.Hom2 g₁ g₂)
      {α' : K.Hom2 f₁' f₂'} {β' : K.Hom2 g₁' g₂'},
      HEq (Phi'.map2 α) α' → HEq (Phi'.map2 β) β' →
      HEq (Phi'.map2 (adjLData.hcomp2 α β)) (K.hcomp2 α' β') := by
    intro x y z f₁ f₂ g₁ g₂ f₁' f₂' g₁' g₂' hf₁ hf₂ hg₁ hg₂ α β α' β' hα hβ
    exact HEq.trans (Phi'.map2_hcomp α β)
      (heq_kHcomp2_dep (ho x) (ho y) (ho z)
        (HEq.trans (h1 y z f₁) (heq_of_eq hf₁)) (HEq.trans (h1 y z f₂) (heq_of_eq hf₂))
        (HEq.trans (h1 x y g₁) (heq_of_eq hg₁)) (HEq.trans (h1 x y g₂) (heq_of_eq hg₂)) hα hβ)
  have heq_Phi_hcomp : ∀ {x y z : AdjObj} {f₁ f₂ : adjLData.Hom1 y z} {g₁ g₂ : adjLData.Hom1 x y}
      (α : adjLData.Hom2 f₁ f₂) (β : adjLData.Hom2 g₁ g₂)
      {α' : K.Hom2 (kMap1 adj y z f₁) (kMap1 adj y z f₂)}
      {β' : K.Hom2 (kMap1 adj x y g₁) (kMap1 adj x y g₂)},
      HEq (Phi'.map2 α) α' → HEq (Phi'.map2 β) β' →
      HEq (Phi'.map2 (adjLData.hcomp2 α β)) (K.hcomp2 α' β') := by
    intro x y z f₁ f₂ g₁ g₂ α β α' β' hα hβ
    exact heq_Phi_hcomp_eq rfl rfl rfl rfl α β hα hβ
  have heq_Phi_cast : ∀ {x y : AdjObj} {m₁ m₂ n₁ n₂ : Nat}
      (hm : m₁ = m₂) (hn : n₁ = n₂) (α : AdjHom2 x y m₁ n₁),
      HEq (Phi'.map2 (adjCast2 hm hn α)) (Phi'.map2 α) := by
    intro x y m₁ m₂ n₁ n₂ hm hn α
    cases hm; cases hn; exact HEq.rfl
  have hF0 : kMap1 adj .zero .one 0 = adj.F := (kMap1_01_eq hK adj 0).trans (hK.comp1_id_right adj.F)
  have hG0 : kMap1 adj .one .zero 0 = adj.G := (kMap1_10_eq hK adj 0).trans (hK.comp1_id_left adj.G)
  have hEpsSrc : kMap1 adj .one .one 1 = K.comp1 adj.F adj.G :=
    congrArg (K.comp1 adj.F) (hK.comp1_id_left adj.G)
  have hPhi_epsF : HEq (Phi'.map2 adjEpsF) (kEpsF hK adj) := by
    have heq1 : (adjCast2 (by (dsimp [adjLData, adjComp1]; rw [hadjF, hadjG]) <;> omega)
        (by (dsimp [adjLData, adjComp1]; rw [hadjF]) <;> omega)
        (adjLData.hcomp2 adjEps (adjLData.id2 adjF)) : AdjHom2 .zero .one 1 0) = adjEpsF := by
      apply adj2_cast_ext; intro i j hij
      have h0 : (adjEpsF.toFun i).1 < 1 := (adjEpsF.toFun i).isLt
      have h1 : ((adjLData.hcomp2 adjEps (adjLData.id2 adjF)).toFun j).1 < 1 :=
        ((adjLData.hcomp2 adjEps (adjLData.id2 adjF)).toFun j).isLt
      change (adjEpsF.toFun i).1 < 1 at h0
      change ((adjLData.hcomp2 adjEps (adjLData.id2 adjF)).toFun j).1 < 1 at h1
      change ((adjLData.hcomp2 adjEps (adjLData.id2 adjF)).toFun j).1 = (adjEpsF.toFun i).1
      omega
    have heq_r : HEq (Phi'.map2 (adjLData.hcomp2 adjEps (adjLData.id2 adjF)))
        (K.hcomp2 adj.eps (K.id2 adj.F)) :=
      heq_Phi_hcomp_eq hEpsSrc rfl hF0 hF0 adjEps (adjLData.id2 adjF) hEps
        (HEq.trans (heq_Phi_id adjF) (heq_kId2 hF0))
    exact HEq.trans (HEq.trans (heq_of_eq (congrArg Phi'.map2 heq1.symm)) (heq_Phi_cast _ _ _))
      (HEq.trans heq_r (kEpsF_core_heq hK adj).symm)
  have hPhi_gEps : HEq (Phi'.map2 adjGEps) (kGEps hK adj) := by
    have heq1 : (adjCast2 (by (dsimp [adjLData, adjComp1]; rw [hadjG]) <;> omega)
        (by (dsimp [adjLData, adjComp1]; rw [hadjG]) <;> omega)
        (adjLData.hcomp2 (adjLData.id2 adjG) adjEps) : AdjHom2 .one .zero 1 0) = adjGEps := by
      apply adj2_cast_ext; intro i j hij
      have h0 : (adjGEps.toFun i).1 < 1 := (adjGEps.toFun i).isLt
      have h1 : ((adjLData.hcomp2 (adjLData.id2 adjG) adjEps).toFun j).1 < 1 :=
        ((adjLData.hcomp2 (adjLData.id2 adjG) adjEps).toFun j).isLt
      change (adjGEps.toFun i).1 < 1 at h0
      change ((adjLData.hcomp2 (adjLData.id2 adjG) adjEps).toFun j).1 < 1 at h1
      change ((adjLData.hcomp2 (adjLData.id2 adjG) adjEps).toFun j).1 = (adjGEps.toFun i).1
      omega
    have heq_r : HEq (Phi'.map2 (adjLData.hcomp2 (adjLData.id2 adjG) adjEps))
        (K.hcomp2 (K.id2 adj.G) adj.eps) :=
      heq_Phi_hcomp_eq hG0 hG0 hEpsSrc rfl (adjLData.id2 adjG) adjEps
        (HEq.trans (heq_Phi_id adjG) (heq_kId2 hG0)) hEps
    exact HEq.trans (HEq.trans (heq_of_eq (congrArg Phi'.map2 heq1.symm)) (heq_Phi_cast _ _ _))
      (HEq.trans heq_r (kGEps_core_heq hK adj).symm)
  have hPhi_mu : HEq (Phi'.map2 adjMu) (kMu hK adj) := by
    let innerAdj : AdjHom2 .zero .one 1 0 := adjLData.hcomp2 adjEps (adjLData.id2 adjF)
    have heq1 : (adjCast2 (by (dsimp [adjLData, adjComp1]; rw [hadjG]) <;> omega)
        (by (dsimp [adjLData, adjComp1]; rw [hadjG]) <;> omega)
        (adjLData.hcomp2 (adjLData.id2 adjG) innerAdj) : AdjHom2 .zero .zero 2 1) = adjMu := by
      apply adj2_cast_ext; intro i j hij
      have h0 : (adjMu.toFun i).1 < 1 := (adjMu.toFun i).isLt
      have h1 : ((adjLData.hcomp2 (adjLData.id2 adjG) innerAdj).toFun j).1 < 1 :=
        ((adjLData.hcomp2 (adjLData.id2 adjG) innerAdj).toFun j).isLt
      change (adjMu.toFun i).1 < 1 at h0
      change ((adjLData.hcomp2 (adjLData.id2 adjG) innerAdj).toFun j).1 < 1 at h1
      change ((adjLData.hcomp2 (adjLData.id2 adjG) innerAdj).toFun j).1 = (adjMu.toFun i).1
      omega
    have hinner : HEq (Phi'.map2 innerAdj) (kEpsF hK adj) := by
      refine HEq.trans (heq_Phi_hcomp_eq hEpsSrc rfl hF0 hF0 adjEps (adjLData.id2 adjF) hEps
        (HEq.trans (heq_Phi_id adjF) (heq_kId2 hF0)))
        (kEpsF_core_heq hK adj).symm
    have heq_r : HEq (Phi'.map2 (adjLData.hcomp2 (adjLData.id2 adjG) innerAdj))
        (K.hcomp2 (K.id2 adj.G) (kEpsF hK adj)) :=
      heq_Phi_hcomp_eq hG0 hG0 rfl rfl (adjLData.id2 adjG) innerAdj
        (HEq.trans (heq_Phi_id adjG) (heq_kId2 hG0)) hinner
    exact HEq.trans (HEq.trans (heq_of_eq (congrArg Phi'.map2 heq1.symm)) (heq_Phi_cast _ _ _))
      (HEq.trans heq_r (kMu_heq_gEpsF hK adj).symm)
  have hPhi_const00 : ∀ (c : Nat), HEq (Phi'.map2 (adjConst00 c)) (kConst00 hK adj c) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih_rec =>
    cases c with
    | zero =>
      have heq : adjConst00 0 = adjEta := by apply adj2_ext; intro i; exact Fin.elim0 i
      rw [heq]; dsimp only [kConst00, kEta]
      exact HEq.trans hEta (kCast2_heq _ _ _).symm
    | succ c' =>
      cases c' with
      | zero =>
        have heq : adjConst00 1 = adjLData.id2 (A := .zero) (B := .zero) (1 : Nat) := by
          apply adj2_ext; intro i; fin_cases i; rfl
        rw [heq]; exact heq_Phi_id (1 : Nat)
      | succ c =>
        have ih := ih_rec (c + 1) (Nat.lt_succ_self (c + 1))
        let bot : AdjHom2 .zero .zero (c + 2) 2 :=
          adjCast2 (by (dsimp [adjLData, adjComp1]) <;> omega)
            (by (dsimp [adjLData, adjComp1]) <;> omega)
            (adjLData.hcomp2 (adjLData.id2 (A := .zero) (B := .zero) (1 : Nat)) (adjConst00 (c + 1)))
        have heq : adjConst00 (c + 2) = adjLData.vcomp2 adjMu bot := by
          apply adj2_ext; intro i; rfl
        rw [heq]
        have hbot : HEq (Phi'.map2 bot)
            (kCast2 (gfPow_succ_eq hK adj (c + 1)).symm (gfPow_succ_eq hK adj 1).symm
              (K.hcomp2 (K.id2 (gfPow adj 1)) (kConst00 hK adj (c + 1)))) :=
          HEq.trans (heq_Phi_cast _ _ _)
            (HEq.trans (heq_Phi_hcomp (adjLData.id2 (1 : Nat)) (adjConst00 (c + 1))
              (heq_Phi_id (1 : Nat)) ih) (kCast2_heq _ _ _).symm)
        exact heq_Phi_vcomp adjMu bot hPhi_mu hbot
  have hPhi_const01 : ∀ (c : Nat), HEq (Phi'.map2 (adjConst01 c)) (kConst01 hK adj c) := by
    intro c
    let bot : AdjHom2 .zero .one c 1 :=
      adjCast2 (by (dsimp [adjLData, adjComp1]; rw [hadjF]) <;> omega)
        (by (dsimp [adjLData, adjComp1]; rw [hadjF]) <;> omega)
        (adjLData.hcomp2 (adjLData.id2 adjF) (adjConst00 c))
    have heq : adjConst01 c = adjLData.vcomp2 adjEpsF bot := by
      apply adj2_ext; intro i
      have h1 := ((adjLData.vcomp2 adjEpsF bot).toFun i).isLt
      change ((adjLData.vcomp2 adjEpsF bot).toFun i).1 < 1 at h1
      have h0 : ((adjConst01 c).toFun i).1 < 1 := ((adjConst01 c).toFun i).isLt
      change ((adjConst01 c).toFun i).1 < 1 at h0
      change ((adjConst01 c).toFun i).1 = ((adjLData.vcomp2 adjEpsF bot).toFun i).1
      omega
    rw [heq]
    have hbot : HEq (Phi'.map2 bot)
        (kCast2 (kMap1_01_eq hK adj c).symm (kMap1_01_eq hK adj 1).symm
          (K.hcomp2 (K.id2 adj.F) (kConst00 hK adj c))) :=
      HEq.trans (heq_Phi_cast _ _ _)
        (HEq.trans (heq_Phi_hcomp_eq hF0 hF0 rfl rfl (adjLData.id2 adjF) (adjConst00 c)
          (HEq.trans (heq_Phi_id adjF) (heq_kId2 hF0))
          (hPhi_const00 c)) (kCast2_heq _ _ _).symm)
    exact heq_Phi_vcomp adjEpsF bot hPhi_epsF hbot
  have hPhi_const10 : ∀ (d : Nat), HEq (Phi'.map2 (adjConst10 d)) (kConst10 hK adj d) := by
    intro d
    let bot : AdjHom2 .one .zero d 1 :=
      adjCast2 (by (dsimp [adjLData, adjComp1]; rw [hadjG]) <;> omega)
        (by (dsimp [adjLData, adjComp1]; rw [hadjG]) <;> omega)
        (adjLData.hcomp2 (adjConst00 d) (adjLData.id2 adjG))
    have heq : adjConst10 d = adjLData.vcomp2 adjGEps bot := by
      apply adj2_ext; intro i
      have h1 := ((adjLData.vcomp2 adjGEps bot).toFun i).isLt
      change ((adjLData.vcomp2 adjGEps bot).toFun i).1 < 1 at h1
      have h0 : ((adjConst10 d).toFun i).1 < 1 := ((adjConst10 d).toFun i).isLt
      change ((adjConst10 d).toFun i).1 < 1 at h0
      change ((adjConst10 d).toFun i).1 = ((adjLData.vcomp2 adjGEps bot).toFun i).1
      omega
    rw [heq]
    have hbot : HEq (Phi'.map2 bot)
        (kCast2 (kMap1_10_eq hK adj d).symm (kMap1_10_eq hK adj 1).symm
          (K.hcomp2 (kConst00 hK adj d) (K.id2 adj.G))) :=
      HEq.trans (heq_Phi_cast _ _ _)
        (HEq.trans (heq_Phi_hcomp_eq rfl rfl hG0 hG0 (adjConst00 d) (adjLData.id2 adjG)
          (hPhi_const00 d)
          (HEq.trans (heq_Phi_id adjG) (heq_kId2 hG0)))
          (kCast2_heq _ _ _).symm)
    exact heq_Phi_vcomp adjGEps bot hPhi_gEps hbot
  have hPhi_00 : ∀ {m n : Nat} (α : AdjHom2 .zero .zero m n),
      HEq (Phi'.map2 α) (kMap00 hK adj α) := by
    intro m n
    induction n generalizing m with
    | zero =>
      intro α
      have hm : m = 0 := emptyHom00 α
      subst hm
      have hid : α = adjLData.id2 (A := .zero) (B := .zero) (0 : Nat) := by
        apply adj2_ext; intro i; exact Fin.elim0 i
      rw [hid]
      exact HEq.trans (heq_Phi_id (0 : Nat)) (kMap00_id hK adj 0).symm
    | succ n' ih =>
      intro α
      have hn : 1 + n' = n' + 1 := Nat.add_comm 1 n'
      let α0 : AdjHom2 .zero .zero m (1 + n') := adjCast2 rfl hn.symm α
      let c := countLt α0.toFun 1
      have hle : c ≤ m := countLt_le α0.toFun 1
      have hsp := split00_hcomp (n₁ := 1) (n₂ := n') α0
      rw [split00L_one α0] at hsp
      have hcnt : countLt α.toFun 1 = c := by
        dsimp only [c]
        by_cases h1 : countLt α.toFun 1 < countLt α0.toFun 1
        · have hle1 : countLt α.toFun 1 < m := Nat.lt_of_lt_of_le h1 (countLt_le α0.toFun 1)
          have ha : 1 ≤ (α.toFun ⟨countLt α.toFun 1, hle1⟩).1 := by
            have := (countLt_lt_iff α.toFun α.mono 1 ⟨countLt α.toFun 1, hle1⟩).mp
            by_contra hn; exact absurd (this (Nat.lt_of_not_le hn)) (Nat.lt_irrefl _)
          have hb : (α0.toFun ⟨countLt α.toFun 1, hle1⟩).1 < 1 :=
            (countLt_lt_iff α0.toFun α0.mono 1 ⟨countLt α.toFun 1, hle1⟩).mpr h1
          have hval : (α0.toFun ⟨countLt α.toFun 1, hle1⟩).1 = (α.toFun ⟨countLt α.toFun 1, hle1⟩).1 :=
            adjCast2_toFun rfl hn.symm α _ _ rfl
          omega
        · by_cases h2 : countLt α0.toFun 1 < countLt α.toFun 1
          · have hle2 : countLt α0.toFun 1 < m := Nat.lt_of_lt_of_le h2 (countLt_le α.toFun 1)
            have ha : 1 ≤ (α0.toFun ⟨countLt α0.toFun 1, hle2⟩).1 := by
              have := (countLt_lt_iff α0.toFun α0.mono 1 ⟨countLt α0.toFun 1, hle2⟩).mp
              by_contra hn; exact absurd (this (Nat.lt_of_not_le hn)) (Nat.lt_irrefl _)
            have hb : (α.toFun ⟨countLt α0.toFun 1, hle2⟩).1 < 1 :=
              (countLt_lt_iff α.toFun α.mono 1 ⟨countLt α0.toFun 1, hle2⟩).mpr h2
            have hval : (α0.toFun ⟨countLt α0.toFun 1, hle2⟩).1 = (α.toFun ⟨countLt α0.toFun 1, hle2⟩).1 :=
              adjCast2_toFun rfl hn.symm α _ _ rfl
            omega
          · omega
      have hleα : countLt α.toFun 1 ≤ m := countLt_le α.toFun 1
      have htail : HEq (tail00 α) (split00R (n₁ := 1) (n₂ := n') α0) := by
        have hteq : adjCast2 (congrArg (m - ·) hcnt.symm) rfl (split00R (n₁ := 1) (n₂ := n') α0) = tail00 α := by
          apply adj2_cast_ext; intro i j hij
          change (α0.toFun _).1 - 1 = (α.toFun _).1 - 1
          have hval := adjCast2_toFun rfl hn.symm α
            ⟨countLt α0.toFun 1 + j.1, by
              have hj : j.1 < m - countLt α0.toFun 1 := j.isLt
              change countLt α0.toFun 1 + j.1 < m
              omega⟩
            ⟨countLt α.toFun 1 + i.1, by
              have hi : i.1 < m - countLt α.toFun 1 := i.isLt
              change countLt α.toFun 1 + i.1 < m
              omega⟩
            (by change countLt α0.toFun 1 + j.1 = countLt α.toFun 1 + i.1; omega)
          exact congrArg (· - 1) hval
        exact HEq.trans (heq_of_eq hteq.symm)
          (adjCast2_heq (congrArg (m - ·) hcnt.symm) rfl (split00R (n₁ := 1) (n₂ := n') α0))
      have hL : HEq (Phi'.map2 α)
          (K.hcomp2 (kConst00 hK adj c) (kMap00 hK adj (split00R (n₁ := 1) (n₂ := n') α0))) := by
        have hα0 : (adjCast2 rfl hn α0 : AdjHom2 .zero .zero m (n' + 1)) = α := by
          apply adj2_cast_ext; intro i j hij; exact adjCast2_toFun rfl hn.symm α j i hij.symm
        have hαeq := hα0.symm.trans (congrArg (adjCast2 rfl hn) hsp.symm)
        refine HEq.trans (heq_of_eq (congrArg Phi'.map2 hαeq)) ?_
        refine HEq.trans (heq_Phi_cast rfl hn _) (HEq.trans (heq_Phi_cast _ rfl _) ?_)
        exact heq_Phi_hcomp (adjConst00 c) (split00R (n₁ := 1) (n₂ := n') α0)
          (hPhi_const00 c) (ih (split00R (n₁ := 1) (n₂ := n') α0))
      have hR : HEq (kMap00 hK adj α)
          (K.hcomp2 (kConst00 hK adj c) (kMap00 hK adj (split00R (n₁ := 1) (n₂ := n') α0))) := by
        dsimp only [kMap00]
        refine HEq.trans (kCast2_heq _ _ _) ?_
        exact heq_kHcomp2 (congrArg (gfPow adj) hcnt) rfl (congrArg (gfPow adj) (congrArg (m - ·) hcnt)) rfl
          (by rw [hcnt]) (heq_kMap00 hK adj (congrArg (m - ·) hcnt) rfl htail)
      exact HEq.trans hL hR.symm
  have hPhi_01 : ∀ {m n : Nat} (α : AdjHom2 .zero .one m n),
      HEq (Phi'.map2 α) (kMap01 hK adj α) := by
    intro m n α
    have hn : 0 + n = n := Nat.zero_add n
    let α0 : AdjHom2 .zero .one m (0 + n) := adjCast2 rfl hn.symm α
    let c := countLt α0.toFun (0 + 1) - 1
    have hsp := split01_hcomp (k := 0) α0
    rw [split01L_zero α0] at hsp
    have hcle := countLt_01_le α0 (0 + 1)
    have htail : (adjCast2 rfl hn.symm (split01R (k := 0) α0) : AdjHom2 .zero .zero _ (0 + n)) = tail01 α0 := by
      apply adj2_cast_ext; intro i j hij
      dsimp only [split01R, tail01]
      exact congrArg (fun x => (α0.toFun x).1 - 1) (Fin.ext (by change countLt α0.toFun 1 + j.1 = countLt α0.toFun 1 + i.1; omega))
    have hL : HEq (Phi'.map2 α)
        (K.hcomp2 (kConst01 hK adj c) (kMap00 hK adj (split01R (k := 0) α0))) := by
      have hα0 : (adjCast2 rfl hn α0 : AdjHom2 .zero .one m n) = α := by
        apply adj2_cast_ext; intro i j hij; exact adjCast2_toFun rfl hn.symm α j i hij.symm
      have hαeq := hα0.symm.trans (congrArg (adjCast2 rfl hn) hsp.symm)
      refine HEq.trans (heq_of_eq (congrArg Phi'.map2 hαeq)) ?_
      refine HEq.trans (heq_Phi_cast rfl hn _) (HEq.trans (heq_Phi_cast _ rfl _) ?_)
      exact heq_Phi_hcomp (adjConst01 c) (split01R (k := 0) α0) (hPhi_const01 c) (hPhi_00 (split01R (k := 0) α0))
    have hR : HEq (kMap01 hK adj α)
        (K.hcomp2 (kConst01 hK adj c) (kMap00 hK adj (split01R (k := 0) α0))) := by
      refine HEq.trans (heq_kMap01 hK adj rfl hn.symm (adjCast2_heq rfl hn.symm α).symm) ?_
      dsimp only [kMap01]
      refine HEq.trans (kCast2_heq _ _ _) ?_
      exact heq_kHcomp2 rfl rfl rfl (congrArg (gfPow adj) hn) HEq.rfl
        (heq_kMap00 hK adj rfl hn (HEq.trans (heq_of_eq htail.symm) (adjCast2_heq rfl hn.symm _)))
    exact HEq.trans hL hR.symm
  have hPhi_10 : ∀ {m n : Nat} (α : AdjHom2 .one .zero m n),
      HEq (Phi'.map2 α) (kMap10 hK adj α) := by
    intro m n α
    have hn : n + 0 = n := Nat.add_zero n
    let α0 : AdjHom2 .one .zero m (n + 0) := adjCast2 rfl hn.symm α
    let p' := countLt α0.toFun n
    have hkle := countLt_10_le α0 n (Nat.le_refl n)
    have hsp := split10_hcomp (k := n) α0
    rw [split10R_zero α0] at hsp
    have hL : HEq (Phi'.map2 α)
        (K.hcomp2 (kMap00 hK adj (split10L α0 n (Nat.le_add_right n 0))) (kConst10 hK adj (m - p'))) := by
      have hα0 : (adjCast2 rfl hn α0 : AdjHom2 .one .zero m n) = α := by
        apply adj2_cast_ext; intro i j hij; exact adjCast2_toFun rfl hn.symm α j i hij.symm
      have hαeq := hα0.symm.trans (congrArg (adjCast2 rfl hn) hsp.symm)
      refine HEq.trans (heq_of_eq (congrArg Phi'.map2 hαeq)) ?_
      refine HEq.trans (heq_Phi_cast rfl hn _) (HEq.trans (heq_Phi_cast _ rfl _) ?_)
      exact heq_Phi_hcomp (split10L α0 n (Nat.le_add_right n 0)) (adjConst10 (m - p'))
        (hPhi_00 _) (hPhi_const10 (m - p'))
    have hR : HEq (kMap10 hK adj α)
        (K.hcomp2 (kMap00 hK adj (split10L α0 n (Nat.le_add_right n 0))) (kConst10 hK adj (m - p'))) := by
      refine HEq.trans (heq_kMap10 hK adj rfl hn.symm (adjCast2_heq rfl hn.symm α).symm) ?_
      dsimp only [kMap10]
      exact kCast2_heq _ _ _
    exact HEq.trans hL hR.symm
  have h2 : ∀ (x y : AdjObj) (f g : adjLData.Hom1 x y) (α : adjLData.Hom2 f g),
      HEq (Phi'.map2 α) (kMap2 hK adj α) := by
    intro x y m n α
    cases x <;> cases y
    · exact hPhi_00 α
    · exact hPhi_01 α
    · exact hPhi_10 α
    · cases n with
      | zero =>
        cases m with
        | zero =>
          have hid : α = adjLData.id2 (A := .one) (B := .one) (0 : Nat) := by
            apply adj2_ext; intro i
            have hi := (α.toFun i).isLt
            have hi0 : ((adjLData.id2 (A := .one) (B := .one) (0 : Nat)).toFun i).1 = 0 := by
              have := ((adjLData.id2 (A := .one) (B := .one) (0 : Nat)).toFun i).isLt
              change _ < 1 at this; omega
            change (α.toFun i).1 = _
            change (α.toFun i).1 < 1 at hi; omega
          rw [hid]
          exact HEq.trans (heq_Phi_id (0 : Nat)) (kMap11_id hK adj 0).symm
        | succ m' =>
          let bot : AdjHom2 .one .one (m' + 1) 1 :=
            adjCast2 (by (dsimp [adjLData, adjComp1]) <;> omega)
              (by (dsimp [adjLData, adjComp1]) <;> omega)
              (adjLData.hcomp2 (adjConst01 0) (adjConst10 m'))
          have hα : α = adjLData.vcomp2 adjEps bot := by
            apply adj2_ext; intro i
            have hi : (α.toFun i).1 < 1 := (α.toFun i).isLt
            have hi2 : ((adjLData.vcomp2 adjEps bot).toFun i).1 < 1 := ((adjLData.vcomp2 adjEps bot).toFun i).isLt
            change (α.toFun i).1 < 1 at hi
            change ((adjLData.vcomp2 adjEps bot).toFun i).1 < 1 at hi2
            change (α.toFun i).1 = ((adjLData.vcomp2 adjEps bot).toFun i).1
            omega
          rw [hα]
          have hbot : HEq (Phi'.map2 bot)
              (kCast2 (kMap1_comp hK adj .one .zero .one 0 m').symm rfl
                (K.hcomp2 (kConst01 hK adj 0) (kConst10 hK adj m'))) :=
            HEq.trans (heq_Phi_cast _ _ _)
              (HEq.trans (heq_Phi_hcomp (adjConst01 0) (adjConst10 m')
                (hPhi_const01 0) (hPhi_const10 m')) (kCast2_heq _ _ _).symm)
          have hL := heq_Phi_vcomp_eq
            (congrArg (kMap1 adj .one .one) (by dsimp [adjComp1]; omega : m' + 1 = adjComp1 .one .zero .one 0 m'))
            hEpsSrc rfl adjEps bot hEps hbot
          have hR := kEps_const01_const10 hK adj 0 m'
          rw [Nat.zero_add] at hR
          exact HEq.trans hL hR
      | succ n' =>
        have hmpos : (1 : Nat) ≤ (m : Nat) := adj11_dom_pos α
        cases m with
        | zero => exact absurd hmpos (Nat.not_succ_le_zero 0)
        | succ m' =>
          have hn : 0 + n' + 1 = n' + 1 := by omega
          have hn0 : 0 + n' = n' := Nat.zero_add n'
          let α0 : AdjHom2 .one .one (m' + 1) (0 + n' + 1) := adjCast2 rfl hn.symm α
          let a₀ := countLt α0.toFun (0 + 1) - 1
          have hsp := split11_hcomp (k := 0) (n'' := n') α0
          rw [split11L_zero α0] at hsp
          have hαb := countLt_11_bounds α0 (0 + 1) (Nat.le_refl 1) (Nat.le_add_left 1 (0 + n'))
          have hb1 := hαb.1; have hb2 := hαb.2
          have hmsp : adjComp1 .one .zero .one a₀ (m' - a₀) = m' + 1 := by dsimp [adjComp1]; omega
          have htail : (adjCast2 rfl hn0.symm (split11R (k := 0) (n'' := n') α0) :
              AdjHom2 .one .zero _ (0 + n')) = tail11 α0 := by
            apply adj2_cast_ext; intro i j hij
            dsimp only [split11R, tail11]
            exact congrArg (fun x => (α0.toFun x).1 - 1) (Fin.ext (by change countLt α0.toFun 1 + j.1 = countLt α0.toFun 1 + i.1; omega))
          have hL : HEq (Phi'.map2 α)
              (K.hcomp2 (kConst01 hK adj a₀) (kMap10 hK adj (split11R (k := 0) (n'' := n') α0))) := by
            have hα0 : (adjCast2 rfl hn α0 : AdjHom2 .one .one (m' + 1) (n' + 1)) = α := by
              apply adj2_cast_ext; intro i j hij; exact adjCast2_toFun rfl hn.symm α j i hij.symm
            have hαeq := hα0.symm.trans (congrArg (adjCast2 rfl hn) hsp.symm)
            refine HEq.trans (heq_of_eq (congrArg Phi'.map2 hαeq)) ?_
            refine HEq.trans (heq_Phi_cast rfl hn _) (HEq.trans (heq_Phi_cast _ rfl _) ?_)
            exact heq_Phi_hcomp (adjConst01 a₀) (split11R (k := 0) (n'' := n') α0)
              (hPhi_const01 a₀) (hPhi_10 _)
          have hR : HEq (kMap11 hK adj α)
              (K.hcomp2 (kConst01 hK adj a₀) (kMap10 hK adj (split11R (k := 0) (n'' := n') α0))) := by
            refine HEq.trans (heq_kMap11 hK adj rfl hn.symm (adjCast2_heq rfl hn.symm α).symm) ?_
            dsimp only [kMap11]
            refine HEq.trans (kCast2_heq _ _ _) ?_
            exact heq_kHcomp2 rfl rfl rfl (congrArg (kMap1 adj .one .zero) hn0) HEq.rfl
              (heq_kMap10 hK adj rfl hn0 (HEq.trans (heq_of_eq htail.symm) (adjCast2_heq rfl hn0.symm _)))
          exact HEq.trans hL hR.symm
  exact strict2Functor_ext Phi' (adj2Functor hK adj) hObj h1 h2

end OMA.Proof_mo_425175_R1_H3

theorem OMA.solution : OMA.R_mo_425175_R1.H3 := by
  intro K hK
  constructor
  · intro adj
    refine ⟨OMA.Proof_mo_425175_R1_H3.adj2Functor hK adj,
      ⟨rfl, rfl, ?_, ?_, OMA.Proof_mo_425175_R1_H3.kMap2_adjEta hK adj,
        OMA.Proof_mo_425175_R1_H3.kMap2_adjEps hK adj⟩, ?_⟩
    · exact OMA.Proof_mo_425175_R1_H3.kMap1_01_eq hK adj 0 |>.trans (hK.comp1_id_right adj.F) ▸ HEq.rfl
    · exact OMA.Proof_mo_425175_R1_H3.kMap1_10_eq hK adj 0 |>.trans (hK.comp1_id_left adj.G) ▸ HEq.rfl
    · intro Phi' ho0 ho1 hF hG hEta hEps
      exact OMA.Proof_mo_425175_R1_H3.adj2Functor_unique hK adj Phi' ho0 ho1 hF hG hEta hEps
  · intro Phi Psi₁ Psi₂ h₁ h₂
    exact OMA.Proof_mo_425175_R1_H3.strict3_eq_of_extends2 hK Phi Psi₁ Psi₂ h₁ h₂

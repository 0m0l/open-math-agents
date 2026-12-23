import OMAStatements.S_mo_323801

namespace OMA.P_mo_323801

open OMA.S_mo_323801

/-! ### Part 1: `BZ2` is a Kan complex with nontrivial `π₁` -/

private lemma bool_xor_assoc (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bool_xor_comm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

private lemma bool_xor_cancel (a b : Bool) :
    Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

private def predSkip {m : Nat} (a v : Fin (m + 3)) (h : v ≠ a) : Fin (m + 2) :=
  if hlt : v.val < a.val then ⟨v.val, by omega⟩ else ⟨v.val - 1, by
    have hne : v.val ≠ a.val := fun heq => h (Fin.ext heq)
    omega⟩

private lemma deltaFace_predSkip {m : Nat} (a v : Fin (m + 3)) (h : v ≠ a) :
    (deltaFace a).fn (predSkip a v h) = v := by
  unfold deltaFace predSkip
  dsimp only
  by_cases hlt : v.val < a.val
  · simp only [hlt, ↓reduceDIte]
  · have hne : v.val ≠ a.val := fun heq => h (Fin.ext heq)
    have hgt : a.val < v.val := by omega
    have hnot : ¬ (v.val - 1 < a.val) := by omega
    simp only [hlt, hnot, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    omega

private lemma deltaFace_ne {m : Nat} (a : Fin (m + 3)) (j : Fin (m + 2)) :
    (deltaFace a).fn j ≠ a := by
  unfold deltaFace
  dsimp only
  intro heq
  have hval := congrArg Fin.val heq
  split at hval <;> dsimp only at hval <;> omega

private lemma deltaFace_inj {m : Nat} (a : Fin (m + 3)) (j₁ j₂ : Fin (m + 2))
    (h : (deltaFace a).fn j₁ = (deltaFace a).fn j₂) : j₁ = j₂ := by
  unfold deltaFace at h
  dsimp only at h
  have hval := congrArg Fin.val h
  split at hval <;> split at hval <;> dsimp only at hval <;> apply Fin.ext <;> omega

private lemma predSkip_deltaFace {m : Nat} (a : Fin (m + 3)) (j : Fin (m + 2)) :
    predSkip a ((deltaFace a).fn j) (deltaFace_ne a j) = j :=
  deltaFace_inj a _ _ (deltaFace_predSkip a _ _)

private lemma horn_compat_vertices {m : Nat} {k : Fin (m + 3)} (h : Horn BZ2 m k)
    (i j : Fin (m + 3)) (hi : i ≠ k) (hj : j ≠ k)
    (u v : Fin (m + 3)) (hui : u ≠ i) (huj : u ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) :
    Bool.xor ((h.face i hi).val (predSkip i u hui)) ((h.face i hi).val (predSkip i v hvi)) =
    Bool.xor ((h.face j hj).val (predSkip j u huj)) ((h.face j hj).val (predSkip j v hvj)) := by
  by_cases hij : i = j
  · subst hij; rfl
  · -- WLOG i.val < j.val
    suffices hlt : ∀ (a b : Fin (m + 3)) (ha : a ≠ k) (hb : b ≠ k), a.val < b.val →
        ∀ (u v : Fin (m + 3)) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b),
        Bool.xor ((h.face a ha).val (predSkip a u hua)) ((h.face a ha).val (predSkip a v hva)) =
        Bool.xor ((h.face b hb).val (predSkip b u hub)) ((h.face b hb).val (predSkip b v hvb)) by
      by_cases h1 : i.val < j.val
      · exact hlt i j hi hj h1 u v hui huj hvi hvj
      · have h2 : j.val < i.val := by
          have : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
          omega
        exact (hlt j i hj hi h2 u v huj hui hvj hvi).symm
    intro a b ha hb hab u v hua hub hva hvb
    have hcomp := h.compat a b ha hb hab
    -- For any w ≠ a, w ≠ b, there is an index idx : Fin (m + 1) such that
    -- δ_{b-1} idx = predSkip a w and δ_a idx = predSkip b w
    have mkIdx : ∀ (w : Fin (m + 3)) (hwa : w ≠ a) (hwb : w ≠ b),
        ∃ idx : Fin (m + 1),
          (deltaFace (n := m) ⟨b.val - 1, by omega⟩).fn idx = predSkip a w hwa ∧
          (deltaFace (n := m) ⟨a.val, by omega⟩).fn idx = predSkip b w hwb := by
      intro w hwa hwb
      have hwa' : w.val ≠ a.val := fun heq => hwa (Fin.ext heq)
      have hwb' : w.val ≠ b.val := fun heq => hwb (Fin.ext heq)
      by_cases h1 : w.val < a.val
      · refine ⟨⟨w.val, by omega⟩, ?_, ?_⟩
        · apply Fin.ext; unfold deltaFace predSkip; dsimp only
          have h2 : w.val < b.val - 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
        · apply Fin.ext; unfold deltaFace predSkip; dsimp only
          have h2 : w.val < b.val := by omega
          simp only [h1, h2, ↓reduceDIte]
      · by_cases h2 : w.val < b.val
        · refine ⟨⟨w.val - 1, by omega⟩, ?_, ?_⟩
          · apply Fin.ext; unfold deltaFace predSkip; dsimp only
            have h3 : w.val - 1 < b.val - 1 := by omega
            simp only [h1, h3, ↓reduceDIte]
          · apply Fin.ext; unfold deltaFace predSkip; dsimp only
            have h3 : ¬ (w.val - 1 < a.val) := by omega
            simp only [h2, h3, ↓reduceDIte]; omega
        · refine ⟨⟨w.val - 2, by omega⟩, ?_, ?_⟩
          · apply Fin.ext; unfold deltaFace predSkip; dsimp only
            have h3 : ¬ (w.val - 2 < b.val - 1) := by omega
            simp only [h1, h3, ↓reduceDIte]; omega
          · apply Fin.ext; unfold deltaFace predSkip; dsimp only
            have h3 : ¬ (w.val - 2 < a.val) := by omega
            simp only [h2, h3, ↓reduceDIte]; omega
    rcases mkIdx u hua hub with ⟨iu, hiu_a, hiu_b⟩
    rcases mkIdx v hva hvb with ⟨iv, hiv_a, hiv_b⟩
    have hu_eq := congrArg (fun x => x.val iu) hcomp
    have hv_eq := congrArg (fun x => x.val iv) hcomp
    simp only [BZ2] at hu_eq hv_eq
    rw [hiu_a, hiu_b] at hu_eq
    rw [hiv_a, hiv_b] at hv_eq
    -- hu_eq : xor (face b (predSkip b u)) (face b c_b) = xor (face a (predSkip a u)) (face a c_a)
    -- hv_eq : xor (face b (predSkip b v)) (face b c_b) = xor (face a (predSkip a v)) (face a c_a)
    -- XORing hu_eq and hv_eq cancels c_a and c_b!
    have hxor : Bool.xor ((h.face b hb).val (predSkip b u hub) ^^ (h.face b hb).val ((deltaFace (n := m) ⟨a.val, by omega⟩).fn ⟨0, by omega⟩))
        ((h.face b hb).val (predSkip b v hvb) ^^ (h.face b hb).val ((deltaFace (n := m) ⟨a.val, by omega⟩).fn ⟨0, by omega⟩)) =
        Bool.xor ((h.face a ha).val (predSkip a u hua) ^^ (h.face a ha).val ((deltaFace (n := m) ⟨b.val - 1, by omega⟩).fn ⟨0, by omega⟩))
        ((h.face a ha).val (predSkip a v hva) ^^ (h.face a ha).val ((deltaFace (n := m) ⟨b.val - 1, by omega⟩).fn ⟨0, by omega⟩)) := by
      rw [hu_eq, hv_eq]
    generalize (h.face a ha).val (predSkip a u hua) = A1 at hxor ⊢
    generalize (h.face a ha).val (predSkip a v hva) = A2 at hxor ⊢
    generalize (h.face b hb).val (predSkip b u hub) = B1 at hxor ⊢
    generalize (h.face b hb).val (predSkip b v hvb) = B2 at hxor ⊢
    generalize (h.face a ha).val ((deltaFace ⟨b.val - 1, _⟩).fn ⟨0, _⟩) = Ca at hxor
    generalize (h.face b hb).val ((deltaFace ⟨a.val, _⟩).fn ⟨0, _⟩) = Cb at hxor
    cases A1 <;> cases A2 <;> cases B1 <;> cases B2 <;> cases Ca <;> cases Cb <;> simp_all

private lemma bz2_isKan : IsKanComplex BZ2 := by
  constructor
  · intro k x
    refine ⟨⟨fun _ => false, rfl⟩, fun i _ => ?_⟩
    apply Subtype.ext
    funext j
    have hj0 : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hj0
    exact x.property.symm
  · intro m k h
    -- Pick two distinct indices a, b ≠ k
    let a : Fin (m + 3) := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let b : Fin (m + 3) := if k.val ≤ 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have ha : a ≠ k := by
      intro heq; have := congrArg Fin.val heq
      dsimp only [a] at this; split at this <;> dsimp only at this <;> omega
    have hb : b ≠ k := by
      intro heq; have := congrArg Fin.val heq
      dsimp only [b] at this; split at this <;> dsimp only at this <;> omega
    have hab : a ≠ b := by
      intro heq; have := congrArg Fin.val heq
      dsimp only [a, b] at this; split at this <;> split at this <;> dsimp only at this <;> omega
    let val : Fin (m + 3) → Bool := fun v =>
      if hva : v = a then
        Bool.xor (Bool.xor ((h.face b hb).val (predSkip b a hab))
          ((h.face b hb).val (predSkip b k hb.symm)))
          ((h.face a ha).val (predSkip a k ha.symm))
      else
        (h.face a ha).val (predSkip a v hva)
    have hval_diff : ∀ (i : Fin (m + 3)) (hi : i ≠ k) (u v : Fin (m + 3)) (hui : u ≠ i) (hvi : v ≠ i),
        Bool.xor (val u) (val v) =
          Bool.xor ((h.face i hi).val (predSkip i u hui)) ((h.face i hi).val (predSkip i v hvi)) := by
      -- First prove for u, v ≠ a, then for u = a, v ≠ a, etc.
      have h_ne_a : ∀ (w : Fin (m + 3)) (hwa : w ≠ a),
          val w = (h.face a ha).val (predSkip a w hwa) := fun w hwa => by
        simp only [val, hwa, ↓reduceDIte]
      have h_diff_a : ∀ (w : Fin (m + 3)) (hwa : w ≠ a),
          Bool.xor (val a) (val w) =
            Bool.xor (Bool.xor ((h.face b hb).val (predSkip b a hab))
              ((h.face b hb).val (predSkip b k hb.symm)))
              (Bool.xor ((h.face a ha).val (predSkip a k ha.symm))
                ((h.face a ha).val (predSkip a w hwa))) := fun w hwa => by
        simp only [val, ↓reduceDIte, hwa, bool_xor_assoc]
      intro i hi u v hui hvi
      by_cases hua : u = a
      · by_cases hva : v = a
        · subst hua; subst hva; simp
        · subst hua
          rw [h_diff_a v hva]
          have h1 := horn_compat_vertices h a i ha hi k v ha.symm hi.symm hva hvi
          rw [h1]
          have h2' := horn_compat_vertices h b i hb hi a k hab hui hb.symm hi.symm
          rw [h2']
          generalize (h.face i hi).val (predSkip i a hui) = X1
          generalize (h.face i hi).val (predSkip i k hi.symm) = X2
          generalize (h.face i hi).val (predSkip i v hvi) = X3
          cases X1 <;> cases X2 <;> cases X3 <;> rfl
      · by_cases hva : v = a
        · subst hva
          rw [bool_xor_comm (val u) (val a), h_diff_a u hua]
          have h1 := horn_compat_vertices h a i ha hi k u ha.symm hi.symm hua hui
          have h2 := horn_compat_vertices h b i hb hi a k hab hvi hb.symm hi.symm
          rw [h1, h2]
          generalize (h.face i hi).val (predSkip i a hvi) = X1
          generalize (h.face i hi).val (predSkip i k hi.symm) = X2
          generalize (h.face i hi).val (predSkip i u hui) = X3
          cases X1 <;> cases X2 <;> cases X3 <;> rfl
        · rw [h_ne_a u hua, h_ne_a v hva]
          exact horn_compat_vertices h a i ha hi u v hua hui hva hvi
    refine ⟨⟨fun v => Bool.xor (val v) (val ⟨0, by omega⟩), Bool.xor_self _⟩, fun i hi => ?_⟩
    apply Subtype.ext
    funext j
    show Bool.xor (Bool.xor (val ((deltaFace i).fn j)) (val ⟨0, by omega⟩))
      (Bool.xor (val ((deltaFace i).fn ⟨0, by omega⟩)) (val ⟨0, by omega⟩)) = (h.face i hi).val j
    have hcancel : Bool.xor (Bool.xor (val ((deltaFace i).fn j)) (val ⟨0, by omega⟩))
        (Bool.xor (val ((deltaFace i).fn ⟨0, by omega⟩)) (val ⟨0, by omega⟩)) =
        Bool.xor (val ((deltaFace i).fn j)) (val ((deltaFace i).fn ⟨0, by omega⟩)) := by
      generalize val ((deltaFace i).fn j) = A
      generalize val ((deltaFace i).fn ⟨0, by omega⟩) = B
      generalize val ⟨0, by omega⟩ = C
      cases A <;> cases B <;> cases C <;> rfl
    rw [hcancel, hval_diff i hi _ _ (deltaFace_ne i j) (deltaFace_ne i ⟨0, by omega⟩),
      predSkip_deltaFace, predSkip_deltaFace, (h.face i hi).property, Bool.xor_false]

private lemma bz2_pi1_nontrivial : ∃ a b : KanPi1 BZ2 BZ2.basepoint, a ≠ b := by
  let inv : KanLoop BZ2 BZ2.basepoint → Bool := fun e => e.val.val ⟨1, by omega⟩
  have hinv : ∀ e₁ e₂ : KanLoop BZ2 BZ2.basepoint,
      LoopHomotopyStep BZ2 BZ2.basepoint e₁ e₂ → inv e₁ = inv e₂ := by
    rintro e₁ e₂ ⟨σ, h2, h1, h0⟩
    have h2v := congrArg (fun x => x.val ⟨1, by omega⟩) h2
    have h1v := congrArg (fun x => x.val ⟨1, by omega⟩) h1
    have h0v := congrArg (fun x => x.val ⟨1, by omega⟩) h0
    simp only [BZ2, deltaFace, sigmaDegen, BZ2.basepoint] at h2v h1v h0v
    have h2' : Bool.xor (σ.val ⟨1, by omega⟩) (σ.val ⟨0, by omega⟩) = e₁.val.val ⟨1, by omega⟩ := h2v
    have h1' : Bool.xor (σ.val ⟨2, by omega⟩) (σ.val ⟨0, by omega⟩) = e₂.val.val ⟨1, by omega⟩ := h1v
    have h0' : Bool.xor (σ.val ⟨2, by omega⟩) (σ.val ⟨1, by omega⟩) = false := h0v
    have hσ0 : σ.val ⟨0, by omega⟩ = false := σ.property
    dsimp only [inv]
    rw [← h2', ← h1', hσ0, Bool.xor_false, Bool.xor_false]
    cases h1s : σ.val ⟨1, by omega⟩ <;> cases h2s : σ.val ⟨2, by omega⟩ <;> simp_all
  let invPi1 : KanPi1 BZ2 BZ2.basepoint → Bool := Quot.lift inv hinv
  let e₀ : KanLoop BZ2 BZ2.basepoint :=
    ⟨⟨fun _ => false, rfl⟩,
      by apply Subtype.ext; funext i; rfl,
      by apply Subtype.ext; funext i; rfl⟩
  let e₁ : KanLoop BZ2 BZ2.basepoint :=
    ⟨⟨fun i => decide (i.val = 1), rfl⟩,
      by apply Subtype.ext; funext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi; rfl,
      by apply Subtype.ext; funext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi; rfl⟩
  refine ⟨Quot.mk _ e₀, Quot.mk _ e₁, fun heq => ?_⟩
  have h := congrArg invPi1 heq
  simp [invPi1, inv, e₀, e₁] at h

/-! ### Part 2: General Model Category & Quillen Equivalence Lemmas -/

private lemma isRetract_of_iso {C : Cat} {A B X Y : C.Obj}
    (f : C.Hom A B) (g : C.Hom X Y)
    (i₁ : C.Hom A X) (r₁ : C.Hom X A) (i₂ : C.Hom B Y) (r₂ : C.Hom Y B)
    (h1 : C.comp i₁ r₁ = C.id A) (h2 : C.comp i₂ r₂ = C.id B)
    (h3 : C.comp r₁ i₁ = C.id X)
    (hsq : C.comp f i₂ = C.comp i₁ g) :
    IsRetract C f g := by
  refine ⟨i₁, r₁, i₂, r₂, h1, h2, hsq, ?_⟩
  calc C.comp g r₂
      = C.comp (C.id X) (C.comp g r₂) := (C.id_comp _).symm
    _ = C.comp (C.comp r₁ i₁) (C.comp g r₂) := by rw [h3]
    _ = C.comp r₁ (C.comp (C.comp i₁ g) r₂) := by rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp r₁ (C.comp (C.comp f i₂) r₂) := by rw [← hsq]
    _ = C.comp r₁ (C.comp f (C.comp i₂ r₂)) := by rw [C.comp_assoc]
    _ = C.comp r₁ (C.comp f (C.id B)) := by rw [h2]
    _ = C.comp r₁ f := by rw [C.comp_id]

private lemma weq_of_iso {C : Cat} (M : ModelCategory C) {X Y : C.Obj}
    (f : C.Hom X Y) (g : C.Hom Y X) (hfg : C.comp f g = C.id X) (hgf : C.comp g f = C.id Y) :
    M.weq f := by
  have hret : IsRetract C f (C.id X) :=
    ⟨C.id X, C.id X, g, f, C.id_comp _, hgf, by rw [C.comp_id, hfg], by rw [C.id_comp]⟩
  exact M.weq_retract hret (M.weq_id X)

private def adj_toLeft_def {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    D.Hom (L.obj X) Y :=
  D.comp (L.map g) (adj.counit Y)

private lemma adj_toRight_toLeft {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    adj.toRight (adj_toLeft_def adj g) = g := by
  unfold Adjunction.toRight adj_toLeft_def
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc, adj.right_triangle, C.comp_id]

private lemma adj_toLeft_toRight {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    adj_toLeft_def adj (adj.toRight f) = f := by
  unfold Adjunction.toRight adj_toLeft_def
  rw [L.map_comp, D.comp_assoc, adj.counit_nat, ← D.comp_assoc, adj.left_triangle, D.id_comp]

private lemma adj_toLeft_comp {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {A : C.Obj} {E B : D.Obj}
    (h : C.Hom A (R.obj E)) (q : D.Hom E B) (v : D.Hom (L.obj A) B)
    (h2 : C.comp h (R.map q) = adj.toRight v) :
    D.comp (adj_toLeft_def adj h) q = v := by
  unfold adj_toLeft_def
  rw [D.comp_assoc, ← adj.counit_nat, ← D.comp_assoc, ← L.map_comp, h2]
  exact adj_toLeft_toRight adj v

private lemma adj_toRight_nat {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X₁ X₂ : C.Obj} {Y₁ Y₂ : D.Obj}
    (a : C.Hom X₁ X₂) (f : D.Hom (L.obj X₂) Y₁) (b : D.Hom Y₁ Y₂) :
    adj.toRight (D.comp (L.map a) (D.comp f b)) =
      C.comp a (C.comp (adj.toRight f) (R.map b)) := by
  unfold Adjunction.toRight
  rw [R.map_comp, R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc, C.comp_assoc]

private lemma hasLLP_adj {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {A B : C.Obj} {X Y : D.Obj}
    (i : C.Hom A B) (p : D.Hom X Y) :
    HasLLP D (L.map i) p ↔ HasLLP C i (R.map p) := by
  constructor
  · intro hL u v hsq
    have hsq' : D.comp (adj_toLeft_def adj u) p = D.comp (L.map i) (adj_toLeft_def adj v) := by
      unfold adj_toLeft_def
      rw [D.comp_assoc, ← adj.counit_nat, ← D.comp_assoc, ← L.map_comp, hsq, L.map_comp, D.comp_assoc]
    rcases hL (adj_toLeft_def adj u) (adj_toLeft_def adj v) hsq' with ⟨h, h1, h2⟩
    refine ⟨adj.toRight h, ?_, ?_⟩
    · have := congrArg adj.toRight h1
      rw [adj_toRight_toLeft] at this
      unfold Adjunction.toRight at this ⊢
      rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc] at this
      exact this
    · have := congrArg adj.toRight h2
      rw [adj_toRight_toLeft] at this
      unfold Adjunction.toRight at this ⊢
      rw [R.map_comp, ← C.comp_assoc] at this
      exact this
  · intro hR u v hsq
    have hsq' : C.comp (adj.toRight u) (R.map p) = C.comp i (adj.toRight v) := by
      unfold Adjunction.toRight
      rw [C.comp_assoc, ← R.map_comp, hsq, R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc]
    rcases hR (adj.toRight u) (adj.toRight v) hsq' with ⟨h, h1, h2⟩
    refine ⟨adj_toLeft_def adj h, ?_, ?_⟩
    · unfold adj_toLeft_def
      rw [← D.comp_assoc, ← L.map_comp, h1]
      exact adj_toLeft_toRight adj u
    · unfold adj_toLeft_def
      rw [D.comp_assoc, ← adj.counit_nat, ← D.comp_assoc, ← L.map_comp, h2]
      exact adj_toLeft_toRight adj v

private lemma rightQuillen_preserves_fib {C D : Cat} {M : ModelCategory C} {N : ModelCategory D}
    {L : Functor C D} {R : Functor D C} {adj : Adjunction L R}
    (hLQ : IsLeftQuillen M N L R adj) {X Y : D.Obj} (p : D.Hom X Y) (hp : N.fib p) :
    M.fib (R.map p) := by
  rcases M.factor_acycCof_fib (R.map p) with ⟨Z, i, q, hic, hiw, hqf, hfac⟩
  have hllp : HasLLP C i (R.map p) :=
    (hasLLP_adj adj i p).mp (N.llp_acycCof_fib (hLQ.2 i hic hiw).1 (hLQ.2 i hic hiw).2 hp)
  rcases hllp (C.id (R.obj X)) q (by rw [C.id_comp, hfac]) with ⟨h, h1, h2⟩
  have hret : IsRetract C (R.map p) q :=
    ⟨i, h, C.id (R.obj Y), C.id (R.obj Y), h1, C.id_comp _, by rw [C.comp_id, hfac], by rw [C.comp_id, h2]⟩
  exact M.fib_retract hret hqf

private lemma rightQuillen_preserves_acycFib {C D : Cat} {M : ModelCategory C} {N : ModelCategory D}
    {L : Functor C D} {R : Functor D C} {adj : Adjunction L R}
    (hLQ : IsLeftQuillen M N L R adj) {X Y : D.Obj} (p : D.Hom X Y) (hp : N.fib p) (hw : N.weq p) :
    M.fib (R.map p) ∧ M.weq (R.map p) := by
  rcases M.factor_cof_acycFib (R.map p) with ⟨Z, i, q, hic, hqf, hqw, hfac⟩
  have hllp : HasLLP C i (R.map p) :=
    (hasLLP_adj adj i p).mp (N.llp_cof_acycFib (hLQ.1 i hic) hp hw)
  rcases hllp (C.id (R.obj X)) q (by rw [C.id_comp, hfac]) with ⟨h, h1, h2⟩
  have hret : IsRetract C (R.map p) q :=
    ⟨i, h, C.id (R.obj Y), C.id (R.obj Y), h1, C.id_comp _, by rw [C.comp_id, hfac], by rw [C.comp_id, h2]⟩
  exact ⟨M.fib_retract hret hqf, M.weq_retract hret hqw⟩

/-! ### Coproducts in `sigmaSetCat` and Ken Brown's Lemma -/

private def sigmaCoprod (X Y : SigmaSet) : SigmaSet where
  obj := fun n => Sum (X.obj n) (Y.obj n)
  map := fun f x =>
    match x with
    | Sum.inl a => Sum.inl (X.map f a)
    | Sum.inr b => Sum.inr (Y.map f b)
  map_id := fun x => by cases x with | inl a => simp [X.map_id] | inr b => simp [Y.map_id]
  map_comp := fun f g x => by cases x with | inl a => simp [X.map_comp] | inr b => simp [Y.map_comp]

private def sigmaInl (X Y : SigmaSet) : SigmaSetHom X (sigmaCoprod X Y) where
  app := fun _ a => Sum.inl a
  natural := fun _ _ => rfl

private def sigmaInr (X Y : SigmaSet) : SigmaSetHom Y (sigmaCoprod X Y) where
  app := fun _ b => Sum.inr b
  natural := fun _ _ => rfl

private def sigmaCopair {X Y Z : SigmaSet} (f : SigmaSetHom X Z) (g : SigmaSetHom Y Z) :
    SigmaSetHom (sigmaCoprod X Y) Z where
  app := fun n x =>
    match x with
    | Sum.inl a => f.app n a
    | Sum.inr b => g.app n b
  natural := fun α x => by
    cases x with
    | inl a => exact f.natural α a
    | inr b => exact g.natural α b

private lemma sigmaInl_cof {M : ModelCategory sigmaSetCat} {X Y : SigmaSet}
    (hY : IsCofibrant M Y) : M.cof (sigmaInl X Y) := by
  apply M.cof_of_llp
  intro E B p hpf hpw u v hsq
  have hsqY : sigmaSetCat.comp (M.fromInit E) p = sigmaSetCat.comp (M.fromInit Y) (sigmaSetCat.comp (sigmaInr X Y) v) := by
    rw [M.fromInit_uniq B (sigmaSetCat.comp (M.fromInit E) p),
      M.fromInit_uniq B (sigmaSetCat.comp (M.fromInit Y) (sigmaSetCat.comp (sigmaInr X Y) v))]
  rcases M.llp_cof_acycFib hY hpf hpw (M.fromInit E) (sigmaSetCat.comp (sigmaInr X Y) v) hsqY with ⟨hY_lift, _, hYp⟩
  refine ⟨sigmaCopair u hY_lift, rfl, ?_⟩
  have happ : (sigmaSetCat.comp (sigmaCopair u hY_lift) p).app = v.app := by
    funext n z
    cases z with
    | inl a => exact congrArg (fun φ => φ.app n a) hsq
    | inr b => exact congrArg (fun φ => φ.app n b) hYp
  exact (SigmaSetHom.mk.injEq _ _ _ _).mpr happ

private lemma sigmaInr_cof {M : ModelCategory sigmaSetCat} {X Y : SigmaSet}
    (hX : IsCofibrant M X) : M.cof (sigmaInr X Y) := by
  apply M.cof_of_llp
  intro E B p hpf hpw u v hsq
  have hsqX : sigmaSetCat.comp (M.fromInit E) p = sigmaSetCat.comp (M.fromInit X) (sigmaSetCat.comp (sigmaInl X Y) v) := by
    rw [M.fromInit_uniq B (sigmaSetCat.comp (M.fromInit E) p),
      M.fromInit_uniq B (sigmaSetCat.comp (M.fromInit X) (sigmaSetCat.comp (sigmaInl X Y) v))]
  rcases M.llp_cof_acycFib hX hpf hpw (M.fromInit E) (sigmaSetCat.comp (sigmaInl X Y) v) hsqX with ⟨hX_lift, _, hXp⟩
  refine ⟨sigmaCopair hX_lift u, rfl, ?_⟩
  have happ : (sigmaSetCat.comp (sigmaCopair hX_lift u) p).app = v.app := by
    funext n z
    cases z with
    | inl a => exact congrArg (fun φ => φ.app n a) hXp
    | inr b => exact congrArg (fun φ => φ.app n b) hsq
  exact (SigmaSetHom.mk.injEq _ _ _ _).mpr happ

private lemma ken_brown_sigma {M : ModelCategory sigmaSetCat} {D : Cat} {N : ModelCategory D}
    {L : Functor sigmaSetCat D} {R : Functor D sigmaSetCat} {adj : Adjunction L R}
    (hLQ : IsLeftQuillen M N L R adj)
    {X Y : SigmaSet} (hX : IsCofibrant M X) (hY : IsCofibrant M Y)
    (f : SigmaSetHom X Y) (hf : M.weq f) : N.weq (L.map f) := by
  rcases M.factor_cof_acycFib (sigmaCopair f (SigmaSetHom.id Y)) with ⟨W, k, r, hkc, hrf, hrw, hfac⟩
  have hinl_c : M.cof (sigmaSetCat.comp (sigmaInl X Y) k) := M.cof_comp (sigmaInl_cof hY) hkc
  have hinr_c : M.cof (sigmaSetCat.comp (sigmaInr X Y) k) := M.cof_comp (sigmaInr_cof hX) hkc
  have hfacL : sigmaSetCat.comp (sigmaSetCat.comp (sigmaInl X Y) k) r = f :=
    congrArg (sigmaSetCat.comp (sigmaInl X Y)) hfac
  have hfacR : sigmaSetCat.comp (sigmaSetCat.comp (sigmaInr X Y) k) r = SigmaSetHom.id Y :=
    congrArg (sigmaSetCat.comp (sigmaInr X Y)) hfac
  have hinl_w : M.weq (sigmaSetCat.comp (sigmaInl X Y) k) :=
    M.weq_of_comp_left (hfacL.symm ▸ hf) hrw
  have hinr_w : M.weq (sigmaSetCat.comp (sigmaInr X Y) k) :=
    M.weq_of_comp_left (hfacR.symm ▸ M.weq_id Y) hrw
  have hL_inl : N.weq (L.map (sigmaSetCat.comp (sigmaInl X Y) k)) := (hLQ.2 _ hinl_c hinl_w).2
  have hL_inr : N.weq (L.map (sigmaSetCat.comp (sigmaInr X Y) k)) := (hLQ.2 _ hinr_c hinr_w).2
  have hLr : N.weq (L.map r) := by
    have hmc := L.map_comp (sigmaSetCat.comp (sigmaInr X Y) k) r
    have hid : D.comp (L.map (sigmaSetCat.comp (sigmaInr X Y) k)) (L.map r) = D.id (L.obj Y) := by
      rw [← hmc, hfacR]; exact L.map_id Y
    exact N.weq_of_comp_right (hid.symm ▸ N.weq_id (L.obj Y)) hL_inr
  have hLf : D.comp (L.map (sigmaSetCat.comp (sigmaInl X Y) k)) (L.map r) = L.map f := by
    have hmc := L.map_comp (sigmaSetCat.comp (sigmaInl X Y) k) r
    rw [← hmc, hfacL]
  rw [← hLf]
  exact N.weq_comp hL_inl hLr

/-! ### Part 3: Question 1 (YES) — `‖-‖ ⊣ Sing_Σ` is a Quillen Equivalence for `can.model` -/

private lemma natReal_isLeftQuillen (kq : KanQuillenStructure)
    (can : CanonicalSigmaStructure kq) (setup : NaturalRealizationSetup kq) :
    IsLeftQuillen can.model setup.serre setup.natReal setup.symSing setup.natAdj := by
  have hsym_fib : ∀ {X Y : setup.topCat.Obj} (p : setup.topCat.Hom X Y),
      setup.serre.fib p → can.model.fib (setup.symSing.map p) := by
    intro X Y p hp
    refine (can.fib_iff (setup.symSing.map p)).mpr ?_
    have hcl := rightQuillen_preserves_fib setup.classicalQE.1 p hp
    have hret := isRetract_of_iso (vStarMap (setup.symSing.map p)) (setup.classicalSing.map p)
      (setup.singCompat.hom X) (setup.singCompat.inv X)
      (setup.singCompat.hom Y) (setup.singCompat.inv Y)
      (setup.singCompat.hom_inv X) (setup.singCompat.hom_inv Y)
      (setup.singCompat.inv_hom X) (setup.singCompat.natural p)
    exact kq.model.fib_retract hret hcl
  have hsym_acycFib : ∀ {X Y : setup.topCat.Obj} (p : setup.topCat.Hom X Y),
      setup.serre.fib p → setup.serre.weq p →
      can.model.fib (setup.symSing.map p) ∧ can.model.weq (setup.symSing.map p) := by
    intro X Y p hp hw
    have hcl := rightQuillen_preserves_acycFib setup.classicalQE.1 p hp hw
    have hret := isRetract_of_iso (vStarMap (setup.symSing.map p)) (setup.classicalSing.map p)
      (setup.singCompat.hom X) (setup.singCompat.inv X)
      (setup.singCompat.hom Y) (setup.singCompat.inv Y)
      (setup.singCompat.hom_inv X) (setup.singCompat.hom_inv Y)
      (setup.singCompat.inv_hom X) (setup.singCompat.natural p)
    exact ⟨(can.fib_iff _).mpr (kq.model.fib_retract hret hcl.1),
      (can.weq_iff _).mpr (kq.model.weq_retract hret hcl.2)⟩
  constructor
  · intro X Y f hfc
    apply setup.serre.cof_of_llp
    intro A B p hpf hpw
    rw [hasLLP_adj setup.natAdj]
    have hs := hsym_acycFib p hpf hpw
    exact can.model.llp_cof_acycFib hfc hs.1 hs.2
  · intro X Y f hfc hfw
    apply setup.serre.acycCof_of_llp
    intro A B p hpf
    rw [hasLLP_adj setup.natAdj]
    exact can.model.llp_acycCof_fib hfc hfw (hsym_fib p hpf)

private lemma vCounit_weq (kq : KanQuillenStructure) (can : CanonicalSigmaStructure kq)
    (X : SigmaSet) : can.model.weq (vCounit X) := by
  rcases can.model.factor_acycCof_fib (can.model.toTerm X) with ⟨R, j, p, _, hjw, hpf, _⟩
  have hR_fib : IsFibrant can.model R := by
    unfold IsFibrant
    rw [can.model.toTerm_uniq R p] at hpf
    exact hpf
  have hcomp_right : vAdjunction.toRight (sigmaSetCat.comp (vCounit X) j) = vStarMap j := by
    have htri : sSetCat.comp (vUnit (vStar X)) (vStarMap (vCounit X)) = sSetCat.id (vStar X) :=
      vAdjunction.right_triangle X
    change sSetCat.comp (sSetCat.comp (vUnit (vStar X)) (vStarMap (vCounit X))) (vStarMap j) = vStarMap j
    rw [htri]; rfl
  have hw_comp : can.model.weq (sigmaSetCat.comp (vCounit X) j) :=
    (can.v_quillen_equiv.2 (vStar X) R (kq.all_cofibrant _) hR_fib _).mpr
      (hcomp_right.symm ▸ (can.weq_iff j).mp hjw)
  exact can.model.weq_of_comp_left hw_comp hjw

private lemma natReal_vShriek_iso_classical (kq : KanQuillenStructure)
    (setup : NaturalRealizationSetup kq) (A : sSetCat.Obj) :
    ∃ (hom : setup.topCat.Hom (setup.natReal.obj (vShriekFunctor.obj A)) (setup.classicalReal.obj A))
      (inv : setup.topCat.Hom (setup.classicalReal.obj A) (setup.natReal.obj (vShriekFunctor.obj A))),
      setup.topCat.comp hom inv = setup.topCat.id _ ∧
      setup.topCat.comp inv hom = setup.topCat.id _ ∧
      ∀ (Y : setup.topCat.Obj) (f : setup.topCat.Hom (setup.natReal.obj (vShriekFunctor.obj A)) Y),
        setup.classicalAdj.toRight (setup.topCat.comp inv f) =
          sSetCat.comp (vAdjunction.unit A)
            (sSetCat.comp (vStarFunctor.map (setup.natAdj.toRight f)) (setup.singCompat.hom Y)) := by
  let hom : setup.topCat.Hom (setup.natReal.obj (vShriekFunctor.obj A)) (setup.classicalReal.obj A) :=
    adj_toLeft_def setup.natAdj
      (adj_toLeft_def vAdjunction
        (sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A))))
  let inv : setup.topCat.Hom (setup.classicalReal.obj A) (setup.natReal.obj (vShriekFunctor.obj A)) :=
    adj_toLeft_def setup.classicalAdj
      (sSetCat.comp (vAdjunction.unit A)
        (sSetCat.comp (vStarFunctor.map (setup.natAdj.unit (vShriekFunctor.obj A)))
          (setup.singCompat.hom (setup.natReal.obj (vShriekFunctor.obj A)))))
  have htoR_inv : ∀ (Y : setup.topCat.Obj) (f : setup.topCat.Hom (setup.natReal.obj (vShriekFunctor.obj A)) Y),
      setup.classicalAdj.toRight (setup.topCat.comp inv f) =
        sSetCat.comp (vAdjunction.unit A)
          (sSetCat.comp (vStarFunctor.map (setup.natAdj.toRight f)) (setup.singCompat.hom Y)) := by
    intro Y f
    unfold Adjunction.toRight inv adj_toLeft_def
    rw [setup.classicalSing.map_comp, ← sSetCat.comp_assoc]
    have h1 : sSetCat.comp (setup.classicalAdj.unit A)
        (setup.classicalSing.map (setup.topCat.comp (setup.classicalReal.map
          (sSetCat.comp (vAdjunction.unit A) (sSetCat.comp (vStarFunctor.map (setup.natAdj.unit (vShriekFunctor.obj A)))
            (setup.singCompat.hom (setup.natReal.obj (vShriekFunctor.obj A))))))
          (setup.classicalAdj.counit (setup.natReal.obj (vShriekFunctor.obj A))))) =
        sSetCat.comp (vAdjunction.unit A) (sSetCat.comp (vStarFunctor.map (setup.natAdj.unit (vShriekFunctor.obj A)))
          (setup.singCompat.hom (setup.natReal.obj (vShriekFunctor.obj A)))) :=
      adj_toRight_toLeft setup.classicalAdj _
    rw [h1]
    have hnat : sSetCat.comp (vStarFunctor.map (setup.symSing.map f)) (setup.singCompat.hom Y) =
        sSetCat.comp (setup.singCompat.hom (setup.natReal.obj (vShriekFunctor.obj A))) (setup.classicalSing.map f) :=
      setup.singCompat.natural f
    exact congrArg (sSetCat.comp (vAdjunction.unit A))
      (congrArg (sSetCat.comp (vStarFunctor.map (setup.natAdj.unit (vShriekFunctor.obj A)))) hnat.symm)
  have htoR_hom : ∀ (Y : setup.topCat.Obj) (g : setup.topCat.Hom (setup.classicalReal.obj A) Y),
      sSetCat.comp (vAdjunction.unit A)
          (sSetCat.comp (vStarFunctor.map (setup.natAdj.toRight (setup.topCat.comp hom g))) (setup.singCompat.hom Y)) =
        setup.classicalAdj.toRight g := by
    intro Y g
    have hstep : setup.natAdj.toRight (setup.topCat.comp hom g) =
        sigmaSetCat.comp (adj_toLeft_def vAdjunction
          (sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A))))
          (setup.symSing.map g) := by
      unfold Adjunction.toRight hom
      rw [setup.symSing.map_comp, ← sigmaSetCat.comp_assoc]
      have h1 : sigmaSetCat.comp (setup.natAdj.unit (vShriekFunctor.obj A))
          (setup.symSing.map (adj_toLeft_def setup.natAdj
            (adj_toLeft_def vAdjunction
              (sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A)))))) =
          adj_toLeft_def vAdjunction
            (sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A))) :=
        adj_toRight_toLeft setup.natAdj _
      rw [h1]
    rw [hstep, vStarFunctor.map_comp]
    have h2 : sSetCat.comp (vAdjunction.unit A)
        (vStarFunctor.map (adj_toLeft_def vAdjunction
          (sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A))))) =
        sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A)) :=
      adj_toRight_toLeft vAdjunction _
    have h3 : sSetCat.comp (vAdjunction.unit A)
        (sSetCat.comp (sSetCat.comp (vStarFunctor.map (adj_toLeft_def vAdjunction
          (sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A)))))
          (vStarFunctor.map (setup.symSing.map g))) (setup.singCompat.hom Y)) =
        sSetCat.comp (sSetCat.comp (vAdjunction.unit A)
          (vStarFunctor.map (adj_toLeft_def vAdjunction
            (sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A))))))
          (sSetCat.comp (vStarFunctor.map (setup.symSing.map g)) (setup.singCompat.hom Y)) := rfl
    rw [h3, h2]
    have hnat : sSetCat.comp (vStarFunctor.map (setup.symSing.map g)) (setup.singCompat.hom Y) =
        sSetCat.comp (setup.singCompat.hom (setup.classicalReal.obj A)) (setup.classicalSing.map g) :=
      setup.singCompat.natural g
    rw [hnat]
    have hinv : sSetCat.comp (setup.singCompat.inv (setup.classicalReal.obj A))
        (setup.singCompat.hom (setup.classicalReal.obj A)) = sSetCat.id _ :=
      setup.singCompat.inv_hom (setup.classicalReal.obj A)
    have h4 : sSetCat.comp (sSetCat.comp (setup.classicalAdj.unit A) (setup.singCompat.inv (setup.classicalReal.obj A)))
        (sSetCat.comp (setup.singCompat.hom (setup.classicalReal.obj A)) (setup.classicalSing.map g)) =
        sSetCat.comp (setup.classicalAdj.unit A)
          (sSetCat.comp (sSetCat.comp (setup.singCompat.inv (setup.classicalReal.obj A))
            (setup.singCompat.hom (setup.classicalReal.obj A))) (setup.classicalSing.map g)) := rfl
    exact h4.trans (congrArg (fun φ => sSetCat.comp (setup.classicalAdj.unit A) (sSetCat.comp φ (setup.classicalSing.map g))) hinv)
  refine ⟨hom, inv, ?_, ?_, htoR_inv⟩
  · have hR : sSetCat.comp (vAdjunction.unit A)
        (sSetCat.comp (vStarFunctor.map (setup.natAdj.toRight (setup.topCat.comp hom inv)))
          (setup.singCompat.hom (setup.natReal.obj (vShriekFunctor.obj A)))) =
        sSetCat.comp (vAdjunction.unit A)
          (sSetCat.comp (vStarFunctor.map (setup.natAdj.toRight (setup.topCat.id (setup.natReal.obj (vShriekFunctor.obj A)))))
            (setup.singCompat.hom (setup.natReal.obj (vShriekFunctor.obj A)))) := by
      rw [htoR_hom, ← setup.topCat.comp_id inv, htoR_inv]
    have hR2 : sSetCat.comp (vAdjunction.unit A) (vStarFunctor.map (setup.natAdj.toRight (setup.topCat.comp hom inv))) =
        sSetCat.comp (vAdjunction.unit A) (vStarFunctor.map (setup.natAdj.toRight (setup.topCat.id _))) := by
      have h1 := congrArg (fun φ => sSetCat.comp φ (setup.singCompat.inv _)) hR
      have hhi0 : sSetCat.comp (setup.singCompat.hom (setup.natReal.obj (vShriekFunctor.obj A)))
          (setup.singCompat.inv (setup.natReal.obj (vShriekFunctor.obj A))) = sSetCat.id _ :=
        setup.singCompat.hom_inv (setup.natReal.obj (vShriekFunctor.obj A))
      have hsimp : ∀ (f : sSetCat.Hom A ((compFunctor setup.symSing vStarFunctor).obj (setup.natReal.obj (vShriekFunctor.obj A)))),
          sSetCat.comp (sSetCat.comp f (setup.singCompat.hom (setup.natReal.obj (vShriekFunctor.obj A))))
            (setup.singCompat.inv (setup.natReal.obj (vShriekFunctor.obj A))) = f := fun f =>
        congrArg (sSetCat.comp f) hhi0
      exact (hsimp (sSetCat.comp (vAdjunction.unit A) (vStarFunctor.map (setup.natAdj.toRight (setup.topCat.comp hom inv))))).symm.trans
        (h1.trans (hsimp (sSetCat.comp (vAdjunction.unit A) (vStarFunctor.map (setup.natAdj.toRight (setup.topCat.id _))))))
    have hM := congrArg (adj_toLeft_def vAdjunction) hR2
    have hM' : setup.natAdj.toRight (setup.topCat.comp hom inv) =
        setup.natAdj.toRight (setup.topCat.id (setup.natReal.obj (vShriekFunctor.obj A))) :=
      (adj_toLeft_toRight vAdjunction _).symm.trans (hM.trans (adj_toLeft_toRight vAdjunction _))
    have hF := congrArg (adj_toLeft_def setup.natAdj) hM'
    exact (adj_toLeft_toRight setup.natAdj _).symm.trans (hF.trans (adj_toLeft_toRight setup.natAdj _))
  · have hR : setup.classicalAdj.toRight (setup.topCat.comp inv hom) =
        setup.classicalAdj.toRight (setup.topCat.id (setup.classicalReal.obj A)) := by
      rw [htoR_inv, ← setup.topCat.comp_id hom, htoR_hom]
    have hF := congrArg (adj_toLeft_def setup.classicalAdj) hR
    exact (adj_toLeft_toRight setup.classicalAdj _).symm.trans (hF.trans (adj_toLeft_toRight setup.classicalAdj _))

private lemma natReal_isQuillenEquiv (kq : KanQuillenStructure)
    (can : CanonicalSigmaStructure kq) (setup : NaturalRealizationSetup kq) :
    IsQuillenEquivalence can.model setup.serre setup.natReal setup.symSing setup.natAdj := by
  have hLQ := natReal_isLeftQuillen kq can setup
  refine ⟨hLQ, fun X Y hXc hYf f => ?_⟩
  have hvX_cof : IsCofibrant can.model (vShriek (vStar X)) := by
    unfold IsCofibrant
    apply can.model.cof_of_llp
    intro E B p hpf hpw u v hsq
    have hllp : HasLLP sSetCat (kq.model.fromInit (vStar X)) (vStarMap p) :=
      kq.model.llp_cof_acycFib (kq.all_cofibrant (vStar X))
        ((can.fib_iff p).mp hpf) ((can.weq_iff p).mp hpw)
    have hsq' : sSetCat.comp (kq.model.fromInit (vStar E)) (vStarMap p) =
        sSetCat.comp (kq.model.fromInit (vStar X)) (vAdjunction.toRight v) :=
      (kq.model.fromInit_uniq (vStar B) _).trans (kq.model.fromInit_uniq (vStar B) _).symm
    rcases hllp (kq.model.fromInit (vStar E)) (vAdjunction.toRight v) hsq' with ⟨h, _, h2⟩
    refine ⟨adj_toLeft_def vAdjunction h, ?_, ?_⟩
    · exact (can.model.fromInit_uniq E _).trans (can.model.fromInit_uniq E u).symm
    · exact adj_toLeft_comp vAdjunction h p v h2
  have hcou_weq : setup.serre.weq (setup.natReal.map (vCounit X)) :=
    ken_brown_sigma hLQ hvX_cof hXc (vCounit X) (vCounit_weq kq can X)
  rcases natReal_vShriek_iso_classical kq setup (vStar X) with ⟨hom, inv, hhi, hih, htoR⟩
  have hinv_weq : setup.serre.weq inv := weq_of_iso setup.serre inv hom hih hhi
  have hcompat_weq : kq.model.weq (setup.singCompat.hom Y) :=
    weq_of_iso kq.model (setup.singCompat.hom Y) (setup.singCompat.inv Y)
      (setup.singCompat.hom_inv Y) (setup.singCompat.inv_hom Y)
  have hcl_iff : setup.serre.weq (setup.topCat.comp inv (setup.topCat.comp (setup.natReal.map (vCounit X)) f)) ↔
      kq.model.weq (setup.classicalAdj.toRight
        (setup.topCat.comp inv (setup.topCat.comp (setup.natReal.map (vCounit X)) f))) :=
    setup.classicalQE.2 (vStar X) Y (kq.all_cofibrant _) hYf _
  have hright_eq : setup.classicalAdj.toRight
      (setup.topCat.comp inv (setup.topCat.comp (setup.natReal.map (vCounit X)) f)) =
      sSetCat.comp (vStarMap (setup.natAdj.toRight f)) (setup.singCompat.hom Y) := by
    rw [htoR]
    have hnat : setup.natAdj.toRight (setup.topCat.comp (setup.natReal.map (vCounit X)) f) =
        sigmaSetCat.comp (vCounit X) (setup.natAdj.toRight f) := by
      have h0 := adj_toRight_nat setup.natAdj (vCounit X) f (setup.topCat.id Y)
      rw [setup.topCat.comp_id, setup.symSing.map_id] at h0
      exact h0
    have hstep1 := congrArg
      (fun φ => sSetCat.comp (vAdjunction.unit (vStar X)) (sSetCat.comp (vStarFunctor.map φ) (setup.singCompat.hom Y)))
      hnat
    have htri : sSetCat.comp (vUnit (vStar X)) (vStarMap (vCounit X)) = sSetCat.id (vStar X) :=
      vAdjunction.right_triangle X
    have hstep2 : sSetCat.comp (vUnit (vStar X)) (vStarMap (sigmaSetCat.comp (vCounit X) (setup.natAdj.toRight f))) =
        vStarMap (setup.natAdj.toRight f) := by
      change sSetCat.comp (sSetCat.comp (vUnit (vStar X)) (vStarMap (vCounit X))) (vStarMap (setup.natAdj.toRight f)) = _
      rw [htri]; rfl
    exact hstep1.trans (congrArg (fun φ => sSetCat.comp φ (setup.singCompat.hom Y)) hstep2)
  rw [hright_eq] at hcl_iff
  constructor
  · intro hf
    have h1 : setup.serre.weq (setup.topCat.comp inv (setup.topCat.comp (setup.natReal.map (vCounit X)) f)) :=
      setup.serre.weq_comp hinv_weq (setup.serre.weq_comp hcou_weq hf)
    have h2 : kq.model.weq (sSetCat.comp (vStarMap (setup.natAdj.toRight f)) (setup.singCompat.hom Y)) :=
      hcl_iff.mp h1
    exact (can.weq_iff _).mpr (kq.model.weq_of_comp_left h2 hcompat_weq)
  · intro hg
    have h2 : kq.model.weq (sSetCat.comp (vStarMap (setup.natAdj.toRight f)) (setup.singCompat.hom Y)) :=
      kq.model.weq_comp ((can.weq_iff _).mp hg) hcompat_weq
    have h1 : setup.serre.weq (setup.topCat.comp inv (setup.topCat.comp (setup.natReal.map (vCounit X)) f)) :=
      hcl_iff.mpr h2
    have h3 : setup.serre.weq (setup.topCat.comp (setup.natReal.map (vCounit X)) f) :=
      setup.serre.weq_of_comp_right h1 hinv_weq
    exact setup.serre.weq_of_comp_right h3 hcou_weq

/-! ### Part 4: Question 3 (NO) and Question 2 (NO) -/

private def vStarSigma1ModSwap_to_BZ2 : SSetHom (vStar Sigma1ModSwap) BZ2 where
  app := fun n =>
    Quot.lift (fun f => ⟨fun i => decide (f i ≠ f ⟨0, Nat.zero_lt_succ n⟩), by simp⟩)
      (fun f g h => by
        apply Subtype.ext
        funext i
        rw [h]
        dsimp only
        have hswap : ∀ x y : Fin 2, (swapFin2 x ≠ swapFin2 y) ↔ (x ≠ y) := by
          intro x y
          cases x with | mk xv hx =>
          cases y with | mk yv hy =>
          have hx' : xv = 0 ∨ xv = 1 := by omega
          have hy' : yv = 0 ∨ yv = 1 := by omega
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [swapFin2]
        simp only [decide_eq_decide]
        exact (hswap (f i) (f ⟨0, Nat.zero_lt_succ n⟩)).symm)
  natural := fun {m n} α x => by
    induction x using Quot.ind with
    | _ f =>
      apply Subtype.ext
      funext i
      show decide (f (α.fn i) ≠ f (α.fn ⟨0, Nat.zero_lt_succ m⟩)) =
        Bool.xor (decide (f (α.fn i) ≠ f ⟨0, Nat.zero_lt_succ n⟩))
          (decide (f (α.fn ⟨0, Nat.zero_lt_succ m⟩) ≠ f ⟨0, Nat.zero_lt_succ n⟩))
      generalize f (α.fn i) = a
      generalize f (α.fn ⟨0, Nat.zero_lt_succ m⟩) = b
      generalize f ⟨0, Nat.zero_lt_succ n⟩ = c
      cases a with | mk av ha =>
      cases b with | mk bv hb =>
      cases c with | mk cv hc =>
      have ha' : av = 0 ∨ av = 1 := by omega
      have hb' : bv = 0 ∨ bv = 1 := by omega
      have hc' : cv = 0 ∨ cv = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;> simp

private def bz2_to_vStarSigma1ModSwap : SSetHom BZ2 (vStar Sigma1ModSwap) where
  app := fun _ g => Quot.mk _ (fun i => if g.val i then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  natural := fun {m n} α g => by
    change Quot.mk _ (fun i => if Bool.xor (g.val (α.fn i)) (g.val (α.fn ⟨0, Nat.zero_lt_succ m⟩))
        then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) =
      Quot.mk _ (fun i => if g.val (α.fn i) then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩)
    cases h0 : g.val (α.fn ⟨0, Nat.zero_lt_succ m⟩)
    · congr 1; funext i; cases g.val (α.fn i) <;> rfl
    · apply (Quot.sound (r := @SwapRel m) _).symm
      funext i
      cases hgi : g.val (α.fn i) <;> simp [hgi, swapFin2]

private lemma vStarSigma1ModSwap_iso_BZ2 :
    sSetCat.comp vStarSigma1ModSwap_to_BZ2 bz2_to_vStarSigma1ModSwap = sSetCat.id _ ∧
    sSetCat.comp bz2_to_vStarSigma1ModSwap vStarSigma1ModSwap_to_BZ2 = sSetCat.id _ := by
  constructor
  · have happ : (sSetCat.comp vStarSigma1ModSwap_to_BZ2 bz2_to_vStarSigma1ModSwap).app =
        (sSetCat.id (vStar Sigma1ModSwap)).app := by
      funext n x
      induction x using Quot.ind with
      | _ f =>
        change Quot.mk _ (fun i => if decide (f i ≠ f ⟨0, Nat.zero_lt_succ n⟩)
            then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) = Quot.mk _ f
        cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ with
        | mk v hv =>
          have hv' : v = 0 ∨ v = 1 := by omega
          rcases hv' with rfl | rfl
          · congr 1; funext i
            cases hfi : f i with
            | mk w hw =>
              have hw' : w = 0 ∨ w = 1 := by omega
              rcases hw' with rfl | rfl <;> simp
          · apply (Quot.sound (r := @SwapRel n) _).symm
            funext i
            cases hfi : f i with
            | mk w hw =>
              have hw' : w = 0 ∨ w = 1 := by omega
              rcases hw' with rfl | rfl <;> simp [swapFin2]
    exact (SSetHom.mk.injEq _ _ _ _).mpr happ
  · have happ : (sSetCat.comp bz2_to_vStarSigma1ModSwap vStarSigma1ModSwap_to_BZ2).app =
        (sSetCat.id BZ2).app := by
      funext n g
      apply Subtype.ext
      funext i
      show decide ((if g.val i then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) ≠
        (if g.val ⟨0, Nat.zero_lt_succ n⟩ then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩)) = g.val i
      rw [g.property]
      cases g.val i <;> decide
    exact (SSetHom.mk.injEq _ _ _ _).mpr happ

private lemma vStarSigma0_isKan : IsKanComplex (vStar Sigma0) :=
  ⟨fun _ _ => ⟨(), fun _ _ => rfl⟩, fun _ _ _ => ⟨(), fun _ _ => rfl⟩⟩

private lemma sigmaToTerm_not_weq (kq : KanQuillenStructure) :
    ¬ kq.model.weq (vStarMap (sigmaToTerm Sigma1ModSwap)) := by
  intro hw
  have hiso : kq.model.weq bz2_to_vStarSigma1ModSwap :=
    weq_of_iso kq.model bz2_to_vStarSigma1ModSwap vStarSigma1ModSwap_to_BZ2
      vStarSigma1ModSwap_iso_BZ2.2 vStarSigma1ModSwap_iso_BZ2.1
  have hw' : kq.model.weq (sSetCat.comp bz2_to_vStarSigma1ModSwap (vStarMap (sigmaToTerm Sigma1ModSwap))) :=
    kq.model.weq_comp hiso hw
  rcases bz2_pi1_nontrivial with ⟨a, b, hab⟩
  have hmap_eq : KanPi1.map (sSetCat.comp bz2_to_vStarSigma1ModSwap (vStarMap (sigmaToTerm Sigma1ModSwap)))
      BZ2.basepoint a =
      KanPi1.map (sSetCat.comp bz2_to_vStarSigma1ModSwap (vStarMap (sigmaToTerm Sigma1ModSwap)))
      BZ2.basepoint b := by
    induction a using Quot.ind with
    | _ e1 =>
      induction b using Quot.ind with
      | _ e2 => rfl
  exact hab (kq.weq_kan_pi1_inj _ bz2_isKan vStarSigma0_isKan hw' BZ2.basepoint a b hmap_eq)

private lemma vCounit_Sigma0_iso :
    ∃ inv : SigmaSetHom Sigma0 (vShriek (vStar Sigma0)),
      sigmaSetCat.comp (vCounit Sigma0) inv = sigmaSetCat.id _ ∧
      sigmaSetCat.comp inv (vCounit Sigma0) = sigmaSetCat.id _ := by
  let inv : SigmaSetHom Sigma0 (vShriek (vStar Sigma0)) :=
    { app := fun n _ => Quot.mk (KanRel (vStar Sigma0) n) ⟨0, fun _ => ⟨0, Nat.zero_lt_succ 0⟩, ()⟩
      natural := fun _ _ => rfl }
  refine ⟨inv, ?_, rfl⟩
  have happ : (sigmaSetCat.comp (vCounit Sigma0) inv).app = (sigmaSetCat.id (vShriek (vStar Sigma0))).app := by
    funext n x
    induction x using Quot.ind with
    | _ g =>
      -- g : KanGen (vStar Sigma0) n
      -- Relate g to ⟨0, const 0, ()⟩ via DeltaHom g.deg 0
      let f0 : DeltaHom g.deg 0 := ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, fun _ _ _ => Nat.le_refl 0⟩
      have hrel := KanRel.step (A := vStar Sigma0) (n := n) g.hom f0 ()
      exact Quot.sound hrel
  exact (SigmaSetHom.mk.injEq _ _ _ _).mpr happ

private lemma natReal_vCounit_not_weq (kq : KanQuillenStructure)
    (can : CanonicalSigmaStructure kq) (setup : NaturalRealizationSetup kq) :
    ¬ setup.serre.weq (setup.natReal.map (vCounit Sigma1ModSwap)) := by
  intro hweq
  have hQE := natReal_isQuillenEquiv kq can setup
  rcases setup.serre.factor_acycCof_fib (setup.serre.toTerm (setup.natReal.obj Sigma0)) with ⟨R, r, p, _, hrw, hpf, _⟩
  have hRf : IsFibrant setup.serre R := by
    unfold IsFibrant
    rw [setup.serre.toTerm_uniq R p] at hpf
    exact hpf
  -- v!(v*(Sigma1ModSwap)) and v!(v*(Sigma0)) are cofibrant in can.model
  have mkCof : ∀ A : SSet, IsCofibrant can.model (vShriek A) := fun A => by
    apply can.model.cof_of_llp
    intro E B q hqf hqw u v hsq
    have hllp := kq.model.llp_cof_acycFib (kq.all_cofibrant A) ((can.fib_iff q).mp hqf) ((can.weq_iff q).mp hqw)
    have hsq' : sSetCat.comp (kq.model.fromInit (vStar E)) (vStarMap q) =
        sSetCat.comp (kq.model.fromInit A) (vAdjunction.toRight v) :=
      (kq.model.fromInit_uniq (vStar B) _).trans (kq.model.fromInit_uniq (vStar B) _).symm
    rcases hllp (kq.model.fromInit (vStar E)) (vAdjunction.toRight v) hsq' with ⟨h, _, h2⟩
    refine ⟨adj_toLeft_def vAdjunction h,
      (can.model.fromInit_uniq E _).trans (can.model.fromInit_uniq E u).symm,
      adj_toLeft_comp vAdjunction h q v h2⟩
  rcases vCounit_Sigma0_iso with ⟨inv0, h01, h02⟩
  have hcou0_weq : setup.serre.weq (setup.natReal.map (vCounit Sigma0)) :=
    weq_of_iso setup.serre (setup.natReal.map (vCounit Sigma0)) (setup.natReal.map inv0)
      (by
        have hmc := setup.natReal.map_comp (vCounit Sigma0) inv0
        rw [← hmc, h01]; exact setup.natReal.map_id _)
      (by
        have hmc := setup.natReal.map_comp inv0 (vCounit Sigma0)
        rw [← hmc, h02]; exact setup.natReal.map_id _)
  have hr0_weq : can.model.weq (setup.natAdj.toRight (setup.topCat.comp (setup.natReal.map (vCounit Sigma0)) r)) :=
    (hQE.2 _ R (mkCof _) hRf _).mp (setup.serre.weq_comp hcou0_weq hrw)
  have hX_top : setup.serre.weq (setup.topCat.comp (setup.natReal.map (sigmaToTerm (vShriek (vStar Sigma1ModSwap)))) r) := by
    have hcomp : sigmaToTerm (vShriek (vStar Sigma1ModSwap)) =
        sigmaSetCat.comp (vCounit Sigma1ModSwap) (sigmaToTerm Sigma1ModSwap) := rfl
    have hmc := setup.natReal.map_comp (vCounit Sigma1ModSwap) (sigmaToTerm Sigma1ModSwap)
    rw [hcomp, hmc, setup.topCat.comp_assoc]
    exact setup.serre.weq_comp hweq (setup.serre.weq_comp setup.quotSimplexContractible hrw)
  have hX_weq : can.model.weq (setup.natAdj.toRight (setup.topCat.comp (setup.natReal.map (sigmaToTerm (vShriek (vStar Sigma1ModSwap)))) r)) :=
    (hQE.2 _ R (mkCof _) hRf _).mp hX_top
  -- Factor through v!(v*(Sigma0))
  have h1 : sigmaToTerm (vShriek (vStar Sigma1ModSwap)) =
      sigmaSetCat.comp (sigmaSetCat.comp (sigmaToTerm (vShriek (vStar Sigma1ModSwap))) inv0) (vCounit Sigma0) := rfl
  have hfac : setup.natAdj.toRight (setup.topCat.comp (setup.natReal.map (sigmaToTerm (vShriek (vStar Sigma1ModSwap)))) r) =
      sigmaSetCat.comp (sigmaSetCat.comp (sigmaToTerm (vShriek (vStar Sigma1ModSwap))) inv0)
        (setup.natAdj.toRight (setup.topCat.comp (setup.natReal.map (vCounit Sigma0)) r)) := by
    have hmc := setup.natReal.map_comp (sigmaSetCat.comp (sigmaToTerm (vShriek (vStar Sigma1ModSwap))) inv0) (vCounit Sigma0)
    have h2 : setup.topCat.comp (setup.natReal.map (sigmaToTerm (vShriek (vStar Sigma1ModSwap)))) r =
        setup.topCat.comp (setup.natReal.map (sigmaSetCat.comp (sigmaToTerm (vShriek (vStar Sigma1ModSwap))) inv0))
          (setup.topCat.comp (setup.natReal.map (vCounit Sigma0)) r) := by
      have h0 := congrArg (fun φ => setup.topCat.comp (setup.natReal.map φ) r) h1
      rw [hmc, setup.topCat.comp_assoc] at h0
      exact h0
    rw [h2]
    have hnat := adj_toRight_nat setup.natAdj
      (sigmaSetCat.comp (sigmaToTerm (vShriek (vStar Sigma1ModSwap))) inv0)
      (setup.topCat.comp (setup.natReal.map (vCounit Sigma0)) r) (setup.topCat.id R)
    rw [setup.topCat.comp_id, setup.symSing.map_id] at hnat
    exact hnat
  rw [hfac] at hX_weq
  have hterm_inv_weq : can.model.weq (sigmaSetCat.comp (sigmaToTerm (vShriek (vStar Sigma1ModSwap))) inv0) :=
    can.model.weq_of_comp_left hX_weq hr0_weq
  have hcou0_can_weq : can.model.weq (vCounit Sigma0) := weq_of_iso can.model (vCounit Sigma0) inv0 h01 h02
  have hterm_v_weq : can.model.weq (sigmaToTerm (vShriek (vStar Sigma1ModSwap))) := by
    rw [h1]
    exact can.model.weq_comp hterm_inv_weq hcou0_can_weq
  have hterm_weq : can.model.weq (sigmaToTerm Sigma1ModSwap) :=
    can.model.weq_of_comp_right hterm_v_weq (vCounit_weq kq can Sigma1ModSwap)
  exact sigmaToTerm_not_weq kq ((can.weq_iff _).mp hterm_weq)

private lemma cisinski_all_cofibrant (kq : KanQuillenStructure)
    (cis : CisinskiSigmaStructure kq) (X : SigmaSet) : IsCofibrant cis.model X := by
  unfold IsCofibrant
  refine (cis.cof_iff (cis.model.fromInit X)).mpr ?_
  intro n x₁ x₂ _
  -- cis.model.init is initial in sigmaSetCat, so (cis.model.init).obj n is empty!
  let emptySigma : SigmaSet :=
    { obj := fun _ => Empty
      map := fun _ e => e.elim
      map_id := fun e => e.elim
      map_comp := fun _ _ e => e.elim }
  exact ((cis.model.fromInit emptySigma).app n x₁).elim

private lemma cisinski_not_leftQuillen (kq : KanQuillenStructure)
    (can : CanonicalSigmaStructure kq)
    (cis : CisinskiSigmaStructure kq)
    (setup : NaturalRealizationSetup kq) :
    ¬ IsLeftQuillen cis.model setup.serre setup.natReal setup.symSing setup.natAdj := by
  intro hLQ
  have hweq_cis : cis.model.weq (vCounit Sigma1ModSwap) :=
    (cis.weq_iff _).mpr ((can.weq_iff _).mp (vCounit_weq kq can Sigma1ModSwap))
  have hnat_weq : setup.serre.weq (setup.natReal.map (vCounit Sigma1ModSwap)) :=
    ken_brown_sigma hLQ (cisinski_all_cofibrant kq cis _) (cisinski_all_cofibrant kq cis _)
      (vCounit Sigma1ModSwap) hweq_cis
  exact natReal_vCounit_not_weq kq can setup hnat_weq

end OMA.P_mo_323801

theorem OMA.solution : type_of% @OMA.S_mo_323801.main := by
  refine ⟨⟨OMA.P_mo_323801.bz2_isKan, OMA.P_mo_323801.bz2_pi1_nontrivial⟩,
    fun kq can cis setup => ?_⟩
  have hQ1 := OMA.P_mo_323801.natReal_isQuillenEquiv kq can setup
  have hcou := OMA.P_mo_323801.vCounit_weq kq can OMA.S_mo_323801.Sigma1ModSwap
  have hnot := OMA.P_mo_323801.natReal_vCounit_not_weq kq can setup
  have hcis := OMA.P_mo_323801.cisinski_not_leftQuillen kq can cis setup
  exact ⟨hQ1, ⟨hcou, hnot⟩, fun hall => hnot (hall _ _ _ hcou), hcis, fun hQE => hcis hQE.1⟩

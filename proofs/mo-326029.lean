import OMAStatements.S_mo_326029

namespace OMA.S_mo_326029_Proof

open OMA.S_mo_326029

/-! ### Helper extensionality lemmas -/

private lemma monoMap_ext {m n : Nat} {f g : MonoMap m n} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

private lemma ssetHom_ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ n x, f.toFun n x = g.toFun n x) : f = g := by
  cases f with | mk tf nf =>
    cases g with | mk tg ng =>
      have hfn : tf = tg := funext fun n => funext fun x => h n x
      subst hfn
      rfl

private lemma nerveSimplex_ext {P : Poset} {n : Nat} {s t : NerveSimplex P n}
    (h : ∀ i, s.vertex i = t.vertex i) : s = t := by
  cases s with | mk vs ms =>
    cases t with | mk vt mt =>
      have hv : vs = vt := funext h
      subst hv
      rfl

private lemma limSimplex_ext {F : InvTower} {k : Nat} {x y : LimSimplex F k}
    (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x with | mk vx cx =>
    cases y with | mk vy cy =>
      have hv : vx = vy := funext h
      subst hv
      rfl

private lemma nonemptySubset_ext {n : Nat} {s t : NonemptySubset n}
    (h : ∀ i, s.mem i = t.mem i) : s = t := by
  cases s with | mk sm sne =>
    cases t with | mk tm tne =>
      have hm : sm = tm := funext h
      subst hm
      rfl

/-! ### Part A: Every nerve of a poset is a quasi-category, and every poset map induces a Joyal fibration -/

private lemma faceMono_apply_lt {m : Nat} (j : Fin (m + 2)) (i : Fin (m + 1)) (h : i.val < j.val) :
    (faceMono j).toFun i = ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩ := by
  dsimp [faceMono]
  rw [if_pos h]

private lemma faceMono_apply_ge {m : Nat} (j : Fin (m + 2)) (i : Fin (m + 1)) (h : ¬ i.val < j.val) :
    (faceMono j).toFun i = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
  dsimp [faceMono]
  rw [if_neg h]

private lemma nerve_innerHorn_vertex_compat {P : Poset} {m : Nat} {i : Fin (m + 3)}
    (h : InnerHorn (nerve P) m i) (a b : Fin (m + 3)) (ha : a ≠ i) (hb : b ≠ i)
    (k : Fin (m + 3)) (hka : k ≠ a) (hkb : k ≠ b) :
    (h.faces a ha).vertex ⟨if k.val < a.val then k.val else k.val - 1, by
      split
      · omega
      · have := k.isLt; have : k.val ≠ a.val := fun heq => hka (Fin.ext heq); omega⟩ =
    (h.faces b hb).vertex ⟨if k.val < b.val then k.val else k.val - 1, by
      split
      · omega
      · have := k.isLt; have : k.val ≠ b.val := fun heq => hkb (Fin.ext heq); omega⟩ := by
  have hlt_case : ∀ (a b : Fin (m + 3)) (hab : a.val < b.val) (ha : a ≠ i) (hb : b ≠ i)
      (hka : k ≠ a) (hkb : k ≠ b),
      (h.faces a ha).vertex ⟨if k.val < a.val then k.val else k.val - 1, by
        split <;> (have := k.isLt; have : k.val ≠ a.val := fun heq => hka (Fin.ext heq); omega)⟩ =
      (h.faces b hb).vertex ⟨if k.val < b.val then k.val else k.val - 1, by
        split <;> (have := k.isLt; have : k.val ≠ b.val := fun heq => hkb (Fin.ext heq); omega)⟩ := by
    intro a b hab ha hb hka hkb
    have hcomp := h.compat a b hab ha hb
    have hka' : k.val ≠ a.val := fun heq => hka (Fin.ext heq)
    have hkb' : k.val ≠ b.val := fun heq => hkb (Fin.ext heq)
    let r : Nat := if k.val < a.val then k.val else if k.val < b.val then k.val - 1 else k.val - 2
    have hr : r < m + 1 := by
      dsimp only [r]
      split
      · omega
      · split
        · omega
        · have := k.isLt; omega
    have hv := congrArg (fun s : NerveSimplex P m => s.vertex ⟨r, hr⟩) hcomp
    dsimp [nerve, faceMono] at hv
    symm
    refine Eq.trans ?_ (Eq.trans hv ?_)
    · congr 1; apply Fin.ext; dsimp only [r]
      by_cases h1 : k.val < a.val
      · have h2 : k.val < b.val := by omega
        simp [h1, h2]
      · by_cases h2 : k.val < b.val
        · have h3 : ¬ (k.val - 1 < a.val) := by omega
          simp [h1, h2, h3]; omega
        · have h3 : ¬ (k.val - 2 < a.val) := by omega
          simp [h1, h2, h3]; omega
    · congr 1; apply Fin.ext; dsimp only [r]
      by_cases h1 : k.val < a.val
      · have h2 : k.val < b.val - 1 := by omega
        simp [h1, h2]
      · by_cases h2 : k.val < b.val
        · have h3 : k.val - 1 < b.val - 1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (k.val - 2 < b.val - 1) := by omega
          simp [h1, h2, h3]; omega
  by_cases hab : a.val < b.val
  · exact hlt_case a b hab ha hb hka hkb
  · by_cases hba : b.val < a.val
    · exact (hlt_case b a hba hb ha hkb hka).symm
    · have heq : a = b := Fin.ext (by omega)
      subst heq
      rfl

private def nerve_innerHorn_filler {P : Poset} {m : Nat} {i : Fin (m + 3)}
    (h : InnerHorn (nerve P) m i) : NerveSimplex P (m + 2) where
  vertex := fun k =>
    if hk : k.val < m + 2 then
      (h.faces ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_high; omega)).vertex ⟨k.val, hk⟩
    else
      (h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_low; omega)).vertex ⟨k.val - 1, by have := k.isLt; omega⟩
  mono := by
    have h_eq : ∀ (j : Fin (m + 3)) (hj : j ≠ i) (k : Fin (m + 3)) (hkj : k ≠ j),
        (if hk : k.val < m + 2 then
          (h.faces ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_high; omega)).vertex ⟨k.val, hk⟩
        else
          (h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_low; omega)).vertex ⟨k.val - 1, by have := k.isLt; omega⟩) =
        (h.faces j hj).vertex ⟨if k.val < j.val then k.val else k.val - 1, by
          split <;> (have := k.isLt; have : k.val ≠ j.val := fun heq => hkj (Fin.ext heq); omega)⟩ := by
      intro j hj k hkj
      by_cases hk : k.val < m + 2
      · rw [dif_pos hk]
        have hkm : k ≠ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have hc := nerve_innerHorn_vertex_compat h ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ j
          (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_high; omega) hj k hkm hkj
        simpa [hk] using hc
      · rw [dif_neg hk]
        have hk0 : k ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have hc := nerve_innerHorn_vertex_compat h ⟨0, Nat.zero_lt_succ (m + 2)⟩ j
          (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_low; omega) hj k hk0 hkj
        have hnot0 : ¬ (k.val < 0) := Nat.not_lt_zero _
        simpa [hnot0] using hc
    intro a b hab
    by_cases hbm : b.val < m + 2
    · have ham : a.val < m + 2 := by omega
      rw [dif_pos ham, dif_pos hbm]
      exact (h.faces ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ _).mono hab
    · by_cases ha0 : 0 < a.val
      · have ha' : a ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have hb' : b ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have h0ne : (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)) ≠ i := by
          intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_low; omega
        rw [h_eq ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne a ha',
            h_eq ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne b hb']
        apply (h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne).mono
        have hna : ¬ (a.val < 0) := Nat.not_lt_zero _
        have hnb : ¬ (b.val < 0) := Nat.not_lt_zero _
        simp only [hna, hnb, ↓reduceIte]
        omega
      · -- a = 0 and b = m + 2; use transitivity through i (0 < i < m + 2)
        have h0ne : (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)) ≠ i := by
          intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_low; omega
        have hmne : (⟨m + 2, Nat.lt_succ_self (m + 2)⟩ : Fin (m + 3)) ≠ i := by
          intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_high; omega
        let v : Fin (m + 3) → P.carrier := fun k =>
          if hk : k.val < m + 2 then
            (h.faces ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hmne).vertex ⟨k.val, hk⟩
          else
            (h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne).vertex ⟨k.val - 1, by have := k.isLt; omega⟩
        have h1 : P.le (v a) (v i) := by
          dsimp only [v]
          have ham : a.val < m + 2 := by omega
          have him : i.val < m + 2 := h.inner_high
          rw [dif_pos ham, dif_pos him]
          exact (h.faces ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hmne).mono (by dsimp only; omega)
        have h2 : P.le (v i) (v b) := by
          dsimp only [v]
          have hi0 : i ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩ := h0ne.symm
          have hb0 : b ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          rw [h_eq ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne i hi0,
              h_eq ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne b hb0]
          apply (h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne).mono
          have hni : ¬ (i.val < 0) := Nat.not_lt_zero _
          have hnb : ¬ (b.val < 0) := Nat.not_lt_zero _
          simp only [hni, hnb, ↓reduceIte]
          have := h.inner_high
          omega
        exact P.le_trans h1 h2

private lemma nerve_innerHorn_filler_faces {P : Poset} {m : Nat} {i : Fin (m + 3)}
    (h : InnerHorn (nerve P) m i) (j : Fin (m + 3)) (hj : j ≠ i) :
    (nerve P).map (faceMono j) (nerve_innerHorn_filler h) = h.faces j hj := by
  apply nerveSimplex_ext
  intro r
  dsimp [nerve, nerve_innerHorn_filler]
  let k := (faceMono j).toFun r
  have hkj : k ≠ j := by
    dsimp [k, faceMono]
    intro heq
    have hv := congrArg Fin.val heq
    split at hv <;> (dsimp only at hv; omega)
  have hr_eq : (if k.val < j.val then k.val else k.val - 1) = r.val := by
    dsimp [k, faceMono]
    by_cases hlt : r.val < j.val
    · simp [hlt]
    · have hge : ¬ (r.val + 1 < j.val) := by omega
      simp [hlt, hge]
  by_cases hk : k.val < m + 2
  · rw [dif_pos hk]
    have hkm : k ≠ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have hc := nerve_innerHorn_vertex_compat h ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ j
      (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_high; omega) hj k hkm hkj
    refine Eq.trans ?_ (Eq.trans hc ?_)
    · congr 1; apply Fin.ext; simp [hk]; rfl
    · congr 1; apply Fin.ext; exact hr_eq
  · rw [dif_neg hk]
    have hk0 : k ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have hc := nerve_innerHorn_vertex_compat h ⟨0, Nat.zero_lt_succ (m + 2)⟩ j
      (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_low; omega) hj k hk0 hkj
    have hnot0 : ¬ (k.val < 0) := Nat.not_lt_zero _
    refine Eq.trans ?_ (Eq.trans hc ?_)
    · congr 1
    · congr 1; apply Fin.ext; exact hr_eq

private lemma nerve_isQuasiCategory (P : Poset) : IsQuasiCategory (nerve P) := by
  intro m i h
  exact ⟨nerve_innerHorn_filler h, nerve_innerHorn_filler_faces h⟩

private lemma nerve_isIso1_eq {P : Poset} (e : (nerve P).obj 1) (he : IsIso1 (nerve P) e) :
    e.vertex ⟨1, by decide⟩ = e.vertex ⟨0, by decide⟩ := by
  rcases he with ⟨e', α, _, hα2, _, hα1, _, _, _⟩
  have hv0 : α.vertex ⟨0, by decide⟩ = e.vertex ⟨0, by decide⟩ := by
    have := congrArg (fun s : NerveSimplex P 1 => s.vertex ⟨0, by decide⟩) hα2
    exact this
  have hv1 : α.vertex ⟨1, by decide⟩ = e.vertex ⟨1, by decide⟩ := by
    have := congrArg (fun s : NerveSimplex P 1 => s.vertex ⟨1, by decide⟩) hα2
    exact this
  have hv2 : α.vertex ⟨2, by decide⟩ = e.vertex ⟨0, by decide⟩ := by
    have := congrArg (fun s : NerveSimplex P 1 => s.vertex ⟨1, by decide⟩) hα1
    exact this
  have hle1 : P.le (e.vertex ⟨0, by decide⟩) (e.vertex ⟨1, by decide⟩) :=
    e.mono (by decide)
  have hle2 : P.le (e.vertex ⟨1, by decide⟩) (e.vertex ⟨0, by decide⟩) := by
    rw [← hv1, ← hv2]
    exact α.mono (by decide)
  exact P.le_antisymm hle2 hle1

private lemma nerveMap_isJoyalFibration {P Q : Poset} (φ : PosetHom P Q) :
    IsJoyalFibration (nerveMap φ) := by
  constructor
  · intro m i h (τ : NerveSimplex Q (m + 2)) hτ
    refine ⟨nerve_innerHorn_filler h, ?_, nerve_innerHorn_filler_faces h⟩
    apply nerveSimplex_ext
    intro k
    by_cases hk : k.val < m + 2
    · have hne : (⟨m + 2, Nat.lt_succ_self (m + 2)⟩ : Fin (m + 3)) ≠ i := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_high; omega
      have hf := hτ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hne
      have hv := congrArg (fun s : NerveSimplex Q (m + 1) => s.vertex ⟨k.val, hk⟩) hf
      dsimp [nerve, nerveMap, faceMono, nerve_innerHorn_filler] at hv ⊢
      rw [dif_pos hk, ← hv]
      simp [hk]
    · have hne : (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)) ≠ i := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := h.inner_low; omega
      have hf := hτ ⟨0, Nat.zero_lt_succ (m + 2)⟩ hne
      have hk1 : k.val - 1 < m + 2 := by have := k.isLt; omega
      have hv := congrArg (fun s : NerveSimplex Q (m + 1) => s.vertex ⟨k.val - 1, hk1⟩) hf
      dsimp [nerve, nerveMap, faceMono, nerve_innerHorn_filler] at hv ⊢
      rw [dif_neg hk, ← hv]
      congr 1; apply Fin.ext; dsimp only; omega
  · intro x e he hsrc
    have heq := nerve_isIso1_eq e he
    let eLift : (nerve P).obj 1 :=
      { vertex := fun _ => x.vertex ⟨0, by decide⟩
        mono := fun _ => P.le_refl _ }
    let αLift : (nerve P).obj 2 :=
      { vertex := fun _ => x.vertex ⟨0, by decide⟩
        mono := fun _ => P.le_refl _ }
    refine ⟨eLift, ⟨eLift, αLift, αLift, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · apply nerveSimplex_ext
      intro i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi; rfl
    · apply nerveSimplex_ext
      intro i
      have hv0 : e.vertex ⟨0, by decide⟩ = φ.toFun (x.vertex ⟨0, by decide⟩) := by
        have := congrArg (fun s : NerveSimplex Q 0 => s.vertex ⟨0, by decide⟩) hsrc
        exact this
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact hv0.symm
      | 1, _ => exact (heq.trans hv0).symm

/-! ### Part B: `π₀`-invariance of `X → Ex^∞(X)` -/

private def sdZeroSimplex (k : Nat) : (Sd 0).obj k where
  vertex := fun _ => ⟨fun _ => true, ⟨⟨0, by decide⟩, rfl⟩⟩
  mono := fun _ _ h => h

private lemma sdZero_unique {k : Nat} (s : (Sd 0).obj k) : s = sdZeroSimplex k := by
  apply nerveSimplex_ext
  intro i
  apply nonemptySubset_ext
  intro j
  have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
  subst hj
  rcases (s.vertex i).nonempty with ⟨a, ha⟩
  have ha0 : a = ⟨0, by decide⟩ := Fin.ext (by have := a.isLt; omega)
  subst ha0
  exact ha

private def exEval0 {X : SSet} (φ : (Ex X).obj 0) : X.obj 0 :=
  φ.toFun 0 (sdZeroSimplex 0)

private lemma exEval0_unit {X : SSet} (x : X.obj 0) :
    exEval0 ((exUnit X).toFun 0 x) = x := by
  dsimp [exEval0, exUnit]
  have hm : ({ toFun := fun i => (lastVertex ((sdZeroSimplex 0).vertex i)).val,
               mono := fun h => (lastVertex _).property.2 _ ((sdZeroSimplex 0).mono h _ (lastVertex _).property.1) } : MonoMap 0 0) =
      monoId 0 := by
    apply monoMap_ext
    funext i
    apply Fin.ext
    have hi := i.isLt
    have hlv := (lastVertex ((sdZeroSimplex 0).vertex i)).val.isLt
    omega
  rw [hm, X.map_id]

private lemma exUnit_eval0 {X : SSet} (φ : (Ex X).obj 0) :
    (exUnit X).toFun 0 (exEval0 φ) = φ := by
  apply ssetHom_ext
  intro k s
  have hs : s = (Sd 0).map (toZeroMono k) (sdZeroSimplex 0) := sdZero_unique s
  rw [hs, φ.naturality]
  dsimp [exUnit, exEval0]
  congr 1

private def sd1Vert0 : NonemptySubset 1 := ⟨fun i => decide (i.val = 0), ⟨⟨0, by decide⟩, rfl⟩⟩
private def sd1Vert1 : NonemptySubset 1 := ⟨fun i => decide (i.val = 1), ⟨⟨1, by decide⟩, rfl⟩⟩
private def sd1Vert01 : NonemptySubset 1 := ⟨fun _ => true, ⟨⟨0, by decide⟩, rfl⟩⟩

private def sd1Edge0 : (Sd 1).obj 1 where
  vertex := fun i => if i.val = 0 then sd1Vert0 else sd1Vert01
  mono := fun {a b} hab j hj => by
    by_cases hb : b.val = 0
    · have ha : a.val = 0 := by omega
      simp [ha, hb] at hj ⊢; exact hj
    · simp [hb, sd1Vert01]

private def sd1Edge1 : (Sd 1).obj 1 where
  vertex := fun i => if i.val = 0 then sd1Vert1 else sd1Vert01
  mono := fun {a b} hab j hj => by
    by_cases hb : b.val = 0
    · have ha : a.val = 0 := by omega
      simp [ha, hb] at hj ⊢; exact hj
    · simp [hb, sd1Vert01]

private lemma exEval0_edgeRel {X : SSet} {u v : (Ex X).obj 0} (h : EdgeRel (Ex X) u v) :
    Quot.mk (EdgeRel X) (exEval0 u) = Quot.mk (EdgeRel X) (exEval0 v) := by
  rcases h with ⟨e, hu, hv⟩
  have h0 : (SdMap (faceMono ⟨1, by decide⟩)).toFun 0 (sdZeroSimplex 0) =
      (Sd 1).map (faceMono ⟨1, by decide⟩) sd1Edge0 := by
    apply nerveSimplex_ext; intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); subst hi
    apply nonemptySubset_ext; intro j
    rcases j with ⟨j, hj⟩
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
  have h1 : (SdMap (faceMono ⟨0, by decide⟩)).toFun 0 (sdZeroSimplex 0) =
      (Sd 1).map (faceMono ⟨1, by decide⟩) sd1Edge1 := by
    apply nerveSimplex_ext; intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); subst hi
    apply nonemptySubset_ext; intro j
    rcases j with ⟨j, hj⟩
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
  have hmid : (Sd 1).map (faceMono ⟨0, by decide⟩) sd1Edge0 =
      (Sd 1).map (faceMono ⟨0, by decide⟩) sd1Edge1 := by
    apply nerveSimplex_ext; intro i; rfl
  have hu' : exEval0 u = X.map (faceMono ⟨1, by decide⟩) (e.toFun 1 sd1Edge0) := by
    rw [← hu]
    exact (congrArg (e.toFun 0) h0).trans (e.naturality (faceMono ⟨1, by decide⟩) sd1Edge0)
  have hv' : exEval0 v = X.map (faceMono ⟨1, by decide⟩) (e.toFun 1 sd1Edge1) := by
    rw [← hv]
    exact (congrArg (e.toFun 0) h1).trans (e.naturality (faceMono ⟨1, by decide⟩) sd1Edge1)
  have hw0 : X.map (faceMono ⟨0, by decide⟩) (e.toFun 1 sd1Edge0) =
      X.map (faceMono ⟨0, by decide⟩) (e.toFun 1 sd1Edge1) := by
    rw [← e.naturality, ← e.naturality, hmid]
  have hstep1 : Quot.mk (EdgeRel X) (exEval0 u) =
      Quot.mk (EdgeRel X) (X.map (faceMono ⟨0, by decide⟩) (e.toFun 1 sd1Edge0)) :=
    Quot.sound ⟨e.toFun 1 sd1Edge0, hu'.symm, rfl⟩
  have hstep2 : Quot.mk (EdgeRel X) (exEval0 v) =
      Quot.mk (EdgeRel X) (X.map (faceMono ⟨0, by decide⟩) (e.toFun 1 sd1Edge1)) :=
    Quot.sound ⟨e.toFun 1 sd1Edge1, hv'.symm, rfl⟩
  rw [hstep1, hstep2, hw0]

private def exIterEval0 {X : SSet} : (m : Nat) → (ExIter m X).obj 0 → X.obj 0
  | 0, x => x
  | m + 1, φ => exIterEval0 m (exEval0 φ)

private lemma exIterEval0_step {X : SSet} (m : Nat) (x : (ExIter m X).obj 0) :
    exIterEval0 (m + 1) ((exUnit (ExIter m X)).toFun 0 x) = exIterEval0 m x := by
  dsimp [exIterEval0]
  rw [exEval0_unit]

private lemma exIterEval0_edgeRel {X : SSet} :
    ∀ (m : Nat) {u v : (ExIter m X).obj 0},
      EdgeRel (ExIter m X) u v →
      Quot.mk (EdgeRel X) (exIterEval0 m u) = Quot.mk (EdgeRel X) (exIterEval0 m v)
  | 0, _, _, h => Quot.sound h
  | m + 1, u, v, h => by
    have h1 : Quot.mk (EdgeRel (ExIter m X)) (exEval0 u) =
        Quot.mk (EdgeRel (ExIter m X)) (exEval0 v) := exEval0_edgeRel h
    let liftMap : Pi0 (ExIter m X) → Pi0 X :=
      Quot.lift (fun a => Quot.mk (EdgeRel X) (exIterEval0 m a)) (fun _ _ hab => exIterEval0_edgeRel m hab)
    exact congrArg liftMap h1

private def exInfEval0 {X : SSet} : (ExInf X).obj 0 → X.obj 0 :=
  Quot.lift (fun p => exIterEval0 p.1 p.2) (by
    intro a b hab
    cases hab with
    | step k x => exact (exIterEval0_step k x).symm)

private lemma exInfEval0_edgeRel {X : SSet} {u v : (ExInf X).obj 0}
    (h : EdgeRel (ExInf X) u v) :
    Quot.mk (EdgeRel X) (exInfEval0 u) = Quot.mk (EdgeRel X) (exInfEval0 v) := by
  rcases h with ⟨e, hu, hv⟩
  induction e using Quot.ind with
  | _ p =>
    rcases p with ⟨m, em⟩
    rw [← hu, ← hv]
    exact exIterEval0_edgeRel m ⟨em, rfl, rfl⟩

private def pi0ExInfInv (X : SSet) : Pi0 (ExInf X) → Pi0 X :=
  Quot.lift (fun u => Quot.mk (EdgeRel X) (exInfEval0 u)) (fun _ _ h => exInfEval0_edgeRel h)

private lemma exInfUnit_isPi0Bijection (X : SSet) : IsPi0Bijection (exInfUnit X) := by
  have hleft : ∀ a : Pi0 X, pi0ExInfInv X (pi0Map (exInfUnit X) a) = a := by
    intro a
    induction a using Quot.ind with
    | _ x => rfl
  have hright : ∀ b : Pi0 (ExInf X), pi0Map (exInfUnit X) (pi0ExInfInv X b) = b := by
    intro b
    induction b using Quot.ind with
    | _ q =>
      induction q using Quot.ind with
      | _ p =>
        rcases p with ⟨m, x⟩
        have hstep : ∀ (m : Nat) (x : (ExIter m X).obj 0),
            Quot.mk (ExInfRel X 0) ⟨0, exIterEval0 m x⟩ = Quot.mk (ExInfRel X 0) ⟨m, x⟩ := by
          intro m
          induction m with
          | zero => intro x; rfl
          | succ m ih =>
            intro x
            refine (ih (exEval0 x)).trans ?_
            have h1 := Quot.sound (ExInfRel.step m (exEval0 x))
            have h2 : (exUnit (ExIter m X)).toFun 0 (exEval0 x) = x := exUnit_eval0 x
            exact h1.trans (congrArg (fun z => Quot.mk (ExInfRel X 0) ⟨m + 1, z⟩) h2)
        change Quot.mk (EdgeRel (ExInf X)) (Quot.mk (ExInfRel X 0) ⟨0, exIterEval0 m x⟩) =
          Quot.mk (EdgeRel (ExInf X)) (Quot.mk (ExInfRel X 0) ⟨m, x⟩)
        rw [hstep m x]
  exact ⟨fun a b hab => by rw [← hleft a, ← hleft b, hab], fun y => ⟨pi0ExInfInv X y, hright y⟩⟩

/-! ### Part C: Positive contrast for constant towers at `nerve P` -/

private lemma ssetId_isJoyalFibration (X : SSet) : IsJoyalFibration (ssetId X) := by
  constructor
  · intro _ _ _ τ hτ
    exact ⟨τ, rfl, hτ⟩
  · intro x e he hsrc
    exact ⟨e, he, hsrc, rfl⟩

private lemma constTower_exInfLimMap_isPi0Bijection (X : SSet) :
    IsPi0Bijection (exInfLimMap (constTower X)) := by
  let constHom : SSetHom X (towerLim (constTower X)) :=
    { toFun := fun _ x => { val := fun _ => x, compat := fun _ => rfl }
      naturality := fun _ _ => rfl }
  let invHom : SSetHom (towerLim (exInfTower (constTower X))) (ExInf (towerLim (constTower X))) :=
    ssetComp (ExInfMap constHom) (towerLimProj (exInfTower (constTower X)) 0)
  have hleft : ∀ k x, invHom.toFun k ((exInfLimMap (constTower X)).toFun k x) = x := by
    intro k q
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨m, x⟩
      change Quot.mk (ExInfRel (towerLim (constTower X)) k)
          ⟨m, (ExIterMap m constHom).toFun k
              ((ExIterMap m (towerLimProj (constTower X) 0)).toFun k x)⟩ =
        Quot.mk (ExInfRel (towerLim (constTower X)) k) ⟨m, x⟩
      have hiter : ∀ (m r : Nat) (x : (ExIter m (towerLim (constTower X))).obj r),
          (ExIterMap m constHom).toFun r
            ((ExIterMap m (towerLimProj (constTower X) 0)).toFun r x) = x := by
        intro m
        induction m with
        | zero =>
          intro r x
          apply limSimplex_ext
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => exact ihn.trans (x.compat n).symm
        | succ m ih =>
          intro r φ
          apply ssetHom_ext
          intro a s
          exact ih a (φ.toFun a s)
      rw [hiter m k x]
  have hExInfId : ∀ (k : Nat) (q : (ExInf X).obj k), (ExInfMap (ssetId X)).toFun k q = q := by
    intro k q
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨m, x⟩
      change Quot.mk (ExInfRel X k) ⟨m, (ExIterMap m (ssetId X)).toFun k x⟩ = Quot.mk (ExInfRel X k) ⟨m, x⟩
      have hiter : ∀ (m r : Nat) (x : (ExIter m X).obj r), (ExIterMap m (ssetId X)).toFun r x = x := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih => intro r φ; apply ssetHom_ext; intro a s; exact ih a (φ.toFun a s)
      rw [hiter m k x]
  have hright : ∀ k y, (exInfLimMap (constTower X)).toFun k (invHom.toFun k y) = y := by
    intro k y
    apply limSimplex_ext
    intro n
    have hy : y.val n = y.val 0 := by
      induction n with
      | zero => rfl
      | succ n ihn => exact ((hExInfId k (y.val (n + 1))).symm.trans (y.compat n)).trans ihn
    rw [hy]
    dsimp [exInfLimMap, invHom, ssetComp, towerLimProj]
    generalize y.val 0 = q
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨m, x⟩
      change Quot.mk (ExInfRel X k)
          ⟨m, (ExIterMap m (towerLimProj (constTower X) n)).toFun k
              ((ExIterMap m constHom).toFun k x)⟩ =
        Quot.mk (ExInfRel X k) ⟨m, x⟩
      have hiter : ∀ (m r : Nat) (x : (ExIter m X).obj r),
          (ExIterMap m (towerLimProj (constTower X) n)).toFun r
            ((ExIterMap m constHom).toFun r x) = x := by
        intro m
        induction m with
        | zero => intro r x; rfl
        | succ m ih =>
          intro r φ
          apply ssetHom_ext
          intro a s
          exact ih a (φ.toFun a s)
      rw [hiter m k x]
  have hpi0_left : ∀ a : Pi0 (ExInf (towerLim (constTower X))),
      pi0Map invHom (pi0Map (exInfLimMap (constTower X)) a) = a := by
    intro a
    induction a using Quot.ind with
    | _ x =>
      change Quot.mk _ (invHom.toFun 0 ((exInfLimMap (constTower X)).toFun 0 x)) = Quot.mk _ x
      rw [hleft 0 x]
  have hpi0_right : ∀ b : Pi0 (towerLim (exInfTower (constTower X))),
      pi0Map (exInfLimMap (constTower X)) (pi0Map invHom b) = b := by
    intro b
    induction b using Quot.ind with
    | _ y =>
      change Quot.mk _ ((exInfLimMap (constTower X)).toFun 0 (invHom.toFun 0 y)) = Quot.mk _ y
      rw [hright 0 y]
  exact ⟨fun a b hab => by rw [← hpi0_left a, ← hpi0_left b, hab],
         fun y => ⟨pi0Map invHom y, hpi0_right y⟩⟩

/-! ### Part D: The Cisinski/Thomason finite-poset zigzag counterexample tower -/

/-- The finite zigzag poset `Z_n` on `Fin (2*n + 1)`:
`0 ≤ 1 ≥ 2 ≤ 3 ≥ ... ≤ 2n-1 ≥ 2n`. -/
private def zigzagFinPoset (n : Nat) : FinPoset where
  carrier := Fin (2 * n + 1)
  le := fun x y =>
    x = y ∨ (x.val % 2 = 0 ∧ y.val = x.val + 1) ∨ (y.val % 2 = 1 ∧ x.val = y.val + 1)
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    rcases hxy with rfl | ⟨hx, hxy⟩ | ⟨hy, hxy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy', _⟩ | ⟨hz', _⟩
      · exact Or.inr (Or.inl ⟨hx, hxy⟩)
      · omega
      · omega
    · rcases hyz with rfl | ⟨hy', _⟩ | ⟨hz', _⟩
      · exact Or.inr (Or.inr ⟨hy, hxy⟩)
      · omega
      · omega
  le_antisymm := by
    intro x y hxy hyx
    rcases hxy with rfl | ⟨hx, hxy⟩ | ⟨hy, hxy⟩
    · rfl
    · rcases hyx with rfl | ⟨hy', _⟩ | ⟨hx', _⟩ <;> omega
    · rcases hyx with rfl | ⟨hy', _⟩ | ⟨hx', _⟩ <;> omega
  card := 2 * n + 1
  toFin := id
  fromFin := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Monotone projection `Z_{n+1} → Z_n` collapsing `{2n, 2n+1, 2n+2}` to `2n`. -/
private def zigzagProj (n : Nat) :
    PosetHom (zigzagFinPoset (n + 1)).toPoset (zigzagFinPoset n).toPoset where
  toFun := fun x =>
    if h : x.val ≤ 2 * n then ⟨x.val, by omega⟩ else ⟨2 * n, by omega⟩
  mono := fun {x y} hxy => by
    change (zigzagFinPoset n).toPoset.le
      (if h : x.val ≤ 2 * n then ⟨x.val, by omega⟩ else ⟨2 * n, by omega⟩)
      (if h : y.val ≤ 2 * n then ⟨y.val, by omega⟩ else ⟨2 * n, by omega⟩)
    rcases hxy with rfl | ⟨hx, hxy⟩ | ⟨hy, hxy⟩
    · exact Or.inl rfl
    · by_cases hy2 : y.val ≤ 2 * n
      · have hx2 : x.val ≤ 2 * n := by omega
        have hx' : (if h : x.val ≤ 2 * n then (⟨x.val, by omega⟩ : Fin (2 * n + 1)) else ⟨2 * n, by omega⟩) = ⟨x.val, by omega⟩ := dif_pos hx2
        have hy' : (if h : y.val ≤ 2 * n then (⟨y.val, by omega⟩ : Fin (2 * n + 1)) else ⟨2 * n, by omega⟩) = ⟨y.val, by omega⟩ := dif_pos hy2
        exact hx'.symm ▸ hy'.symm ▸ Or.inr (Or.inl ⟨hx, hxy⟩)
      · have hx2 : x.val = 2 * n := by have := y.isLt; omega
        have hx2' : x.val ≤ 2 * n := by omega
        have hx' : (if h : x.val ≤ 2 * n then (⟨x.val, by omega⟩ : Fin (2 * n + 1)) else ⟨2 * n, by omega⟩) = ⟨x.val, by omega⟩ := dif_pos hx2'
        have hy' : (if h : y.val ≤ 2 * n then (⟨y.val, by omega⟩ : Fin (2 * n + 1)) else ⟨2 * n, by omega⟩) = ⟨2 * n, by omega⟩ := dif_neg hy2
        exact hx'.symm ▸ hy'.symm ▸ Or.inl (Fin.ext hx2)
    · by_cases hx2 : x.val ≤ 2 * n
      · have hy2 : y.val ≤ 2 * n := by omega
        have hx' : (if h : x.val ≤ 2 * n then (⟨x.val, by omega⟩ : Fin (2 * n + 1)) else ⟨2 * n, by omega⟩) = ⟨x.val, by omega⟩ := dif_pos hx2
        have hy' : (if h : y.val ≤ 2 * n then (⟨y.val, by omega⟩ : Fin (2 * n + 1)) else ⟨2 * n, by omega⟩) = ⟨y.val, by omega⟩ := dif_pos hy2
        exact hx'.symm ▸ hy'.symm ▸ Or.inr (Or.inr ⟨hy, hxy⟩)
      · by_cases hy2 : y.val ≤ 2 * n
        · omega
        · have hx' : (if h : x.val ≤ 2 * n then (⟨x.val, by omega⟩ : Fin (2 * n + 1)) else ⟨2 * n, by omega⟩) = ⟨2 * n, by omega⟩ := dif_neg hx2
          have hy' : (if h : y.val ≤ 2 * n then (⟨y.val, by omega⟩ : Fin (2 * n + 1)) else ⟨2 * n, by omega⟩) = ⟨2 * n, by omega⟩ := dif_neg hy2
          exact hx'.symm ▸ hy'.symm ▸ Or.inl rfl

/-- Monotone section `Z_n → Z_{n+1}` embedding `k ↦ k`. -/
private def zigzagIncl (n : Nat) :
    PosetHom (zigzagFinPoset n).toPoset (zigzagFinPoset (n + 1)).toPoset where
  toFun := fun x => ⟨x.val, by have := x.isLt; omega⟩
  mono := fun {x y} hxy => by
    rcases hxy with rfl | ⟨hx, hxy⟩ | ⟨hy, hxy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hx, hxy⟩)
    · exact Or.inr (Or.inr ⟨hy, hxy⟩)

private lemma zigzagProj_incl (n : Nat) (x : Fin (2 * n + 1)) :
    (zigzagProj n).toFun ((zigzagIncl n).toFun x) = x := by
  have hx : x.val ≤ 2 * n := by have := x.isLt; omega
  exact dif_pos hx

private def zigzagTower : InvTower where
  obj := fun n => nerve (zigzagFinPoset n).toPoset
  proj := fun n => nerveMap (zigzagProj n)

private def zeroThread : (towerLim zigzagTower).obj 0 where
  val := fun n => { vertex := fun _ => ⟨0, by omega⟩, mono := fun _ => Or.inl rfl }
  compat := fun n => by
    apply nerveSimplex_ext; intro i
    rfl

private def infThread : (towerLim zigzagTower).obj 0 where
  val := fun n => { vertex := fun _ => ⟨2 * n, by omega⟩, mono := fun _ => Or.inl rfl }
  compat := fun n => by
    apply nerveSimplex_ext; intro i
    exact dif_neg (by dsimp only; omega)

private lemma zigzagTower_infThread_isolated {u v : (towerLim zigzagTower).obj 0}
    (h : EdgeRel (towerLim zigzagTower) u v) :
    u = infThread ↔ v = infThread := by
  rcases h with ⟨e, hu, hv⟩
  have hedge : ∀ n, ((e.val n).vertex ⟨0, by decide⟩).val + 1 ≥ ((e.val n).vertex ⟨1, by decide⟩).val ∧
      ((e.val n).vertex ⟨1, by decide⟩).val + 1 ≥ ((e.val n).vertex ⟨0, by decide⟩).val := by
    intro n
    have hle := (e.val n).mono (a := ⟨0, by decide⟩) (b := ⟨1, by decide⟩) (by decide)
    rcases hle with heq | ⟨_, hxy⟩ | ⟨_, hxy⟩
    · rw [heq]; omega
    · omega
    · omega
  have hsrc : ∀ n, (u.val n).vertex ⟨0, by decide⟩ = (e.val n).vertex ⟨0, by decide⟩ := by
    intro n; rw [← hu]; rfl
  have htgt : ∀ n, (v.val n).vertex ⟨0, by decide⟩ = (e.val n).vertex ⟨1, by decide⟩ := by
    intro n; rw [← hv]; rfl
  have hdir : ∀ (a b : (towerLim zigzagTower).obj 0),
      (∀ n, ((a.val n).vertex ⟨0, by decide⟩).val + 1 ≥ ((b.val n).vertex ⟨0, by decide⟩).val ∧
            ((b.val n).vertex ⟨0, by decide⟩).val + 1 ≥ ((a.val n).vertex ⟨0, by decide⟩).val) →
      a = infThread → b = infThread := by
    intro a b hab ha
    apply limSimplex_ext
    intro n
    apply nerveSimplex_ext
    intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    apply Fin.ext
    dsimp [infThread]
    have hbn := (b.val n).vertex ⟨0, by decide⟩ |>.isLt
    by_cases hlt : ((b.val n).vertex ⟨0, by decide⟩).val < 2 * n
    · exfalso
      have hcompat : (zigzagProj n).toFun ((b.val (n + 1)).vertex ⟨0, by decide⟩) =
          (b.val n).vertex ⟨0, by decide⟩ :=
        congrArg (fun s : NerveSimplex (zigzagFinPoset n).toPoset 0 => s.vertex ⟨0, by decide⟩) (b.compat n)
      have hbn1 : ((b.val (n + 1)).vertex ⟨0, by decide⟩).val ≤ 2 * n := by
        by_cases hle : ((b.val (n + 1)).vertex ⟨0, by decide⟩).val ≤ 2 * n
        · exact hle
        · have h1 : (zigzagProj n).toFun ((b.val (n + 1)).vertex ⟨0, by decide⟩) = ⟨2 * n, by omega⟩ := dif_neg hle
          have h2 := congrArg Fin.val (h1.symm.trans hcompat)
          dsimp only at h2
          omega
      have ha1 : ((a.val (n + 1)).vertex ⟨0, by decide⟩).val = 2 * (n + 1) := by
        rw [ha]; rfl
      have hclose := hab (n + 1)
      omega
    · exact Nat.le_antisymm (Nat.le_of_lt_succ hbn) (Nat.le_of_not_lt hlt)
  constructor
  · exact hdir u v (fun n => by rw [hsrc n, htgt n]; exact hedge n)
  · exact hdir v u (fun n => by rw [hsrc n, htgt n]; exact ⟨(hedge n).2, (hedge n).1⟩)

private lemma zigzagTower_zero_ne_inf_pi0 :
    Quot.mk (EdgeRel (towerLim zigzagTower)) zeroThread ≠
    Quot.mk (EdgeRel (towerLim zigzagTower)) infThread := by
  intro heq
  let isInf : Pi0 (towerLim zigzagTower) → Prop :=
    Quot.lift (fun u => u = infThread) (fun _ _ h => propext (zigzagTower_infThread_isolated h))
  have h1 : isInf (Quot.mk (EdgeRel (towerLim zigzagTower)) zeroThread) =
      isInf (Quot.mk (EdgeRel (towerLim zigzagTower)) infThread) := congrArg isInf heq
  have h2 : zeroThread = infThread := h1.mpr rfl
  have h3 := congrArg (fun x : (towerLim zigzagTower).obj 0 => ((x.val 1).vertex ⟨0, by decide⟩).val) h2
  dsimp [zeroThread, infThread] at h3
  omega

/-! ### Part E: Path-connectedness of `lim Ex^∞(zigzagTower)` -/

/-- Glue two 1-simplices `e0` (from `a` to `b`) and `e1` (from `c` to `b`) in `X`
into a single 1-simplex in `Ex X` from `exUnit a` to `exUnit c`. -/
private def exGlue1 {X : SSet} (e0 e1 : X.obj 1)
    (hmid : X.map (faceMono ⟨0, by decide⟩) e0 = X.map (faceMono ⟨0, by decide⟩) e1) :
    (Ex X).obj 1 where
  toFun := fun k s =>
    -- If every vertex of s is contained in {0} or {0,1} (i.e. never {1}), pull back along e0;
    -- otherwise pull back along e1.
    -- More cleanly: in Sd(Δ^1), any simplex s has either all vertices in {{0}, {0,1}} or all in {{1}, {0,1}}!
    if (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
       (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false then
      X.map {
        toFun := fun i =>
          if (s.vertex i).mem ⟨1, by decide⟩ = false then ⟨0, by decide⟩ else ⟨1, by decide⟩
        mono := fun {a b} hab => by
          by_cases ha : (s.vertex a).mem ⟨1, by decide⟩ = false
          · rw [if_pos ha]; exact Nat.zero_le _
          · have ha1 : (s.vertex a).mem ⟨1, by decide⟩ = true := by
              cases h : (s.vertex a).mem ⟨1, by decide⟩
              · exact absurd h ha
              · rfl
            have hb1 : (s.vertex b).mem ⟨1, by decide⟩ = true := s.mono hab ⟨1, by decide⟩ ha1
            have hb : (s.vertex b).mem ⟨1, by decide⟩ ≠ false := by rw [hb1]; exact Bool.noConfusion
            rw [if_neg ha, if_neg hb]; exact Nat.le_refl _
      } e0
    else
      X.map {
        toFun := fun i =>
          if (s.vertex i).mem ⟨0, by decide⟩ = false then ⟨0, by decide⟩ else ⟨1, by decide⟩
        mono := fun {a b} hab => by
          by_cases ha : (s.vertex a).mem ⟨0, by decide⟩ = false
          · rw [if_pos ha]; exact Nat.zero_le _
          · have ha0 : (s.vertex a).mem ⟨0, by decide⟩ = true := by
              cases h : (s.vertex a).mem ⟨0, by decide⟩
              · exact absurd h ha
              · rfl
            have hb0 : (s.vertex b).mem ⟨0, by decide⟩ = true := s.mono hab ⟨0, by decide⟩ ha0
            have hb : (s.vertex b).mem ⟨0, by decide⟩ ≠ false := by rw [hb0]; exact Bool.noConfusion
            rw [if_neg ha, if_neg hb]; exact Nat.le_refl _
      } e1
  naturality := fun {m n} f (s : NerveSimplex (SdPoset 1) n) => by
    dsimp [Sd, nerve]
    change (if (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨0, by decide⟩ = true ∧
               (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨1, by decide⟩ = false then _ else _) =
      X.map f (if (s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨0, by decide⟩ = true ∧
                  (s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨1, by decide⟩ = false then _ else _)
    by_cases h0 : (s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨0, by decide⟩ = true ∧
                  (s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨1, by decide⟩ = false
    · by_cases hf0 : (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨0, by decide⟩ = true ∧
                     (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨1, by decide⟩ = false
      · rw [if_pos hf0, if_pos h0, ← X.map_comp]; rfl
      · rw [if_neg hf0, if_pos h0, ← X.map_comp]
        -- Since s(0) = {0} and s(f(0)) ≠ {0}, s(f(0)) must be {0,1}, so s(f(i)) = {0,1} for all i!
        have hall1 : ∀ i : Fin (m + 1), (s.vertex (f.toFun i)).mem ⟨1, by decide⟩ = true := by
          intro i
          have h0f : (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨0, by decide⟩ = true :=
            s.mono (Nat.zero_le _) ⟨0, by decide⟩ h0.1
          have h1f : (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨1, by decide⟩ = true := by
            cases h1 : (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨1, by decide⟩
            · exact absurd ⟨h0f, h1⟩ hf0
            · rfl
          exact s.mono (f.mono (Nat.zero_le _)) ⟨1, by decide⟩ h1f
        have hall0 : ∀ i : Fin (m + 1), (s.vertex (f.toFun i)).mem ⟨0, by decide⟩ = true := by
          intro i
          exact s.mono (Nat.zero_le _) ⟨0, by decide⟩ h0.1
        have hm1 : ∀ p1, X.map (MonoMap.mk (fun i => if (s.vertex (f.toFun i)).mem ⟨0, by decide⟩ = false then ⟨0, by decide⟩ else ⟨1, by decide⟩) p1) e1 =
            X.map (toZeroMono m) (X.map (faceMono ⟨0, by decide⟩) e1) := fun _ => by
          rw [← X.map_comp]
          congr 1
          apply monoMap_ext; funext i
          dsimp [monoComp, faceMono, toZeroMono]
          exact if_neg (fun hc => Bool.noConfusion ((hall0 i).symm.trans hc))
        have hm0 : ∀ p0, X.map (monoComp (MonoMap.mk (fun i => if (s.vertex i).mem ⟨1, by decide⟩ = false then ⟨0, by decide⟩ else ⟨1, by decide⟩) p0) f) e0 =
            X.map (toZeroMono m) (X.map (faceMono ⟨0, by decide⟩) e0) := fun _ => by
          rw [← X.map_comp]
          congr 1
          apply monoMap_ext; funext i
          dsimp [monoComp, faceMono, toZeroMono]
          exact if_neg (fun hc => Bool.noConfusion ((hall1 i).symm.trans hc))
        exact (hm1 _).trans ((congrArg (X.map (toZeroMono m)) hmid.symm).trans (hm0 _).symm)
    · have hf0 : ¬ ((s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨0, by decide⟩ = true ∧
                    (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨1, by decide⟩ = false) := by
        intro ⟨hfa, hfb⟩
        apply h0
        have h00 : (s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨1, by decide⟩ = false := by
          cases h1 : (s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨1, by decide⟩
          · rfl
          · have := s.mono (Nat.zero_le (f.toFun ⟨0, Nat.zero_lt_succ m⟩).val) ⟨1, by decide⟩ h1
            rw [hfb] at this; exact Bool.noConfusion this
        rcases (s.vertex ⟨0, Nat.zero_lt_succ n⟩).nonempty with ⟨j, hj⟩
        rcases j with ⟨j, hjl⟩
        match j, hjl with
        | 0, _ => exact ⟨hj, h00⟩
        | 1, _ => rw [h00] at hj; exact Bool.noConfusion hj
      rw [if_neg hf0, if_neg h0, ← X.map_comp]; rfl

private lemma exGlue1_d1 {X : SSet} (e0 e1 : X.obj 1)
    (hmid : X.map (faceMono ⟨0, by decide⟩) e0 = X.map (faceMono ⟨0, by decide⟩) e1) :
    (Ex X).map (faceMono ⟨1, by decide⟩) (exGlue1 e0 e1 hmid) =
    (exUnit X).toFun 0 (X.map (faceMono ⟨1, by decide⟩) e0) := by
  apply ssetHom_ext
  intro k (s : NerveSimplex (SdPoset 0) k)
  have hsu := sdZero_unique s
  subst hsu
  dsimp [Ex, ssetComp, exGlue1, exUnit]
  have hs0 : (((SdMap (faceMono ⟨1, by decide⟩)).toFun k (sdZeroSimplex k)).vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
             (((SdMap (faceMono ⟨1, by decide⟩)).toFun k (sdZeroSimplex k)).vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false :=
    ⟨rfl, rfl⟩
  change (if (((SdMap (faceMono ⟨1, by decide⟩)).toFun k (sdZeroSimplex k)).vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
             (((SdMap (faceMono ⟨1, by decide⟩)).toFun k (sdZeroSimplex k)).vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false then _ else _) = _
  rw [if_pos hs0, ← X.map_comp]
  congr 1

private lemma exGlue1_d0 {X : SSet} (e0 e1 : X.obj 1)
    (hmid : X.map (faceMono ⟨0, by decide⟩) e0 = X.map (faceMono ⟨0, by decide⟩) e1) :
    (Ex X).map (faceMono ⟨0, by decide⟩) (exGlue1 e0 e1 hmid) =
    (exUnit X).toFun 0 (X.map (faceMono ⟨1, by decide⟩) e1) := by
  apply ssetHom_ext
  intro k (s : NerveSimplex (SdPoset 0) k)
  have hsu := sdZero_unique s
  subst hsu
  dsimp [Ex, ssetComp, exGlue1, exUnit]
  have hs0 : ¬ ((((SdMap (faceMono ⟨0, by decide⟩)).toFun k (sdZeroSimplex k)).vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
                (((SdMap (faceMono ⟨0, by decide⟩)).toFun k (sdZeroSimplex k)).vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false) := by
    intro ⟨h, _⟩
    exact Bool.noConfusion h
  change (if (((SdMap (faceMono ⟨0, by decide⟩)).toFun k (sdZeroSimplex k)).vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
             (((SdMap (faceMono ⟨0, by decide⟩)).toFun k (sdZeroSimplex k)).vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false then _ else _) = _
  rw [if_neg hs0, ← X.map_comp]
  congr 1

private lemma exGlue1_map {X Y : SSet} (f : SSetHom X Y) (e0 e1 : X.obj 1)
    (hmid : X.map (faceMono ⟨0, by decide⟩) e0 = X.map (faceMono ⟨0, by decide⟩) e1) :
    (ExMap f).toFun 1 (exGlue1 e0 e1 hmid) =
    exGlue1 (f.toFun 1 e0) (f.toFun 1 e1) (by rw [← f.naturality, ← f.naturality, hmid]) := by
  apply ssetHom_ext
  intro k (s : NerveSimplex (SdPoset 1) k)
  dsimp [ExMap, ssetComp, exGlue1]
  change f.toFun k (if (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
                       (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false then _ else _) =
    (if (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
        (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false then _ else _)
  by_cases h0 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
                (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false
  · rw [if_pos h0, if_pos h0, f.naturality]
  · rw [if_neg h0, if_neg h0, f.naturality]

private lemma exGlue1_degen {X : SSet} (e0 : X.obj 1) :
    exGlue1 e0 (X.map (toZeroMono 1) (X.map (faceMono ⟨0, by decide⟩) e0))
      (by
        rw [← X.map_comp]
        have hm : monoComp (toZeroMono 1) (faceMono ⟨0, by decide⟩) = monoId 0 := by
          apply monoMap_ext; funext i; apply Fin.ext; have := i.isLt; omega
        rw [hm, X.map_id]) =
    (exUnit X).toFun 1 e0 := by
  apply ssetHom_ext
  intro k (s : NerveSimplex (SdPoset 1) k)
  dsimp [exGlue1, exUnit]
  change (if (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
             (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false then _ else _) = _
  by_cases h0 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true ∧
                (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false
  · rw [if_pos h0]
    congr 1
    apply monoMap_ext
    funext i
    apply Fin.ext
    change (if (s.vertex i).mem ⟨1, by decide⟩ = false then (⟨0, by decide⟩ : Fin 2) else ⟨1, by decide⟩).val =
      (lastVertex (s.vertex i)).val.val
    by_cases hi1 : (s.vertex i).mem ⟨1, by decide⟩ = false
    · rw [if_pos hi1]
      have hlv := (lastVertex (s.vertex i)).property.1
      rcases hv : (lastVertex (s.vertex i)).val with ⟨v, hvl⟩
      match v, hvl with
      | 0, _ => rfl
      | 1, _ => rw [hv] at hlv; rw [hi1] at hlv; exact Bool.noConfusion hlv
    · rw [if_neg hi1]
      have hi1' : (s.vertex i).mem ⟨1, by decide⟩ = true := by
        cases h : (s.vertex i).mem ⟨1, by decide⟩
        · exact absurd h hi1
        · rfl
      have hle := (lastVertex (s.vertex i)).property.2 ⟨1, by decide⟩ hi1'
      have hlt := (lastVertex (s.vertex i)).val.isLt
      dsimp only at hle ⊢
      omega
  · rw [if_neg h0, ← X.map_comp, ← X.map_comp]
    congr 1
    apply monoMap_ext
    funext i
    apply Fin.ext
    dsimp [monoComp, faceMono, toZeroMono]
    have hi1 : (s.vertex i).mem ⟨1, by decide⟩ = true := by
      have h01 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = true := by
        cases h1 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩
        · rcases (s.vertex ⟨0, Nat.zero_lt_succ k⟩).nonempty with ⟨j, hj⟩
          rcases j with ⟨j, hjl⟩
          match j, hjl with
          | 0, _ => exact absurd ⟨hj, h1⟩ h0
          | 1, _ => rw [h1] at hj; exact Bool.noConfusion hj
        · rfl
      exact s.mono (Nat.zero_le _) ⟨1, by decide⟩ h01
    have hle := (lastVertex (s.vertex i)).property.2 ⟨1, by decide⟩ hi1
    have hlt := (lastVertex (s.vertex i)).val.isLt
    dsimp only at hle ⊢
    omega

private lemma exGlue1_congr {X : SSet} {e0 e0' e1 e1' : X.obj 1}
    {h : X.map (faceMono ⟨0, by decide⟩) e0 = X.map (faceMono ⟨0, by decide⟩) e1}
    {h' : X.map (faceMono ⟨0, by decide⟩) e0' = X.map (faceMono ⟨0, by decide⟩) e1'}
    (h0 : e0 = e0') (h1 : e1 = e1') :
    exGlue1 e0 e1 h = exGlue1 e0' e1' h' := by
  subst h0; subst h1; rfl

/-- Lift a simplex from stage `1` to stage `n + 1` via `exUnit`. -/
private def exUnitIterFrom1 {X : SSet} : (n : Nat) → (k : Nat) → (Ex X).obj k → (ExIter (n + 1) X).obj k
  | 0, _, x => x
  | n + 1, k, x => (exUnit (ExIter (n + 1) X)).toFun k (exUnitIterFrom1 n k x)

private lemma exUnitIterFrom1_naturality {X : SSet} (n : Nat) {a b : Nat} (f : MonoMap a b)
    (x : (Ex X).obj b) :
    exUnitIterFrom1 n a ((Ex X).map f x) = (ExIter (n + 1) X).map f (exUnitIterFrom1 n b x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [exUnitIterFrom1]
    rw [ih, (exUnit (ExIter (n + 1) X)).naturality]
    rfl

private lemma exUnitIterFrom1_map {X Y : SSet} (f : SSetHom X Y) (n k : Nat) (x : (Ex X).obj k) :
    (ExIterMap (n + 1) f).toFun k (exUnitIterFrom1 n k x) =
    exUnitIterFrom1 n k ((ExMap f).toFun k x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [ExIterMap, exUnitIterFrom1]
    rw [← ih]
    apply ssetHom_ext
    intro r s
    dsimp [ExMap, exUnit, ssetComp]
    exact (ExIterMap (n + 1) f).naturality _ _

/-- Lift a 1-simplex from stage `0` to stage `m` via `exUnit`. -/
private def exUnitIter {X : SSet} : (m : Nat) → (k : Nat) → X.obj k → (ExIter m X).obj k
  | 0, _, x => x
  | m + 1, k, x => (exUnit (ExIter m X)).toFun k (exUnitIter m k x)

private lemma exUnitIterFrom1_unit {X : SSet} (n k : Nat) (x : X.obj k) :
    exUnitIterFrom1 n k ((exUnit X).toFun k x) = exUnitIter (n + 1) k x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [exUnitIterFrom1, exUnitIter]
    rw [ih]
    rfl

private lemma exUnitIter_naturality {X : SSet} (m : Nat) {a b : Nat} (f : MonoMap a b) (x : X.obj b) :
    exUnitIter m a (X.map f x) = (ExIter m X).map f (exUnitIter m b x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [exUnitIter]
    rw [ih, (exUnit (ExIter m X)).naturality]
    rfl

private lemma exUnitIter_map {X Y : SSet} (f : SSetHom X Y) (m k : Nat) (x : X.obj k) :
    (ExIterMap m f).toFun k (exUnitIter m k x) = exUnitIter m k (f.toFun k x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [ExIterMap, exUnitIter]
    rw [← ih]
    apply ssetHom_ext
    intro r s
    dsimp [ExMap, exUnit, ssetComp]
    exact (ExIterMap m f).naturality _ _

private lemma exIterEval0_unitIter {X : SSet} (m : Nat) (x : X.obj 0) :
    exIterEval0 m (exUnitIter m 0 x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [exUnitIter]
    rw [exIterEval0_step, ih]

private lemma exInf_eq_unitIter {X : SSet} (m k : Nat) (x : X.obj k) :
    Quot.mk (ExInfRel X k) ⟨m, exUnitIter m k x⟩ = Quot.mk (ExInfRel X k) ⟨0, x⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (Quot.sound (ExInfRel.step m (exUnitIter m k x))).symm.trans ih

/-- For any `v_n ∈ Z_n` and `v_{n+1} ∈ Z_{n+1}` with `zigzagProj n v_{n+1} = v_n`,
there is a 1-simplex in `Ex (nerve Z_{n+1})` from `v_{n+1}` to `zigzagIncl n v_n`
whose image under `ExMap (nerveMap (zigzagProj n))` is degenerate at `v_n`. -/
private def zigzagStepEdge (n : Nat) (vn : Fin (2 * n + 1)) (vn1 : Fin (2 * (n + 1) + 1))
    (hcompat : (zigzagProj n).toFun vn1 = vn) :
    { e : (Ex (nerve (zigzagFinPoset (n + 1)).toPoset)).obj 1 //
      (Ex (nerve (zigzagFinPoset (n + 1)).toPoset)).map (faceMono ⟨1, by decide⟩) e =
        (exUnit (nerve (zigzagFinPoset (n + 1)).toPoset)).toFun 0
          { vertex := fun _ => vn1, mono := fun _ => Or.inl rfl } ∧
      (Ex (nerve (zigzagFinPoset (n + 1)).toPoset)).map (faceMono ⟨0, by decide⟩) e =
        (exUnit (nerve (zigzagFinPoset (n + 1)).toPoset)).toFun 0
          { vertex := fun _ => (zigzagIncl n).toFun vn, mono := fun _ => Or.inl rfl } ∧
      (ExMap (nerveMap (zigzagProj n))).toFun 1 e =
        (Ex (nerve (zigzagFinPoset n).toPoset)).map (toZeroMono 1)
          ((exUnit (nerve (zigzagFinPoset n).toPoset)).toFun 0
            { vertex := fun _ => vn, mono := fun _ => Or.inl rfl }) } := by
  -- Define a 1-simplex in Ex(nerve Z_{n+1}) by gluing two 1-simplices in nerve Z_{n+1}:
  -- mid vertex is `mid` = vn if vn1 ≤ 2n, else 2n+1.
  let mid : Fin (2 * (n + 1) + 1) :=
    if vn1.val ≤ 2 * n then (zigzagIncl n).toFun vn else ⟨2 * n + 1, by omega⟩
  have hle0 : (zigzagFinPoset (n + 1)).toPoset.le vn1 mid := by
    have h1 : mid = if vn1.val ≤ 2 * n then (zigzagIncl n).toFun vn else ⟨2 * n + 1, by omega⟩ := rfl
    by_cases h : vn1.val ≤ 2 * n
    · have hm : mid = (zigzagIncl n).toFun vn := h1.trans (if_pos h)
      rw [hm]
      have heq : vn1 = (zigzagIncl n).toFun vn := by
        apply Fin.ext
        have hvn : (zigzagProj n).toFun vn1 = ⟨vn1.val, by omega⟩ := dif_pos h
        have hvn' := congrArg Fin.val (hvn.symm.trans hcompat)
        exact hvn'
      exact Or.inl heq
    · have hm : mid = ⟨2 * n + 1, by omega⟩ := h1.trans (if_neg h)
      rw [hm]
      have hlt := vn1.isLt
      by_cases h1' : vn1.val = 2 * n + 1
      · exact Or.inl (Fin.ext h1')
      · have h2 : vn1.val = 2 * n + 2 := by omega
        exact Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)
  have hle1 : (zigzagFinPoset (n + 1)).toPoset.le ((zigzagIncl n).toFun vn) mid := by
    have h1 : mid = if vn1.val ≤ 2 * n then (zigzagIncl n).toFun vn else ⟨2 * n + 1, by omega⟩ := rfl
    by_cases h : vn1.val ≤ 2 * n
    · have hm : mid = (zigzagIncl n).toFun vn := h1.trans (if_pos h)
      rw [hm]; exact Or.inl rfl
    · have hm : mid = ⟨2 * n + 1, by omega⟩ := h1.trans (if_neg h)
      rw [hm]
      have hvn : (zigzagProj n).toFun vn1 = ⟨2 * n, by omega⟩ := dif_neg h
      have hvn' := congrArg Fin.val (hvn.symm.trans hcompat)
      dsimp only at hvn'
      exact Or.inr (Or.inl ⟨by dsimp [zigzagIncl]; omega, by dsimp [zigzagIncl]; omega⟩)
  let e0 : (nerve (zigzagFinPoset (n + 1)).toPoset).obj 1 :=
    { vertex := fun i => if i.val = 0 then vn1 else mid
      mono := fun {a b} hab => by
        by_cases ha : a.val = 0
        · by_cases hb : b.val = 0
          · simp [ha, hb]; exact Or.inl rfl
          · simp [ha, hb]; exact hle0
        · have hb : b.val ≠ 0 := by omega
          simp [ha, hb]; exact Or.inl rfl }
  let e1 : (nerve (zigzagFinPoset (n + 1)).toPoset).obj 1 :=
    { vertex := fun i => if i.val = 0 then (zigzagIncl n).toFun vn else mid
      mono := fun {a b} hab => by
        by_cases ha : a.val = 0
        · by_cases hb : b.val = 0
          · simp [ha, hb]; exact Or.inl rfl
          · simp [ha, hb]; exact hle1
        · have hb : b.val ≠ 0 := by omega
          simp [ha, hb]; exact Or.inl rfl }
  have hmid : (nerve (zigzagFinPoset (n + 1)).toPoset).map (faceMono ⟨0, by decide⟩) e0 =
      (nerve (zigzagFinPoset (n + 1)).toPoset).map (faceMono ⟨0, by decide⟩) e1 := by
    apply nerveSimplex_ext; intro i; rfl
  refine ⟨exGlue1 e0 e1 hmid, ?_, ?_, ?_⟩
  · rw [exGlue1_d1]
    congr 1; apply nerveSimplex_ext; intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); subst hi; rfl
  · rw [exGlue1_d0]
    congr 1; apply nerveSimplex_ext; intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); subst hi; rfl
  · rw [exGlue1_map]
    have hmid_proj : (zigzagProj n).toFun mid = vn := by
      have h1 : mid = if vn1.val ≤ 2 * n then (zigzagIncl n).toFun vn else ⟨2 * n + 1, by omega⟩ := rfl
      by_cases h : vn1.val ≤ 2 * n
      · have hm : mid = (zigzagIncl n).toFun vn := h1.trans (if_pos h)
        rw [hm]
        exact zigzagProj_incl n vn
      · have hm : mid = ⟨2 * n + 1, by omega⟩ := h1.trans (if_neg h)
        rw [hm]
        have hvn : (zigzagProj n).toFun vn1 = ⟨2 * n, by omega⟩ := dif_neg h
        have hmid2 : (zigzagProj n).toFun ⟨2 * n + 1, by omega⟩ = ⟨2 * n, by omega⟩ :=
          dif_neg (by dsimp only; omega)
        exact hmid2.trans (hvn.symm.trans hcompat)
    have hpe0 : (nerveMap (zigzagProj n)).toFun 1 e0 =
        (nerve (zigzagFinPoset n).toPoset).map (toZeroMono 1)
          { vertex := fun _ => vn, mono := fun _ => Or.inl rfl } := by
      apply nerveSimplex_ext; intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact hcompat
      | 1, _ => exact hmid_proj
    have hpe1 : (nerveMap (zigzagProj n)).toFun 1 e1 =
        (nerve (zigzagFinPoset n).toPoset).map (toZeroMono 1)
          { vertex := fun _ => vn, mono := fun _ => Or.inl rfl } := by
      apply nerveSimplex_ext; intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact zigzagProj_incl n vn
      | 1, _ => exact hmid_proj
    have hdegen : (nerveMap (zigzagProj n)).toFun 1 e1 =
        (nerve (zigzagFinPoset n).toPoset).map (toZeroMono 1)
          ((nerve (zigzagFinPoset n).toPoset).map (faceMono ⟨0, by decide⟩)
            ((nerveMap (zigzagProj n)).toFun 1 e0)) := by
      rw [hpe0, hpe1, ← (nerve (zigzagFinPoset n).toPoset).map_comp]; rfl
    have hgl := (exGlue1_congr
      (h := by rw [← (nerveMap (zigzagProj n)).naturality, ← (nerveMap (zigzagProj n)).naturality, hmid])
      rfl hdegen).trans (exGlue1_degen ((nerveMap (zigzagProj n)).toFun 1 e0))
    exact hgl.trans ((congrArg ((exUnit (nerve (zigzagFinPoset n).toPoset)).toFun 1) hpe0).trans
      ((exUnit (nerve (zigzagFinPoset n).toPoset)).naturality (toZeroMono 1) _))

/-- For any 0-simplex `x` of `lim Ex^∞(zigzagTower)`, build a compatible sequence of 1-simplices
`e_n ∈ (ExIter (n + 1) (zigzagTower.obj n))_1` from `0` to `v_n`. -/
private def zigzagPathStep (v : ∀ n, Fin (2 * n + 1))
    (hv : ∀ n, (zigzagProj n).toFun (v (n + 1)) = v n) :
    (n : Nat) →
    { e : (ExIter (n + 1) (zigzagTower.obj n)).obj 1 //
      (ExIter (n + 1) (zigzagTower.obj n)).map (faceMono ⟨1, by decide⟩) e =
        exUnitIter (X := zigzagTower.obj n) (n + 1) 0
          { vertex := fun _ => ⟨0, by omega⟩, mono := fun _ => Or.inl rfl } ∧
      (ExIter (n + 1) (zigzagTower.obj n)).map (faceMono ⟨0, by decide⟩) e =
        exUnitIter (X := zigzagTower.obj n) (n + 1) 0
          { vertex := fun _ => v n, mono := fun _ => Or.inl rfl } }
  | 0 =>
    ⟨exUnitIter (X := zigzagTower.obj 0) 1 1
       { vertex := fun _ => ⟨0, by omega⟩, mono := fun _ => Or.inl rfl },
     (exUnitIter_naturality (X := zigzagTower.obj 0) 1 (faceMono ⟨1, by decide⟩) _).symm,
     by
       refine (exUnitIter_naturality (X := zigzagTower.obj 0) 1 (faceMono ⟨0, by decide⟩) _).symm.trans ?_
       congr 1; apply nerveSimplex_ext; intro i
       apply Fin.ext; have := (v 0).isLt; omega⟩
  | n + 1 =>
    let prev := zigzagPathStep v hv n
    let e0 : (ExIter (n + 1) (zigzagTower.obj (n + 1))).obj 1 :=
      (ExIterMap (n + 1) (nerveMap (zigzagIncl n))).toFun 1 prev.val
    let step := zigzagStepEdge n (v n) (v (n + 1)) (hv n)
    let e1 : (ExIter (n + 1) (zigzagTower.obj (n + 1))).obj 1 :=
      exUnitIterFrom1 n 1 step.val
    have hmid : (ExIter (n + 1) (zigzagTower.obj (n + 1))).map (faceMono ⟨0, by decide⟩) e0 =
        (ExIter (n + 1) (zigzagTower.obj (n + 1))).map (faceMono ⟨0, by decide⟩) e1 := by
      have hL : (ExIter (n + 1) (zigzagTower.obj (n + 1))).map (faceMono ⟨0, by decide⟩) e0 =
          exUnitIter (X := zigzagTower.obj (n + 1)) (n + 1) 0
            { vertex := fun _ => (zigzagIncl n).toFun (v n), mono := fun _ => Or.inl rfl } := by
        refine ((ExIterMap (n + 1) (nerveMap (zigzagIncl n))).naturality (faceMono ⟨0, by decide⟩) prev.val).symm.trans ?_
        refine (congrArg ((ExIterMap (n + 1) (nerveMap (zigzagIncl n))).toFun 0) prev.property.2).trans ?_
        exact exUnitIter_map (nerveMap (zigzagIncl n)) (n + 1) 0 _
      have hR : (ExIter (n + 1) (zigzagTower.obj (n + 1))).map (faceMono ⟨0, by decide⟩) e1 =
          exUnitIter (X := zigzagTower.obj (n + 1)) (n + 1) 0
            { vertex := fun _ => (zigzagIncl n).toFun (v n), mono := fun _ => Or.inl rfl } := by
        refine (exUnitIterFrom1_naturality n (faceMono ⟨0, by decide⟩) step.val).symm.trans ?_
        refine (congrArg (exUnitIterFrom1 n 0) step.property.2.1).trans ?_
        exact exUnitIterFrom1_unit n 0 _
      exact hL.trans hR.symm
    ⟨exGlue1 e0 e1 hmid,
     by
       change (Ex (ExIter (n + 1) (zigzagTower.obj (n + 1)))).map (faceMono ⟨1, by decide⟩) (exGlue1 e0 e1 hmid) = _
       rw [exGlue1_d1]
       dsimp only [e0]
       congr 1
       refine ((ExIterMap (n + 1) (nerveMap (zigzagIncl n))).naturality (faceMono ⟨1, by decide⟩) prev.val).symm.trans ?_
       refine (congrArg ((ExIterMap (n + 1) (nerveMap (zigzagIncl n))).toFun 0) prev.property.1).trans ?_
       exact exUnitIter_map (nerveMap (zigzagIncl n)) (n + 1) 0 _,
     by
       change (Ex (ExIter (n + 1) (zigzagTower.obj (n + 1)))).map (faceMono ⟨0, by decide⟩) (exGlue1 e0 e1 hmid) = _
       rw [exGlue1_d0]
       dsimp only [e1]
       congr 1
       refine (exUnitIterFrom1_naturality n (faceMono ⟨1, by decide⟩) step.val).symm.trans ?_
       rw [step.property.1]
       exact exUnitIterFrom1_unit n 0 _⟩

private lemma zigzagPathStep_compat (v : ∀ n, Fin (2 * n + 1))
    (hv : ∀ n, (zigzagProj n).toFun (v (n + 1)) = v n) (n : Nat) :
    (ExIterMap (n + 2) (zigzagTower.proj n)).toFun 1 (zigzagPathStep v hv (n + 1)).val =
    (exUnit (ExIter (n + 1) (zigzagTower.obj n))).toFun 1 (zigzagPathStep v hv n).val := by
  dsimp only [zigzagPathStep]
  refine (exGlue1_map (ExIterMap (n + 1) (zigzagTower.proj n)) _ _ _).trans ?_
  have hpi : ∀ (m r : Nat) (x : (ExIter m (zigzagTower.obj n)).obj r),
      (ExIterMap m (zigzagTower.proj n)).toFun r
        ((ExIterMap m (nerveMap (zigzagIncl n))).toFun r x) = x := by
    intro m
    induction m with
    | zero =>
      intro r x
      apply nerveSimplex_ext; intro i
      exact zigzagProj_incl n (x.vertex i)
    | succ m ih =>
      intro r φ
      apply ssetHom_ext; intro a s
      exact ih a (φ.toFun a s)
  have he0 : (ExIterMap (n + 1) (zigzagTower.proj n)).toFun 1
      ((ExIterMap (n + 1) (nerveMap (zigzagIncl n))).toFun 1 (zigzagPathStep v hv n).val) =
      (zigzagPathStep v hv n).val := hpi (n + 1) 1 _
  have he1 : (ExIterMap (n + 1) (zigzagTower.proj n)).toFun 1
      (exUnitIterFrom1 n 1 (zigzagStepEdge n (v n) (v (n + 1)) (hv n)).val) =
      (ExIter (n + 1) (zigzagTower.obj n)).map (toZeroMono 1)
        ((ExIter (n + 1) (zigzagTower.obj n)).map (faceMono ⟨0, by decide⟩)
          (zigzagPathStep v hv n).val) := by
    refine (exUnitIterFrom1_map (zigzagTower.proj n) n 1 _).trans ?_
    refine (congrArg (exUnitIterFrom1 n 1) (zigzagStepEdge n (v n) (v (n + 1)) (hv n)).property.2.2).trans ?_
    refine (exUnitIterFrom1_naturality n (toZeroMono 1) _).trans ?_
    refine (congrArg ((ExIter (n + 1) (zigzagTower.obj n)).map (toZeroMono 1)) (exUnitIterFrom1_unit n 0 _)).trans ?_
    exact congrArg ((ExIter (n + 1) (zigzagTower.obj n)).map (toZeroMono 1)) (zigzagPathStep v hv n).property.2.symm
  exact (exGlue1_congr he0 he1).trans (exGlue1_degen (zigzagPathStep v hv n).val)

private lemma zigzagTower_limExInf_connected :
    ∃ c₀ : Pi0 (towerLim (exInfTower zigzagTower)),
      ∀ c : Pi0 (towerLim (exInfTower zigzagTower)), c = c₀ := by
  let base0 : (towerLim (exInfTower zigzagTower)).obj 0 :=
    (exInfLimMap zigzagTower).toFun 0 ((exInfUnit (towerLim zigzagTower)).toFun 0 zeroThread)
  refine ⟨Quot.mk (EdgeRel (towerLim (exInfTower zigzagTower))) base0, ?_⟩
  intro c
  induction c using Quot.ind with
  | _ x =>
    let v : ∀ n, Fin (2 * n + 1) := fun n => (exInfEval0 (x.val n)).vertex ⟨0, by decide⟩
    have hv : ∀ n, (zigzagProj n).toFun (v (n + 1)) = v n := by
      intro n
      have hxc := x.compat n
      have hev := congrArg exInfEval0 hxc
      have hnat : ∀ (X Y : SSet) (f : SSetHom X Y) (q : (ExInf X).obj 0),
          exInfEval0 ((ExInfMap f).toFun 0 q) = f.toFun 0 (exInfEval0 q) := by
        intro X Y f q
        induction q using Quot.ind with
        | _ p =>
          rcases p with ⟨m, y⟩
          induction m with
          | zero => rfl
          | succ m ih => exact ih (exEval0 y)
      dsimp [exInfTower] at hev
      rw [hnat] at hev
      exact congrArg (fun s : NerveSimplex (zigzagFinPoset n).toPoset 0 => s.vertex ⟨0, by decide⟩) hev
    let e : (towerLim (exInfTower zigzagTower)).obj 1 :=
      { val := fun n => Quot.mk (ExInfRel (zigzagTower.obj n) 1) ⟨n + 1, (zigzagPathStep v hv n).val⟩
        compat := fun n => by
          change Quot.mk (ExInfRel (zigzagTower.obj n) 1)
              ⟨n + 2, (ExIterMap (n + 2) (zigzagTower.proj n)).toFun 1 (zigzagPathStep v hv (n + 1)).val⟩ =
            Quot.mk (ExInfRel (zigzagTower.obj n) 1) ⟨n + 1, (zigzagPathStep v hv n).val⟩
          rw [zigzagPathStep_compat v hv n]
          exact (Quot.sound (ExInfRel.step (n + 1) (zigzagPathStep v hv n).val)).symm }
    have hd1 : (towerLim (exInfTower zigzagTower)).map (faceMono ⟨1, by decide⟩) e = base0 := by
      apply limSimplex_ext
      intro n
      change Quot.mk (ExInfRel (zigzagTower.obj n) 0)
          ⟨n + 1, (ExIter (n + 1) (zigzagTower.obj n)).map (faceMono ⟨1, by decide⟩) (zigzagPathStep v hv n).val⟩ =
        Quot.mk (ExInfRel (zigzagTower.obj n) 0) ⟨0, zeroThread.val n⟩
      rw [(zigzagPathStep v hv n).property.1]
      exact exInf_eq_unitIter (n + 1) 0 (zeroThread.val n)
    have hd0 : (towerLim (exInfTower zigzagTower)).map (faceMono ⟨0, by decide⟩) e = x := by
      apply limSimplex_ext
      intro n
      change Quot.mk (ExInfRel (zigzagTower.obj n) 0)
          ⟨n + 1, (ExIter (n + 1) (zigzagTower.obj n)).map (faceMono ⟨0, by decide⟩) (zigzagPathStep v hv n).val⟩ =
        x.val n
      rw [(zigzagPathStep v hv n).property.2]
      refine (exInf_eq_unitIter (X := zigzagTower.obj n) (n + 1) 0
        { vertex := fun _ => v n, mono := fun _ => Or.inl rfl }).trans ?_
      have hx : ∀ (X : SSet) (q : (ExInf X).obj 0),
          Quot.mk (ExInfRel X 0) ⟨0, exInfEval0 q⟩ = q := by
        intro X q
        induction q using Quot.ind with
        | _ p =>
          rcases p with ⟨m, y⟩
          induction m with
          | zero => rfl
          | succ m ih =>
            refine (ih (exEval0 y)).trans ?_
            have h1 := Quot.sound (ExInfRel.step m (exEval0 y))
            have h2 : (exUnit (ExIter m X)).toFun 0 (exEval0 y) = y := exUnit_eval0 y
            exact h1.trans (congrArg (fun z => Quot.mk (ExInfRel X 0) ⟨m + 1, z⟩) h2)
      have hvn : ({ vertex := fun _ => v n, mono := fun _ => Or.inl rfl } : (zigzagTower.obj n).obj 0) =
          exInfEval0 (x.val n) := by
        apply nerveSimplex_ext; intro i
        have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
        subst hi; rfl
      rw [hvn]
      exact hx (zigzagTower.obj n) (x.val n)
    exact (Quot.sound ⟨e, hd1, hd0⟩).symm

end OMA.S_mo_326029_Proof

theorem OMA.solution : type_of% @OMA.S_mo_326029.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨OMA.S_mo_326029_Proof.zigzagTower, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun n => OMA.S_mo_326029_Proof.nerve_isQuasiCategory _,
             fun n => OMA.S_mo_326029_Proof.nerveMap_isJoyalFibration _⟩
    · intro n
      exact ⟨OMA.S_mo_326029_Proof.zigzagFinPoset n,
             ⟨{ toHom := OMA.S_mo_326029.ssetId _
                invHom := OMA.S_mo_326029.ssetId _
                left_inv := fun _ _ => rfl
                right_inv := fun _ _ => rfl }⟩⟩
    · exact OMA.S_mo_326029_Proof.zigzagTower_limExInf_connected
    · let u := OMA.S_mo_326029.pi0Map (OMA.S_mo_326029.exInfUnit _)
        (Quot.mk _ OMA.S_mo_326029_Proof.zeroThread)
      let v := OMA.S_mo_326029.pi0Map (OMA.S_mo_326029.exInfUnit _)
        (Quot.mk _ OMA.S_mo_326029_Proof.infThread)
      have huv : u ≠ v := by
        intro heq
        exact OMA.S_mo_326029_Proof.zigzagTower_zero_ne_inf_pi0
          ((OMA.S_mo_326029_Proof.exInfUnit_isPi0Bijection _).1 _ _ heq)
      rcases OMA.S_mo_326029_Proof.zigzagTower_limExInf_connected with ⟨c₀, hc₀⟩
      exact ⟨u, v, huv, (hc₀ _).trans (hc₀ _).symm⟩
    · intro hbij
      let u := OMA.S_mo_326029.pi0Map (OMA.S_mo_326029.exInfUnit _)
        (Quot.mk _ OMA.S_mo_326029_Proof.zeroThread)
      let v := OMA.S_mo_326029.pi0Map (OMA.S_mo_326029.exInfUnit _)
        (Quot.mk _ OMA.S_mo_326029_Proof.infThread)
      have huv : u ≠ v := by
        intro heq
        exact OMA.S_mo_326029_Proof.zigzagTower_zero_ne_inf_pi0
          ((OMA.S_mo_326029_Proof.exInfUnit_isPi0Bijection _).1 _ _ heq)
      rcases OMA.S_mo_326029_Proof.zigzagTower_limExInf_connected with ⟨c₀, hc₀⟩
      exact huv (hbij.1 u v ((hc₀ _).trans (hc₀ _).symm))
  · exact OMA.S_mo_326029_Proof.exInfUnit_isPi0Bijection
  · intro P
    exact ⟨⟨fun _ => OMA.S_mo_326029_Proof.nerve_isQuasiCategory P,
            fun _ => OMA.S_mo_326029_Proof.ssetId_isJoyalFibration (OMA.S_mo_326029.nerve P)⟩,
           OMA.S_mo_326029_Proof.constTower_exInfLimMap_isPi0Bijection (OMA.S_mo_326029.nerve P)⟩

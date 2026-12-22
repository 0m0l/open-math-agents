import OMAStatements.S_mo_415467
import Mathlib
-- Credit: @pankajarm

namespace OMA.P415467
open OMA.S_mo_415467

section Bary
variable {M : StratifiedComplex}

theorem bh_refl {a b : M.Cell} (p : BaryPath M a b) : BaryHomotopy M p p := .refl p

theorem BaryEdge.rev_rev' {a b : M.Cell} (e : BaryEdge M a b) : e.rev.rev = e := by
  cases e <;> rfl

theorem BaryPath.append_nil' {a b : M.Cell} (p : BaryPath M a b) : p.append (.nil b) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [BaryPath.append, ih]

theorem BaryPath.append_assoc' {a b c d : M.Cell} (p : BaryPath M a b) (q : BaryPath M b c)
    (r : BaryPath M c d) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [BaryPath.append, ih]

def bRev {a b : M.Cell} : BaryPath M a b → BaryPath M b a
  | .nil a => .nil a
  | .cons e p => (bRev p).append (.cons e.rev (.nil _))

theorem BaryPath.rev_append' {a b c : M.Cell} (p : BaryPath M a b) (q : BaryPath M b c) :
    (bRev (p.append q)) = (bRev q).append (bRev p) := by
  induction p with
  | nil => simp [BaryPath.append, bRev, BaryPath.append_nil']
  | cons e p ih => simp only [BaryPath.append, bRev, ih, BaryPath.append_assoc']

theorem BaryPath.rev_rev' {a b : M.Cell} (p : BaryPath M a b) : (bRev (bRev p)) = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp only [bRev, BaryPath.rev_append', ih, BaryEdge.rev_rev']
    rfl

theorem bh_append_left {a b c : M.Cell} (p : BaryPath M a b) {q q' : BaryPath M b c}
    (h : BaryHomotopy M q q') : BaryHomotopy M (p.append q) (p.append q') :=
  .append_congr (.refl p) h

theorem bh_append_right {a b c : M.Cell} {p p' : BaryPath M a b} (q : BaryPath M b c)
    (h : BaryHomotopy M p p') : BaryHomotopy M (p.append q) (p'.append q) :=
  .append_congr h (.refl q)

theorem bh_self_rev {a b : M.Cell} (p : BaryPath M a b) :
    BaryHomotopy M (p.append (bRev p)) (.nil a) := by
  induction p with
  | nil => exact .refl _
  | cons e p ih =>
    simp only [BaryPath.append, bRev]
    rw [← BaryPath.append_assoc']
    refine .trans (.cons_congr e (bh_append_right _ ih)) ?_
    exact .backtrack e

theorem bh_rev_self {a b : M.Cell} (p : BaryPath M a b) :
    BaryHomotopy M ((bRev p).append p) (.nil b) := by
  have := bh_self_rev (bRev p)
  rwa [BaryPath.rev_rev'] at this

/-- Every vertex of a barycentric path lies in the star of `σ`. -/
def bAll (σ : M.Cell) : {a b : M.Cell} → BaryPath M a b → Prop
  | _, _, .nil a => M.InStar σ a
  | a, _, .cons _ p => M.InStar σ a ∧ (bAll σ p)

theorem bAll.start {σ a b : M.Cell} {p : BaryPath M a b} (h : (bAll σ p)) :
    M.InStar σ a := by
  cases p with
  | nil => exact h
  | cons e p => exact h.1

theorem bAll.last {σ a b : M.Cell} {p : BaryPath M a b} (h : (bAll σ p)) :
    M.InStar σ b := by
  induction p with
  | nil => exact h
  | cons e p ih => exact ih h.2

theorem bAll.append {σ a b c : M.Cell} {p : BaryPath M a b} {q : BaryPath M b c}
    (hp : (bAll σ p)) (hq : (bAll σ q)) : (bAll σ (p.append q)) := by
  induction p with
  | nil => exact hq
  | cons e p ih => exact ⟨hp.1, ih hp.2 hq⟩

theorem bAll.rev {σ a b : M.Cell} {p : BaryPath M a b} (hp : (bAll σ p)) :
    (bAll σ (bRev p)) := by
  induction p with
  | nil => exact hp
  | cons e p ih =>
    exact bAll.append (ih hp.2) ⟨hp.2.start, hp.1⟩

theorem inStar_trans {ρ σ x : M.Cell} (h1 : M.InStar ρ σ) (h2 : M.InStar σ x) : M.InStar ρ x := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (M.inc_trans h1 h2)

theorem bAll.mono {ρ σ a b : M.Cell} {p : BaryPath M a b} (h : M.InStar ρ σ)
    (hp : (bAll σ p)) : (bAll ρ p) := by
  induction p with
  | nil => exact inStar_trans h hp
  | cons e p ih => exact ⟨inStar_trans h hp.1, ih hp.2⟩

theorem inc_irrefl {σ : M.Cell} (h : M.inc σ σ) : False := by
  have := M.inc_codim h; omega

theorem inc_asymm {σ τ : M.Cell} (h : M.inc σ τ) (h' : M.inc τ σ) : False := by
  have := M.inc_codim h; have := M.inc_codim h'; omega

/-- Spokes from `σ` to a vertex of its star. -/
inductive Spoke (σ : M.Cell) : (x : M.Cell) → BaryPath M σ x → Prop where
  | self : Spoke σ σ (.nil σ)
  | up {x : M.Cell} (h : M.inc σ x) : Spoke σ x (.cons (.up h) (.nil x))

theorem spoke_exists {σ x : M.Cell} (h : M.InStar σ x) : ∃ a : BaryPath M σ x, Spoke σ x a := by
  rcases h with rfl | h
  · exact ⟨_, .self⟩
  · exact ⟨_, .up h⟩

theorem spoke_unique {σ x : M.Cell} {a b : BaryPath M σ x} (ha : Spoke σ x a) (hb : Spoke σ x b) :
    a = b := by
  cases ha with
  | self =>
    cases hb with
    | self => rfl
    | up h => exact (inc_irrefl h).elim
  | up h =>
    cases hb with
    | self => exact (inc_irrefl h).elim
    | up h' => rfl

theorem spoke_edge {σ x y : M.Cell} (e : BaryEdge M x y) (hy : M.InStar σ y)
    {a : BaryPath M σ x} {b : BaryPath M σ y} (ha : Spoke σ x a) (hb : Spoke σ y b) :
    BaryHomotopy M (a.append (.cons e (.nil y))) b := by
  cases e with
  | up h =>
    cases ha with
    | self =>
      cases hb with
      | self => exact (inc_irrefl h).elim
      | up h' => exact .refl _
    | up h0 =>
      cases hb with
      | self => exact (inc_asymm h0 h).elim
      | up h' => exact .tri_up h0 h
  | down h =>
    cases ha with
    | self =>
      rcases hy with rfl | hy
      · exact (inc_irrefl h).elim
      · exact (inc_asymm h hy).elim
    | up h0 =>
      cases hb with
      | self => exact .backtrack (.up h0)
      | up h1 =>
        have t := BaryHomotopy.tri_up (M := M) h1 h
        -- [up h1, up h, down h] ~ [up h1]
        have e1 : BaryHomotopy M (BaryPath.cons (.up h1) (.cons (.up h) (.cons (.down h) (.nil _))))
            (BaryPath.cons (.up h1) (.nil _)) :=
          .cons_congr _ (.backtrack (.up h))
        have e2 : BaryHomotopy M (BaryPath.cons (.up h1) (.cons (.up h) (.cons (.down h) (.nil _))))
            (BaryPath.cons (.up (M.inc_trans h1 h)) (.cons (.down h) (.nil _))) := by
          have := BaryHomotopy.append_congr t (.refl (BaryPath.cons (.down h) (.nil _)))
          simpa [BaryPath.append] using this
        exact .trans (.symm e2) e1

theorem cone_lemma {σ x y : M.Cell} (p : BaryPath M x y) (hp : (bAll σ p))
    {a : BaryPath M σ x} {b : BaryPath M σ y} (ha : Spoke σ x a) (hb : Spoke σ y b) :
    BaryHomotopy M (a.append p) b := by
  induction p with
  | nil x =>
    rw [spoke_unique ha hb, BaryPath.append_nil']
    exact .refl _
  | @cons x m y e p ih =>
    obtain ⟨c, hc⟩ := spoke_exists hp.2.start
    have h1 := spoke_edge e hp.2.start ha hc
    have h2 := ih hp.2 hc hb
    have : a.append (.cons e p) = (a.append (.cons e (.nil m))).append p := by
      rw [BaryPath.append_assoc']; rfl
    rw [this]
    exact .trans (bh_append_right p h1) h2

theorem bh_cancel_left {a b c : M.Cell} (r : BaryPath M a b) {p q : BaryPath M b c}
    (h : BaryHomotopy M (r.append p) (r.append q)) : BaryHomotopy M p q := by
  have h1 : BaryHomotopy M (((bRev r).append r).append p) (((bRev r).append r).append q) := by
    rw [BaryPath.append_assoc', BaryPath.append_assoc']
    exact bh_append_left _ h
  have h2 := bh_append_right p (bh_rev_self r)
  have h3 := bh_append_right q (bh_rev_self r)
  exact .trans (.symm h2) (.trans h1 h3)

theorem star_homotopic {σ x y : M.Cell} (p q : BaryPath M x y) (hp : (bAll σ p)) (hq : (bAll σ q)) :
    BaryHomotopy M p q := by
  obtain ⟨a, ha⟩ := spoke_exists hp.start
  obtain ⟨b, hb⟩ := spoke_exists hp.last
  exact bh_cancel_left a (.trans (cone_lemma p hp ha hb) (.symm (cone_lemma q hq ha hb)))

end Bary

end OMA.P415467
namespace OMA.P415467
open OMA.S_mo_415467

section Trans
variable {M : StratifiedComplex}

theorem t_start {a b : M.Cell} (p : TransverseWalk M a b) : M.codim a = 0 := by
  cases p with
  | nil c hc => exact hc
  | cons e p => exact e.hc₁

theorem t_last {a b : M.Cell} (p : TransverseWalk M a b) : M.codim b = 0 := by
  induction p with
  | nil c hc => exact hc
  | cons e p ih => exact ih

theorem t_append_nil {a b : M.Cell} (p : TransverseWalk M a b) (hb : M.codim b = 0) :
    p.append (.nil b hb) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [TransverseWalk.append, ih]

theorem t_append_assoc {a b c d : M.Cell} (p : TransverseWalk M a b) (q : TransverseWalk M b c)
    (r : TransverseWalk M c d) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [TransverseWalk.append, ih]

def tRev {a b : M.Cell} : TransverseWalk M a b → TransverseWalk M b a
  | .nil c hc => .nil c hc
  | .cons e p => (tRev p).append (.cons e.rev (.nil _ e.hc₁))

theorem tRev_append {a b c : M.Cell} (p : TransverseWalk M a b) (q : TransverseWalk M b c) :
    tRev (p.append q) = (tRev q).append (tRev p) := by
  induction p with
  | nil c hc => simp [TransverseWalk.append, tRev, t_append_nil]
  | cons e p ih => simp only [TransverseWalk.append, tRev, ih, t_append_assoc]

theorem tRev_rev {a b : M.Cell} (p : TransverseWalk M a b) : tRev (tRev p) = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp only [tRev, tRev_append, ih]
    rfl

theorem th_append_left {a b c : M.Cell} (p : TransverseWalk M a b) {q q' : TransverseWalk M b c}
    (h : TransverseHomotopy M q q') : TransverseHomotopy M (p.append q) (p.append q') :=
  .append_congr (.refl p) h

theorem th_append_right {a b c : M.Cell} {p p' : TransverseWalk M a b} (q : TransverseWalk M b c)
    (h : TransverseHomotopy M p p') : TransverseHomotopy M (p.append q) (p'.append q) :=
  .append_congr h (.refl q)

theorem th_self_rev {a b : M.Cell} (p : TransverseWalk M a b) :
    TransverseHomotopy M (p.append (tRev p)) (.nil a (t_start p)) := by
  induction p with
  | nil => exact .refl _
  | cons e p ih =>
    simp only [TransverseWalk.append, tRev]
    rw [← t_append_assoc]
    refine .trans (.cons_congr e (th_append_right _ ih)) ?_
    exact .backtrack e

theorem th_rev_self {a b : M.Cell} (p : TransverseWalk M a b) :
    TransverseHomotopy M ((tRev p).append p) (.nil b (t_last p)) := by
  have := th_self_rev (tRev p)
  rwa [tRev_rev] at this

theorem star_start {σ a b : M.Cell} {p : TransverseWalk M a b} (h : p.InStarOf σ) :
    M.InStar σ a := by
  cases p with
  | nil => exact h
  | cons e p => exact h.2.1

theorem star_append {σ a b c : M.Cell} {p : TransverseWalk M a b} {q : TransverseWalk M b c}
    (hp : p.InStarOf σ) (hq : q.InStarOf σ) : (p.append q).InStarOf σ := by
  induction p with
  | nil => exact hq
  | cons e p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 hq⟩

theorem star_rev {σ a b : M.Cell} {p : TransverseWalk M a b} (hp : p.InStarOf σ) :
    (tRev p).InStarOf σ := by
  induction p with
  | nil => exact hp
  | cons e p ih =>
    exact star_append (ih hp.2.2) ⟨hp.1, star_start hp.2.2, hp.2.1⟩

theorem star_mono {ρ σ a b : M.Cell} {p : TransverseWalk M a b} (h : M.InStar ρ σ)
    (hp : p.InStarOf σ) : p.InStarOf ρ := by
  induction p with
  | nil => exact inStar_trans h hp
  | cons e p ih => exact ⟨inStar_trans h hp.1, inStar_trans h hp.2.1, ih hp.2.2⟩

theorem toBary_append {a b c : M.Cell} (p : TransverseWalk M a b) (q : TransverseWalk M b c) :
    (p.append q).toBaryPath = p.toBaryPath.append q.toBaryPath := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [TransverseWalk.append, TransverseWalk.toBaryPath, ih]; rfl

theorem toBary_all {σ a b : M.Cell} {p : TransverseWalk M a b} (hp : p.InStarOf σ) :
    bAll σ p.toBaryPath := by
  induction p with
  | nil => exact hp
  | cons e p ih => exact ⟨hp.2.1, hp.1, ih hp.2.2⟩

theorem th_to_bh {a b : M.Cell} {p q : TransverseWalk M a b} (h : TransverseHomotopy M p q) :
    BaryHomotopy M p.toBaryPath q.toBaryPath := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cons_congr e _ ih => exact .cons_congr _ (.cons_congr _ ih)
  | append_congr _ _ ih1 ih2 =>
    rw [toBary_append, toBary_append]; exact .append_congr ih1 ih2
  | backtrack e =>
    apply star_homotopic (σ := e.wall)
    · exact ⟨Or.inr e.inc₁, Or.inl rfl, Or.inr e.inc₂, Or.inl rfl, Or.inr e.inc₁⟩
    · exact Or.inr e.inc₁
  | ridge_contract hr hc w hstar =>
    apply star_homotopic _ _ (toBary_all hstar)
    exact star_start hstar

/-! ### The transverse approximation map -/

def psi (C : ConnectedDualLinks M) : {a b : M.Cell} → BaryPath M a b →
    TransverseWalk M (C.chamberOf a) (C.chamberOf b)
  | _, _, .nil a => .nil (C.chamberOf a) (C.chamber_codim a)
  | _, _, .cons (.up h) p => (C.linkWalk h).append (psi C p)
  | _, _, .cons (.down h) p => (tRev (C.linkWalk h)).append (psi C p)

theorem psi_append (C : ConnectedDualLinks M) {a b c : M.Cell} (p : BaryPath M a b)
    (q : BaryPath M b c) : psi C (p.append q) = (psi C p).append (psi C q) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    cases e with
    | up h => simp only [BaryPath.append, psi, ih, t_append_assoc]
    | down h => simp only [BaryPath.append, psi, ih, t_append_assoc]

theorem spoke_all {σ x τ : M.Cell} {a : BaryPath M σ x} (ha : Spoke σ x a) (hτ : M.InStar τ σ) :
    bAll τ a := by
  cases ha with
  | self => exact hτ
  | up h => exact ⟨hτ, inStar_trans hτ (Or.inr h)⟩

theorem path_transversal_aux (C : ConnectedDualLinks M) {a b : M.Cell} (γ : BaryPath M a b) :
    ∀ (a' b' : M.Cell) (pa : BaryPath M a a') (pb : BaryPath M b b'),
      Spoke a a' pa → Spoke b b' pb → a' = C.chamberOf a → b' = C.chamberOf b →
      ∃ w : TransverseWalk M a' b', BaryHomotopy M (γ.append pb) (pa.append w.toBaryPath) := by
  induction γ with
  | nil a =>
    intro a' b' pa pb ha hb ea eb
    subst ea eb
    refine ⟨.nil _ (C.chamber_codim a), ?_⟩
    rw [spoke_unique ha hb]
    simp only [BaryPath.append, TransverseWalk.toBaryPath, BaryPath.append_nil']
    exact .refl _
  | @cons x m y e γ ih =>
    intro a' b' pa pb ha hb ea eb
    subst ea eb
    obtain ⟨pm, hpm⟩ := spoke_exists (C.chamber_star m)
    obtain ⟨w', hw'⟩ := ih (C.chamberOf m) (C.chamberOf y) pm pb hpm hb rfl rfl
    have hstar_pa : ∀ {σ : M.Cell}, M.InStar σ x → bAll σ pa := fun hσ => spoke_all ha hσ
    have hstar_pm : ∀ {σ : M.Cell}, M.InStar σ m → bAll σ pm := fun hσ => spoke_all hpm hσ
    have hedge : ∃ we : TransverseWalk M (C.chamberOf x) (C.chamberOf m),
        BaryHomotopy M ((BaryPath.cons e (.nil m)).append pm) (pa.append we.toBaryPath) := by
      cases e with
      | up h =>
        refine ⟨C.linkWalk h, star_homotopic (σ := x) _ _ ?_ ?_⟩
        · exact ⟨Or.inl rfl, hstar_pm (Or.inr h)⟩
        · exact bAll.append (hstar_pa (Or.inl rfl))
            (toBary_all (C.linkWalk_star h))
      | down h =>
        refine ⟨tRev (C.linkWalk h), star_homotopic (σ := m) _ _ ?_ ?_⟩
        · exact ⟨Or.inr h, hstar_pm (Or.inl rfl)⟩
        · exact bAll.append (hstar_pa (Or.inr h))
            (toBary_all (star_rev (C.linkWalk_star h)))
    obtain ⟨we, hwe⟩ := hedge
    refine ⟨we.append w', ?_⟩
    have e1 : (BaryPath.cons e γ).append pb = BaryPath.cons e (γ.append pb) := rfl
    rw [e1, toBary_append, ← BaryPath.append_assoc']
    refine .trans (.cons_congr e hw') ?_
    have e2 : BaryPath.cons e (pm.append w'.toBaryPath) =
        ((BaryPath.cons e (.nil m)).append pm).append w'.toBaryPath := by
      rw [BaryPath.append_assoc']; rfl
    rw [e2]
    exact bh_append_right _ hwe

theorem path_transversal (C : ConnectedDualLinks M) (c₁ c₂ : M.Cell) (h1 : M.codim c₁ = 0)
    (h2 : M.codim c₂ = 0) (γ : BaryPath M c₁ c₂) :
    ∃ w : TransverseWalk M c₁ c₂, BaryHomotopy M γ w.toBaryPath := by
  obtain ⟨w, hw⟩ := path_transversal_aux C γ c₁ c₂ (.nil c₁) (.nil c₂) .self .self
    (C.chamber_self c₁ h1).symm (C.chamber_self c₂ h2).symm
  refine ⟨w, ?_⟩
  rw [BaryPath.append_nil'] at hw
  exact hw

/-! ### Simply connected links -/

theorem th_star (S : SimplyConnectedDualLinks M) {σ a b : M.Cell} (hσ : 1 ≤ M.codim σ)
    (p q : TransverseWalk M a b) (hp : p.InStarOf σ) (hq : q.InStarOf σ) :
    TransverseHomotopy M p q := by
  have h1 := S σ a hσ (t_start p) (p.append (tRev q)) (star_append hp (star_rev hq))
  have h2 : TransverseHomotopy M p ((p.append (tRev q)).append q) := by
    rw [t_append_assoc]
    have := th_append_left p (th_rev_self q)
    rw [t_append_nil] at this
    exact .symm this
  exact .trans h2 (.trans (th_append_right q h1) (.refl _))

theorem psi_star (C : ConnectedDualLinks M) {σ a b : M.Cell} {p : BaryPath M a b}
    (hp : bAll σ p) : ∀ {τ : M.Cell}, M.InStar τ σ → (psi C p).InStarOf τ := by
  intro τ hτ
  induction p with
  | nil a => exact inStar_trans (inStar_trans hτ hp) (C.chamber_star a)
  | cons e p ih =>
    cases e with
    | up h =>
      exact star_append (star_mono (inStar_trans hτ hp.1) (C.linkWalk_star h)) (ih hp.2)
    | down h =>
      exact star_append (star_mono (inStar_trans hτ hp.2.start) (star_rev (C.linkWalk_star h)))
        (ih hp.2)

theorem psi_bh (C : ConnectedDualLinks M) (S : SimplyConnectedDualLinks M) {a b : M.Cell}
    {p q : BaryPath M a b} (h : BaryHomotopy M p q) :
    TransverseHomotopy M (psi C p) (psi C q) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cons_congr e _ ih =>
    cases e with
    | up h => exact th_append_left _ ih
    | down h => exact th_append_left _ ih
  | append_congr _ _ ih1 ih2 =>
    rw [psi_append, psi_append]; exact .append_congr ih1 ih2
  | backtrack e =>
    cases e with
    | up h =>
      simp only [BaryEdge.rev, psi]
      rw [t_append_nil]
      exact th_self_rev _
    | down h =>
      simp only [BaryEdge.rev, psi]
      rw [t_append_nil]
      have := th_rev_self (C.linkWalk h)
      exact this
  | @tri_up ρ σ τ h₁ h₂ =>
    simp only [psi]
    rw [t_append_nil, t_append_nil]
    have hρ : 1 ≤ M.codim ρ := by have := M.inc_codim h₁; omega
    exact th_star S hρ _ _
      (star_append (C.linkWalk_star h₁) (star_mono (Or.inr h₁) (C.linkWalk_star h₂)))
      (C.linkWalk_star _)
  | @tri_down ρ σ τ h₁ h₂ =>
    simp only [psi]
    rw [t_append_nil, t_append_nil]
    have hρ : 1 ≤ M.codim ρ := by have := M.inc_codim h₁; omega
    exact th_star S hρ _ _
      (star_append (star_rev (star_mono (Or.inr h₁) (C.linkWalk_star h₂)))
        (star_rev (C.linkWalk_star h₁)))
      (star_rev (C.linkWalk_star _))

def castW {a a' b b' : M.Cell} (h1 : a = a') (h2 : b = b') (w : TransverseWalk M a b) :
    TransverseWalk M a' b' := h1 ▸ h2 ▸ w

theorem castW_append {a a' b b' c c' : M.Cell} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (p : TransverseWalk M a b) (q : TransverseWalk M b c) :
    castW h1 h3 (p.append q) = (castW h1 h2 p).append (castW h2 h3 q) := by
  subst h1 h2 h3; rfl

theorem castW_th {a a' b b' : M.Cell} (h1 : a = a') (h2 : b = b')
    {p q : TransverseWalk M a b} (h : TransverseHomotopy M p q) :
    TransverseHomotopy M (castW h1 h2 p) (castW h1 h2 q) := by
  subst h1 h2; exact h

theorem castW_star {σ a a' b b' : M.Cell} (h1 : a = a') (h2 : b = b')
    {p : TransverseWalk M a b} (h : p.InStarOf σ) : (castW h1 h2 p).InStarOf σ := by
  subst h1 h2; exact h

theorem psi_toBary (C : ConnectedDualLinks M) (S : SimplyConnectedDualLinks M) {a b : M.Cell}
    (w : TransverseWalk M a b) :
    TransverseHomotopy M (castW (C.chamber_self a (t_start w)) (C.chamber_self b (t_last w))
      (psi C w.toBaryPath)) w := by
  induction w with
  | nil c hc =>
    have : ∀ (c' : M.Cell) (h h' : C.chamberOf c = c') (hc' : M.codim c' = 0),
        castW h h' (TransverseWalk.nil (M := M) (C.chamberOf c) (C.chamber_codim c)) = .nil c' hc' := by
      intro c' h h' hc'; subst h; rfl
    simp only [TransverseWalk.toBaryPath, psi]
    rw [this c _ _ hc]
    exact .refl _
  | @cons c₁ c₂ c₃ e p ih =>
    simp only [TransverseWalk.toBaryPath, psi]
    rw [← t_append_assoc]
    rw [castW_append _ (C.chamber_self c₂ e.hc₂) _]
    have hX : TransverseHomotopy M
        (castW (C.chamber_self c₁ (t_start (.cons e p))) (C.chamber_self c₂ e.hc₂)
          ((tRev (C.linkWalk e.inc₁)).append (C.linkWalk e.inc₂)))
        (.cons e (.nil c₂ e.hc₂)) := by
      apply th_star S (σ := e.wall) (by rw [e.hw])
      · exact castW_star _ _ (star_append (star_rev (C.linkWalk_star _)) (C.linkWalk_star _))
      · exact ⟨Or.inl rfl, Or.inr e.inc₁, Or.inr e.inc₂⟩
    exact .append_congr hX ih

theorem trans_iff (C : ConnectedDualLinks M) (S : SimplyConnectedDualLinks M) {a b : M.Cell}
    (w₁ w₂ : TransverseWalk M a b) :
    BaryHomotopy M w₁.toBaryPath w₂.toBaryPath ↔ TransverseHomotopy M w₁ w₂ := by
  constructor
  · intro h
    have h1 := castW_th (C.chamber_self a (t_start w₁)) (C.chamber_self b (t_last w₁)) (psi_bh C S h)
    exact .trans (.symm (psi_toBary C S w₁)) (.trans h1 (psi_toBary C S w₂))
  · exact th_to_bh

end Trans

end OMA.P415467
namespace OMA.P415467
open OMA.S_mo_415467

section Groups
variable (M : StratifiedComplex)

theorem bh_of_eqv {a b : M.Cell} {p q : BaryPath M a b} (h : Relation.EqvGen (@BaryHomotopy M a b) p q) :
    BaryHomotopy M p q := by
  induction h with
  | rel _ _ h => exact h
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans ih1 ih2

theorem th_of_eqv {a b : M.Cell} {p q : TransverseWalk M a b}
    (h : Relation.EqvGen (@TransverseHomotopy M a b) p q) : TransverseHomotopy M p q := by
  induction h with
  | rel _ _ h => exact h
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans ih1 ih2

theorem bh_rev_congr {a b : M.Cell} {p q : BaryPath M a b} (h : BaryHomotopy M p q) :
    BaryHomotopy M (bRev p) (bRev q) := by
  have h1 : BaryHomotopy M (bRev p) ((bRev p).append (q.append (bRev q))) := by
    have := bh_append_left (bRev p) (bh_self_rev q)
    rw [BaryPath.append_nil'] at this
    exact .symm this
  have h2 : BaryHomotopy M ((bRev p).append (q.append (bRev q)))
      ((bRev p).append (p.append (bRev q))) :=
    bh_append_left _ (bh_append_right _ (.symm h))
  have h3 : BaryHomotopy M ((bRev p).append (p.append (bRev q))) (bRev q) := by
    rw [← BaryPath.append_assoc']
    exact bh_append_right _ (bh_rev_self p)
  exact .trans h1 (.trans h2 h3)

theorem th_rev_congr {a b : M.Cell} {p q : TransverseWalk M a b} (h : TransverseHomotopy M p q) :
    TransverseHomotopy M (tRev p) (tRev q) := by
  have h1 : TransverseHomotopy M (tRev p) ((tRev p).append (q.append (tRev q))) := by
    have := th_append_left (tRev p) (th_self_rev q)
    rw [t_append_nil] at this
    exact .symm this
  have h2 : TransverseHomotopy M ((tRev p).append (q.append (tRev q)))
      ((tRev p).append (p.append (tRev q))) :=
    th_append_left _ (th_append_right _ (.symm h))
  have h3 : TransverseHomotopy M ((tRev p).append (p.append (tRev q))) (tRev q) := by
    rw [← t_append_assoc]
    have := th_append_right (tRev q) (th_rev_self p)
    exact this
  exact .trans h1 (.trans h2 h3)

def bGroup (c₀ : M.Cell) : Group (BaryPi1 M c₀) :=
  letI : Mul (BaryPi1 M c₀) := ⟨Quot.map₂ (fun p q => p.append q)
    (fun p _ _ h => bh_append_left p h) (fun _ _ q h => bh_append_right q h)⟩
  letI : One (BaryPi1 M c₀) := ⟨Quot.mk _ (.nil c₀)⟩
  letI : Inv (BaryPi1 M c₀) := ⟨Quot.map bRev (fun _ _ h => bh_rev_congr M h)⟩
  Group.ofLeftAxioms
    (by
      intro a b c
      induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
      exact congrArg (Quot.mk _) (BaryPath.append_assoc' _ _ _))
    (by intro a; induction a using Quot.ind; rfl)
    (by
      intro a; induction a using Quot.ind
      exact Quot.sound (bh_rev_self _))

def tGroup (c₀ : M.Cell) (hc₀ : M.codim c₀ = 0) : Group (TransversePi1 M c₀) :=
  letI : Mul (TransversePi1 M c₀) := ⟨Quot.map₂ (fun p q => p.append q)
    (fun p _ _ h => th_append_left p h) (fun _ _ q h => th_append_right q h)⟩
  letI : One (TransversePi1 M c₀) := ⟨Quot.mk _ (.nil c₀ hc₀)⟩
  letI : Inv (TransversePi1 M c₀) := ⟨Quot.map tRev (fun _ _ h => th_rev_congr M h)⟩
  Group.ofLeftAxioms
    (by
      intro a b c
      induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
      exact congrArg (Quot.mk _) (t_append_assoc _ _ _))
    (by intro a; induction a using Quot.ind; rfl)
    (by
      intro a; induction a using Quot.ind
      exact Quot.sound (th_rev_self _))

def phiHom (c₀ : M.Cell) (hc₀ : M.codim c₀ = 0) :
    @MonoidHom (TransversePi1 M c₀) (BaryPi1 M c₀) (tGroup M c₀ hc₀).toMulOneClass.toMulOne
      (bGroup M c₀).toMulOneClass.toMulOne :=
  letI := tGroup M c₀ hc₀
  letI := bGroup M c₀
  { toFun := Quot.lift (fun w => Quot.mk _ w.toBaryPath) (fun _ _ h => Quot.sound (th_to_bh h))
    map_one' := rfl
    map_mul' := by
      intro x y
      induction x using Quot.ind; induction y using Quot.ind
      exact congrArg (Quot.mk _) (toBary_append _ _) }

theorem phiHom_mk (c₀ : M.Cell) (hc₀ : M.codim c₀ = 0) (w : TransverseWalk M c₀ c₀) :
    phiHom M c₀ hc₀ (Quot.mk _ w) = Quot.mk _ w.toBaryPath := rfl

theorem phiHom_surj (C : ConnectedDualLinks M) (c₀ : M.Cell) (hc₀ : M.codim c₀ = 0) :
    Function.Surjective (phiHom M c₀ hc₀) := by
  intro y
  induction y using Quot.ind with
  | mk γ =>
  obtain ⟨w, hw⟩ := path_transversal C c₀ c₀ hc₀ hc₀ γ
  exact ⟨Quot.mk _ w, Quot.sound (.symm hw)⟩

theorem phiHom_inj (C : ConnectedDualLinks M) (S : SimplyConnectedDualLinks M) (c₀ : M.Cell)
    (hc₀ : M.codim c₀ = 0) : Function.Injective (phiHom M c₀ hc₀) := by
  intro x y hxy
  induction x using Quot.ind with
  | mk w₁ =>
  induction y using Quot.ind with
  | mk w₂ =>
  rw [phiHom_mk, phiHom_mk] at hxy
  have := bh_of_eqv M (Quot.eqvGen_exact hxy)
  exact Quot.sound ((trans_iff C S w₁ w₂).1 this)

end Groups

/-! ### Counterexamples -/

def pe1 : BaryEdge pinchedComplex PinchedCell.c0 PinchedCell.v :=
  BaryEdge.down (show pinchedComplex.inc PinchedCell.v PinchedCell.c0 from trivial)
def pe2 : BaryEdge pinchedComplex PinchedCell.v PinchedCell.c1 :=
  BaryEdge.up (show pinchedComplex.inc PinchedCell.v PinchedCell.c1 from trivial)

theorem pinched_eq {a b : pinchedComplex.Cell} (w : TransverseWalk pinchedComplex a b) : a = b := by
  cases w with
  | nil => rfl
  | cons e p =>
    exfalso
    rcases e with ⟨wall, _, _, hw, _, _⟩
    revert hw
    cases wall <;> decide

theorem pinched_part : Nonempty (BaryPath pinchedComplex .c0 .c1) ∧
    IsEmpty (TransverseWalk pinchedComplex .c0 .c1) := by
  refine ⟨⟨.cons pe1 (.cons pe2 (.nil _))⟩, ⟨?_⟩⟩
  intro w
  have := pinched_eq w
  cases this

def cc01 : WallCrossing coneCircleComplex ConeCircleCell.c0 ConeCircleCell.c1 := ⟨.w01, rfl, rfl, rfl, trivial, trivial⟩
def cc12 : WallCrossing coneCircleComplex ConeCircleCell.c1 ConeCircleCell.c2 := ⟨.w12, rfl, rfl, rfl, trivial, trivial⟩
def cc20 : WallCrossing coneCircleComplex ConeCircleCell.c2 ConeCircleCell.c0 := ⟨.w20, rfl, rfl, rfl, trivial, trivial⟩
def cc02 : WallCrossing coneCircleComplex ConeCircleCell.c0 ConeCircleCell.c2 := ⟨.w20, rfl, rfl, rfl, trivial, trivial⟩

def ccCh : ConeCircleCell → ConeCircleCell
  | .c0 => .c0
  | .c1 => .c1
  | .c2 => .c2
  | .w01 => .c0
  | .w12 => .c1
  | .w20 => .c2
  | .p => .c0

def ccLink : (σ τ : ConeCircleCell) → coneCircleComplex.inc σ τ →
    TransverseWalk coneCircleComplex (ccCh σ) (ccCh τ)
  | .w01, .c0, _ => .nil (M := coneCircleComplex) ConeCircleCell.c0 rfl
  | .w01, .c1, _ => .cons cc01 (.nil (M := coneCircleComplex) ConeCircleCell.c1 rfl)
  | .w12, .c1, _ => .nil (M := coneCircleComplex) ConeCircleCell.c1 rfl
  | .w12, .c2, _ => .cons cc12 (.nil (M := coneCircleComplex) ConeCircleCell.c2 rfl)
  | .w20, .c2, _ => .nil (M := coneCircleComplex) ConeCircleCell.c2 rfl
  | .w20, .c0, _ => .cons cc20 (.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl)
  | .p, .c0, _ => .nil (M := coneCircleComplex) ConeCircleCell.c0 rfl
  | .p, .c1, _ => .cons cc01 (.nil (M := coneCircleComplex) ConeCircleCell.c1 rfl)
  | .p, .c2, _ => .cons cc02 (.nil (M := coneCircleComplex) ConeCircleCell.c2 rfl)
  | .p, .w01, _ => .nil (M := coneCircleComplex) ConeCircleCell.c0 rfl
  | .p, .w12, _ => .cons cc01 (.nil (M := coneCircleComplex) ConeCircleCell.c1 rfl)
  | .p, .w20, _ => .cons cc02 (.nil (M := coneCircleComplex) ConeCircleCell.c2 rfl)
  | .c0, _, h => h.elim
  | .c1, _, h => h.elim
  | .c2, _, h => h.elim
  | .w01, .c2, h => h.elim
  | .w01, .w01, h => h.elim
  | .w01, .w12, h => h.elim
  | .w01, .w20, h => h.elim
  | .w01, .p, h => h.elim
  | .w12, .c0, h => h.elim
  | .w12, .w01, h => h.elim
  | .w12, .w12, h => h.elim
  | .w12, .w20, h => h.elim
  | .w12, .p, h => h.elim
  | .w20, .c1, h => h.elim
  | .w20, .w01, h => h.elim
  | .w20, .w12, h => h.elim
  | .w20, .w20, h => h.elim
  | .w20, .p, h => h.elim
  | .p, .p, h => h.elim

def ccLinks : ConnectedDualLinks coneCircleComplex where
  chamberOf := ccCh
  chamber_codim := by intro σ; cases σ <;> rfl
  chamber_self := by intro σ h; cases σ <;> first | rfl | exact absurd h (by decide)
  chamber_star := by
    intro σ
    cases σ
    all_goals first | exact Or.inl rfl | exact Or.inr trivial
  linkWalk := fun {σ τ} h => ccLink σ τ h
  linkWalk_star := by
    intro σ τ h
    cases σ <;> cases τ
    all_goals first
      | exact h.elim
      | simp [ccLink, TransverseWalk.InStarOf, StratifiedComplex.InStar, coneCircleComplex, cc01, cc12,
          cc20, cc02, ccCh]

def ccF : ConeCircleCell → ConeCircleCell → Int
  | .c0, .c1 => 1
  | .c1, .c2 => 1
  | .c2, .c0 => 1
  | _, _ => 0

def ccStep (x y : ConeCircleCell) : Int := ccF x y - ccF y x

def ccWind : {a b : coneCircleComplex.Cell} → TransverseWalk coneCircleComplex a b → Int
  | _, _, .nil _ _ => 0
  | a, _, @TransverseWalk.cons _ _ b _ _ p => ccStep a b + ccWind p

theorem ccWind_append {a b c : coneCircleComplex.Cell} (p : TransverseWalk coneCircleComplex a b)
    (q : TransverseWalk coneCircleComplex b c) : ccWind (p.append q) = ccWind p + ccWind q := by
  induction p with
  | nil => simp [TransverseWalk.append, ccWind]
  | cons e p ih => simp only [TransverseWalk.append, ccWind, ih]; ring

theorem ccWind_th {a b : coneCircleComplex.Cell} {p q : TransverseWalk coneCircleComplex a b}
    (h : TransverseHomotopy coneCircleComplex p q) : ccWind p = ccWind q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons_congr e _ ih => simp only [ccWind, ih]
  | append_congr _ _ ih1 ih2 => rw [ccWind_append, ccWind_append, ih1, ih2]
  | backtrack e =>
    simp only [ccWind, ccStep]
    ring
  | ridge_contract hr hc w hstar =>
    rename_i r c
    exfalso
    cases r <;> revert hr <;> decide

def ccLoop : TransverseWalk coneCircleComplex ConeCircleCell.c0 ConeCircleCell.c0 :=
  .cons cc01 (.cons cc12 (.cons cc20 (.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl)))

theorem cone_part : Nonempty (ConnectedDualLinks coneCircleComplex) ∧
      ∃ (w : TransverseWalk coneCircleComplex .c0 .c0),
        BaryHomotopy coneCircleComplex w.toBaryPath
          (BaryPath.nil (M := coneCircleComplex) ConeCircleCell.c0) ∧
        ¬ TransverseHomotopy coneCircleComplex w
          (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl) := by
  refine ⟨⟨ccLinks⟩, ccLoop, ?_, ?_⟩
  · apply star_homotopic (σ := ConeCircleCell.p)
    · exact ⟨Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr trivial,
        Or.inr trivial, Or.inr trivial⟩
    · exact Or.inr trivial
  · intro h
    have := ccWind_th h
    revert this
    decide

end OMA.P415467
namespace OMA.P415467.Br
open OMA.S_mo_415467

abbrev DD : DualComplex := braid3Complex
abbrev Wk : Type := DualWalk DD () ()
abbrev Pi : Type := DualPi1 (D := DD) () (fun _ => rfl)

def wNil : Wk := DualWalk.nil (D := DD) ()

def toL : {a b : DD.Chamber} → DualWalk DD a b → List DD.Wall
  | _, _, .nil _ => []
  | _, _, .cons e p => e :: toL p

def ofL (l : List DD.Wall) : Wk := DualWalk.ofUnitList (fun _ => rfl) l

theorem ofL_nil : ofL [] = wNil := rfl
theorem ofL_cons (e : DD.Wall) (l : List DD.Wall) : ofL (e :: l) = .cons e (ofL l) := rfl

theorem w_append_nil {a b : DD.Chamber} (p : DualWalk DD a b) : p.append (.nil b) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [DualWalk.append, ih]

theorem w_append_assoc {a b c d : DD.Chamber} (p : DualWalk DD a b) (q : DualWalk DD b c)
    (r : DualWalk DD c d) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [DualWalk.append, ih]

theorem wk_assoc (p q r : Wk) : (p.append q).append r = p.append (q.append r) :=
  w_append_assoc p q r

theorem wk_append_nil (p : Wk) : p.append wNil = p := w_append_nil p

theorem ofL_append (l₁ l₂ : List DD.Wall) : ofL (l₁ ++ l₂) = (ofL l₁).append (ofL l₂) := by
  induction l₁ with
  | nil => rfl
  | cons e l ih => rw [List.cons_append, ofL_cons, ofL_cons, ih]; rfl

theorem toL_append {a b c : DD.Chamber} (p : DualWalk DD a b) (q : DualWalk DD b c) :
    toL (p.append q) = toL p ++ toL q := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [DualWalk.append, toL, ih, List.cons_append]

theorem wk_toL_append (p q : Wk) : toL (p.append q) = toL p ++ toL q := toL_append p q

theorem toL_ofL (l : List DD.Wall) : toL (ofL l) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [ofL_cons]; show e :: toL (ofL l) = e :: l; rw [ih]

theorem ofL_toL {a b : DD.Chamber} (w : DualWalk DD a b) : ofL (toL w) = w := by
  induction w with
  | nil => rfl
  | cons e p ih => simp only [toL, ofL_cons, ih]; rfl

abbrev R : Wk → Wk → Prop := DualHomotopy (D := DD) () (fun _ => rfl)

theorem R_of_eq {x y z : Wk} (h : x = y) (hr : R y z) : R x z := h ▸ hr

theorem wk_ofL_toL (w : Wk) : ofL (toL w) = w := ofL_toL w

theorem R_left (p : Wk) {q q' : Wk} (h : R q q') : R (p.append q) (p.append q') :=
  .append_congr (.refl p) h

theorem R_right {p p' : Wk} (q : Wk) (h : R p p') : R (p.append q) (p'.append q) :=
  .append_congr h (.refl q)

def wRev (w : Wk) : Wk := ofL ((toL w).reverse.map DD.rev)

theorem R_pair (e : DD.Wall) : R (ofL [e, DD.rev e]) (wNil) := .backtrack e

theorem R_pair' (e : DD.Wall) : R (ofL [DD.rev e, e]) (wNil) := by
  have := DualHomotopy.backtrack (D := DD) (c₀ := ()) (hU := fun _ => rfl) (DD.rev e)
  rw [DD.rev_rev] at this
  exact this

theorem R_rev_self_list (l : List DD.Wall) :
    R ((ofL (l.reverse.map DD.rev)).append (ofL l)) (wNil) := by
  induction l with
  | nil => exact .refl _
  | cons e l ih =>
    rw [List.reverse_cons, List.map_append, ofL_append, wk_assoc]
    have h1 : (ofL ([e].map DD.rev)).append (ofL (e :: l)) = (ofL [DD.rev e, e]).append (ofL l) := by
      rw [← ofL_append, ← ofL_append]; rfl
    rw [h1]
    refine .trans (R_left _ (R_right _ (R_pair' e))) ?_
    exact ih

theorem R_self_rev_list (l : List DD.Wall) :
    R ((ofL l).append (ofL (l.reverse.map DD.rev))) (wNil) := by
  induction l with
  | nil => exact .refl _
  | cons e l ih =>
    rw [List.reverse_cons, List.map_append, ofL_append, ofL_cons]
    have h1 : (DualWalk.cons (D := DD) e (ofL l)).append ((ofL (l.reverse.map DD.rev)).append
        (ofL ([e].map DD.rev))) =
        (ofL [e]).append (((ofL l).append (ofL (l.reverse.map DD.rev))).append (ofL [DD.rev e])) := by
      rw [wk_assoc]; rfl
    refine R_of_eq h1 ?_
    refine .trans (R_left _ (R_right _ ih)) ?_
    exact R_pair e

theorem R_rev_self (w : Wk) : R ((wRev w).append w) (wNil) := by
  have := R_rev_self_list (toL w)
  exact R_of_eq (congrArg (fun x : Wk => (wRev w).append x) (wk_ofL_toL w).symm) this

theorem R_self_rev (w : Wk) : R (w.append (wRev w)) (wNil) := by
  have := R_self_rev_list (toL w)
  exact R_of_eq (congrArg (fun x : Wk => x.append (wRev w)) (wk_ofL_toL w).symm) this

theorem R_rev_congr {p q : Wk} (h : R p q) : R (wRev p) (wRev q) := by
  have h1 : R (wRev p) ((wRev p).append (q.append (wRev q))) := by
    have := R_left (wRev p) (R_self_rev q)
    rw [wk_append_nil] at this
    exact .symm this
  have h2 : R ((wRev p).append (q.append (wRev q))) ((wRev p).append (p.append (wRev q))) :=
    R_left _ (R_right _ (.symm h))
  have h3 : R ((wRev p).append (p.append (wRev q))) (wRev q) := by
    rw [← wk_assoc]
    exact R_right (wRev q) (R_rev_self p)
  exact .trans h1 (.trans h2 h3)

def piGroup : Group Pi :=
  letI : Mul Pi := ⟨Quot.map₂ (fun p q => p.append q)
    (fun p _ _ h => R_left p h) (fun _ _ q h => R_right q h)⟩
  letI : One Pi := ⟨Quot.mk _ (wNil)⟩
  letI : Inv Pi := ⟨Quot.map wRev (fun _ _ h => R_rev_congr h)⟩
  Group.ofLeftAxioms
    (by
      intro a b c
      induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
      exact congrArg (Quot.mk _) (wk_assoc _ _ _))
    (by intro a; induction a using Quot.ind; rfl)
    (by
      intro a; induction a using Quot.ind
      exact Quot.sound (R_rev_self _))

def gen (e : DD.Wall) : Pi := Quot.mk _ (ofL [e])

theorem mk_append (p q : Wk) :
    (Quot.mk _ (p.append q) : Pi) = piGroup.mul (Quot.mk _ p) (Quot.mk _ q) := rfl

theorem mk_ofL (l : List DD.Wall) :
    (Quot.mk _ (ofL l) : Pi) = @List.prod Pi piGroup.toMul piGroup.toOne (l.map gen) := by
  let _ := piGroup
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    have : ofL (e :: l) = (ofL [e]).append (ofL l) := by rw [← ofL_append]; rfl
    rw [this]
    rfl

theorem gen_rev (e : DD.Wall) : gen (DD.rev e) = @Inv.inv Pi piGroup.toInv (gen e) := by
  let _ := piGroup
  have h : gen e * gen (DD.rev e) = 1 := by
    show Quot.mk _ ((ofL [e]).append (ofL [DD.rev e])) = Quot.mk _ (wNil)
    rw [← ofL_append]
    exact Quot.sound (R_pair e)
  exact (eq_inv_of_mul_eq_one_right h)

theorem gen_span (x : Pi) : ∃ l : List DD.Wall, x = @List.prod Pi piGroup.toMul piGroup.toOne (l.map gen) := by
  induction x using Quot.ind with
  | mk w =>
    refine ⟨toL w, Eq.trans ?_ (mk_ofL (toL w))⟩
    exact congrArg (Quot.mk _) (wk_ofL_toL w).symm

def liftHom (G : Type) [Group G] (f : DD.Wall → G) (hrev : ∀ e, f e * f (DD.rev e) = 1)
    (hridge : ∀ r, ((DD.ridgeLoop r).map f).prod = 1) :
    @MonoidHom Pi G piGroup.toMulOneClass.toMulOne _ :=
  letI := piGroup
  { toFun := Quot.lift (fun w => ((toL w).map f).prod) (by
      intro p q h
      induction h with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | append_congr _ _ ih1 ih2 =>
        rw [wk_toL_append, wk_toL_append, List.map_append, List.map_append, List.prod_append,
          List.prod_append, ih1, ih2]
      | backtrack e =>
        show ((toL (ofL [e, DD.rev e])).map f).prod = 1
        rw [toL_ofL]
        simpa using hrev e
      | ridge r =>
        show ((toL (ofL (DD.ridgeLoop r))).map f).prod = 1
        rw [toL_ofL]
        exact hridge r)
    map_one' := rfl
    map_mul' := by
      intro x y
      induction x using Quot.ind; induction y using Quot.ind
      show ((toL (DualWalk.append _ _)).map f).prod = _
      rw [wk_toL_append, List.map_append, List.prod_append] }

theorem liftHom_gen (G : Type) [Group G] (f : DD.Wall → G) (hrev : ∀ e, f e * f (DD.rev e) = 1)
    (hridge : ∀ r, ((DD.ridgeLoop r).map f).prod = 1) (e : DD.Wall) :
    liftHom G f hrev hridge (gen e) = f e := by
  show ((toL (ofL [e])).map f).prod = f e
  rw [toL_ofL]
  simp

theorem hom_ext' (G : Type) [Group G] (φ ψ : @MonoidHom Pi G piGroup.toMulOneClass.toMulOne _)
    (h : ∀ e, φ (gen e) = ψ (gen e)) : φ = ψ := by
  let _ := piGroup
  apply MonoidHom.ext
  intro x
  obtain ⟨l, rfl⟩ := gen_span x
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left (fun e _ => h e)

end OMA.P415467.Br
namespace OMA.P415467.Ca
open OMA.S_mo_415467

abbrev DD : DualComplex := cactus3Complex
abbrev Wk : Type := DualWalk DD () ()
abbrev Pi : Type := DualPi1 (D := DD) () (fun _ => rfl)

def wNil : Wk := DualWalk.nil (D := DD) ()

def toL : {a b : DD.Chamber} → DualWalk DD a b → List DD.Wall
  | _, _, .nil _ => []
  | _, _, .cons e p => e :: toL p

def ofL (l : List DD.Wall) : Wk := DualWalk.ofUnitList (fun _ => rfl) l

theorem ofL_nil : ofL [] = wNil := rfl
theorem ofL_cons (e : DD.Wall) (l : List DD.Wall) : ofL (e :: l) = .cons e (ofL l) := rfl

theorem w_append_nil {a b : DD.Chamber} (p : DualWalk DD a b) : p.append (.nil b) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [DualWalk.append, ih]

theorem w_append_assoc {a b c d : DD.Chamber} (p : DualWalk DD a b) (q : DualWalk DD b c)
    (r : DualWalk DD c d) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [DualWalk.append, ih]

theorem wk_assoc (p q r : Wk) : (p.append q).append r = p.append (q.append r) :=
  w_append_assoc p q r

theorem wk_append_nil (p : Wk) : p.append wNil = p := w_append_nil p

theorem ofL_append (l₁ l₂ : List DD.Wall) : ofL (l₁ ++ l₂) = (ofL l₁).append (ofL l₂) := by
  induction l₁ with
  | nil => rfl
  | cons e l ih => rw [List.cons_append, ofL_cons, ofL_cons, ih]; rfl

theorem toL_append {a b c : DD.Chamber} (p : DualWalk DD a b) (q : DualWalk DD b c) :
    toL (p.append q) = toL p ++ toL q := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [DualWalk.append, toL, ih, List.cons_append]

theorem wk_toL_append (p q : Wk) : toL (p.append q) = toL p ++ toL q := toL_append p q

theorem toL_ofL (l : List DD.Wall) : toL (ofL l) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [ofL_cons]; show e :: toL (ofL l) = e :: l; rw [ih]

theorem ofL_toL {a b : DD.Chamber} (w : DualWalk DD a b) : ofL (toL w) = w := by
  induction w with
  | nil => rfl
  | cons e p ih => simp only [toL, ofL_cons, ih]; rfl

abbrev R : Wk → Wk → Prop := DualHomotopy (D := DD) () (fun _ => rfl)

theorem R_of_eq {x y z : Wk} (h : x = y) (hr : R y z) : R x z := h ▸ hr

theorem wk_ofL_toL (w : Wk) : ofL (toL w) = w := ofL_toL w

theorem R_left (p : Wk) {q q' : Wk} (h : R q q') : R (p.append q) (p.append q') :=
  .append_congr (.refl p) h

theorem R_right {p p' : Wk} (q : Wk) (h : R p p') : R (p.append q) (p'.append q) :=
  .append_congr h (.refl q)

def wRev (w : Wk) : Wk := ofL ((toL w).reverse.map DD.rev)

theorem R_pair (e : DD.Wall) : R (ofL [e, DD.rev e]) (wNil) := .backtrack e

theorem R_pair' (e : DD.Wall) : R (ofL [DD.rev e, e]) (wNil) := by
  have := DualHomotopy.backtrack (D := DD) (c₀ := ()) (hU := fun _ => rfl) (DD.rev e)
  rw [DD.rev_rev] at this
  exact this

theorem R_rev_self_list (l : List DD.Wall) :
    R ((ofL (l.reverse.map DD.rev)).append (ofL l)) (wNil) := by
  induction l with
  | nil => exact .refl _
  | cons e l ih =>
    rw [List.reverse_cons, List.map_append, ofL_append, wk_assoc]
    have h1 : (ofL ([e].map DD.rev)).append (ofL (e :: l)) = (ofL [DD.rev e, e]).append (ofL l) := by
      rw [← ofL_append, ← ofL_append]; rfl
    rw [h1]
    refine .trans (R_left _ (R_right _ (R_pair' e))) ?_
    exact ih

theorem R_self_rev_list (l : List DD.Wall) :
    R ((ofL l).append (ofL (l.reverse.map DD.rev))) (wNil) := by
  induction l with
  | nil => exact .refl _
  | cons e l ih =>
    rw [List.reverse_cons, List.map_append, ofL_append, ofL_cons]
    have h1 : (DualWalk.cons (D := DD) e (ofL l)).append ((ofL (l.reverse.map DD.rev)).append
        (ofL ([e].map DD.rev))) =
        (ofL [e]).append (((ofL l).append (ofL (l.reverse.map DD.rev))).append (ofL [DD.rev e])) := by
      rw [wk_assoc]; rfl
    refine R_of_eq h1 ?_
    refine .trans (R_left _ (R_right _ ih)) ?_
    exact R_pair e

theorem R_rev_self (w : Wk) : R ((wRev w).append w) (wNil) := by
  have := R_rev_self_list (toL w)
  exact R_of_eq (congrArg (fun x : Wk => (wRev w).append x) (wk_ofL_toL w).symm) this

theorem R_self_rev (w : Wk) : R (w.append (wRev w)) (wNil) := by
  have := R_self_rev_list (toL w)
  exact R_of_eq (congrArg (fun x : Wk => x.append (wRev w)) (wk_ofL_toL w).symm) this

theorem R_rev_congr {p q : Wk} (h : R p q) : R (wRev p) (wRev q) := by
  have h1 : R (wRev p) ((wRev p).append (q.append (wRev q))) := by
    have := R_left (wRev p) (R_self_rev q)
    rw [wk_append_nil] at this
    exact .symm this
  have h2 : R ((wRev p).append (q.append (wRev q))) ((wRev p).append (p.append (wRev q))) :=
    R_left _ (R_right _ (.symm h))
  have h3 : R ((wRev p).append (p.append (wRev q))) (wRev q) := by
    rw [← wk_assoc]
    exact R_right (wRev q) (R_rev_self p)
  exact .trans h1 (.trans h2 h3)

def piGroup : Group Pi :=
  letI : Mul Pi := ⟨Quot.map₂ (fun p q => p.append q)
    (fun p _ _ h => R_left p h) (fun _ _ q h => R_right q h)⟩
  letI : One Pi := ⟨Quot.mk _ (wNil)⟩
  letI : Inv Pi := ⟨Quot.map wRev (fun _ _ h => R_rev_congr h)⟩
  Group.ofLeftAxioms
    (by
      intro a b c
      induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
      exact congrArg (Quot.mk _) (wk_assoc _ _ _))
    (by intro a; induction a using Quot.ind; rfl)
    (by
      intro a; induction a using Quot.ind
      exact Quot.sound (R_rev_self _))

def gen (e : DD.Wall) : Pi := Quot.mk _ (ofL [e])

theorem mk_append (p q : Wk) :
    (Quot.mk _ (p.append q) : Pi) = piGroup.mul (Quot.mk _ p) (Quot.mk _ q) := rfl

theorem mk_ofL (l : List DD.Wall) :
    (Quot.mk _ (ofL l) : Pi) = @List.prod Pi piGroup.toMul piGroup.toOne (l.map gen) := by
  let _ := piGroup
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    have : ofL (e :: l) = (ofL [e]).append (ofL l) := by rw [← ofL_append]; rfl
    rw [this]
    rfl

theorem gen_rev (e : DD.Wall) : gen (DD.rev e) = @Inv.inv Pi piGroup.toInv (gen e) := by
  let _ := piGroup
  have h : gen e * gen (DD.rev e) = 1 := by
    show Quot.mk _ ((ofL [e]).append (ofL [DD.rev e])) = Quot.mk _ (wNil)
    rw [← ofL_append]
    exact Quot.sound (R_pair e)
  exact (eq_inv_of_mul_eq_one_right h)

theorem gen_span (x : Pi) : ∃ l : List DD.Wall, x = @List.prod Pi piGroup.toMul piGroup.toOne (l.map gen) := by
  induction x using Quot.ind with
  | mk w =>
    refine ⟨toL w, Eq.trans ?_ (mk_ofL (toL w))⟩
    exact congrArg (Quot.mk _) (wk_ofL_toL w).symm

def liftHom (G : Type) [Group G] (f : DD.Wall → G) (hrev : ∀ e, f e * f (DD.rev e) = 1)
    (hridge : ∀ r, ((DD.ridgeLoop r).map f).prod = 1) :
    @MonoidHom Pi G piGroup.toMulOneClass.toMulOne _ :=
  letI := piGroup
  { toFun := Quot.lift (fun w => ((toL w).map f).prod) (by
      intro p q h
      induction h with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | append_congr _ _ ih1 ih2 =>
        rw [wk_toL_append, wk_toL_append, List.map_append, List.map_append, List.prod_append,
          List.prod_append, ih1, ih2]
      | backtrack e =>
        show ((toL (ofL [e, DD.rev e])).map f).prod = 1
        rw [toL_ofL]
        simpa using hrev e
      | ridge r =>
        show ((toL (ofL (DD.ridgeLoop r))).map f).prod = 1
        rw [toL_ofL]
        exact hridge r)
    map_one' := rfl
    map_mul' := by
      intro x y
      induction x using Quot.ind; induction y using Quot.ind
      show ((toL (DualWalk.append _ _)).map f).prod = _
      rw [wk_toL_append, List.map_append, List.prod_append] }

theorem liftHom_gen (G : Type) [Group G] (f : DD.Wall → G) (hrev : ∀ e, f e * f (DD.rev e) = 1)
    (hridge : ∀ r, ((DD.ridgeLoop r).map f).prod = 1) (e : DD.Wall) :
    liftHom G f hrev hridge (gen e) = f e := by
  show ((toL (ofL [e])).map f).prod = f e
  rw [toL_ofL]
  simp

theorem hom_ext' (G : Type) [Group G] (φ ψ : @MonoidHom Pi G piGroup.toMulOneClass.toMulOne _)
    (h : ∀ e, φ (gen e) = ψ (gen e)) : φ = ψ := by
  let _ := piGroup
  apply MonoidHom.ext
  intro x
  obtain ⟨l, rfl⟩ := gen_span x
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left (fun e _ => h e)

end OMA.P415467.Ca
namespace OMA.P415467.Br
open OMA.S_mo_415467

theorem ridge_one (r : DD.Ridge) : letI := piGroup
    ((DD.ridgeLoop r).map gen).prod = 1 := by
  letI := piGroup
  exact (mk_ofL _).symm.trans (Quot.sound (DualHomotopy.ridge (D := DD) (c₀ := ()) (hU := fun _ => rfl) r))

theorem braid_rel_pi : letI := piGroup
    gen Braid3Wall.s1 * gen Braid3Wall.s2 * gen Braid3Wall.s1 =
      gen Braid3Wall.s2 * gen Braid3Wall.s1 * gen Braid3Wall.s2 := by
  letI := piGroup
  have h := ridge_one ()
  have h1 : gen Braid3Wall.s1Inv = (gen Braid3Wall.s1)⁻¹ := gen_rev Braid3Wall.s1
  have h2 : gen Braid3Wall.s2Inv = (gen Braid3Wall.s2)⁻¹ := gen_rev Braid3Wall.s2
  change [gen Braid3Wall.s1, gen Braid3Wall.s2, gen Braid3Wall.s1, gen Braid3Wall.s2Inv,
    gen Braid3Wall.s1Inv, gen Braid3Wall.s2Inv].prod = 1 at h
  rw [h1, h2] at h
  simp only [List.prod_cons, List.prod_nil, mul_one] at h
  set a := gen Braid3Wall.s1
  set b := gen Braid3Wall.s2
  calc a * b * a = (a * (b * (a * (b⁻¹ * (a⁻¹ * b⁻¹))))) * (b * a * b) := by group
    _ = b * a * b := by rw [h, one_mul]

def fB {G : Type} [Group G] (x y : G) : DD.Wall → G
  | .s1 => x
  | .s1Inv => x⁻¹
  | .s2 => y
  | .s2Inv => y⁻¹

theorem fB_rev {G : Type} [Group G] (x y : G) : ∀ e : DD.Wall, fB x y e * fB x y (DD.rev e) = 1 := by
  intro e
  cases e <;> simp [fB, DD, braid3Complex]

theorem fB_ridge {G : Type} [Group G] (x y : G) (h : x * y * x = y * x * y) :
    ∀ r : DD.Ridge, ((DD.ridgeLoop r).map (fB x y)).prod = 1 := by
  intro r
  change [x, y, x, y⁻¹, x⁻¹, y⁻¹].prod = 1
  simp only [List.prod_cons, List.prod_nil, mul_one]
  calc x * (y * (x * (y⁻¹ * (x⁻¹ * y⁻¹)))) = (x * y * x) * (y⁻¹ * x⁻¹ * y⁻¹) := by group
    _ = 1 := by rw [h]; group

theorem braid_part :
    ∃ (inst : Group (DualPi1 (D := braid3Complex) () (fun _ => rfl))),
      (∀ (G : Type) [Group G],
        ∃ (eval : (@MonoidHom _ G inst.toMulOneClass.toMulOne _) →
            { p : G × G // p.1 * p.2 * p.1 = p.2 * p.1 * p.2 }),
          Function.Bijective eval) ∧
      (∃ x y : DualPi1 (D := braid3Complex) () (fun _ => rfl),
        inst.mul x y ≠ inst.mul y x) := by
  letI := piGroup
  refine ⟨piGroup, fun G _ => ?_, ?_⟩
  · refine ⟨fun φ => ⟨(φ (gen Braid3Wall.s1), φ (gen Braid3Wall.s2)), ?_⟩, ?_, ?_⟩
    · simp only [← map_mul]
      rw [braid_rel_pi]
    · intro φ ψ hφψ
      have e1 := congrArg (fun p => p.1.1) hφψ
      have e2 := congrArg (fun p => p.1.2) hφψ
      simp only at e1 e2
      apply hom_ext'
      intro e
      cases e with
      | s1 => exact e1
      | s2 => exact e2
      | s1Inv =>
        have h1 : gen Braid3Wall.s1Inv = (gen Braid3Wall.s1)⁻¹ := gen_rev Braid3Wall.s1
        rw [h1, map_inv, map_inv, e1]
      | s2Inv =>
        have h2 : gen Braid3Wall.s2Inv = (gen Braid3Wall.s2)⁻¹ := gen_rev Braid3Wall.s2
        rw [h2, map_inv, map_inv, e2]
    · rintro ⟨⟨x, y⟩, h⟩
      refine ⟨liftHom G (fB x y) (fB_rev x y) (fB_ridge x y h), ?_⟩
      apply Subtype.ext
      exact Prod.ext (liftHom_gen G _ _ _ Braid3Wall.s1) (liftHom_gen G _ _ _ Braid3Wall.s2)
  · refine ⟨gen Braid3Wall.s1, gen Braid3Wall.s2, ?_⟩
    intro h
    have hb : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 * Equiv.swap 0 1 =
        Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
    have := congrArg (liftHom (Equiv.Perm (Fin 3)) (fB (Equiv.swap 0 1) (Equiv.swap 1 2))
      (fB_rev _ _) (fB_ridge _ _ hb)) h
    change liftHom _ _ _ _ (gen Braid3Wall.s1 * gen Braid3Wall.s2) =
      liftHom _ _ _ _ (gen Braid3Wall.s2 * gen Braid3Wall.s1) at this
    have l1 := liftHom_gen (Equiv.Perm (Fin 3)) (fB (Equiv.swap 0 1) (Equiv.swap 1 2))
      (fB_rev _ _) (fB_ridge _ _ hb) Braid3Wall.s1
    have l2 := liftHom_gen (Equiv.Perm (Fin 3)) (fB (Equiv.swap 0 1) (Equiv.swap 1 2))
      (fB_rev _ _) (fB_ridge _ _ hb) Braid3Wall.s2
    rw [map_mul, map_mul, l1, l2] at this
    revert this
    decide

end OMA.P415467.Br

namespace OMA.P415467.Ca
open OMA.S_mo_415467

theorem ridge_one (r : DD.Ridge) : letI := piGroup
    ((DD.ridgeLoop r).map gen).prod = 1 := by
  letI := piGroup
  exact (mk_ofL _).symm.trans (Quot.sound (DualHomotopy.ridge (D := DD) (c₀ := ()) (hU := fun _ => rfl) r))

theorem sq_one (e : Cactus3Wall) : letI := piGroup; gen e * gen e = 1 := by
  letI := piGroup
  cases e
  · have h := ridge_one Cactus3Ridge.inv12
    change [gen Cactus3Wall.s12, gen Cactus3Wall.s12].prod = 1 at h
    simpa using h
  · have h := ridge_one Cactus3Ridge.inv23
    change [gen Cactus3Wall.s23, gen Cactus3Wall.s23].prod = 1 at h
    simpa using h
  · have h := ridge_one Cactus3Ridge.inv13
    change [gen Cactus3Wall.s13, gen Cactus3Wall.s13].prod = 1 at h
    simpa using h

theorem nested_pi : letI := piGroup
    gen Cactus3Wall.s13 * gen Cactus3Wall.s12 * gen Cactus3Wall.s13 = gen Cactus3Wall.s23 := by
  letI := piGroup
  have h := ridge_one Cactus3Ridge.nested
  change [gen Cactus3Wall.s13, gen Cactus3Wall.s12, gen Cactus3Wall.s13,
    gen Cactus3Wall.s23].prod = 1 at h
  simp only [List.prod_cons, List.prod_nil, mul_one] at h
  have h23 := sq_one Cactus3Wall.s23
  set a := gen Cactus3Wall.s12
  set b := gen Cactus3Wall.s23
  set c := gen Cactus3Wall.s13
  calc c * a * c = c * a * c * (b * b) := by rw [h23, mul_one]
    _ = (c * (a * (c * b))) * b := by group
    _ = b := by rw [h, one_mul]

def fC {G : Type} (x y z : G) : DD.Wall → G
  | .s12 => x
  | .s23 => y
  | .s13 => z

theorem fC_rev {G : Type} [Group G] (x y z : G) (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    ∀ e : DD.Wall, fC x y z e * fC x y z (DD.rev e) = 1 := by
  intro e
  cases e
  · exact hx
  · exact hy
  · exact hz

theorem fC_ridge {G : Type} [Group G] (x y z : G) (hx : x * x = 1) (hy : y * y = 1)
    (hz : z * z = 1) (h : z * x * z = y) :
    ∀ r : DD.Ridge, ((DD.ridgeLoop r).map (fC x y z)).prod = 1 := by
  intro r
  cases r
  · change [x, x].prod = 1; simpa using hx
  · change [y, y].prod = 1; simpa using hy
  · change [z, z].prod = 1; simpa using hz
  · change [z, x, z, y].prod = 1
    simp only [List.prod_cons, List.prod_nil, mul_one]
    calc z * (x * (z * y)) = (z * x * z) * y := by group
      _ = 1 := by rw [h, hy]

theorem cactus_part :
    ∃ (inst : Group (DualPi1 (D := cactus3Complex) () (fun _ => rfl))),
      (∀ (G : Type) [Group G],
        ∃ (eval : (@MonoidHom _ G inst.toMulOneClass.toMulOne _) →
            { t : G × G × G //
              t.1 * t.1 = 1 ∧ t.2.1 * t.2.1 = 1 ∧ t.2.2 * t.2.2 = 1 ∧
              t.2.2 * t.1 * t.2.2 = t.2.1 }),
          Function.Bijective eval) ∧
      (∃ x y : DualPi1 (D := cactus3Complex) () (fun _ => rfl),
        inst.mul x y ≠ inst.mul y x) := by
  letI := piGroup
  refine ⟨piGroup, fun G _ => ?_, ?_⟩
  · refine ⟨fun φ => ⟨(φ (gen Cactus3Wall.s12), φ (gen Cactus3Wall.s23), φ (gen Cactus3Wall.s13)),
      ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [← map_mul, sq_one, map_one]
    · simp only [← map_mul, sq_one, map_one]
    · simp only [← map_mul, sq_one, map_one]
    · simp only [← map_mul]; rw [nested_pi]
    · intro φ ψ hφψ
      have e1 := congrArg (fun p => p.1.1) hφψ
      have e2 := congrArg (fun p => p.1.2.1) hφψ
      have e3 := congrArg (fun p => p.1.2.2) hφψ
      simp only at e1 e2 e3
      apply hom_ext'
      intro e
      cases e
      · exact e1
      · exact e2
      · exact e3
    · rintro ⟨⟨x, y, z⟩, hx, hy, hz, h⟩
      refine ⟨liftHom G (fC x y z) (fC_rev x y z hx hy hz) (fC_ridge x y z hx hy hz h), ?_⟩
      apply Subtype.ext
      exact Prod.ext (liftHom_gen G _ _ _ Cactus3Wall.s12)
        (Prod.ext (liftHom_gen G _ _ _ Cactus3Wall.s23) (liftHom_gen G _ _ _ Cactus3Wall.s13))
  · refine ⟨gen Cactus3Wall.s12, gen Cactus3Wall.s23, ?_⟩
    intro h
    have hx : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 1 = 1 := by decide
    have hy : (Equiv.swap (1 : Fin 3) 2) * Equiv.swap 1 2 = 1 := by decide
    have hz : (Equiv.swap (0 : Fin 3) 2) * Equiv.swap 0 2 = 1 := by decide
    have hn : (Equiv.swap (0 : Fin 3) 2) * Equiv.swap 0 1 * Equiv.swap 0 2 = Equiv.swap 1 2 := by
      decide
    have := congrArg (liftHom (Equiv.Perm (Fin 3)) (fC (Equiv.swap 0 1) (Equiv.swap 1 2)
      (Equiv.swap 0 2)) (fC_rev _ _ _ hx hy hz) (fC_ridge _ _ _ hx hy hz hn)) h
    change liftHom _ _ _ _ (gen Cactus3Wall.s12 * gen Cactus3Wall.s23) =
      liftHom _ _ _ _ (gen Cactus3Wall.s23 * gen Cactus3Wall.s12) at this
    have l1 := liftHom_gen (Equiv.Perm (Fin 3)) (fC (Equiv.swap 0 1) (Equiv.swap 1 2)
      (Equiv.swap 0 2)) (fC_rev _ _ _ hx hy hz) (fC_ridge _ _ _ hx hy hz hn) Cactus3Wall.s12
    have l2 := liftHom_gen (Equiv.Perm (Fin 3)) (fC (Equiv.swap 0 1) (Equiv.swap 1 2)
      (Equiv.swap 0 2)) (fC_rev _ _ _ hx hy hz) (fC_ridge _ _ _ hx hy hz hn) Cactus3Wall.s23
    rw [map_mul, map_mul, l1, l2] at this
    revert this
    decide

end OMA.P415467.Ca

theorem OMA.solution : type_of% @OMA.S_mo_415467.main := by
  refine ⟨?_, ?_, OMA.P415467.pinched_part, OMA.P415467.cone_part, OMA.P415467.Br.braid_part,
    OMA.P415467.Ca.cactus_part⟩
  · intro M C
    exact ⟨fun c₁ c₂ h1 h2 γ => OMA.P415467.path_transversal C c₁ c₂ h1 h2 γ,
      fun c₀ hc₀ => ⟨OMA.P415467.tGroup M c₀ hc₀, OMA.P415467.bGroup M c₀,
        OMA.P415467.phiHom M c₀ hc₀, fun _ => rfl, OMA.P415467.phiHom_surj M C c₀ hc₀⟩⟩
  · intro M C S
    exact ⟨fun c₁ c₂ w₁ w₂ => OMA.P415467.trans_iff C S w₁ w₂,
      fun c₀ hc₀ => ⟨OMA.P415467.tGroup M c₀ hc₀, OMA.P415467.bGroup M c₀,
        OMA.P415467.phiHom M c₀ hc₀, fun _ => rfl,
        ⟨OMA.P415467.phiHom_inj M C S c₀ hc₀, OMA.P415467.phiHom_surj M C c₀ hc₀⟩⟩⟩

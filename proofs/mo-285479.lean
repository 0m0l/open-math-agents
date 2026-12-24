import OMAStatements.S_mo_285479
import Mathlib
-- Credit: @pankajarm

namespace OMA.Sec285479
open OMA.S_mo_285479

/-! ### Combinatorics of tree quivers -/

theorem red_tail_fwd {Q : FinQuiver} {u v w : Q.V} (a : Q.E) (hs : Q.src a = v) (ht : Q.tgt a = w)
    (p : UWalk Q u v) (h : (UWalk.fwd a hs ht p).Reduced) : p.Reduced := by
  cases p with
  | nil => simp [UWalk.Reduced]
  | fwd a' hs' ht' p' => simpa [UWalk.Reduced] using h
  | bwd a' hs' ht' p' => simp only [UWalk.Reduced] at h; exact h.2

theorem red_tail_bwd {Q : FinQuiver} {u v w : Q.V} (a : Q.E) (ht : Q.tgt a = v) (hs : Q.src a = w)
    (p : UWalk Q u v) (h : (UWalk.bwd a ht hs p).Reduced) : p.Reduced := by
  cases p with
  | nil => simp [UWalk.Reduced]
  | fwd a' hs' ht' p' => simp only [UWalk.Reduced] at h; exact h.2
  | bwd a' hs' ht' p' => simpa [UWalk.Reduced] using h

theorem red_fwd_or {Q : FinQuiver} {u v : Q.V} (p : UWalk Q u v) (a : Q.E) (hs : Q.src a = v)
    (h : p.Reduced) : (UWalk.fwd a hs rfl p).Reduced ∨
      ∃ p' : UWalk Q u (Q.tgt a), p = UWalk.bwd a rfl hs p' := by
  cases p with
  | nil => left; simp [UWalk.Reduced]
  | fwd a' hs' ht' p' => left; simpa [UWalk.Reduced] using h
  | bwd a' ht' hs' p' =>
    by_cases e : a = a'
    · subst e; subst ht'; right; exact ⟨p', rfl⟩
    · left; simp only [UWalk.Reduced]; exact ⟨e, h⟩

section tree
variable {Q : FinQuiver} (hT : IsTreeQuiver Q)
include hT

theorem red_uniq {u v : Q.V} {p q : UWalk Q u v} (hp : p.Reduced) (hq : q.Reduced) : p = q :=
  (hT u v).unique hp hq

noncomputable def W (r v : Q.V) : UWalk Q r v := (hT r v).choose

theorem W_red (r v : Q.V) : (W hT r v).Reduced := (hT r v).choose_spec.1

theorem W_eq {r v : Q.V} {p : UWalk Q r v} (hp : p.Reduced) : W hT r v = p :=
  red_uniq hT (W_red hT r v) hp

theorem no_loop (a : Q.E) : Q.src a ≠ Q.tgt a := by
  intro h
  have := red_uniq hT (p := UWalk.fwd a rfl h.symm (.nil (Q.src a))) (q := .nil (Q.src a))
    (by simp [UWalk.Reduced]) (by simp [UWalk.Reduced])
  cases this

theorem W_step (r : Q.V) (a : Q.E) :
    W hT r (Q.tgt a) = .fwd a rfl rfl (W hT r (Q.src a)) ∨
    W hT r (Q.src a) = .bwd a rfl rfl (W hT r (Q.tgt a)) := by
  rcases red_fwd_or (W hT r (Q.src a)) a rfl (W_red hT r _) with h | ⟨p', h⟩
  · left; exact W_eq hT h
  · right
    have h2 := W_red hT r (Q.src a)
    rw [h] at h2
    rw [W_eq hT (red_tail_bwd _ _ _ _ h2)]; exact h

end tree

/-- incidence -/
def Inc (Q : FinQuiver) (a : Q.E) (v : Q.V) : Prop := v = Q.src a ∨ v = Q.tgt a

section tree
variable {Q : FinQuiver} (hT : IsTreeQuiver Q)
include hT

/-- two distinct edges share at most one vertex -/
theorem share_uniq {a b : Q.E} (hab : a ≠ b) {u v : Q.V} (hau : Inc Q a u) (hav : Inc Q a v)
    (hbu : Inc Q b u) (hbv : Inc Q b v) : u = v := by
  by_contra huv
  have key : ∀ c : Q.E, Inc Q c u → Inc Q c v →
      (∃ (h1 : Q.src c = u) (h2 : Q.tgt c = v), W hT u v = .fwd c h1 h2 (.nil u)) ∨
      (∃ (h1 : Q.tgt c = u) (h2 : Q.src c = v), W hT u v = .bwd c h1 h2 (.nil u)) := by
    intro c h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) huv
    · left; exact ⟨h1.symm, h2.symm, W_eq hT (by simp [UWalk.Reduced])⟩
    · right; exact ⟨h1.symm, h2.symm, W_eq hT (by simp [UWalk.Reduced])⟩
    · exact absurd (h1.trans h2.symm) huv
  rcases key a hau hav with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;>
  rcases key b hbu hbv with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;>
  · rw [h1] at h2; first | (cases h2; done) | (cases h2; exact hab rfl)

end tree

def toW {Q : FinQuiver} : ∀ {u v : Q.V}, QPath Q u v → UWalk Q u v
  | _, _, .nil v => .nil v
  | _, _, .cons a hs ht p => .fwd a hs ht (toW p)

theorem toW_red {Q : FinQuiver} : ∀ {u v : Q.V} (p : QPath Q u v), (toW p).Reduced
  | _, _, .nil v => by simp [toW, UWalk.Reduced]
  | _, _, .cons a hs ht (.nil _) => by simp [toW, UWalk.Reduced]
  | _, _, .cons a hs ht (.cons b hs' ht' p) => by
    have := toW_red (.cons b hs' ht' p)
    simpa [toW, UWalk.Reduced] using this

theorem toW_inj {Q : FinQuiver} {u v : Q.V} (p q : QPath Q u v) (h : toW p = toW q) : p = q := by
  induction p with
  | nil => cases q with
    | nil => rfl
    | cons a hs ht q => simp [toW] at h
  | cons a hs ht p ih => cases q with
    | nil => simp [toW] at h
    | cons a' hs' ht' q =>
      simp only [toW] at h
      subst hs; subst hs'
      rw [UWalk.fwd.injEq] at h
      obtain ⟨_, h1, h2⟩ := h
      subst h1
      rw [ih q (eq_of_heq h2)]

theorem top_fwd {Q : FinQuiver} {u v y : Q.V} (p : QPath Q u y) (b : Q.E) (hs : Q.src b = v)
    (ht : Q.tgt b = y) (w : UWalk Q u v) (h : toW p = .fwd b hs ht w) :
    Nonempty (QPath Q u v) := by
  cases p with
  | nil => simp [toW] at h
  | cons a hs' ht' p =>
    simp only [toW] at h
    rw [UWalk.fwd.injEq] at h
    obtain ⟨h0, _, _⟩ := h
    subst h0
    exact ⟨p⟩

def len {Q : FinQuiver} : ∀ {u v : Q.V}, QPath Q u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ p => len p + 1

theorem len_comp {Q : FinQuiver} {u v w : Q.V} (q : QPath Q v w) (p : QPath Q u v) :
    len (q.comp p) = len q + len p := by
  induction q with
  | nil => simp [QPath.comp, len]
  | cons a hs ht q ih => simp [QPath.comp, len, ih]; omega

theorem eq_of_len {Q : FinQuiver} {u v : Q.V} (p : QPath Q u v) (h : len p = 0) : u = v := by
  cases p with
  | nil => rfl
  | cons => simp [len] at h

section tree
variable {Q : FinQuiver} (hT : IsTreeQuiver Q)
include hT

theorem path_sub (u v : Q.V) : Subsingleton (QPath Q u v) :=
  ⟨fun p q => toW_inj p q (red_uniq hT (toW_red p) (toW_red q))⟩

theorem path_antisymm {u v : Q.V} (p : QPath Q u v) (q : QPath Q v u) : u = v := by
  have h := (path_sub hT u u).elim (q.comp p) (.nil u)
  have h2 := congrArg len h
  rw [len_comp] at h2
  exact eq_of_len p (by simp only [len] at h2; omega)

theorem path_edge {a : Q.E} {j : Q.V} (p : QPath Q (Q.src a) j) (q : QPath Q j (Q.tgt a)) :
    Inc Q a j := by
  have h := (path_sub hT _ _).elim (q.comp p) (QPath.arrow a)
  have h2 := congrArg len h
  rw [len_comp] at h2
  simp [len, QPath.arrow] at h2
  by_cases h3 : len p = 0
  · left; exact (eq_of_len p h3).symm
  · right; exact eq_of_len q (by omega)

omit hT in
def OverB (b : Q.E) : ∀ {u v : Q.V}, UWalk Q u v → Prop
  | _, _, .nil _ => False
  | _, _, .fwd _ _ _ w => OverB b w
  | _, _, .bwd a _ _ _ => a = b

/-- after a backward step, a forward path either cancels it or keeps it. -/
theorem fwd_from_bwd (r : Q.V) (b : Q.E) {x y : Q.V} (q : QPath Q x y)
    (hb : OverB b (W hT r x)) :
    Nonempty (QPath Q (Q.tgt b) y) ∨ OverB b (W hT r y) := by
  revert hb
  induction q with
  | nil => intro hb; right; exact hb
  | cons e hs ht q ih =>
    intro hb
    subst hs; subst ht
    rcases ih hb with ⟨⟨q'⟩⟩ | h
    · left; exact ⟨.cons e rfl rfl q'⟩
    · rcases W_step hT r e with h' | h'
      · right; rw [h']; simpa [OverB] using h
      · left; rw [h'] at h
        have : e = b := by simpa [OverB] using h
        subst this; exact ⟨.nil _⟩

theorem share_of_paths {a b : Q.E} (p : QPath Q (Q.src a) (Q.tgt b))
    (q : QPath Q (Q.src b) (Q.tgt a)) : ∃ v, Inc Q a v ∧ Inc Q b v := by
  rcases W_step hT (Q.src a) b with h | h
  · have h1 : W hT (Q.src a) (Q.tgt b) = toW p := W_eq hT (toW_red p)
    rw [h] at h1
    obtain ⟨p'⟩ := top_fwd p b rfl rfl _ h1.symm
    exact ⟨_, path_edge hT p' q, Or.inl rfl⟩
  · have h1 : OverB b (W hT (Q.src a) (Q.src b)) := by rw [h]; simp [OverB]
    rcases fwd_from_bwd hT _ b q h1 with ⟨⟨q'⟩⟩ | h2
    · exact ⟨_, path_edge hT p q', Or.inr rfl⟩
    · rw [W_eq hT (p := UWalk.fwd a rfl rfl (.nil _)) (by simp [UWalk.Reduced])] at h2
      simp [OverB] at h2

omit hT in
theorem paths_of_share {a b : Q.E} {v : Q.V} (ha : Inc Q a v) (hb : Inc Q b v) :
    Nonempty (QPath Q (Q.src a) (Q.tgt b)) := by
  have h1 : Nonempty (QPath Q (Q.src a) v) := by
    rcases ha with rfl | rfl
    · exact ⟨.nil _⟩
    · exact ⟨.arrow a⟩
  have h2 : Nonempty (QPath Q v (Q.tgt b)) := by
    rcases hb with rfl | rfl
    · exact ⟨.arrow b⟩
    · exact ⟨.nil _⟩
  exact ⟨h2.some.comp h1.some⟩

theorem exists_inc {u v : Q.V} (h : u ≠ v) : ∃ a, Inc Q a v := by
  have := W hT u v
  cases this with
  | nil => exact absurd rfl h
  | fwd a hs ht _ => exact ⟨a, Or.inr ht.symm⟩
  | bwd a ht hs _ => exact ⟨a, Or.inl hs.symm⟩

/-- propagation along the tree -/
theorem propagate (P : Q.V → Prop) (r : Q.V) (hr : P r)
    (hstep : ∀ a, P (Q.src a) ↔ P (Q.tgt a)) (v : Q.V) : P v := by
  have : ∀ {u v : Q.V}, UWalk Q u v → P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | fwd a hs ht _ ih => subst hs; subst ht; exact fun h => (hstep a).1 (ih h)
    | bwd a ht hs _ ih => subst hs; subst ht; exact fun h => (hstep a).2 (ih h)
  exact this (W hT r v) hr

end tree

section gw
variable {K : Type} [CommRing K] {Q : FinQuiver}

/-- solution propagated along walks -/
def gw (t : Q.E → K) (s : Q.V → Q.E → Q.E → K) (g0 : Q.E → K) :
    ∀ {u v : Q.V}, UWalk Q u v → Q.E → K
  | _, _, .nil _, a => g0 a
  | _, v, .fwd e _ _ w, a => if a = e then t e - gw t s g0 w e else s v a e - (t e - gw t s g0 w e)
  | _, v, .bwd e _ _ w, a => if a = e then t e - gw t s g0 w e else s v a e - (t e - gw t s g0 w e)

theorem gw_solve (hT : IsTreeQuiver Q) (r : Q.V) (t : Q.E → K) (s : Q.V → Q.E → Q.E → K)
    (hs : ∀ v a b, s v a b = s v b a) (g0 : Q.E → K)
    (hdeg : ∀ v, v ≠ r → ∀ a b c, Inc Q a v → Inc Q b v → Inc Q c v → a = b ∨ b = c ∨ a = c) :
    ∃ g : Q.E → Q.V → K, (∀ a, g a (Q.src a) + g a (Q.tgt a) = t a) ∧
      (∀ a, g a r = g0 a) ∧
      (∀ v, v ≠ r → ∀ a b, a ≠ b → Inc Q a v → Inc Q b v → g a v + g b v = s v a b) := by
  refine ⟨fun a v => gw t s g0 (W hT r v) a, ?_, ?_, ?_⟩
  · intro a
    dsimp only
    rcases W_step hT r a with h | h
    · rw [h]; simp [gw]
    · rw [h]; simp [gw]
  · intro a
    dsimp only
    rw [W_eq hT (p := .nil r) (by simp [UWalk.Reduced])]; simp [gw]
  · intro v hv a b hab ha hb
    dsimp only
    generalize W hT r v = w
    have fin : ∀ (e : Q.E) (G : K), Inc Q e v →
      (if a = e then G else s v a e - G) + (if b = e then G else s v b e - G) = s v a b := by
      intro e G he
      by_cases h1 : a = e
      · subst h1; rw [if_pos rfl, if_neg (Ne.symm hab), hs v b a]; ring
      · by_cases h2 : b = e
        · subst h2; rw [if_pos rfl, if_neg h1]; ring
        · rcases hdeg v hv a b e ha hb he with h | h | h
          · exact absurd h hab
          · exact absurd h h2
          · exact absurd h h1
    cases w with
    | nil => exact absurd rfl hv
    | fwd e hs' ht' w => simp only [gw]; exact fin e _ (Or.inr ht'.symm)
    | bwd e ht' hs' w => simp only [gw]; exact fin e _ (Or.inl hs'.symm)

end gw

section homs
variable {K : Type} [CommRing K] {P P' P'' : Type}

open Classical in
noncomputable def ex (φ : P → K) : K := if h : Nonempty P then φ h.some else 0

theorem ex_eq [Subsingleton P] (p : P) (φ : P → K) : ex φ = φ p := by
  unfold ex
  rw [dif_pos ⟨p⟩]
  exact congrArg φ (Subsingleton.elim _ _)

theorem ex_empty (h : ¬ Nonempty P) (φ : P → K) : ex φ = 0 := by
  unfold ex; rw [dif_neg h]

theorem ex_add (φ ψ : P → K) : ex (φ + ψ) = ex φ + ex ψ := by
  unfold ex; split_ifs <;> simp

theorem ex_smul (c : K) (φ : P → K) : ex (c • φ) = c * ex φ := by
  unfold ex; split_ifs <;> simp

noncomputable def mkH (P P' : Type) (c : K) : (P → K) →ₗ[K] (P' → K) where
  toFun φ := fun _ => c * ex φ
  map_add' φ ψ := by funext q; simp [ex_add, mul_add]
  map_smul' d φ := by funext q; simp [ex_smul]; ring

noncomputable def ev : ((P → K) →ₗ[K] (P' → K)) →ₗ[K] K where
  toFun F := ex (F (fun _ => 1))
  map_add' F G := by simp [ex_add]
  map_smul' d F := by simp [ex_smul]

theorem ev_left (h : ¬ Nonempty P) (F : (P → K) →ₗ[K] (P' → K)) : ev F = 0 := by
  have : (fun _ => 1 : P → K) = 0 := by
    funext p; exact absurd ⟨p⟩ h
  show ex (F (fun _ => 1)) = 0
  rw [this, map_zero]; unfold ex; split_ifs <;> simp

theorem ev_right (h : ¬ Nonempty P') (F : (P → K) →ₗ[K] (P' → K)) : ev F = 0 :=
  ex_empty h _

theorem ev_mk [Subsingleton P] [Subsingleton P'] (h : Nonempty P) (h' : Nonempty P') (c : K) :
    ev (mkH P P' c) = c := by
  obtain ⟨p⟩ := h; obtain ⟨q⟩ := h'
  show ex (fun _ : P' => c * ex (fun _ : P => (1 : K))) = c
  rw [ex_eq q, ex_eq p, mul_one]

theorem hom_ext [Subsingleton P] [Subsingleton P'] {F G : (P → K) →ₗ[K] (P' → K)}
    (h : Nonempty P → Nonempty P' → ev F = ev G) : F = G := by
  apply LinearMap.ext
  intro φ
  funext q
  by_cases hp : Nonempty P
  · obtain ⟨p⟩ := hp
    have h1 : φ = φ p • (fun _ => 1 : P → K) := by
      funext p'; simp [Subsingleton.elim p' p]
    have h2 : ex (F (fun _ => 1)) = ex (G (fun _ => 1)) := h ⟨p⟩ ⟨q⟩
    rw [ex_eq q, ex_eq q] at h2
    rw [h1, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, h2]
  · have : φ = 0 := by funext p; exact absurd ⟨p⟩ hp
    rw [this, map_zero, map_zero]

end homs

section strip
variable {K : Type} [CommRing K] {Q : FinQuiver}

theorem stripHead_cons (a : Q.E) {u : Q.V} (p : QPath Q u (Q.src a)) :
    (QPath.cons a rfl rfl p).stripHead a = some p := by
  simp [QPath.stripHead]

theorem stripTail_comp (b : Q.E) {v : Q.V} (p : QPath Q (Q.tgt b) v) :
    (p.comp (QPath.arrow b)).stripTail b = some p := by
  induction p with
  | nil => simp [QPath.comp, QPath.arrow, QPath.stripTail]
  | cons a hs ht p ih =>
    cases p with
    | nil => simp [QPath.comp, QPath.arrow, QPath.stripTail]
    | cons a' hs' ht' p' =>
      simp only [QPath.comp] at ih ⊢
      simp only [QPath.stripTail]
      rw [ih]; rfl

theorem ev_regL (hT : IsTreeQuiver Q) {P : Type} (a : Q.E) (j : Q.V)
    (hq : Nonempty (QPath Q j (Q.tgt a))) (F : (P → K) →ₗ[K] (QPath Q j (Q.src a) → K)) :
    ev ((regL K Q a j).comp F) = ev F := by
  obtain ⟨q⟩ := hq
  have := path_sub hT
  show ex (regL K Q a j (F _)) = ex (F _)
  rw [ex_eq q]
  by_cases hp : Nonempty (QPath Q j (Q.src a))
  · obtain ⟨p⟩ := hp
    rw [ex_eq p, Subsingleton.elim q (QPath.cons a rfl rfl p)]
    simp only [regL, LinearMap.coe_mk, AddHom.coe_mk, stripHead_cons]
  · rw [ex_empty hp]
    simp only [regL, LinearMap.coe_mk, AddHom.coe_mk]
    cases h : q.stripHead a with
    | none => rfl
    | some p => exact absurd ⟨p⟩ hp

theorem ev_regR (hT : IsTreeQuiver Q) {P : Type} (i : Q.V) (b : Q.E)
    (hq : Nonempty (QPath Q (Q.src b) i)) (F : (P → K) →ₗ[K] (QPath Q (Q.tgt b) i → K)) :
    ev ((regR K Q i b).comp F) = ev F := by
  obtain ⟨q⟩ := hq
  have := path_sub hT
  show ex (regR K Q i b (F _)) = ex (F _)
  rw [ex_eq q]
  by_cases hp : Nonempty (QPath Q (Q.tgt b) i)
  · obtain ⟨p⟩ := hp
    rw [ex_eq p, Subsingleton.elim q (p.comp (QPath.arrow b))]
    simp only [regR, LinearMap.coe_mk, AddHom.coe_mk, stripTail_comp]
  · rw [ex_empty hp]
    simp only [regR, LinearMap.coe_mk, AddHom.coe_mk]
    cases h : q.stripTail b with
    | none => rfl
    | some p => exact absurd ⟨p⟩ hp

theorem ev_dualL {P : Type} (a : Q.E) (j : Q.V)
    (F : (QPath Q (Q.tgt a) j → K) →ₗ[K] (P → K)) :
    ev (F.comp (dualL K Q a j)) = ev F := rfl

theorem ev_dualR {P : Type} (i : Q.V) (b : Q.E)
    (F : (QPath Q i (Q.src b) → K) →ₗ[K] (P → K)) :
    ev (F.comp (dualR K Q i b)) = ev F := rfl

theorem ev_d01 (hT : IsTreeQuiver Q) (f : Cochain0 K Q) (a : Q.E) (j : Q.V)
    (hq : Nonempty (QPath Q j (Q.tgt a))) :
    ev ((diff0 K Q f).1 a j) = ev (f (Q.src a) j) - ev (f (Q.tgt a) j) := by
  show ev ((regL K Q a j).comp (f (Q.src a) j) - (f (Q.tgt a) j).comp (dualL K Q a j)) = _
  rw [map_sub, ev_regL hT a j hq, ev_dualL]

theorem ev_d02 (hT : IsTreeQuiver Q) (f : Cochain0 K Q) (i : Q.V) (b : Q.E)
    (hq : Nonempty (QPath Q (Q.src b) i)) :
    ev ((diff0 K Q f).2 i b) = ev (f i (Q.src b)) - ev (f i (Q.tgt b)) := by
  show ev ((f i (Q.src b)).comp (dualR K Q i b) - (regR K Q i b).comp (f i (Q.tgt b))) = _
  rw [map_sub, ev_regR hT i b hq, ev_dualR]

theorem ev_d1 (hT : IsTreeQuiver Q) (f : Cochain1 K Q) (a b : Q.E)
    (hq : Nonempty (QPath Q (Q.src b) (Q.tgt a))) :
    ev (diff1 K Q f a b) = (ev (f.1 a (Q.src b)) - ev (f.1 a (Q.tgt b))) -
      (ev (f.2 (Q.src a) b) - ev (f.2 (Q.tgt a) b)) := by
  show ev (((f.1 a (Q.src b)).comp (dualR K Q (Q.src a) b) -
        (regR K Q (Q.tgt a) b).comp (f.1 a (Q.tgt b))) -
      ((regL K Q a (Q.src b)).comp (f.2 (Q.src a) b) -
        (f.2 (Q.tgt a) b).comp (dualL K Q a (Q.tgt b)))) = _
  rw [map_sub, map_sub, map_sub, ev_regR hT _ b hq, ev_regL hT a _ hq, ev_dualR, ev_dualL]

end strip

section coords
variable {K : Type} [CommRing K] {Q : FinQuiver}

noncomputable def eps (K : Type) [CommRing K] {Q : FinQuiver} (a : Q.E) (v : Q.V) : K :=
  if v = Q.src a then 1 else -1

theorem eps_mul (a : Q.E) (v : Q.V) : eps K a v * eps K a v = 1 := by
  unfold eps; split_ifs <;> ring

theorem eps_src (a : Q.E) : eps K a (Q.src a) = 1 := by simp [eps]

theorem eps_tgt (hT : IsTreeQuiver Q) (a : Q.E) : eps K a (Q.tgt a) = -1 := by
  simp [eps, (no_loop hT a).symm]

noncomputable def X (f : Cochain1 K Q) (a : Q.E) (v : Q.V) : K := eps K a v * ev (f.1 a v)
noncomputable def Y (f : Cochain1 K Q) (a : Q.E) (v : Q.V) : K := eps K a v * ev (f.2 v a)

theorem f1_eq (f : Cochain1 K Q) (a : Q.E) (v : Q.V) : ev (f.1 a v) = eps K a v * X f a v := by
  rw [X, ← mul_assoc, eps_mul, one_mul]
theorem f2_eq (f : Cochain1 K Q) (a : Q.E) (v : Q.V) : ev (f.2 v a) = eps K a v * Y f a v := by
  rw [Y, ← mul_assoc, eps_mul, one_mul]

theorem inc_paths {a : Q.E} {v : Q.V} (h : Inc Q a v) :
    Nonempty (QPath Q (Q.src a) v) ∧ Nonempty (QPath Q v (Q.tgt a)) := by
  rcases h with rfl | rfl
  · exact ⟨⟨.nil _⟩, ⟨.arrow a⟩⟩
  · exact ⟨⟨.arrow a⟩, ⟨.nil _⟩⟩

theorem f1_zero (hT : IsTreeQuiver Q) (f : Cochain1 K Q) (a : Q.E) (v : Q.V) (h : ¬ Inc Q a v) :
    ev (f.1 a v) = 0 := by
  by_cases h1 : Nonempty (QPath Q (Q.src a) v)
  · by_cases h2 : Nonempty (QPath Q v (Q.tgt a))
    · exact absurd (path_edge hT h1.some h2.some) h
    · exact ev_right h2 _
  · exact ev_left h1 _

theorem f2_zero (hT : IsTreeQuiver Q) (f : Cochain1 K Q) (a : Q.E) (v : Q.V) (h : ¬ Inc Q a v) :
    ev (f.2 v a) = 0 := by
  by_cases h1 : Nonempty (QPath Q (Q.src a) v)
  · by_cases h2 : Nonempty (QPath Q v (Q.tgt a))
    · exact absurd (path_edge hT h1.some h2.some) h
    · exact ev_left h2 _
  · exact ev_right h1 _

theorem f0_zero (hT : IsTreeQuiver Q) (f : Cochain0 K Q) {i j : Q.V} (h : i ≠ j) :
    ev (f i j) = 0 := by
  by_cases h1 : Nonempty (QPath Q i j)
  · by_cases h2 : Nonempty (QPath Q j i)
    · exact absurd (path_antisymm hT h1.some h2.some) h
    · exact ev_right h2 _
  · exact ev_left h1 _

theorem c1_ext (hT : IsTreeQuiver Q) {f g : Cochain1 K Q}
    (hX : ∀ a v, Inc Q a v → X f a v = X g a v) (hY : ∀ a v, Inc Q a v → Y f a v = Y g a v) :
    f = g := by
  have := path_sub hT
  apply Prod.ext
  · funext a v
    apply hom_ext; intro h1 h2
    have h := path_edge hT h1.some h2.some
    rw [f1_eq, f1_eq, hX a v h]
  · funext v a
    apply hom_ext; intro h1 h2
    have h := path_edge hT h2.some h1.some
    rw [f2_eq, f2_eq, hY a v h]

noncomputable def mkC1 (x y : Q.E → Q.V → K) : Cochain1 K Q :=
  (fun a v => mkH _ _ (eps K a v * x a v), fun v a => mkH _ _ (eps K a v * y a v))

theorem X_mk (hT : IsTreeQuiver Q) (x y : Q.E → Q.V → K) (a : Q.E) (v : Q.V) (h : Inc Q a v) :
    X (mkC1 x y) a v = x a v := by
  have := path_sub hT
  have h1 : ev ((mkC1 x y).1 a v) = eps K a v * x a v := ev_mk (inc_paths h).1 (inc_paths h).2 _
  rw [X, h1, ← mul_assoc, eps_mul, one_mul]

theorem Y_mk (hT : IsTreeQuiver Q) (x y : Q.E → Q.V → K) (a : Q.E) (v : Q.V) (h : Inc Q a v) :
    Y (mkC1 x y) a v = y a v := by
  have := path_sub hT
  have h1 : ev ((mkC1 x y).2 v a) = eps K a v * y a v := ev_mk (inc_paths h).2 (inc_paths h).1 _
  rw [Y, h1, ← mul_assoc, eps_mul, one_mul]

theorem X_d0 (hT : IsTreeQuiver Q) (f : Cochain0 K Q) (a : Q.E) (v : Q.V) (h : Inc Q a v) :
    X (diff0 K Q f) a v = ev (f v v) := by
  rw [X, ev_d01 hT f a v (inc_paths h).2]
  rcases h with rfl | rfl
  · rw [eps_src, f0_zero hT f (no_loop hT a).symm]; ring
  · rw [eps_tgt hT, f0_zero hT f (no_loop hT a)]; ring

theorem Y_d0 (hT : IsTreeQuiver Q) (f : Cochain0 K Q) (a : Q.E) (v : Q.V) (h : Inc Q a v) :
    Y (diff0 K Q f) a v = ev (f v v) := by
  rw [Y, ev_d02 hT f v a (inc_paths h).1]
  rcases h with rfl | rfl
  · rw [eps_src, f0_zero hT f (no_loop hT a)]; ring
  · rw [eps_tgt hT, f0_zero hT f (no_loop hT a).symm]; ring

theorem d1_same (hT : IsTreeQuiver Q) (f : Cochain1 K Q) (a : Q.E) :
    ev (diff1 K Q f a a) =
      (X f a (Q.src a) - Y f a (Q.src a)) + (X f a (Q.tgt a) - Y f a (Q.tgt a)) := by
  rw [ev_d1 hT f a a ⟨.arrow a⟩]
  simp only [f1_eq, f2_eq, eps_src, eps_tgt hT]; ring

theorem d1_ne (hT : IsTreeQuiver Q) (f : Cochain1 K Q) {a b : Q.E} (hab : a ≠ b) {v : Q.V}
    (ha : Inc Q a v) (hb : Inc Q b v) :
    ev (diff1 K Q f a b) = eps K a v * eps K b v * (X f a v - Y f b v) := by
  rw [ev_d1 hT f a b (paths_of_share hb ha)]
  have hu : ∀ u, u ≠ v → Inc Q a u → ¬ Inc Q b u := fun u hu h1 h2 =>
    hu (share_uniq hT hab h1 ha h2 hb)
  have h1 : ev (f.1 a (Q.src b)) - ev (f.1 a (Q.tgt b)) = eps K a v * eps K b v * X f a v := by
    rcases hb with rfl | rfl
    · rw [f1_zero hT f a (Q.tgt b) (fun h => hu _ (no_loop hT b).symm h (Or.inr rfl)), f1_eq,
        eps_src]; ring
    · rw [f1_zero hT f a (Q.src b) (fun h => hu _ (no_loop hT b) h (Or.inl rfl)), f1_eq,
        eps_tgt hT b]; ring
  have h2 : ev (f.2 (Q.src a) b) - ev (f.2 (Q.tgt a) b) = eps K a v * eps K b v * Y f b v := by
    rcases ha with rfl | rfl
    · rw [f2_zero hT f b (Q.tgt a) (fun h => hu _ (no_loop hT a).symm (Or.inr rfl) h), f2_eq,
        eps_src]; ring
    · rw [f2_zero hT f b (Q.src a) (fun h => hu _ (no_loop hT a) (Or.inl rfl) h), f2_eq,
        eps_tgt hT a]; ring
  rw [h1, h2]; ring

noncomputable def cc (c : Cochain2 K Q) (v : Q.V) (a b : Q.E) : K :=
  eps K a v * eps K b v * ev (c a b)

theorem cc_d1 (hT : IsTreeQuiver Q) (f : Cochain1 K Q) {a b : Q.E} (hab : a ≠ b) {v : Q.V}
    (ha : Inc Q a v) (hb : Inc Q b v) :
    cc (diff1 K Q f) v a b = X f a v - Y f b v := by
  rw [cc, d1_ne hT f hab ha hb]
  linear_combination (eps K b v * eps K b v * (X f a v - Y f b v)) * eps_mul (K := K) a v
    + (X f a v - Y f b v) * eps_mul (K := K) b v

theorem c2_ext (hT : IsTreeQuiver Q) {c d : Cochain2 K Q}
    (h1 : ∀ a, ev (c a a) = ev (d a a))
    (h2 : ∀ a b v, a ≠ b → Inc Q a v → Inc Q b v → cc c v a b = cc d v a b) : c = d := by
  have := path_sub hT
  funext a b
  apply hom_ext; intro p q
  by_cases hab : a = b
  · subst hab; exact h1 a
  · obtain ⟨v, ha, hb⟩ := share_of_paths hT p.some q.some
    have h := h2 a b v hab ha hb
    unfold cc at h
    have e1 := eps_mul (K := K) a v
    have e2 := eps_mul (K := K) b v
    have key : ∀ z : K, z = eps K a v * eps K b v * (eps K a v * eps K b v * z) := by
      intro z
      linear_combination (-(eps K b v * eps K b v * z)) * e1 - z * e2
    rw [key (ev (c a b)), h, ← key]

theorem ker_ne (hT : IsTreeQuiver Q) {f : Cochain1 K Q} (hf : diff1 K Q f = 0) {a b : Q.E}
    (hab : a ≠ b) {v : Q.V} (ha : Inc Q a v) (hb : Inc Q b v) : X f a v = Y f b v := by
  have h := cc_d1 hT f hab ha hb
  rw [hf] at h
  have h0 : cc (0 : Cochain2 K Q) v a b = 0 := by
    show eps K a v * eps K b v * ev (0 : _ →ₗ[K] _) = 0
    rw [map_zero, mul_zero]
  rw [h0] at h
  exact (sub_eq_zero.1 h.symm)

theorem ker_same (hT : IsTreeQuiver Q) {f : Cochain1 K Q} (hf : diff1 K Q f = 0) (a : Q.E) :
    (X f a (Q.src a) - Y f a (Q.src a)) + (X f a (Q.tgt a) - Y f a (Q.tgt a)) = 0 := by
  rw [← d1_same hT, hf]
  exact map_zero _

theorem ker_iff (hT : IsTreeQuiver Q) {f : Cochain1 K Q}
    (h1 : ∀ a, (X f a (Q.src a) - Y f a (Q.src a)) + (X f a (Q.tgt a) - Y f a (Q.tgt a)) = 0)
    (h2 : ∀ a b v, a ≠ b → Inc Q a v → Inc Q b v → X f a v = Y f b v) : diff1 K Q f = 0 := by
  apply c2_ext hT
  · intro a; rw [d1_same hT, h1]; exact (map_zero _).symm
  · intro a b v hab ha hb
    rw [cc_d1 hT f hab ha hb, h2 a b v hab ha hb, sub_self]
    show 0 = eps K a v * eps K b v * ev (0 : _ →ₗ[K] _)
    rw [map_zero, mul_zero]

/-- `Ext⁰ = 0` when every vertex has an incident edge. -/
theorem ext0_sub (hT : IsTreeQuiver Q) (hi : ∀ v, ∃ a, Inc Q a v) : Subsingleton (Ext0 K Q) := by
  have := path_sub hT
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : Ext0 K Q, z = 0 := by
    intro z
    apply Subtype.ext
    funext i j
    apply hom_ext; intro p q
    have hij := path_antisymm hT p.some q.some
    subst hij
    obtain ⟨a, ha⟩ := hi i
    rw [← X_d0 hT z.1 a i ha, show diff0 K Q z.1 = 0 from z.2]
    show eps K a i * ev (0 : _ →ₗ[K] _) = ev (0 : _ →ₗ[K] _)
    rw [map_zero, mul_zero, map_zero]
  rw [key x, key y]

theorem range_of (hT : IsTreeQuiver Q) (hi : ∀ v, ∃ a, Inc Q a v) {f : Cochain1 K Q}
    (hf : diff1 K Q f = 0) (hg : ∀ a v, Inc Q a v → X f a v - Y f a v = 0) :
    f ∈ LinearMap.range (diff0 K Q) := by
  have := path_sub hT
  choose e he using hi
  let z : Cochain0 K Q := fun i j => mkH _ _ (X f (e i) i)
  have hz : ∀ v, ev (z v v) = X f (e v) v := fun v => ev_mk ⟨.nil _⟩ ⟨.nil _⟩ _
  have hX : ∀ a v, Inc Q a v → X f a v = X f (e v) v := by
    intro a v ha
    by_cases h : a = e v
    · rw [h]
    · rw [ker_ne hT hf h ha (he v)]; exact (sub_eq_zero.1 (hg _ _ (he v))).symm
  refine ⟨z, c1_ext hT ?_ ?_⟩
  · intro a v ha; rw [X_d0 hT z a v ha, hz, hX a v ha]
  · intro a v ha; rw [Y_d0 hT z a v ha, hz, ← hX a v ha]; exact sub_eq_zero.1 (hg _ _ ha)

/-- if the invariant vanishes at one flag, it vanishes everywhere. -/
theorem g_zero (hT : IsTreeQuiver Q) {f : Cochain1 K Q} (hf : diff1 K Q f = 0) {a0 : Q.E}
    {v0 : Q.V} (h0 : Inc Q a0 v0) (hg : X f a0 v0 - Y f a0 v0 = 0) :
    ∀ a v, Inc Q a v → X f a v - Y f a v = 0 := by
  have loc : ∀ a b v, Inc Q a v → Inc Q b v → X f a v - Y f a v = 0 → X f b v - Y f b v = 0 := by
    intro a b v ha hb h
    by_cases hab : a = b
    · rw [← hab]; exact h
    · have h1 := ker_ne hT hf hab ha hb
      have h2 := ker_ne hT hf (Ne.symm hab) hb ha
      linear_combination -h + h1 + h2
  have := propagate hT (fun v => ∀ a, Inc Q a v → X f a v - Y f a v = 0) v0
    (fun a ha => loc a0 a v0 h0 ha hg) (by
      intro a
      have hs := ker_same hT hf a
      constructor
      · intro h b hb
        refine loc a b _ (Or.inr rfl) hb ?_
        have := h a (Or.inl rfl)
        linear_combination hs - this
      · intro h b hb
        refine loc a b _ (Or.inl rfl) hb ?_
        have := h a (Or.inr rfl)
        linear_combination hs - this)
  exact fun a v ha => this v a ha

theorem solve_local (hT : IsTreeQuiver Q) (c : Cochain2 K Q) (g : Q.E → Q.V → K)
    (h1 : ∀ a, g a (Q.src a) + g a (Q.tgt a) = ev (c a a))
    (h2 : ∀ v a b, a ≠ b → Inc Q a v → Inc Q b v → g a v + g b v = cc c v a b + cc c v b a)
    (h3 : ∀ v a b e, a ≠ b → a ≠ e → b ≠ e → Inc Q a v → Inc Q b v → Inc Q e v →
      cc c v a e + cc c v e b - cc c v a b = g e v) :
    ∃ f : Cochain1 K Q, diff1 K Q f = c ∧ ∀ a v, Inc Q a v → X f a v - Y f a v = g a v := by
  have loc : ∀ v, ∃ x y : Q.E → K, (∀ a b, a ≠ b → Inc Q a v → Inc Q b v →
      x a - y b = cc c v a b) ∧ ∀ a, Inc Q a v → x a - y a = g a v := by
    intro v
    by_cases h : ∃ e, Inc Q e v
    · obtain ⟨e, he⟩ := h
      refine ⟨fun b => if b = e then g e v else cc c v b e,
        fun b => if b = e then 0 else g e v - cc c v e b, ?_, ?_⟩
      · intro a b hab ha hb
        by_cases hae : a = e
        · have hbe : b ≠ e := fun h => hab (hae.trans h.symm)
          simp only [if_pos hae, if_neg hbe]; rw [hae]; ring
        · by_cases hbe : b = e
          · simp only [if_neg hae, if_pos hbe]; rw [hbe]; ring
          · simp only [if_neg hae, if_neg hbe]
            linear_combination h3 v a b e hab hae hbe ha hb he
      · intro a ha
        by_cases hae : a = e
        · simp only [if_pos hae]; rw [hae]; ring
        · simp only [if_neg hae]
          linear_combination -h2 v a e hae ha he
    · exact ⟨0, 0, fun a b _ ha => absurd ⟨a, ha⟩ h, fun a ha => absurd ⟨a, ha⟩ h⟩
  choose x y hxy hg using loc
  have hX := X_mk (K := K) hT (fun a v => x v a) (fun a v => y v a)
  have hY := Y_mk (K := K) hT (fun a v => x v a) (fun a v => y v a)
  refine ⟨mkC1 (fun a v => x v a) (fun a v => y v a), c2_ext hT ?_ ?_, ?_⟩
  · intro a
    rw [d1_same hT, hX _ _ (Or.inl rfl), hX _ _ (Or.inr rfl), hY _ _ (Or.inl rfl),
      hY _ _ (Or.inr rfl), hg _ _ (Or.inl rfl), hg _ _ (Or.inr rfl), h1]
  · intro a b v hab ha hb
    rw [cc_d1 hT _ hab ha hb, hX _ _ ha, hY _ _ hb, hxy v a b hab ha hb]
  · intro a v ha
    rw [hX _ _ ha, hY _ _ ha, hg v a ha]

end coords

section partOne
variable {K : Type} [CommRing K] {Q : FinQuiver}

theorem splits_iff (ω : LinearMap.ker (diff1 K Q)) :
    (ext1ShortExact K Q ω).Splits ↔ ω.1 ∈ LinearMap.range (diff0 K Q) := by
  constructor
  · rintro ⟨s, hs⟩
    let f : Cochain0 K Q := fun i j => (LinearMap.fst K _ _).comp (s.f i j)
    have h2 : ∀ i j (b : QPath Q i j → K), s.f i j b = (f i j b, b) := by
      intro i j b
      exact Prod.ext rfl (hs i j b)
    refine ⟨-f, ?_⟩
    apply Prod.ext
    · funext a j
      apply LinearMap.ext; intro m
      have h := s.map_L a j m
      have e1 : s.f (Q.tgt a) j ((dualBimodule K Q).L a j m) =
        (f (Q.tgt a) j (dualL K Q a j m), dualL K Q a j m) := h2 _ _ _
      rw [e1, h2 _ _ m] at h
      have h' : f (Q.tgt a) j (dualL K Q a j m) =
        regL K Q a j (f (Q.src a) j m) + ω.1.1 a j m := congrArg Prod.fst h
      show regL K Q a j ((-f) (Q.src a) j m) - (-f) (Q.tgt a) j (dualL K Q a j m) = ω.1.1 a j m
      have e2 : (-f) (Q.src a) j m = -(f (Q.src a) j m) := rfl
      have e3 : (-f) (Q.tgt a) j (dualL K Q a j m) = -(f (Q.tgt a) j (dualL K Q a j m)) := rfl
      rw [e2, e3, map_neg, h']; abel
    · funext i b
      apply LinearMap.ext; intro m
      have h := s.map_R i b m
      have e1 : s.f i (Q.src b) ((dualBimodule K Q).R i b m) =
        (f i (Q.src b) (dualR K Q i b m), dualR K Q i b m) := h2 _ _ _
      rw [e1, h2 _ _ m] at h
      have h' : f i (Q.src b) (dualR K Q i b m) =
        regR K Q i b (f i (Q.tgt b) m) - ω.1.2 i b m := congrArg Prod.fst h
      show (-f) i (Q.src b) (dualR K Q i b m) - regR K Q i b ((-f) i (Q.tgt b) m) = ω.1.2 i b m
      have e2 : (-f) i (Q.tgt b) m = -(f i (Q.tgt b) m) := rfl
      have e3 : (-f) i (Q.src b) (dualR K Q i b m) = -(f i (Q.src b) (dualR K Q i b m)) := rfl
      rw [e2, e3, map_neg, h']; abel
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun i j => LinearMap.prod (-(f i j)) LinearMap.id, ?_, ?_⟩, fun _ _ _ => rfl⟩
    · intro a j m
      have h : regL K Q a j (f (Q.src a) j m) - f (Q.tgt a) j (dualL K Q a j m) = ω.1.1 a j m := by
        rw [← hf]; rfl
      apply Prod.ext
      · show -(f (Q.tgt a) j (dualL K Q a j m)) =
          regL K Q a j (-(f (Q.src a) j m)) + ω.1.1 a j m
        rw [← h, map_neg]; abel
      · rfl
    · intro i b m
      have h : f i (Q.src b) (dualR K Q i b m) - regR K Q i b (f i (Q.tgt b) m) = ω.1.2 i b m := by
        rw [← hf]; rfl
      apply Prod.ext
      · show -(f i (Q.src b) (dualR K Q i b m)) =
          regR K Q i b (-(f i (Q.tgt b) m)) - ω.1.2 i b m
        rw [← h, map_neg]; abel
      · rfl

theorem part1 (ω : LinearMap.ker (diff1 K Q)) :
    (ext1ShortExact K Q ω).Splits ↔
        Submodule.Quotient.mk (p := (LinearMap.range (diff0 K Q)).comap
          (LinearMap.ker (diff1 K Q)).subtype) ω = 0 := by
  rw [splits_iff, Submodule.Quotient.mk_eq_zero]; rfl

end partOne

section degree
variable {Q : FinQuiver}

def star (Q : FinQuiver) (v : Q.V) : Finset Q.E :=
  Finset.univ.filter (fun a : Q.E => Q.src a = v) ∪ Finset.univ.filter (fun a : Q.E => Q.tgt a = v)

theorem mem_star (v : Q.V) (a : Q.E) : a ∈ star Q v ↔ Inc Q a v := by
  simp only [star, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Inc]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem card_star (hT : IsTreeQuiver Q) (v : Q.V) : (star Q v).card = vertexDeg Q v := by
  rw [star, vertexDeg, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro a h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact no_loop hT a (h1.trans h2.symm)

theorem deg_le_two (hT : IsTreeQuiver Q) {v : Q.V} (h : vertexDeg Q v ≤ 2) (a b c : Q.E)
    (ha : Inc Q a v) (hb : Inc Q b v) (hc : Inc Q c v) : a = b ∨ b = c ∨ a = c := by
  by_contra hn
  push Not at hn
  have : 2 < (star Q v).card := Finset.two_lt_card.2
    ⟨a, (mem_star _ _).2 ha, b, (mem_star _ _).2 hb, c, (mem_star _ _).2 hc, hn.1, hn.2.2, hn.2.1⟩
  rw [card_star hT] at this
  omega

theorem deg_ge_three (hT : IsTreeQuiver Q) {v : Q.V} (h : 3 ≤ vertexDeg Q v) :
    ∃ a b c : Q.E, Inc Q a v ∧ Inc Q b v ∧ Inc Q c v ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [← card_star hT] at h
  obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ := Finset.two_lt_card.1 h
  exact ⟨a, b, c, (mem_star _ _).1 ha, (mem_star _ _).1 hb, (mem_star _ _).1 hc, h1, h2, h3⟩

theorem hi_of_edge (hT : IsTreeQuiver Q) (a : Q.E) (v : Q.V) : ∃ b, Inc Q b v := by
  by_cases h : Q.src a = v
  · exact ⟨a, Or.inl h.symm⟩
  · exact exists_inc hT h

end degree

section parts
variable {K : Type} [CommRing K] {Q : FinQuiver}

theorem part2 (hT : IsTreeQuiver Q) (h1 : Fintype.card Q.V = 1) :
    Nonempty (Ext0 K Q ≃ₗ[K] K) ∧ Subsingleton (Ext1 K Q) ∧ Subsingleton (Ext2 K Q) := by
  have := path_sub hT
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 h1
  have hE : IsEmpty Q.E := ⟨fun a => no_loop hT a ((hv _).trans (hv _).symm)⟩
  have hC1 : Subsingleton (Cochain1 K Q) :=
    ⟨fun f g => Prod.ext (funext fun a => (hE.false a).elim)
      (funext fun i => funext fun a => (hE.false a).elim)⟩
  have hC2 : Subsingleton (Cochain2 K Q) := ⟨fun f g => funext fun a => (hE.false a).elim⟩
  refine ⟨?_, ?_, ?_⟩
  · let φ : Ext0 K Q →ₗ[K] K :=
      { toFun := fun f => ev (f.1 v v)
        map_add' := fun f g => map_add ev (f.1 v v) (g.1 v v)
        map_smul' := fun c f => map_smul ev c (f.1 v v) }
    refine ⟨LinearEquiv.ofBijective φ ⟨?_, ?_⟩⟩
    · intro f g hfg
      apply Subtype.ext
      funext i j
      have hi := hv i; have hj := hv j
      subst hi; subst hj
      exact hom_ext (fun _ _ => hfg)
    · intro c
      refine ⟨⟨fun i j => mkH _ _ c, Subsingleton.elim _ _⟩, ?_⟩
      exact ev_mk ⟨.nil _⟩ ⟨.nil _⟩ c
  · exact (Submodule.Quotient.mk_surjective _).subsingleton
  · exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- the invariant at a flag -/
noncomputable def phi (K : Type) [CommRing K] (Q : FinQuiver) (a : Q.E) (v : Q.V) :
    LinearMap.ker (diff1 K Q) →ₗ[K] K where
  toFun f := X f.1 a v - Y f.1 a v
  map_add' f g := by
    show eps K a v * ev (f.1.1 a v + g.1.1 a v) - eps K a v * ev (f.1.2 v a + g.1.2 v a) = _
    rw [map_add, map_add, X, Y, X, Y]; ring
  map_smul' c f := by
    show eps K a v * ev (c • f.1.1 a v) - eps K a v * ev (c • f.1.2 v a) = _
    rw [map_smul, map_smul, X, Y]
    simp only [smul_eq_mul, RingHom.id_apply]; ring

theorem ker_phi (hT : IsTreeQuiver Q) {a : Q.E} {v : Q.V} (ha : Inc Q a v) :
    (LinearMap.range (diff0 K Q)).comap (LinearMap.ker (diff1 K Q)).subtype =
      LinearMap.ker (phi K Q a v) := by
  ext f
  constructor
  · rintro ⟨z, hz⟩
    show X f.1 a v - Y f.1 a v = 0
    have hz' : diff0 K Q z = f.1 := hz
    rw [← hz', X_d0 hT z a v ha, Y_d0 hT z a v ha, sub_self]
  · intro h
    exact range_of hT (hi_of_edge hT a) f.2 (g_zero hT f.2 ha h)

/-- solving when all degrees are at most two -/
theorem solve_two (hT : IsTreeQuiver Q) (hd : ∀ v, vertexDeg Q v ≤ 2) (c : Cochain2 K Q)
    (a0 : Q.E) (γ : K) : ∃ f : Cochain1 K Q, diff1 K Q f = c ∧
      X f a0 (Q.src a0) - Y f a0 (Q.src a0) = γ := by
  have hd' := fun v => deg_le_two hT (hd v)
  let s : Q.V → Q.E → Q.E → K := fun v a b => cc c v a b + cc c v b a
  obtain ⟨g, h1, h2, h3⟩ := gw_solve hT (Q.src a0) (fun a => ev (c a a)) s
    (fun v a b => add_comm _ _) (fun a => if a = a0 then γ else s (Q.src a0) a a0 - γ)
    (fun v _ => hd' v)
  obtain ⟨f, hf, hg⟩ := solve_local hT c g h1 (by
    intro v a b hab ha hb
    by_cases hv : v = Q.src a0
    · subst hv
      rw [h2, h2]
      rcases hd' _ a b a0 ha hb (Or.inl rfl) with h | h | h
      · exact absurd h hab
      · subst h; rw [if_neg hab, if_pos rfl]; simp only [s]; ring
      · subst h; rw [if_neg (Ne.symm hab), if_pos rfl]; simp only [s]; ring
    · exact h3 v hv a b hab ha hb) (by
    intro v a b e h1 h2 h3 ha hb he
    rcases hd' v a b e ha hb he with h | h | h
    · exact absurd h h1
    · exact absurd h h3
    · exact absurd h h2)
  exact ⟨f, hf, by rw [hg _ _ (Or.inl rfl), h2, if_pos rfl]⟩

theorem part3 (hT : IsTreeQuiver Q) (h2 : 2 ≤ Fintype.card Q.V) (hd : ∀ v, vertexDeg Q v ≤ 2) :
    Subsingleton (Ext0 K Q) ∧
      Nonempty (Ext1 K Q ≃ₗ[K] K) ∧
      Subsingleton (Ext2 K Q) ∧
      ∃ ω : LinearMap.ker (diff1 K Q),
        (∀ x : Ext1 K Q, ∃ c : K, x = c • Submodule.Quotient.mk ω) ∧
        (Nontrivial K → ¬ (ext1ShortExact K Q ω).Splits) := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.1 h2
  obtain ⟨a0, -⟩ := exists_inc hT huv
  have hi := hi_of_edge hT a0
  have hk := ker_phi (K := K) hT (a := a0) (v := Q.src a0) (Or.inl rfl)
  have hs : Function.Surjective (phi K Q a0 (Q.src a0)) := by
    intro γ
    obtain ⟨f, hf, hg⟩ := solve_two hT hd (0 : Cochain2 K Q) a0 γ
    exact ⟨⟨f, hf⟩, hg⟩
  refine ⟨ext0_sub hT hi, ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    ((phi K Q a0 (Q.src a0)).quotKerEquivOfSurjective hs)⟩, ?_, ?_⟩
  · refine ⟨fun x y => ?_⟩
    have key : ∀ z : Ext2 K Q, z = 0 := by
      intro z
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨f, hf, _⟩ := solve_two hT hd c a0 0
      exact ⟨f, hf⟩
    rw [key x, key y]
  · obtain ⟨ω, hω⟩ := hs 1
    refine ⟨ω, ?_, ?_⟩
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨phi K Q a0 (Q.src a0) y, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hk, LinearMap.mem_ker, map_sub,
        map_smul, hω, smul_eq_mul, mul_one, sub_self]
    · intro hK hsp
      rw [part1, Submodule.Quotient.mk_eq_zero, hk, LinearMap.mem_ker, hω] at hsp
      exact one_ne_zero hsp

theorem part4 (hT : IsTreeQuiver Q) (hd : ∃ v, 3 ≤ vertexDeg Q v) :
    Subsingleton (Ext0 K Q) ∧ Subsingleton (Ext1 K Q) := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := deg_ge_three hT hv
  have hi := hi_of_edge hT a
  refine ⟨ext0_sub hT hi, ⟨fun x y => ?_⟩⟩
  have key : ∀ z : Ext1 K Q, z = 0 := by
    intro z
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.Quotient.mk_eq_zero]
    refine range_of hT hi f.2 (g_zero hT f.2 ha ?_)
    have h1 := ker_ne hT f.2 hab ha hb
    have h2 := ker_ne hT f.2 (Ne.symm hbc) hc hb
    have h3 := ker_ne hT f.2 (Ne.symm hac) hc ha
    show X f.1 a v - Y f.1 a v = 0
    rw [h1, ← h2, h3, sub_self]
  rw [key x, key y]

/-- hexagon functional -/
noncomputable def hexa (K : Type) [CommRing K] (Q : FinQuiver) (v : Q.V) (a b c : Q.E) :
    Cochain2 K Q →ₗ[K] K where
  toFun z := cc z v a b - cc z v c b + cc z v c a - cc z v b a + cc z v b c - cc z v a c
  map_add' z w := by
    have h : ∀ p q, cc (z + w) v p q = cc z v p q + cc w v p q := by
      intro p q
      show eps K p v * eps K q v * ev (z p q + w p q) = _
      rw [map_add, cc, cc]; ring
    simp only [h]; ring
  map_smul' d z := by
    have h : ∀ p q, cc (d • z) v p q = d * cc z v p q := by
      intro p q
      show eps K p v * eps K q v * ev (d • z p q) = _
      rw [map_smul, cc, smul_eq_mul]; ring
    simp only [h, smul_eq_mul, RingHom.id_apply]; ring

theorem part5a (hT : IsTreeQuiver Q)
    (hd : ∃ v₀ : Q.V, vertexDeg Q v₀ = 3 ∧ ∀ v : Q.V, v ≠ v₀ → vertexDeg Q v ≤ 2) :
    Nonempty (Ext2 K Q ≃ₗ[K] K) := by
  classical
  have := path_sub hT
  obtain ⟨r, hr, hd⟩ := hd
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := deg_ge_three hT hr.ge
  have hstar : ∀ e, Inc Q e r → e = a ∨ e = b ∨ e = c := by
    intro e he
    have h1 : ({a, b, c} : Finset Q.E) = star Q r := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (mem_star _ _).2 ha
        · exact (mem_star _ _).2 hb
        · exact (mem_star _ _).2 hc
      · rw [card_star hT, hr, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
    have h2 := (mem_star _ _).2 he
    rw [← h1] at h2
    simpa using h2
  have hd' := fun v hv => deg_le_two hT (hd v hv)
  have hker : LinearMap.range (diff1 K Q) = LinearMap.ker (hexa K Q r a b c) := by
    ext z
    constructor
    · rintro ⟨f, rfl⟩
      show cc (diff1 K Q f) r a b - cc (diff1 K Q f) r c b + cc (diff1 K Q f) r c a -
        cc (diff1 K Q f) r b a + cc (diff1 K Q f) r b c - cc (diff1 K Q f) r a c = 0
      rw [cc_d1 hT f hab ha hb, cc_d1 hT f hbc.symm hc hb, cc_d1 hT f hac.symm hc ha,
        cc_d1 hT f hab.symm hb ha, cc_d1 hT f hbc hb hc, cc_d1 hT f hac ha hc]
      ring
    · intro hz
      have hz : cc z r a b - cc z r c b + cc z r c a - cc z r b a + cc z r b c - cc z r a c = 0 := hz
      obtain ⟨g, h1, h2, h3⟩ := gw_solve hT r (fun a => ev (z a a))
        (fun v a b => cc z v a b + cc z v b a) (fun v a b => add_comm _ _)
        (fun e => if e = a then cc z r b a + cc z r a c - cc z r b c else
          if e = b then cc z r c b + cc z r b a - cc z r c a else
            cc z r a c + cc z r c b - cc z r a b) hd'
      have ga : g a r = cc z r b a + cc z r a c - cc z r b c := by rw [h2, if_pos rfl]
      have gb : g b r = cc z r c b + cc z r b a - cc z r c a := by
        rw [h2, if_neg hab.symm, if_pos rfl]
      have gc : g c r = cc z r a c + cc z r c b - cc z r a b := by
        rw [h2, if_neg hac.symm, if_neg hbc.symm]
      obtain ⟨f, hf, _⟩ := solve_local hT z g h1 (by
        intro v x y hxy hx hy
        by_cases hv : v = r
        · subst hv
          rcases hstar x hx with rfl | rfl | rfl <;> rcases hstar y hy with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hxy
          | (simp only [ga, gb, gc]; done)
          | (simp only [ga, gb, gc]; ring1)
          | (simp only [ga, gb, gc]; linear_combination hz)
          | (simp only [ga, gb, gc]; linear_combination -hz)
        · exact h3 v hv x y hxy hx hy) (by
        intro v x y e hxy hxe hye hx hy he
        by_cases hv : v = r
        · subst hv
          rcases hstar x hx with rfl | rfl | rfl <;> rcases hstar y hy with rfl | rfl | rfl <;>
          rcases hstar e he with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hxy
          | exact absurd rfl hxe
          | exact absurd rfl hye
          | (simp only [ga, gb, gc]; done)
          | (simp only [ga, gb, gc]; ring1)
          | (simp only [ga, gb, gc]; linear_combination hz)
          | (simp only [ga, gb, gc]; linear_combination -hz)
        · rcases hd' v hv x y e hx hy he with h | h | h
          · exact absurd h hxy
          · exact absurd h hye
          · exact absurd h hxe)
      exact ⟨f, hf⟩
  have hs : Function.Surjective (hexa K Q r a b c) := by
    intro γ
    let z : Cochain2 K Q := fun p q =>
      if p = a ∧ q = b then mkH _ _ (eps K a r * eps K b r * γ) else 0
    have hz0 : ∀ p q, ¬ (p = a ∧ q = b) → cc z r p q = 0 := by
      intro p q h
      have : z p q = 0 := if_neg h
      rw [cc, this, map_zero, mul_zero]
    have hz1 : cc z r a b = γ := by
      have : z a b = mkH _ _ (eps K a r * eps K b r * γ) := if_pos ⟨rfl, rfl⟩
      rw [cc, this, ev_mk (paths_of_share ha hb) (paths_of_share hb ha)]
      linear_combination (eps K b r * eps K b r * γ) * eps_mul (K := K) a r
        + γ * eps_mul (K := K) b r
    refine ⟨z, ?_⟩
    show cc z r a b - cc z r c b + cc z r c a - cc z r b a + cc z r b c - cc z r a c = γ
    rw [hz1, hz0 c b (fun h => hac h.1.symm), hz0 c a (fun h => hac h.1.symm),
      hz0 b a (fun h => hab h.1.symm), hz0 b c (fun h => hab h.1.symm), hz0 a c (fun h => hbc h.2.symm)]
    ring
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans
    ((hexa K Q r a b c).quotKerEquivOfSurjective hs)⟩

end parts

section fourTerm
variable {K : Type} [CommRing K] {Q : FinQuiver}

theorem ex_regL (hT : IsTreeQuiver Q) (a : Q.E) (j : Q.V)
    (hq : Nonempty (QPath Q j (Q.tgt a))) (g : QPath Q j (Q.src a) → K) :
    ex (regL K Q a j g) = ex g := by
  have h := ev_regL hT a j hq
    ((LinearMap.toSpanSingleton K _ g).comp (LinearMap.proj (R := K) (φ := fun _ : Unit => K) ()))
  have e : (LinearMap.toSpanSingleton K _ g) (1 : K) = g := by simp
  have h' : ex (regL K Q a j ((LinearMap.toSpanSingleton K _ g) (1 : K))) =
    ex ((LinearMap.toSpanSingleton K _ g) (1 : K)) := h
  rwa [e] at h'

theorem ex_regR (hT : IsTreeQuiver Q) (i : Q.V) (b : Q.E)
    (hq : Nonempty (QPath Q (Q.src b) i)) (g : QPath Q (Q.tgt b) i → K) :
    ex (regR K Q i b g) = ex g := by
  have h := ev_regR hT i b hq
    ((LinearMap.toSpanSingleton K _ g).comp (LinearMap.proj (R := K) (φ := fun _ : Unit => K) ()))
  have e : (LinearMap.toSpanSingleton K _ g) (1 : K) = g := by simp
  have h' : ex (regR K Q i b ((LinearMap.toSpanSingleton K _ g) (1 : K))) =
    ex ((LinearMap.toSpanSingleton K _ g) (1 : K)) := h
  rwa [e] at h'

/-- `A × A` with right action twisted by `δ`. -/
noncomputable def midR (K : Type) [CommRing K] (Q : FinQuiver) (δ : Q.E → K) : Bimodule K Q where
  obj i j := (QPath Q j i → K) × (QPath Q j i → K)
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L a j := (regL K Q a j).prodMap (regL K Q a j)
  R i b := LinearMap.prod ((regR K Q i b).comp (LinearMap.fst K _ _) +
    δ b • (regR K Q i b).comp (LinearMap.snd K _ _)) 0
  comm a b m := by
    have h : ∀ x, regL K Q a (Q.src b) (regR K Q (Q.src a) b x) =
      regR K Q (Q.tgt a) b (regL K Q a (Q.tgt b) x) := (regBimodule K Q).comm a b
    apply Prod.ext
    · show regL K Q a (Q.src b) (regR K Q (Q.src a) b m.1 + δ b • regR K Q (Q.src a) b m.2) =
        regR K Q (Q.tgt a) b (regL K Q a (Q.tgt b) m.1) +
          δ b • regR K Q (Q.tgt a) b (regL K Q a (Q.tgt b) m.2)
      rw [map_add, map_smul, h, h]
    · exact map_zero (regL K Q a (Q.src b))

noncomputable def endR (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := (QPath Q j i → K) × (QPath Q i j → K)
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L a j := (regL K Q a j).prodMap (dualL K Q a j)
  R i b := LinearMap.prodMap 0 (dualR K Q i b)
  comm a b _ := Prod.ext (map_zero (regL K Q a (Q.src b))) rfl

noncomputable def seqR (K : Type) [CommRing K] (Q : FinQuiver) (δ : Q.E → K) :
    BimoduleExact4 (regBimodule K Q) (dualBimodule K Q) where
  M0 := midR K Q δ
  M1 := endR K Q
  i :=
    { f := fun i j => LinearMap.inl K (QPath Q j i → K) (QPath Q j i → K)
      map_L := fun a j m => Prod.ext rfl (map_zero (regL K Q a j)).symm
      map_R := fun i b m => Prod.ext (by
        show regR K Q i b m = regR K Q i b m + δ b • regR K Q i b 0
        rw [map_zero, smul_zero, add_zero]) rfl }
  p :=
    { f := fun i j => LinearMap.prod (LinearMap.snd K (QPath Q j i → K) (QPath Q j i → K)) 0
      map_L := fun a j m => Prod.ext rfl (map_zero (dualL K Q a j)).symm
      map_R := fun i b m => Prod.ext rfl (map_zero (dualR K Q i b)).symm }
  q :=
    { f := fun i j => LinearMap.snd K (QPath Q j i → K) (QPath Q i j → K)
      map_L := fun _ _ _ => rfl
      map_R := fun _ _ _ => rfl }
  i_inj := fun _ _ _ _ h => congrArg Prod.fst h
  exact_M0 := fun _ _ x =>
    ⟨fun hx => ⟨x.1, Prod.ext rfl (congrArg Prod.fst hx).symm⟩, fun ⟨a, ha⟩ => by rw [← ha]; rfl⟩
  exact_M1 := fun _ _ y =>
    ⟨fun hy => ⟨(0, y.1), Prod.ext rfl hy.symm⟩, fun ⟨a, ha⟩ => by rw [← ha]; rfl⟩
  q_surj := fun _ _ b => ⟨(0, b), rfl⟩

theorem seqR_ne (hT : IsTreeQuiver Q) [Nontrivial K] {b0 b1 : Q.E} (hb : b1 ≠ b0) {v : Q.V}
    (h0 : Q.tgt b0 = v) (h1 : Q.tgt b1 = v) :
    ¬ (seqR K Q (fun b => if b = b0 then 1 else 0)).HasLeftRetraction := by
  rintro ⟨r, hr⟩
  have := path_sub hT
  have key : ∀ b, Q.tgt b = v →
      ex (r.f v v ((0, fun _ => 1) : (QPath Q v v → K) × (QPath Q v v → K)) : QPath Q v v → K) =
        if b = b0 then 1 else 0 := by
    intro b hbv
    subst hbv
    have h := r.map_R (Q.tgt b) b ((0, fun _ => 1) : (QPath Q _ _ → K) × (QPath Q _ _ → K))
    have hq : Nonempty (QPath Q (Q.src b) (Q.tgt b)) := ⟨.arrow b⟩
    have e : (midR K Q (fun b => if b = b0 then 1 else 0)).R (Q.tgt b) b
        ((0, fun _ => 1) : (QPath Q _ _ → K) × (QPath Q _ _ → K)) =
        LinearMap.inl K (QPath Q (Q.src b) (Q.tgt b) → K) (QPath Q (Q.src b) (Q.tgt b) → K)
          ((if b = b0 then (1 : K) else 0) • regR K Q (Q.tgt b) b (fun _ => 1)) := by
      apply Prod.ext
      · show regR K Q (Q.tgt b) b 0 + (if b = b0 then (1 : K) else 0) • regR K Q (Q.tgt b) b (fun _ => 1)
          = _
        rw [map_zero, zero_add]; rfl
      · rfl
    have h' := (congrArg (r.f (Q.tgt b) (Q.src b)) e.symm).trans h
    have h2 := (hr _ _ _).symm.trans h'
    have h3 := congrArg (ex (K := K)) h2
    have h4 := h3.trans (ex_regR hT (Q.tgt b) b hq _)
    rw [← h4, ex_smul, ex_regR hT _ _ hq, ex_eq (QPath.nil (Q.tgt b)), mul_one]
  have k0 := key b0 h0
  have k1 := key b1 h1
  rw [if_pos rfl] at k0
  rw [if_neg hb, k0] at k1
  exact one_ne_zero k1

/-- `A × A` with left action twisted by `δ`. -/
noncomputable def midL (K : Type) [CommRing K] (Q : FinQuiver) (δ : Q.E → K) : Bimodule K Q where
  obj i j := (QPath Q j i → K) × (QPath Q j i → K)
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L a j := LinearMap.prod ((regL K Q a j).comp (LinearMap.fst K _ _) +
    δ a • (regL K Q a j).comp (LinearMap.snd K _ _)) 0
  R i b := (regR K Q i b).prodMap (regR K Q i b)
  comm a b m := by
    have h : ∀ x, regL K Q a (Q.src b) (regR K Q (Q.src a) b x) =
      regR K Q (Q.tgt a) b (regL K Q a (Q.tgt b) x) := (regBimodule K Q).comm a b
    apply Prod.ext
    · show regL K Q a (Q.src b) (regR K Q (Q.src a) b m.1) +
          δ a • regL K Q a (Q.src b) (regR K Q (Q.src a) b m.2) =
        regR K Q (Q.tgt a) b (regL K Q a (Q.tgt b) m.1 + δ a • regL K Q a (Q.tgt b) m.2)
      rw [map_add, map_smul, h, h]
    · exact (map_zero (regR K Q (Q.tgt a) b)).symm

noncomputable def endL (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := (QPath Q j i → K) × (QPath Q i j → K)
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L a j := LinearMap.prodMap 0 (dualL K Q a j)
  R i b := (regR K Q i b).prodMap (dualR K Q i b)
  comm a b _ := Prod.ext (map_zero (regR K Q (Q.tgt a) b)).symm rfl

noncomputable def seqL (K : Type) [CommRing K] (Q : FinQuiver) (δ : Q.E → K) :
    BimoduleExact4 (regBimodule K Q) (dualBimodule K Q) where
  M0 := midL K Q δ
  M1 := endL K Q
  i :=
    { f := fun i j => LinearMap.inl K (QPath Q j i → K) (QPath Q j i → K)
      map_L := fun a j m => Prod.ext (by
        show regL K Q a j m = regL K Q a j m + δ a • regL K Q a j 0
        rw [map_zero, smul_zero, add_zero]) rfl
      map_R := fun i b m => Prod.ext rfl (map_zero (regR K Q i b)).symm }
  p :=
    { f := fun i j => LinearMap.prod (LinearMap.snd K (QPath Q j i → K) (QPath Q j i → K)) 0
      map_L := fun a j m => Prod.ext rfl (map_zero (dualL K Q a j)).symm
      map_R := fun i b m => Prod.ext rfl (map_zero (dualR K Q i b)).symm }
  q :=
    { f := fun i j => LinearMap.snd K (QPath Q j i → K) (QPath Q i j → K)
      map_L := fun _ _ _ => rfl
      map_R := fun _ _ _ => rfl }
  i_inj := fun _ _ _ _ h => congrArg Prod.fst h
  exact_M0 := fun _ _ x =>
    ⟨fun hx => ⟨x.1, Prod.ext rfl (congrArg Prod.fst hx).symm⟩, fun ⟨a, ha⟩ => by rw [← ha]; rfl⟩
  exact_M1 := fun _ _ y =>
    ⟨fun hy => ⟨(0, y.1), Prod.ext rfl hy.symm⟩, fun ⟨a, ha⟩ => by rw [← ha]; rfl⟩
  q_surj := fun _ _ b => ⟨(0, b), rfl⟩

theorem seqL_ne (hT : IsTreeQuiver Q) [Nontrivial K] {b0 b1 : Q.E} (hb : b1 ≠ b0) {v : Q.V}
    (h0 : Q.src b0 = v) (h1 : Q.src b1 = v) :
    ¬ (seqL K Q (fun b => if b = b0 then 1 else 0)).HasLeftRetraction := by
  rintro ⟨r, hr⟩
  have := path_sub hT
  have key : ∀ b, Q.src b = v →
      ex (r.f v v ((0, fun _ => 1) : (QPath Q v v → K) × (QPath Q v v → K)) : QPath Q v v → K) =
        if b = b0 then 1 else 0 := by
    intro b hbv
    subst hbv
    have h := r.map_L b (Q.src b) ((0, fun _ => 1) : (QPath Q _ _ → K) × (QPath Q _ _ → K))
    have hq : Nonempty (QPath Q (Q.src b) (Q.tgt b)) := ⟨.arrow b⟩
    have e : (midL K Q (fun b => if b = b0 then 1 else 0)).L b (Q.src b)
        ((0, fun _ => 1) : (QPath Q _ _ → K) × (QPath Q _ _ → K)) =
        LinearMap.inl K (QPath Q (Q.src b) (Q.tgt b) → K) (QPath Q (Q.src b) (Q.tgt b) → K)
          ((if b = b0 then (1 : K) else 0) • regL K Q b (Q.src b) (fun _ => 1)) := by
      apply Prod.ext
      · show regL K Q b (Q.src b) 0 + (if b = b0 then (1 : K) else 0) • regL K Q b (Q.src b) (fun _ => 1)
          = _
        rw [map_zero, zero_add]; rfl
      · rfl
    have h' := (congrArg (r.f (Q.tgt b) (Q.src b)) e.symm).trans h
    have h2 := (hr _ _ _).symm.trans h'
    have h3 := congrArg (ex (K := K)) h2
    have h4 := h3.trans (ex_regL hT b (Q.src b) hq _)
    rw [← h4, ex_smul, ex_regL hT _ _ hq, ex_eq (QPath.nil (Q.src b)), mul_one]
  have k0 := key b0 h0
  have k1 := key b1 h1
  rw [if_pos rfl] at k0
  rw [if_neg hb, k0] at k1
  exact one_ne_zero k1

theorem part5b (hT : IsTreeQuiver Q) {v : Q.V} (hv : 3 ≤ vertexDeg Q v) :
    ∃ E : BimoduleExact4 (regBimodule K Q) (dualBimodule K Q),
        Nontrivial K → ¬ E.HasLeftRetraction := by
  have h : 1 < (Finset.univ.filter (fun a : Q.E => Q.src a = v)).card ∨
      1 < (Finset.univ.filter (fun a : Q.E => Q.tgt a = v)).card := by
    unfold vertexDeg at hv; omega
  rcases h with h | h
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact ⟨seqL K Q (fun x => if x = b then 1 else 0), fun _ => seqL_ne hT hab hb ha⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact ⟨seqR K Q (fun x => if x = b then 1 else 0), fun _ => seqR_ne hT hab hb ha⟩

end fourTerm

section kron
variable {K : Type} [CommRing K]

def v0 : kroneckerQuiver.V := (0 : Fin 2)
def v1 : kroneckerQuiver.V := (1 : Fin 2)
def ed (a : Fin 2) : kroneckerQuiver.E := a

theorem v01 : v0 ≠ v1 := by
  show ¬ ((0 : Fin 2) = 1); decide

theorem v_cases (v : kroneckerQuiver.V) : v = v0 ∨ v = v1 := by
  have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  exact h v

def idx : ∀ {u v : kroneckerQuiver.V}, QPath kroneckerQuiver u v → Fin 2
  | _, _, .nil _ => 0
  | _, _, .cons a _ _ _ => a

theorem to_v0 {u w : kroneckerQuiver.V} (p : QPath kroneckerQuiver u w) (h : w = v0) :
    u = v0 ∧ idx p = 0 := by
  cases p with
  | nil => exact ⟨h, rfl⟩
  | cons a hs ht p => exact absurd (h.symm.trans ht.symm) v01

theorem from_v1 {u w : kroneckerQuiver.V} (p : QPath kroneckerQuiver u w) (h : u = v1) :
    w = v1 ∧ idx p = 0 := by
  cases p with
  | nil => exact ⟨h, rfl⟩
  | cons a hs ht p => exact absurd ((to_v0 p hs.symm).1.symm.trans h) v01

theorem idx_inj {u w : kroneckerQuiver.V} (p q : QPath kroneckerQuiver u w) (h : idx p = idx q) :
    p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons a hs ht q =>
      exact absurd ((to_v0 q hs.symm).1.symm.trans ht.symm) v01
  | cons a hs ht p ih =>
    cases q with
    | nil => exact absurd ((to_v0 p hs.symm).1.symm.trans ht.symm) v01
    | cons a' hs' ht' q =>
      have e : a = a' := h
      subst e; subst hs; subst hs'
      rw [ih q ((to_v0 p rfl).2.trans (to_v0 q rfl).2.symm)]

def arr (c : Fin 2) : QPath kroneckerQuiver v0 v1 := QPath.arrow (Q := kroneckerQuiver) c

theorem arr_idx (q : QPath kroneckerQuiver v0 v1) : q = arr (idx q) := idx_inj _ _ rfl

theorem loop_nil {v : kroneckerQuiver.V} (q : QPath kroneckerQuiver v v) : q = .nil v := by
  apply idx_inj
  rcases v_cases v with h | h
  · exact (to_v0 q h).2
  · exact (from_v1 q h).2

theorem no_back (q : QPath kroneckerQuiver v1 v0) : False :=
  v01 (from_v1 q rfl).1

def dl (K : Type) [CommRing K] (c : Fin 2) : QPath kroneckerQuiver v0 v1 → K :=
  fun q => if idx q = c then 1 else 0

def one (K : Type) [CommRing K] (v : kroneckerQuiver.V) : QPath kroneckerQuiver v v → K :=
  fun _ => 1

theorem dec01 (φ : QPath kroneckerQuiver v0 v1 → K) :
    φ = φ (arr 0) • dl K 0 + φ (arr 1) • dl K 1 := by
  funext q
  rw [arr_idx q]
  have h : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  have h0 : idx (arr 0) = 0 := rfl
  have h1 : idx (arr 1) = 1 := rfl
  rcases h (idx q) with h | h <;> rw [h] <;> simp [dl, h0, h1]

theorem decvv {v : kroneckerQuiver.V} (φ : QPath kroneckerQuiver v v → K) :
    φ = φ (.nil v) • one K v := by
  funext q
  rw [loop_nil q]; simp [one]

theorem ext01 {M : Type} [AddCommGroup M] [Module K M]
    {F G : (QPath kroneckerQuiver v0 v1 → K) →ₗ[K] M} (h : ∀ c, F (dl K c) = G (dl K c)) :
    F = G := by
  apply LinearMap.ext; intro φ
  rw [dec01 φ, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h, h]

theorem extvv {M : Type} [AddCommGroup M] [Module K M] {v : kroneckerQuiver.V}
    {F G : (QPath kroneckerQuiver v v → K) →ₗ[K] M} (h : F (one K v) = G (one K v)) :
    F = G := by
  apply LinearMap.ext; intro φ
  rw [decvv φ, map_smul, map_smul, h]

omit [CommRing K] in
theorem fun01 {φ ψ : QPath kroneckerQuiver v0 v1 → K} (h : ∀ d, φ (arr d) = ψ (arr d)) : φ = ψ := by
  funext q; rw [arr_idx q]; exact h _

omit [CommRing K] in
theorem funvv {v : kroneckerQuiver.V} {φ ψ : QPath kroneckerQuiver v v → K}
    (h : φ (.nil v) = ψ (.nil v)) : φ = ψ := by
  funext q; rw [loop_nil q]; exact h

/-- Kronecker delta -/
def dd (K : Type) [CommRing K] (a b : Fin 2) : K := if a = b then 1 else 0

theorem d00 : dd K 0 0 = 1 := by simp [dd]
theorem d11 : dd K 1 1 = 1 := by simp [dd]
theorem d01 : dd K 0 1 = 0 := by simp [dd]
theorem d10 : dd K 1 0 = 0 := by simp [dd]

theorem dualR0 (b c : Fin 2) :
    dualR K kroneckerQuiver v0 (ed b) (dl K c) = dd K b c • one K v0 := by
  funext q
  show dl K c (QPath.cons (Q := kroneckerQuiver) b rfl rfl q) = dd K b c * 1
  rw [mul_one]; rfl

theorem dualL1 (a c : Fin 2) :
    dualL K kroneckerQuiver (ed a) v1 (dl K c) = dd K a c • one K v1 := by
  apply funvv
  show dl K c (arr a) = dd K a c * 1
  rw [mul_one]; rfl

theorem regL_some {Q : FinQuiver} {a : Q.E} {j : Q.V} {q : QPath Q j (Q.tgt a)}
    {p : QPath Q j (Q.src a)} (h : q.stripHead a = some p) (g : QPath Q j (Q.src a) → K) :
    regL K Q a j g q = g p := by
  simp only [regL, LinearMap.coe_mk, AddHom.coe_mk, h]

theorem regL_none {Q : FinQuiver} {a : Q.E} {j : Q.V} {q : QPath Q j (Q.tgt a)}
    (h : q.stripHead a = none) (g : QPath Q j (Q.src a) → K) :
    regL K Q a j g q = 0 := by
  simp only [regL, LinearMap.coe_mk, AddHom.coe_mk, h]

theorem regR_some {Q : FinQuiver} {b : Q.E} {i : Q.V} {q : QPath Q (Q.src b) i}
    {p : QPath Q (Q.tgt b) i} (h : q.stripTail b = some p) (g : QPath Q (Q.tgt b) i → K) :
    regR K Q i b g q = g p := by
  simp only [regR, LinearMap.coe_mk, AddHom.coe_mk, h]

theorem regR_none {Q : FinQuiver} {b : Q.E} {i : Q.V} {q : QPath Q (Q.src b) i}
    (h : q.stripTail b = none) (g : QPath Q (Q.tgt b) i → K) :
    regR K Q i b g q = 0 := by
  simp only [regR, LinearMap.coe_mk, AddHom.coe_mk, h]

theorem regL0 (a d : Fin 2) (g : QPath kroneckerQuiver v0 v0 → K) :
    regL K kroneckerQuiver (ed a) v0 g (arr d) = dd K d a * g (.nil v0) := by
  by_cases h : d = a
  · subst h
    refine (regL_some (Q := kroneckerQuiver) (a := ed d)
      (stripHead_cons (Q := kroneckerQuiver) (ed d) (.nil v0)) g).trans ?_
    simp [dd]
  · refine (regL_none (Q := kroneckerQuiver) (a := ed a) (j := v0) (q := arr d) (dif_neg h) g).trans ?_
    simp [dd, h]

theorem regR1 (b d : Fin 2) (g : QPath kroneckerQuiver v1 v1 → K) :
    regR K kroneckerQuiver v1 (ed b) g (arr d) = dd K d b * g (.nil v1) := by
  by_cases h : d = b
  · subst h
    refine (regR_some (Q := kroneckerQuiver) (b := ed d)
      (stripTail_comp (Q := kroneckerQuiver) (ed d) (.nil v1)) g).trans ?_
    simp [dd]
  · refine (regR_none (Q := kroneckerQuiver) (b := ed b) (i := v1) (q := arr d) (dif_neg h) g).trans ?_
    simp [dd, h]

def cx (f : Cochain1 K kroneckerQuiver) (a d : Fin 2) : K := f.1 (ed a) v0 (one K v0) (arr d)
def cz (f : Cochain1 K kroneckerQuiver) (a c : Fin 2) : K := f.1 (ed a) v1 (dl K c) (.nil v1)
def cy (f : Cochain1 K kroneckerQuiver) (b c : Fin 2) : K := f.2 v0 (ed b) (dl K c) (.nil v0)
def ce (f : Cochain1 K kroneckerQuiver) (b d : Fin 2) : K := f.2 v1 (ed b) (one K v1) (arr d)
def cT (t : Cochain2 K kroneckerQuiver) (a b c d : Fin 2) : K := t (ed a) (ed b) (dl K c) (arr d)

theorem k1_ext {f g : Cochain1 K kroneckerQuiver} (hx : ∀ a d, cx f a d = cx g a d)
    (hz : ∀ a d, cz f a d = cz g a d) (hy : ∀ a d, cy f a d = cy g a d)
    (he : ∀ a d, ce f a d = ce g a d) : f = g := by
  apply Prod.ext
  · funext a j
    rcases v_cases j with rfl | rfl
    · exact extvv (fun01 (hx a))
    · exact ext01 (fun c => funvv (hz a c))
  · funext i b
    rcases v_cases i with rfl | rfl
    · exact ext01 (fun c => funvv (hy b c))
    · exact extvv (fun01 (he b))

theorem k2_ext {s t : Cochain2 K kroneckerQuiver} (h : ∀ a b c d, cT s a b c d = cT t a b c d) :
    s = t := by
  funext a b
  exact ext01 (fun c => fun01 (h a b c))

theorem cT_d1 (f : Cochain1 K kroneckerQuiver) (a b c d : Fin 2) :
    cT (diff1 K kroneckerQuiver f) a b c d =
      (dd K b c * cx f a d - dd K d b * cz f a c) - (dd K d a * cy f b c - dd K a c * ce f b d) := by
  have e1 : f.1 (ed a) v0 (dualR K kroneckerQuiver v0 (ed b) (dl K c)) (arr d) =
      dd K b c * cx f a d :=
    (congrFun (congrArg (f.1 (ed a) v0) (dualR0 b c)) (arr d)).trans
      (congrFun (map_smul (f.1 (ed a) v0) (dd K b c) (one K v0)) (arr d))
  have e4 : f.2 v1 (ed b) (dualL K kroneckerQuiver (ed a) v1 (dl K c)) (arr d) =
      dd K a c * ce f b d :=
    (congrFun (congrArg (f.2 v1 (ed b)) (dualL1 a c)) (arr d)).trans
      (congrFun (map_smul (f.2 v1 (ed b)) (dd K a c) (one K v1)) (arr d))
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) e1 (regR1 b d _)) (congrArg₂ (· - ·) (regL0 a d _) e4)

def c0 (f : Cochain0 K kroneckerQuiver) (v : kroneckerQuiver.V) : K := f v v (one K v) (.nil v)

theorem k0_ext {f g : Cochain0 K kroneckerQuiver} (h0 : c0 f v0 = c0 g v0)
    (h1 : c0 f v1 = c0 g v1) : f = g := by
  funext i j
  rcases v_cases i with rfl | rfl <;> rcases v_cases j with rfl | rfl
  · exact extvv (funvv h0)
  · apply LinearMap.ext; intro φ; funext q; exact (no_back q).elim
  · apply LinearMap.ext; intro φ
    have : φ = 0 := by funext q; exact (no_back q).elim
    rw [this, map_zero, map_zero]
  · exact extvv (funvv h1)

theorem emp10 (F : (QPath kroneckerQuiver v1 v0 → K) →ₗ[K] (QPath kroneckerQuiver v0 v1 → K)) :
    F = 0 := by
  apply LinearMap.ext; intro φ
  have : φ = 0 := by funext q; exact (no_back q).elim
  rw [this, map_zero, map_zero]

theorem emp01 (F : (QPath kroneckerQuiver v0 v1 → K) →ₗ[K] (QPath kroneckerQuiver v1 v0 → K)) :
    F = 0 := by
  apply LinearMap.ext; intro φ; funext q; exact (no_back q).elim

theorem cx_d0 (f : Cochain0 K kroneckerQuiver) (a d : Fin 2) :
    cx (diff0 K kroneckerQuiver f) a d = dd K d a * c0 f v0 := by
  have e2 : f v1 v0 (dualL K kroneckerQuiver (ed a) v0 (one K v0)) (arr d) = 0 :=
    congrFun (LinearMap.congr_fun (emp10 (f v1 v0)) _) (arr d)
  exact (congrArg₂ (· - ·) (regL0 a d _) e2).trans (sub_zero _)

theorem cz_d0 (f : Cochain0 K kroneckerQuiver) (a c : Fin 2) :
    cz (diff0 K kroneckerQuiver f) a c = - (dd K a c * c0 f v1) := by
  have e1 : regL K kroneckerQuiver (ed a) v1 (f v0 v1 (dl K c)) (.nil v1) = 0 :=
    (congrFun (congrArg (regL K kroneckerQuiver (ed a) v1)
      (LinearMap.congr_fun (emp01 (f v0 v1)) (dl K c))) (.nil v1)).trans
      (congrFun (map_zero (regL K kroneckerQuiver (ed a) v1)) (.nil v1))
  have e2 : f v1 v1 (dualL K kroneckerQuiver (ed a) v1 (dl K c)) (.nil v1) = dd K a c * c0 f v1 :=
    (congrFun (congrArg (f v1 v1) (dualL1 a c)) (.nil v1)).trans
      (congrFun (map_smul (f v1 v1) (dd K a c) (one K v1)) (.nil v1))
  exact (congrArg₂ (· - ·) e1 e2).trans (zero_sub _)

theorem cy_d0 (f : Cochain0 K kroneckerQuiver) (b c : Fin 2) :
    cy (diff0 K kroneckerQuiver f) b c = dd K b c * c0 f v0 := by
  have e1 : regR K kroneckerQuiver v0 (ed b) (f v0 v1 (dl K c)) (.nil v0) = 0 :=
    (congrFun (congrArg (regR K kroneckerQuiver v0 (ed b))
      (LinearMap.congr_fun (emp01 (f v0 v1)) (dl K c))) (.nil v0)).trans
      (congrFun (map_zero (regR K kroneckerQuiver v0 (ed b))) (.nil v0))
  have e2 : f v0 v0 (dualR K kroneckerQuiver v0 (ed b) (dl K c)) (.nil v0) = dd K b c * c0 f v0 :=
    (congrFun (congrArg (f v0 v0) (dualR0 b c)) (.nil v0)).trans
      (congrFun (map_smul (f v0 v0) (dd K b c) (one K v0)) (.nil v0))
  exact (congrArg₂ (· - ·) e2 e1).trans (sub_zero _)

theorem ce_d0 (f : Cochain0 K kroneckerQuiver) (b d : Fin 2) :
    ce (diff0 K kroneckerQuiver f) b d = - (dd K d b * c0 f v1) := by
  have e1 : f v1 v0 (dualR K kroneckerQuiver v1 (ed b) (one K v1)) (arr d) = 0 :=
    congrFun (LinearMap.congr_fun (emp10 (f v1 v0)) _) (arr d)
  exact (congrArg₂ (· - ·) e1 (regR1 b d _)).trans (zero_sub _)

def mA (v : kroneckerQuiver.V) (g : Fin 2 → K) :
    (QPath kroneckerQuiver v v → K) →ₗ[K] (QPath kroneckerQuiver v0 v1 → K) where
  toFun φ := fun q => φ (.nil v) * g (idx q)
  map_add' φ ψ := by funext q; simp [add_mul]
  map_smul' c φ := by funext q; simp [mul_assoc]

def mB (v : kroneckerQuiver.V) (g : Fin 2 → K) :
    (QPath kroneckerQuiver v0 v1 → K) →ₗ[K] (QPath kroneckerQuiver v v → K) where
  toFun φ := fun _ => φ (arr 0) * g 0 + φ (arr 1) * g 1
  map_add' φ ψ := by funext q; simp only [Pi.add_apply]; ring
  map_smul' c φ := by funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def mC (g : Fin 2 → Fin 2 → K) :
    (QPath kroneckerQuiver v0 v1 → K) →ₗ[K] (QPath kroneckerQuiver v0 v1 → K) where
  toFun φ := fun q => φ (arr 0) * g 0 (idx q) + φ (arr 1) * g 1 (idx q)
  map_add' φ ψ := by funext q; simp only [Pi.add_apply]; ring
  map_smul' c φ := by funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem dl_arr (c d : Fin 2) : dl K c (arr d) = dd K d c := rfl

theorem sum_dl (g : Fin 2 → K) (c : Fin 2) :
    dl K c (arr 0) * g 0 + dl K c (arr 1) * g 1 = g c := by
  have h : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  rcases h c with rfl | rfl <;> simp only [dl_arr, d00, d01, d10, d11] <;> ring

theorem k0_surj (p q : K) : ∃ f : Cochain0 K kroneckerQuiver, c0 f v0 = p ∧ c0 f v1 = q := by
  let m : ∀ i j : kroneckerQuiver.V,
      (QPath kroneckerQuiver i j → K) →ₗ[K] (QPath kroneckerQuiver j i → K) := fun i j =>
    mkH _ _ (if i = v0 then p else q)
  have hs : ∀ v : kroneckerQuiver.V, Subsingleton (QPath kroneckerQuiver v v) :=
    fun v => ⟨fun x y => (loop_nil x).trans (loop_nil y).symm⟩
  have hm : ∀ v, c0 m v = if v = v0 then p else q := by
    intro v
    have := hs v
    show (if v = v0 then p else q) * ex (one K v) = _
    rw [ex_eq (.nil v)]; exact mul_one _
  refine ⟨m, ?_, ?_⟩
  · rw [hm, if_pos rfl]
  · rw [hm, if_neg v01.symm]

theorem k1_surj (x z y e : Fin 2 → Fin 2 → K) : ∃ f : Cochain1 K kroneckerQuiver,
    cx f = x ∧ cz f = z ∧ cy f = y ∧ ce f = e := by
  let f1 : ∀ (a : kroneckerQuiver.E) (j : kroneckerQuiver.V),
      (QPath kroneckerQuiver (kroneckerQuiver.src a) j → K) →ₗ[K]
        (QPath kroneckerQuiver j (kroneckerQuiver.tgt a) → K) := fun a j =>
    match j with
    | (0 : Fin 2) => mA v0 (x a)
    | (1 : Fin 2) => mB v1 (z a)
  let f2 : ∀ (i : kroneckerQuiver.V) (b : kroneckerQuiver.E),
      (QPath kroneckerQuiver i (kroneckerQuiver.tgt b) → K) →ₗ[K]
        (QPath kroneckerQuiver (kroneckerQuiver.src b) i → K) := fun i b =>
    match i with
    | (0 : Fin 2) => mB v0 (y b)
    | (1 : Fin 2) => mA v1 (e b)
  refine ⟨(f1, f2), ?_, ?_, ?_, ?_⟩
  · funext a d; exact one_mul _
  · funext a c; exact sum_dl (z a) c
  · funext b c; exact sum_dl (y b) c
  · funext b d; exact one_mul _

theorem k2_surj (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K) :
    ∃ t : Cochain2 K kroneckerQuiver, cT t = g := by
  refine ⟨fun a b => mC (g a b), ?_⟩
  funext a b c d
  exact sum_dl (fun c => g a b c d) c

theorem all2 {P : Fin 2 → Fin 2 → Prop} (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0) (h11 : P 1 1) :
    ∀ a b, P a b := by
  have h : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  intro a b
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> assumption

/-- the three invariants -/
def mu (K : Type) [CommRing K] : LinearMap.ker (diff1 K kroneckerQuiver) →ₗ[K] (Fin 3 → K) where
  toFun f := ![cx f.1 0 1, cx f.1 1 0, cx f.1 0 0 - cx f.1 1 1]
  map_add' f g := by
    have h : ∀ a d, cx (f + g).1 a d = cx f.1 a d + cx g.1 a d := fun _ _ => rfl
    simp only [h]
    funext i; fin_cases i <;> simp; ring
  map_smul' c f := by
    have h : ∀ a d, cx (c • f).1 a d = c * cx f.1 a d := fun _ _ => rfl
    simp only [h]
    funext i; fin_cases i <;> simp; ring

theorem part6a : Subsingleton (Ext0 K kroneckerQuiver) := by
  refine ⟨fun f g => ?_⟩
  have key : ∀ f : Ext0 K kroneckerQuiver, c0 f.1 v0 = 0 ∧ c0 f.1 v1 = 0 := by
    intro f
    have hf : diff0 K kroneckerQuiver f.1 = 0 := f.2
    have h1 := cx_d0 f.1 0 0
    have h2 := cz_d0 f.1 0 0
    rw [hf, d00] at h1 h2
    have z1 : cx (0 : Cochain1 K kroneckerQuiver) 0 0 = 0 := rfl
    have z2 : cz (0 : Cochain1 K kroneckerQuiver) 0 0 = 0 := rfl
    rw [z1] at h1; rw [z2] at h2
    constructor
    · linear_combination -h1
    · linear_combination h2
  exact Subtype.ext (k0_ext ((key f).1.trans (key g).1.symm) ((key f).2.trans (key g).2.symm))

theorem part6b : Nonempty (Ext1 K kroneckerQuiver ≃ₗ[K] (Fin 3 → K)) := by
  have hk : (LinearMap.range (diff0 K kroneckerQuiver)).comap
      (LinearMap.ker (diff1 K kroneckerQuiver)).subtype = LinearMap.ker (mu K) := by
    ext f
    constructor
    · rintro ⟨w, hw⟩
      have hw' : diff0 K kroneckerQuiver w = f.1 := hw
      rw [LinearMap.mem_ker]
      show ![cx f.1 0 1, cx f.1 1 0, cx f.1 0 0 - cx f.1 1 1] = 0
      rw [← hw']
      simp only [cx_d0, d00, d01, d10, d11]
      funext i; fin_cases i <;> simp
    · intro hm
      have hm' : ![cx f.1 0 1, cx f.1 1 0, cx f.1 0 0 - cx f.1 1 1] = 0 := hm
      have m0 : cx f.1 0 1 = 0 := congrFun hm' 0
      have m1 : cx f.1 1 0 = 0 := congrFun hm' 1
      have m2 : cx f.1 0 0 - cx f.1 1 1 = 0 := congrFun hm' 2
      have h : ∀ a b c d, (dd K b c * cx f.1 a d - dd K d b * cz f.1 a c) -
          (dd K d a * cy f.1 b c - dd K a c * ce f.1 b d) = 0 := by
        intro a b c d
        rw [← cT_d1, show diff1 K kroneckerQuiver f.1 = 0 from f.2]; rfl
      obtain ⟨w, hw0, hw1⟩ := k0_surj (cx f.1 0 0) (-cz f.1 0 0)
      refine ⟨w, ?_⟩
      show diff0 K kroneckerQuiver w = f.1
      generalize f.1 = F at *
      have h0000 := h 0 0 0 0
      have h0001 := h 0 0 0 1
      have h0010 := h 0 0 1 0
      have h0011 := h 0 0 1 1
      have h0100 := h 0 1 0 0
      have h0101 := h 0 1 0 1
      have h0110 := h 0 1 1 0
      have h0111 := h 0 1 1 1
      have h1000 := h 1 0 0 0
      have h1001 := h 1 0 0 1
      have h1010 := h 1 0 1 0
      have h1011 := h 1 0 1 1
      have h1100 := h 1 1 0 0
      have h1101 := h 1 1 0 1
      have h1110 := h 1 1 1 0
      have h1111 := h 1 1 1 1
      simp only [d00, d01, d10, d11] at h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111 h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111
      have ke11 : ce F 1 1 = cz F 0 0 := by
        linear_combination h0101
      have ke10 : ce F 1 0 = - cx F 1 0 := by
        linear_combination h0100 + h1000 - h1101
      have ke01 : ce F 0 1 = - cx F 0 1 := by
        linear_combination h0001
      have ke00 : ce F 0 0 = - cx F 0 0 + cx F 1 1 + cz F 0 0 := by
        linear_combination h0000 - h1001
      have ky11 : cy F 1 1 = cx F 0 0 := by
        linear_combination - h0110
      have ky10 : cy F 1 0 = - cx F 1 0 := by
        linear_combination h1000 - h1101
      have ky01 : cy F 0 1 = - cx F 0 1 := by
        linear_combination - h0010 + h0111
      have ky00 : cy F 0 0 = cx F 1 1 := by
        linear_combination - h1001
      have kz11 : cz F 1 1 = - cx F 0 0 + cx F 1 1 + cz F 0 0 := by
        linear_combination h0000 - h1001 - h1010
      have kz10 : cz F 1 0 = cx F 1 0 := by
        linear_combination - h1000
      have kz01 : cz F 0 1 = cx F 0 1 := by
        linear_combination - h0111
      apply k1_ext <;> apply all2 <;>
        simp only [cx_d0, cz_d0, cy_d0, ce_d0, hw0, hw1, d00, d01, d10, d11, ke11, ke10, ke01, ke00,
          ky11, ky10, ky01, ky00, kz11, kz10, kz01, m0, m1] <;>
        first
        | ring1
        | linear_combination m2
        | linear_combination -m2
  have hs : Function.Surjective (mu K) := by
    intro γ
    obtain ⟨f, hx, hz, hy, he⟩ := k1_surj (K := K) ![![γ 2, γ 0], ![γ 1, 0]]
      ![![0, γ 0], ![γ 1, -γ 2]] ![![0, -γ 0], ![-γ 1, γ 2]] ![![-γ 2, -γ 0], ![-γ 1, 0]]
    refine ⟨⟨f, ?_⟩, ?_⟩
    · have h0 : ∀ a b c d, cT (0 : Cochain2 K kroneckerQuiver) a b c d = 0 := fun _ _ _ _ => rfl
      apply k2_ext
      intro a b
      apply all2 <;> revert a b <;> apply all2 <;> rw [cT_d1, hx, hz, hy, he, h0] <;>
        simp only [d00, d01, d10, d11] <;>
        simp
    · show ![cx f 0 1, cx f 1 0, cx f 0 0 - cx f 1 1] = γ
      rw [hx]
      funext i; fin_cases i <;> simp
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans ((mu K).quotKerEquivOfSurjective hs)⟩

/-- the five invariants (binary quartic) -/
def la (K : Type) [CommRing K] : Cochain2 K kroneckerQuiver →ₗ[K] (Fin 5 → K) where
  toFun t := ![cT t 0 0 1 1,
    - cT t 0 0 0 1 - cT t 0 0 1 0 + cT t 0 1 1 1 + cT t 1 0 1 1,
    cT t 0 0 0 0 - cT t 0 1 0 1 - cT t 0 1 1 0 - cT t 1 0 0 1 - cT t 1 0 1 0 + cT t 1 1 1 1,
    cT t 0 1 0 0 + cT t 1 0 0 0 - cT t 1 1 0 1 - cT t 1 1 1 0,
    cT t 1 1 0 0]
  map_add' f g := by
    have h : ∀ a b c d, cT (f + g) a b c d = cT f a b c d + cT g a b c d := fun _ _ _ _ => rfl
    simp only [h]
    funext i; fin_cases i <;> simp <;> ring
  map_smul' r f := by
    have h : ∀ a b c d, cT (r • f) a b c d = r * cT f a b c d := fun _ _ _ _ => rfl
    simp only [h]
    funext i; fin_cases i <;> simp <;> ring

theorem part6c : Nonempty (Ext2 K kroneckerQuiver ≃ₗ[K] (Fin 5 → K)) := by
  have hk : LinearMap.range (diff1 K kroneckerQuiver) = LinearMap.ker (la K) := by
    ext t
    constructor
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      show ![_, _, _, _, _] = 0
      simp only [cT_d1, d00, d01, d10, d11]
      funext i; fin_cases i <;> simp <;> ring
    · intro hm
      have m0 : cT t 0 0 1 1 = 0 := congrFun hm 0
      have m1 : - cT t 0 0 0 1 - cT t 0 0 1 0 + cT t 0 1 1 1 + cT t 1 0 1 1 = 0 := congrFun hm 1
      have m2 : cT t 0 0 0 0 - cT t 0 1 0 1 - cT t 0 1 1 0 - cT t 1 0 0 1 - cT t 1 0 1 0 +
        cT t 1 1 1 1 = 0 := congrFun hm 2
      have m3 : cT t 0 1 0 0 + cT t 1 0 0 0 - cT t 1 1 0 1 - cT t 1 1 1 0 = 0 := congrFun hm 3
      have m4 : cT t 1 1 0 0 = 0 := congrFun hm 4
      generalize hT : cT t = T at *
      obtain ⟨f, hx, hz, hy, he⟩ := k1_surj (K := K) ![![0, 0], ![0, 0]]
        ![![0, - T 0 1 1 1], ![- T 1 0 0 0, T 0 0 0 0 - T 1 0 0 1 - T 1 0 1 0]]
        ![![- T 1 0 0 1, - T 0 0 1 0 + T 0 1 1 1], ![T 1 0 0 0 - T 1 1 0 1, - T 0 1 1 0]]
        ![![T 0 0 0 0 - T 1 0 0 1, T 0 0 0 1], ![T 0 1 0 0 + T 1 0 0 0 - T 1 1 0 1, T 0 1 0 1]]
      refine ⟨f, k2_ext ?_⟩
      intro a b
      apply all2 <;> revert a b <;> apply all2 <;> rw [cT_d1, hx, hz, hy, he, hT] <;>
        simp only [d00, d01, d10, d11, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;>
        first
        | ring1
        | linear_combination -m0
        | linear_combination -m1
        | linear_combination -m2
        | linear_combination m3
        | linear_combination -m4
  have hs : Function.Surjective (la K) := by
    intro γ
    obtain ⟨t, ht⟩ := k2_surj (K := K) (fun a b c d => dd K c 1 * dd K d 1 *
      (dd K a 0 * dd K b 0 * γ 0 + dd K a 1 * dd K b 0 * γ 1 + dd K a 1 * dd K b 1 * γ 2) +
      dd K a 1 * dd K b 1 * (dd K c 0 * dd K d 0 * γ 4 - dd K c 1 * dd K d 0 * γ 3))
    refine ⟨t, ?_⟩
    show ![_, _, _, _, _] = γ
    rw [ht]
    simp only [d00, d01, d10, d11]
    funext i; fin_cases i <;> simp
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans ((la K).quotKerEquivOfSurjective hs)⟩

end kron

end OMA.Sec285479

theorem OMA.solution : type_of% @OMA.S_mo_285479.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ Q ω; exact OMA.Sec285479.part1 ω
  · intro K _ Q hT h; exact OMA.Sec285479.part2 hT h
  · intro K _ Q hT h hd; exact OMA.Sec285479.part3 hT h hd
  · intro K _ Q hT h; exact OMA.Sec285479.part4 hT h
  · intro K _ Q hT h
    obtain ⟨v, hv, hd⟩ := h
    obtain ⟨h0, h1⟩ := OMA.Sec285479.part4 (K := K) hT ⟨v, hv.ge⟩
    exact ⟨h0, h1, OMA.Sec285479.part5a hT ⟨v, hv, hd⟩, OMA.Sec285479.part5b hT hv.ge⟩
  · intro K _
    exact ⟨OMA.Sec285479.part6a, OMA.Sec285479.part6b, OMA.Sec285479.part6c⟩

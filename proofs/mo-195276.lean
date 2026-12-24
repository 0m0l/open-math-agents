import OMAStatements.S_mo_195276
import Mathlib
-- Credit: @pankajarm
-- MathOverflow 195276. Proof written from scratch. Part 1 (inner anodyne => Joyal equivalence) uses the
-- function complex Q^J -> Q x Q, shown to be an inner fibration via an explicit (Morse-matching style)
-- filtration of Delta^n x J relative to Lambda^n_k x J u Delta^n x dJ, attached rank by rank.

namespace OMA.S_mo_195276

theorem SSetHom.ext' {X Y : SSet} (f g : SSetHom X Y)
    (h : ∀ (n : Nat) (x : X.obj n), f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have : @f = @g := by
        funext n x
        exact h n x
      subst this
      rfl

theorem incl_mono {Y : SSet} (S : SubSSet Y) : IsMono S.incl := by
  intro n x₁ x₂ h
  exact Subtype.ext h

theorem inner_anodyne_extend {X Y : SSet} (i : SSetHom X Y) (hi : IsInnerAnodyne i)
    (Q : SSet) (hQ : IsQuasicat Q) (g : SSetHom X Q) : ∃ f : SSetHom Y Q, f.comp i = g := by
  obtain ⟨h, h1, _⟩ := hi Q (stdSimplex 0) (terminalHom Q) hQ g (terminalHom Y)
    (SSetHom.ext' _ _ (fun _ _ => rfl))
  exact ⟨h, h1⟩

theorem boundary_surj_low {m : Nat} (hm : m ≤ 2) (σ : (nerve (posetCat 3)).obj m) :
    ∃ x, (nerveBoundary 3).incl.toFun x = σ := by
  have : ∃ j : Fin 4, ∀ i, σ.obj i ≠ j := by
    by_contra hc
    push Not at hc
    have hs : Function.Surjective (σ.obj : Fin (m + 1) → Fin 4) := fun j => by
      obtain ⟨i, hi⟩ := hc j
      exact ⟨i, hi⟩
    have := Fintype.card_le_of_surjective (α := Fin (m + 1)) (β := Fin 4) _ hs
    simp at this
    omega
  exact ⟨⟨σ, this⟩, rfl⟩


theorem SSetHom.comp_toFun {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) {n : Nat}
    (x : X.obj n) : (g.comp f).toFun x = g.toFun (f.toFun x) := rfl

/-- Relative lifting along `S ⊆ T` inside `Y`. -/
def RelLift {Y : SSet} (S T : SubSSet Y) : Prop :=
  (∀ {n : Nat} (x : Y.obj n), S.mem x → T.mem x) ∧
  ∀ (E B : SSet) (p : SSetHom E B), IsInnerFibration p →
    ∀ (f : SSetHom S.toSSet E) (g : SSetHom Y B), p.comp f = g.comp S.incl →
      ∃ h : SSetHom T.toSSet E,
        (∀ {n : Nat} (x : Y.obj n) (hS : S.mem x) (hT : T.mem x), h.toFun ⟨x, hT⟩ = f.toFun ⟨x, hS⟩) ∧
        p.comp h = g.comp T.incl

theorem relLift_refl {Y : SSet} (S : SubSSet Y) : RelLift S S := by
  refine ⟨fun _ h => h, ?_⟩
  intro E B p _ f g hfg
  exact ⟨f, fun _ _ _ => rfl, hfg⟩

open Classical in
theorem relLift_step {Y : SSet} (M T : SubSSet Y) (h : IsSingleInnerHornStep M T) :
    RelLift M T := by
  obtain ⟨n, k, hk0, hkn, σ, h1, h2, h3⟩ := h
  refine ⟨fun x hx => (h3 x).2 (Or.inl hx), ?_⟩
  intro E B p hp f g hfg
  -- horn map
  let fh : SSetHom (horn n k).toSSet E :=
    { toFun := fun {m} α => f.toFun ⟨Y.map α.1 σ, (h1 α.1).2 α.2⟩
      naturality := by
        intro a b β α
        have := f.naturality β ⟨Y.map α.1 σ, (h1 α.1).2 α.2⟩
        rw [← this]
        congr 1
        exact Subtype.ext (Y.map_comp β α.1 σ) }
  let gh : SSetHom (stdSimplex n) B :=
    { toFun := fun {m} α => g.toFun (Y.map α σ)
      naturality := by
        intro a b β α
        rw [← g.naturality]
        exact congrArg g.toFun (Y.map_comp (n := n) β α σ) }
  have hcomm : p.comp fh = gh.comp (horn n k).incl := by
    apply SSetHom.ext'
    intro m α
    have := congrArg (fun F => SSetHom.toFun F (n := m)) hfg
    exact congrFun this ⟨Y.map α.1 σ, (h1 α.1).2 α.2⟩
  obtain ⟨h0, h0a, h0b⟩ := hp n k hk0 hkn fh gh hcomm
  have hσ : ∀ {m : Nat} (x : Y.obj m), T.mem x → ¬ M.mem x → ∃ α : MonoMap m n, x = Y.map α σ :=
    fun x hT hM => ((h3 x).1 hT).resolve_left hM
  let H : ∀ {m : Nat}, T.toSSet.obj m → E.obj m := fun {m} x =>
    if hM : M.mem x.1 then f.toFun ⟨x.1, hM⟩ else h0.toFun (Classical.choose (hσ x.1 x.2 hM))
  have hH1 : ∀ {m : Nat} (x : T.toSSet.obj m) (hM : M.mem x.1), H x = f.toFun ⟨x.1, hM⟩ :=
    fun x hM => dif_pos hM
  have hH2 : ∀ {m : Nat} (x : T.toSSet.obj m) (α : MonoMap m n), x.1 = Y.map α σ →
      ¬ (horn n k).mem α → H x = h0.toFun α := by
    intro m x α hx hα
    have hM : ¬ M.mem x.1 := by
      rw [hx, h1]; exact hα
    have hc := Classical.choose_spec (hσ x.1 x.2 hM)
    have hc' : ¬ (horn n k).mem (Classical.choose (hσ x.1 x.2 hM)) := by
      intro hh
      apply hM
      have := (h1 (Classical.choose (hσ x.1 x.2 hM))).2 hh
      rw [hc]; exact this
    show (if hM : M.mem x.1 then f.toFun ⟨x.1, hM⟩ else
      h0.toFun (Classical.choose (hσ x.1 x.2 hM))) = _
    rw [dif_neg hM]
    congr 1
    exact h2 _ _ hc' hα (hc.symm.trans hx)
  have hH3 : ∀ {m : Nat} (α : MonoMap m n) (hT : T.mem (Y.map α σ)),
      H ⟨Y.map α σ, hT⟩ = h0.toFun α := by
    intro m α hT
    by_cases hα : (horn n k).mem α
    · refine (hH1 ⟨Y.map α σ, hT⟩ ((h1 α).2 hα)).trans ?_
      have := congrArg (fun F => SSetHom.toFun F (n := m)) h0a
      exact (congrFun this ⟨α, hα⟩).symm
    · exact hH2 _ α rfl hα
  refine ⟨{ toFun := H, naturality := ?_ }, ?_, ?_⟩
  · intro a b β x
    by_cases hM : M.mem x.1
    · refine (hH1 (T.toSSet.map β x) (M.closed β hM)).trans ?_
      rw [hH1 x hM]
      exact f.naturality β ⟨x.1, hM⟩
    · obtain ⟨α, hα⟩ := hσ x.1 x.2 hM
      have hαh : ¬ (horn n k).mem α := by
        intro hh; apply hM; have := (h1 α).2 hh; rw [hα]; exact this
      rw [hH2 x α hα hαh]
      have e : (T.toSSet.map β x) = ⟨Y.map (α.comp β) σ, by
          rw [Y.map_comp, ← hα]; exact T.closed β x.2⟩ := by
        apply Subtype.ext
        show Y.map β x.1 = Y.map (α.comp β) σ
        rw [Y.map_comp, ← hα]
      rw [e, hH3]
      exact h0.naturality β α
  · intro m x hS hT
    exact hH1 ⟨x, hT⟩ hS
  · apply SSetHom.ext'
    intro m x
    show p.toFun (H x) = g.toFun x.1
    by_cases hM : M.mem x.1
    · rw [hH1 x hM]
      have := congrArg (fun F => SSetHom.toFun F (n := m)) hfg
      exact congrFun this ⟨x.1, hM⟩
    · obtain ⟨α, hα⟩ := hσ x.1 x.2 hM
      have hαh : ¬ (horn n k).mem α := by
        intro hh; apply hM; have := (h1 α).2 hh; rw [hα]; exact this
      rw [hH2 x α hα hαh, hα]
      have := congrArg (fun F => SSetHom.toFun F (n := m)) h0b
      exact congrFun this α


theorem relLift_trans {Y : SSet} {S M T : SubSSet Y} (h1 : RelLift S M) (h2 : RelLift M T) :
    RelLift S T := by
  refine ⟨fun x hx => h2.1 x (h1.1 x hx), ?_⟩
  intro E B p hp f g hfg
  obtain ⟨hM, hM1, hM2⟩ := h1.2 E B p hp f g hfg
  obtain ⟨hT, hT1, hT2⟩ := h2.2 E B p hp hM g hM2
  refine ⟨hT, fun x hS hTx => ?_, hT2⟩
  rw [hT1 x (h1.1 x hS) hTx, hM1 x hS]

theorem relLift_of_filtration {Y : SSet} {S T : SubSSet Y} (h : InnerHornFiltration S T) :
    RelLift S T := by
  induction h with
  | refl => exact relLift_refl _
  | step _ hs ih => exact relLift_trans ih (relLift_step _ _ hs)

theorem innerAnodyne_of_filtration {Y : SSet} (X : SubSSet Y)
    (h : InnerHornFiltration X (SubSSet.top Y)) : IsInnerAnodyne X.incl := by
  intro E B p hp f g hfg
  obtain ⟨H, H1, H2⟩ := (relLift_of_filtration h).2 E B p hp f g hfg
  refine ⟨{ toFun := fun y => H.toFun ⟨y, trivial⟩
            naturality := fun α y => H.naturality α ⟨y, trivial⟩ }, ?_, ?_⟩
  · apply SSetHom.ext'
    intro n x
    exact H1 x.1 x.2 trivial
  · apply SSetHom.ext'
    intro n y
    have := congrArg (fun F => SSetHom.toFun F (n := n)) H2
    exact congrFun this ⟨y, trivial⟩


theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem monoMap_ext {m n : Nat} (α β : MonoMap m n) (h : ∀ i, α.toFun i = β.toFun i) :
    α = β := by
  cases α; cases β
  simp only [MonoMap.mk.injEq]
  funext i; exact h i

def KCoc (n : Nat) : Type :=
  { x : Fin (n+1) → Fin (n+1) → Fin (n+1) → ZMod 2 //
    (∀ a b d, ¬ (a < b ∧ b < d) → x a b d = 0) ∧
    ∀ a b d e, a < b → b < d → d < e → x b d e + x a d e + x a b e + x a b d = 0 }

theorem mono_lt_of {m n : Nat} (α : MonoMap m n) {a b : Fin (m+1)}
    (h : α.toFun a < α.toFun b) : a < b := by
  by_contra hc
  push Not at hc
  exact absurd (α.monotone hc) (not_le.mpr h)

theorem kmap_norm {m n : Nat} (α : MonoMap m n) (x : KCoc n) (a b d : Fin (m+1))
    (h : ¬ (a < b ∧ b < d)) : x.1 (α.toFun a) (α.toFun b) (α.toFun d) = 0 := by
  apply x.2.1
  rintro ⟨h1, h2⟩
  exact h ⟨mono_lt_of α h1, mono_lt_of α h2⟩

theorem kmap_coc {m n : Nat} (α : MonoMap m n) (x : KCoc n) (a b d e : Fin (m+1))
    (h1 : a < b) (h2 : b < d) (h3 : d < e) :
    x.1 (α.toFun b) (α.toFun d) (α.toFun e) + x.1 (α.toFun a) (α.toFun d) (α.toFun e)
      + x.1 (α.toFun a) (α.toFun b) (α.toFun e) + x.1 (α.toFun a) (α.toFun b) (α.toFun d) = 0 := by
  have m1 := α.monotone h1.le
  have m2 := α.monotone h2.le
  have m3 := α.monotone h3.le
  have N := x.2.1
  rcases lt_or_eq_of_le m1 with q1 | q1
  · rcases lt_or_eq_of_le m2 with q2 | q2
    · rcases lt_or_eq_of_le m3 with q3 | q3
      · exact x.2.2 _ _ _ _ q1 q2 q3
      · rw [q3, N (α.toFun b) (α.toFun e) (α.toFun e) (by simp),
          N (α.toFun a) (α.toFun e) (α.toFun e) (by simp), zero_add, zero_add, zmod2_add_self]
    · rw [q2, N (α.toFun d) (α.toFun d) (α.toFun e) (by simp),
        N (α.toFun a) (α.toFun d) (α.toFun d) (by simp), zero_add, add_zero, zmod2_add_self]
  · rw [q1, N (α.toFun b) (α.toFun b) (α.toFun e) (by simp),
      N (α.toFun b) (α.toFun b) (α.toFun d) (by simp), add_zero, add_zero, zmod2_add_self]

def KZ2 : SSet where
  obj := KCoc
  map := fun α x => ⟨fun a b d => x.1 (α.toFun a) (α.toFun b) (α.toFun d),
    kmap_norm α x, kmap_coc α x⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

theorem KZ2_map_val {m n : Nat} (α : MonoMap m n) (x : KZ2.obj n) (a b d : Fin (m+1)) :
    (KZ2.map α x).1 a b d = x.1 (α.toFun a) (α.toFun b) (α.toFun d) := rfl

def mkM {m n : Nat} (f : Fin (m+1) → Fin (n+1)) (hf : ∀ i j : Fin (m+1), i ≤ j → f i ≤ f j) :
    MonoMap m n := ⟨f, fun h => hf _ _ h⟩

def triM {n : Nat} (a b d : Fin (n+1)) (h1 : a ≤ b) (h2 : b ≤ d) : MonoMap 2 n where
  toFun := fun i => if i.val = 0 then a else if i.val = 1 then b else d
  monotone := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have : i.val ≤ j.val := hij
    rw [Fin.le_def] at h1 h2
    split_ifs <;> (try rw [Fin.le_def]) <;> omega

def quadM {n : Nat} (a b d e : Fin (n+1)) (h1 : a ≤ b) (h2 : b ≤ d) (h3 : d ≤ e) : MonoMap 3 n where
  toFun := fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then d else e
  monotone := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have : i.val ≤ j.val := hij
    rw [Fin.le_def] at h1 h2 h3
    split_ifs <;> (try rw [Fin.le_def]) <;> omega

@[simp] theorem triM_0 {n : Nat} (a b d : Fin (n+1)) (h1 h2) : (triM a b d h1 h2).toFun 0 = a := rfl
@[simp] theorem triM_1 {n : Nat} (a b d : Fin (n+1)) (h1 h2) : (triM a b d h1 h2).toFun 1 = b := rfl
@[simp] theorem triM_2 {n : Nat} (a b d : Fin (n+1)) (h1 h2) : (triM a b d h1 h2).toFun 2 = d := rfl
@[simp] theorem quadM_0 {n : Nat} (a b d e : Fin (n+1)) (h1 h2 h3) :
    (quadM a b d e h1 h2 h3).toFun 0 = a := rfl
@[simp] theorem quadM_1 {n : Nat} (a b d e : Fin (n+1)) (h1 h2 h3) :
    (quadM a b d e h1 h2 h3).toFun 1 = b := rfl
@[simp] theorem quadM_2 {n : Nat} (a b d e : Fin (n+1)) (h1 h2 h3) :
    (quadM a b d e h1 h2 h3).toFun 2 = d := rfl
@[simp] theorem quadM_3 {n : Nat} (a b d e : Fin (n+1)) (h1 h2 h3) :
    (quadM a b d e h1 h2 h3).toFun 3 = e := rfl

abbrev hornTri {n : Nat} (k a b d : Fin (n+1)) : Prop := ∃ j, j ≠ k ∧ j ≠ a ∧ j ≠ b ∧ j ≠ d

theorem triM_horn {n : Nat} {k a b d : Fin (n+1)} (h1 : a ≤ b) (h2 : b ≤ d)
    (h : hornTri k a b d) : (horn n k).mem (triM a b d h1 h2) := by
  obtain ⟨j, hk, ha, hb, hd⟩ := h
  refine ⟨j, hk, fun i => ?_⟩
  simp only [triM]
  split_ifs
  · exact Ne.symm ha
  · exact Ne.symm hb
  · exact Ne.symm hd

open Classical in
noncomputable def wv {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (a b d : Fin (n+1)) : ZMod 2 :=
  if h : a < b ∧ b < d ∧ hornTri k a b d then
    (f.toFun ⟨triM a b d h.1.le h.2.1.le, triM_horn _ _ h.2.2⟩).1 0 1 2 else 0

theorem wv_nonstrict {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (a b d : Fin (n+1)) (h : ¬ (a < b ∧ b < d)) : wv f a b d = 0 := by
  unfold wv
  rw [dif_neg]
  rintro ⟨h1, h2, _⟩
  exact h ⟨h1, h2⟩

theorem wv_nonhorn {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (a b d : Fin (n+1)) (h : ¬ hornTri k a b d) : wv f a b d = 0 := by
  unfold wv
  rw [dif_neg]
  rintro ⟨_, _, h3⟩
  exact h h3

def edgeA : MonoMap 1 2 := mkM (fun i => if i.val = 0 then 1 else 2) (by decide)
def degA : MonoMap 2 1 := mkM (fun i => if i.val = 2 then 1 else 0) (by decide)
def edgeB : MonoMap 1 2 := mkM (fun i => if i.val = 0 then 0 else 1) (by decide)
def degB : MonoMap 2 1 := mkM (fun i => if i.val = 0 then 0 else 1) (by decide)

theorem f_degen {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (β : MonoMap 2 n) (hβ : (horn n k).mem β)
    (h : β.toFun 0 = β.toFun 1 ∨ β.toFun 1 = β.toFun 2) :
    (f.toFun ⟨β, hβ⟩).1 0 1 2 = 0 := by
  rcases h with h | h
  · have e : (⟨β, hβ⟩ : (horn n k).toSSet.obj 2) =
        (horn n k).toSSet.map degA ⟨β.comp edgeA, (horn n k).closed edgeA hβ⟩ := by
      apply Subtype.ext
      apply monoMap_ext
      intro i
      fin_cases i
      · exact h
      · rfl
      · rfl
    rw [e]; erw [f.naturality]
    exact (f.toFun _).2.1 _ _ _ (by decide)
  · have e : (⟨β, hβ⟩ : (horn n k).toSSet.obj 2) =
        (horn n k).toSSet.map degB ⟨β.comp edgeB, (horn n k).closed edgeB hβ⟩ := by
      apply Subtype.ext
      apply monoMap_ext
      intro i
      fin_cases i
      · rfl
      · rfl
      · exact h.symm
    rw [e]; erw [f.naturality]
    exact (f.toFun _).2.1 _ _ _ (by decide)

theorem fval {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    {m : Nat} (α : MonoMap m n) (hα : (horn n k).mem α) (a b d : Fin (m+1)) :
    (f.toFun ⟨α, hα⟩).1 a b d = wv f (α.toFun a) (α.toFun b) (α.toFun d) := by
  by_cases hs : a < b ∧ b < d
  · have e1 : (f.toFun ⟨α, hα⟩).1 a b d =
        (KZ2.map (triM a b d hs.1.le hs.2.le) (f.toFun ⟨α, hα⟩)).1 0 1 2 := rfl
    rw [e1]; erw [← f.naturality (triM a b d hs.1.le hs.2.le) ⟨α, hα⟩]
    by_cases hs2 : α.toFun a < α.toFun b ∧ α.toFun b < α.toFun d
    · obtain ⟨j, hjk, hj⟩ := hα
      have hh : hornTri k (α.toFun a) (α.toFun b) (α.toFun d) :=
        ⟨j, hjk, Ne.symm (hj a), Ne.symm (hj b), Ne.symm (hj d)⟩
      unfold wv
      rw [dif_pos ⟨hs2.1, hs2.2, hh⟩]
      have e2 : (horn n k).toSSet.map (triM a b d hs.1.le hs.2.le) ⟨α, ⟨j, hjk, hj⟩⟩ =
          ⟨triM (α.toFun a) (α.toFun b) (α.toFun d) hs2.1.le hs2.2.le, triM_horn _ _ hh⟩ := by
        apply Subtype.ext
        apply monoMap_ext
        intro i
        fin_cases i <;> rfl
      rw [e2]
    · rw [wv_nonstrict f _ _ _ hs2]
      apply f_degen
      have m1 := α.monotone hs.1.le
      have m2 := α.monotone hs.2.le
      show α.toFun a = α.toFun b ∨ α.toFun b = α.toFun d
      by_contra hc
      push Not at hc
      exact hs2 ⟨lt_of_le_of_ne m1 hc.1, lt_of_le_of_ne m2 hc.2⟩
  · rw [(f.toFun ⟨α, hα⟩).2.1 a b d hs]
    rw [wv_nonstrict]
    rintro ⟨h1, h2⟩
    exact hs ⟨mono_lt_of α h1, mono_lt_of α h2⟩

theorem wv_coc {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (a b d e : Fin (n+1)) (h1 : a < b) (h2 : b < d) (h3 : d < e)
    (hq : ∃ j, j ≠ k ∧ j ≠ a ∧ j ≠ b ∧ j ≠ d ∧ j ≠ e) :
    wv f b d e + wv f a d e + wv f a b e + wv f a b d = 0 := by
  obtain ⟨j, hjk, ha, hb, hd, he⟩ := hq
  have hm : (horn n k).mem (quadM a b d e h1.le h2.le h3.le) := by
    refine ⟨j, hjk, fun i => ?_⟩
    simp only [quadM]
    split_ifs
    · exact Ne.symm ha
    · exact Ne.symm hb
    · exact Ne.symm hd
    · exact Ne.symm he
  have := (f.toFun ⟨_, hm⟩).2.2 0 1 2 3 (by decide) (by decide) (by decide)
  rw [fval, fval, fval, fval] at this
  simpa using this

noncomputable def Dsum {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2) : ZMod 2 :=
  ∑ a, ∑ b, ∑ d, wv f a b d

open Classical in
noncomputable def tau {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (a b d : Fin (n+1)) : ZMod 2 :=
  if a < b ∧ b < d then (if hornTri k a b d then wv f a b d else Dsum f) else 0

theorem tau_wv {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (a b d : Fin (n+1)) (h1 : a < b) (h2 : b < d) (h : hornTri k a b d) :
    tau f a b d = wv f a b d := by
  unfold tau; rw [if_pos ⟨h1, h2⟩, if_pos h]

theorem tau_D {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (a b d : Fin (n+1)) (h1 : a < b) (h2 : b < d) (h : ¬ hornTri k a b d) :
    tau f a b d = Dsum f := by
  unfold tau; rw [if_pos ⟨h1, h2⟩, if_neg h]

theorem tau_norm {n : Nat} {k : Fin (n+1)} (f : SSetHom (horn n k).toSSet KZ2)
    (a b d : Fin (n+1)) (h : ¬ (a < b ∧ b < d)) : tau f a b d = 0 := by
  unfold tau; rw [if_neg h]

theorem tau_coc {n : Nat} {k : Fin (n+1)} (hk0 : 0 < k.val) (hkn : k.val < n)
    (f : SSetHom (horn n k).toSSet KZ2)
    (a b d e : Fin (n+1)) (h1 : a < b) (h2 : b < d) (h3 : d < e) :
    tau f b d e + tau f a d e + tau f a b e + tau f a b d = 0 := by
  by_cases hq : ∃ j, j ≠ k ∧ j ≠ a ∧ j ≠ b ∧ j ≠ d ∧ j ≠ e
  · obtain ⟨j, hjk, ha, hb, hd, he⟩ := hq
    rw [tau_wv f _ _ _ h2 h3 ⟨j, hjk, hb, hd, he⟩, tau_wv f _ _ _ (h1.trans h2) h3 ⟨j, hjk, ha, hd, he⟩,
      tau_wv f _ _ _ h1 (h2.trans h3) ⟨j, hjk, ha, hb, he⟩, tau_wv f _ _ _ h1 h2 ⟨j, hjk, ha, hb, hd⟩]
    exact wv_coc f a b d e h1 h2 h3 ⟨j, hjk, ha, hb, hd, he⟩
  · push Not at hq
    have hs : (Finset.univ.erase k) ⊆ ({a, b, d, e} : Finset (Fin (n+1))) := by
      intro j hj
      rw [Finset.mem_erase] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      exact hc.2.2.2 (hq j hj.1 hc.1 hc.2.1 hc.2.2.1)
    have hc := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
    have h4 : ({a, b, d, e} : Finset (Fin (n+1))).card ≤ 4 := Finset.card_le_four
    have v1 : a.val < b.val := h1
    have v2 : b.val < d.val := h2
    have v3 : d.val < e.val := h3
    have ve := e.isLt
    have hn : n = 3 ∨ n = 4 := by omega
    rcases hn with rfl | rfl
    · have hk : k.val = 1 ∨ k.val = 2 := by omega
      obtain rfl : a = 0 := Fin.ext (by rw [show a.val = 0 by omega]; rfl)
      obtain rfl : b = 1 := Fin.ext (by rw [show b.val = 1 by omega]; rfl)
      obtain rfl : d = 2 := Fin.ext (by rw [show d.val = 2 by omega]; rfl)
      obtain rfl : e = 3 := Fin.ext (by rw [show e.val = 3 by omega]; rfl)
      rcases hk with hk | hk
      · obtain rfl : k = 1 := Fin.ext (by rw [hk]; rfl)
        simp (disch := decide) only [tau_wv, tau_D]
        rw [show Dsum f = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, wv f a b d from rfl]
        simp only [Fin.sum_univ_four]
        simp (disch := decide) only [wv_nonstrict, wv_nonhorn]
        ring_nf
        reduce_mod_char
      · obtain rfl : k = 2 := Fin.ext (by rw [hk]; rfl)
        simp (disch := decide) only [tau_wv, tau_D]
        rw [show Dsum f = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, wv f a b d from rfl]
        simp only [Fin.sum_univ_four]
        simp (disch := decide) only [wv_nonstrict, wv_nonhorn]
        ring_nf
        reduce_mod_char
    · have hk : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
      have q0 := hq ⟨0, by omega⟩
      have q1 := hq ⟨1, by omega⟩
      have q2 := hq ⟨2, by omega⟩
      have q3 := hq ⟨3, by omega⟩
      have q4 := hq ⟨4, by omega⟩
      simp only [ne_eq, Fin.ext_iff] at q0 q1 q2 q3 q4
      rcases hk with hk | hk | hk
      · obtain rfl : a = 0 := Fin.ext (by rw [show a.val = 0 by omega]; rfl)
        obtain rfl : b = 2 := Fin.ext (by rw [show b.val = 2 by omega]; rfl)
        obtain rfl : d = 3 := Fin.ext (by rw [show d.val = 3 by omega]; rfl)
        obtain rfl : e = 4 := Fin.ext (by rw [show e.val = 4 by omega]; rfl)
        obtain rfl : k = 1 := Fin.ext (by rw [hk]; rfl)
        simp (disch := decide) only [tau_wv]
        have c0 := wv_coc f 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
        have c1 := wv_coc f 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
        have c2 := wv_coc f 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
        have c3 := wv_coc f 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        linear_combination (norm := skip) c0 + c1 + c2 + c3
        ring_nf
        reduce_mod_char
      · obtain rfl : a = 0 := Fin.ext (by rw [show a.val = 0 by omega]; rfl)
        obtain rfl : b = 1 := Fin.ext (by rw [show b.val = 1 by omega]; rfl)
        obtain rfl : d = 3 := Fin.ext (by rw [show d.val = 3 by omega]; rfl)
        obtain rfl : e = 4 := Fin.ext (by rw [show e.val = 4 by omega]; rfl)
        obtain rfl : k = 2 := Fin.ext (by rw [hk]; rfl)
        simp (disch := decide) only [tau_wv]
        have c0 := wv_coc f 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
        have c1 := wv_coc f 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
        have c2 := wv_coc f 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
        have c3 := wv_coc f 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        linear_combination (norm := skip) c0 + c1 + c2 + c3
        ring_nf
        reduce_mod_char
      · obtain rfl : a = 0 := Fin.ext (by rw [show a.val = 0 by omega]; rfl)
        obtain rfl : b = 1 := Fin.ext (by rw [show b.val = 1 by omega]; rfl)
        obtain rfl : d = 2 := Fin.ext (by rw [show d.val = 2 by omega]; rfl)
        obtain rfl : e = 4 := Fin.ext (by rw [show e.val = 4 by omega]; rfl)
        obtain rfl : k = 3 := Fin.ext (by rw [hk]; rfl)
        simp (disch := decide) only [tau_wv]
        have c0 := wv_coc f 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
        have c1 := wv_coc f 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
        have c2 := wv_coc f 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
        have c3 := wv_coc f 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        linear_combination (norm := skip) c0 + c1 + c2 + c3
        ring_nf
        reduce_mod_char

noncomputable def tauTop {n : Nat} {k : Fin (n+1)} (hk0 : 0 < k.val) (hkn : k.val < n)
    (f : SSetHom (horn n k).toSSet KZ2) : KZ2.obj n :=
  ⟨tau f, tau_norm f, tau_coc hk0 hkn f⟩

theorem monoMap0_eq {m : Nat} (α β : MonoMap m 0) : α = β :=
  monoMap_ext α β (fun i => Fin.ext (by have := (α.toFun i).isLt; have := (β.toFun i).isLt; omega))

theorem KZ2_quasicat : IsQuasicat KZ2 := by
  intro n k hk0 hkn f g _
  refine ⟨{ toFun := fun {m} α => KZ2.map α (tauTop hk0 hkn f), naturality := fun _ _ => rfl }, ?_, ?_⟩
  · apply SSetHom.ext'
    intro m x
    obtain ⟨α, hα⟩ := x
    apply Subtype.ext
    funext a b d
    show tau f (α.toFun a) (α.toFun b) (α.toFun d) = (f.toFun ⟨α, hα⟩).1 a b d
    erw [fval f α hα a b d]
    by_cases hs : α.toFun a < α.toFun b ∧ α.toFun b < α.toFun d
    · obtain ⟨j, hjk, hj⟩ := hα
      exact tau_wv f _ _ _ hs.1 hs.2 ⟨j, hjk, Ne.symm (hj a), Ne.symm (hj b), Ne.symm (hj d)⟩
    · rw [tau_norm f _ _ _ hs, wv_nonstrict f _ _ _ hs]
  · apply SSetHom.ext'
    intro m x
    exact monoMap0_eq _ _

theorem ns_ext {C : SmallCat} (hC : ∀ x y : C.Obj, Subsingleton (C.Hom x y)) {m : Nat}
    (σ τ : NerveSimplex C m) (h : ∀ i, σ.obj i = τ.obj i) : σ = τ := by
  obtain ⟨o1, h1, _, _⟩ := σ
  obtain ⟨o2, h2, _, _⟩ := τ
  have : o1 = o2 := funext h
  subst this
  have : @h1 = @h2 := by
    funext i j hij
    exact Subsingleton.elim _ _
  subst this
  rfl

theorem posetCat_sub (n : Nat) : ∀ x y : (posetCat n).Obj, Subsingleton ((posetCat n).Hom x y) :=
  fun _ _ => ⟨fun a b => by cases a; cases b; rfl⟩

theorem isoCat_sub : ∀ x y : walkingIsoCat.Obj, Subsingleton (walkingIsoCat.Hom x y) :=
  fun _ _ => ⟨fun a b => by cases a; cases b; rfl⟩

def vec3 {α : Type} (x y z : α) : Fin 3 → α := fun i => if i.val = 0 then x else if i.val = 1 then y else z
def vec4 {α : Type} (x y z w : α) : Fin 4 → α :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else if i.val = 2 then z else w

theorem vec3_mono (x y z : Fin 4) (h1 : x ≤ y) (h2 : y ≤ z) :
    ∀ i j : Fin 3, i ≤ j → vec3 x y z i ≤ vec3 x y z j := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have : i.val ≤ j.val := hij
  rw [Fin.le_def] at h1 h2
  simp only [vec3]
  split_ifs <;> (try rw [Fin.le_def]) <;> omega

theorem vec4_mono (x y z w : Fin 4) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) :
    ∀ i j : Fin 4, i ≤ j → vec4 x y z w i ≤ vec4 x y z w j := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have : i.val ≤ j.val := hij
  rw [Fin.le_def] at h1 h2 h3
  simp only [vec4]
  split_ifs <;> (try rw [Fin.le_def]) <;> omega

def nsMk {m : Nat} (v : Fin (m+1) → Fin 4) (hv : ∀ i j, i ≤ j → v i ≤ v j) :
    (nerve (posetCat 3)).obj m where
  obj := v
  hom := fun h => ⟨hv _ _ h⟩
  hom_id := fun _ => rfl
  hom_comp := fun _ _ => rfl

def wMk {m : Nat} (w : Fin (m+1) → Bool) : walkingIso.obj m where
  obj := w
  hom := fun _ => PUnit.unit
  hom_id := fun _ => rfl
  hom_comp := fun _ _ => rfl

abbrev BJ : SSet := prodSSet (nerveBoundary 3).toSSet walkingIso

def pB {m : Nat} (v : Fin (m+1) → Fin 4) (hv : ∀ i j, i ≤ j → v i ≤ v j)
    (hm : ∃ j : Fin 4, ∀ i, v i ≠ j) (w : Fin (m+1) → Bool) : BJ.obj m :=
  (⟨nsMk v hv, hm⟩, wMk w)

theorem pB_ext {m : Nat} (y z : BJ.obj m) (h1 : ∀ i, y.1.1.obj i = z.1.1.obj i)
    (h2 : ∀ i, y.2.obj i = z.2.obj i) : y = z := by
  obtain ⟨⟨y1, _⟩, y2⟩ := y
  obtain ⟨⟨z1, _⟩, z2⟩ := z
  have e1 : y1 = z1 := ns_ext (posetCat_sub 3) _ _ h1
  have e2 : y2 = z2 := ns_ext isoCat_sub _ _ h2
  subst e1; subst e2; rfl

open Classical in
noncomputable def Phi (H : SSetHom BJ KZ2) (x y z : Fin 4) (p q r : Bool) : ZMod 2 :=
  if h : x ≤ y ∧ y ≤ z ∧ ∃ j : Fin 4, j ≠ x ∧ j ≠ y ∧ j ≠ z then
    (H.toFun (pB (vec3 x y z) (vec3_mono x y z h.1 h.2.1)
      (by obtain ⟨j, h1, h2, h3⟩ := h.2.2
          exact ⟨j, fun i => by simp only [vec3]; split_ifs <;> exact Ne.symm ‹_›⟩)
      (vec3 p q r))).1 0 1 2
  else 0

theorem phi_face (H : SSetHom BJ KZ2) {m : Nat} (v : Fin (m+1) → Fin 4)
    (hv : ∀ i j, i ≤ j → v i ≤ v j) (hm : ∃ j : Fin 4, ∀ i, v i ≠ j) (w : Fin (m+1) → Bool)
    (a b d : Fin (m+1)) (h1 : a ≤ b) (h2 : b ≤ d) :
    (H.toFun (pB v hv hm w)).1 a b d = Phi H (v a) (v b) (v d) (w a) (w b) (w d) := by
  have e1 : (H.toFun (pB v hv hm w)).1 a b d =
      (KZ2.map (triM a b d h1 h2) (H.toFun (pB v hv hm w))).1 0 1 2 := rfl
  rw [e1, ← H.naturality]
  obtain ⟨j, hj⟩ := hm
  unfold Phi
  rw [dif_pos ⟨hv _ _ h1, hv _ _ h2, j, Ne.symm (hj a), Ne.symm (hj b), Ne.symm (hj d)⟩]
  refine congrArg (fun y => (H.toFun y).1 0 1 2) (pB_ext _ _ ?_ ?_)
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem cocP (H : SSetHom BJ KZ2) (v0 v1 v2 v3 : Fin 4) (h1 : v0 ≤ v1) (h2 : v1 ≤ v2) (h3 : v2 ≤ v3)
    (hm : ∃ j : Fin 4, j ≠ v0 ∧ j ≠ v1 ∧ j ≠ v2 ∧ j ≠ v3) (b0 b1 b2 b3 : Bool) :
    Phi H v1 v2 v3 b1 b2 b3 + Phi H v0 v2 v3 b0 b2 b3 + Phi H v0 v1 v3 b0 b1 b3
      + Phi H v0 v1 v2 b0 b1 b2 = 0 := by
  have hm' : ∃ j : Fin 4, ∀ i, vec4 v0 v1 v2 v3 i ≠ j := by
    obtain ⟨j, a0, a1, a2, a3⟩ := hm
    exact ⟨j, fun i => by simp only [vec4]; split_ifs <;> exact Ne.symm ‹_›⟩
  have := (H.toFun (pB _ (vec4_mono v0 v1 v2 v3 h1 h2 h3) hm' (vec4 b0 b1 b2 b3))).2.2 0 1 2 3
    (by decide) (by decide) (by decide)
  rw [phi_face H _ _ _ _ 1 2 3 (by decide) (by decide), phi_face H _ _ _ _ 0 2 3 (by decide) (by decide),
    phi_face H _ _ _ _ 0 1 3 (by decide) (by decide), phi_face H _ _ _ _ 0 1 2 (by decide) (by decide)]
    at this
  exact this

def F123 : (nerveBoundary 3).toSSet.obj 2 := ⟨nsMk (vec3 1 2 3) (by decide), ⟨0, fun i => by
    change vec3 (1 : Fin 4) 2 3 i ≠ 0; fin_cases i <;> decide⟩⟩
def F023 : (nerveBoundary 3).toSSet.obj 2 := ⟨nsMk (vec3 0 2 3) (by decide), ⟨1, fun i => by
    change vec3 (0 : Fin 4) 2 3 i ≠ 1; fin_cases i <;> decide⟩⟩
def F013 : (nerveBoundary 3).toSSet.obj 2 := ⟨nsMk (vec3 0 1 3) (by decide), ⟨2, fun i => by
    change vec3 (0 : Fin 4) 1 3 i ≠ 2; fin_cases i <;> decide⟩⟩
def F012 : (nerveBoundary 3).toSSet.obj 2 := ⟨nsMk (vec3 0 1 2) (by decide), ⟨3, fun i => by
    change vec3 (0 : Fin 4) 1 2 i ≠ 3; fin_cases i <;> decide⟩⟩

def invK (h : SSetHom (nerveBoundary 3).toSSet KZ2) : ZMod 2 :=
  (h.toFun F123).1 0 1 2 + (h.toFun F023).1 0 1 2 + (h.toFun F013).1 0 1 2 + (h.toFun F012).1 0 1 2

theorem link (H : SSetHom BJ KZ2) (p q r : Fin 4) (h1 : p ≤ q) (h2 : q ≤ r)
    (hm : ∃ j : Fin 4, j ≠ p ∧ j ≠ q ∧ j ≠ r) (F : (nerveBoundary 3).toSSet.obj 2)
    (hF : ∀ i, F.1.obj i = vec3 p q r i) (b : Bool) :
    (H.toFun (F, constWalkingIso b 2)).1 0 1 2 = Phi H p q r b b b := by
  unfold Phi
  rw [dif_pos ⟨h1, h2, hm⟩]
  refine congrArg (fun y => (H.toFun y).1 0 1 2) (pB_ext _ _ ?_ ?_)
  · exact hF
  · intro i; fin_cases i <;> rfl

theorem inv_homot {g h : SSetHom (nerveBoundary 3).toSSet KZ2} (hh : JoyalHomotopic g h) :
    invK g = invK h := by
  obtain ⟨H, h0, h1⟩ := hh
  unfold invK
  rw [← h0 F123, ← h0 F023, ← h0 F013, ← h0 F012, ← h1 F123, ← h1 F023, ← h1 F013, ← h1 F012]
  rw [link H 1 2 3 (by decide) (by decide) (by decide) F123 (fun i => rfl),
    link H 0 2 3 (by decide) (by decide) (by decide) F023 (fun i => rfl),
    link H 0 1 3 (by decide) (by decide) (by decide) F013 (fun i => rfl),
    link H 0 1 2 (by decide) (by decide) (by decide) F012 (fun i => rfl),
    link H 1 2 3 (by decide) (by decide) (by decide) F123 (fun i => rfl),
    link H 0 2 3 (by decide) (by decide) (by decide) F023 (fun i => rfl),
    link H 0 1 3 (by decide) (by decide) (by decide) F013 (fun i => rfl),
    link H 0 1 2 (by decide) (by decide) (by decide) F012 (fun i => rfl)]
  have a0 := cocP H 1 1 2 3 (by decide) (by decide) (by decide) (by decide) false true true true
  have a1 := cocP H 1 2 2 3 (by decide) (by decide) (by decide) (by decide) false false true true
  have a2 := cocP H 1 2 3 3 (by decide) (by decide) (by decide) (by decide) false false false true
  have b0 := cocP H 0 0 2 3 (by decide) (by decide) (by decide) (by decide) false true true true
  have b1 := cocP H 0 2 2 3 (by decide) (by decide) (by decide) (by decide) false false true true
  have b2 := cocP H 0 2 3 3 (by decide) (by decide) (by decide) (by decide) false false false true
  have c0 := cocP H 0 0 1 3 (by decide) (by decide) (by decide) (by decide) false true true true
  have c1 := cocP H 0 1 1 3 (by decide) (by decide) (by decide) (by decide) false false true true
  have c2 := cocP H 0 1 3 3 (by decide) (by decide) (by decide) (by decide) false false false true
  have d0 := cocP H 0 0 1 2 (by decide) (by decide) (by decide) (by decide) false true true true
  have d1 := cocP H 0 1 1 2 (by decide) (by decide) (by decide) (by decide) false false true true
  have d2 := cocP H 0 1 2 2 (by decide) (by decide) (by decide) (by decide) false false false true
  linear_combination (norm := skip) a0 + a1 + a2 + b0 + b1 + b2 + c0 + c1 + c2 + d0 + d1 + d2
  ring_nf
  reduce_mod_char

theorem inv_rel {g h : SSetHom (nerveBoundary 3).toSSet KZ2} (hh : JoyalEquivRel g h) :
    invK g = invK h := by
  induction hh with
  | refl => rfl
  | step _ hs ih => exact ih.trans (inv_homot hs)

abbrev ind (x y z : Fin 4) : ZMod 2 := if x = 0 ∧ y = 1 ∧ z = 2 then 1 else 0

theorem ind_comb : ∀ va vb vd ve : Fin 4, va ≤ vb → vb ≤ vd → vd ≤ ve →
    ¬ (va = 0 ∧ vb = 1 ∧ vd = 2 ∧ ve = 3) →
    ind vb vd ve + ind va vd ve + ind va vb ve + ind va vb vd = 0 := by decide

def sv {m : Nat} (σ : (nerveBoundary 3).toSSet.obj m) (i : Fin (m+1)) : Fin 4 := σ.1.obj i

theorem bd_mono {m : Nat} (σ : (nerveBoundary 3).toSSet.obj m) {i j : Fin (m+1)} (h : i ≤ j) :
    sv σ i ≤ sv σ j := (σ.1.hom h).down

theorem bd_lt {m : Nat} (σ : (nerveBoundary 3).toSSet.obj m) {i j : Fin (m+1)}
    (h : sv σ i < sv σ j) : i < j := by
  by_contra hc
  push Not at hc
  exact absurd (bd_mono σ hc) (not_le.mpr h)

def g0 : SSetHom (nerveBoundary 3).toSSet KZ2 where
  toFun := fun {m} σ => ⟨fun a b d => ind (sv σ a) (sv σ b) (sv σ d), by
      intro a b d hn
      show ind (sv σ a) (sv σ b) (sv σ d) = 0
      unfold ind
      rw [if_neg]
      rintro ⟨h0, h1, h2⟩
      apply hn
      refine ⟨bd_lt σ ?_, bd_lt σ ?_⟩
      · rw [h0, h1]; decide
      · rw [h1, h2]; decide, by
      intro a b d e h1 h2 h3
      apply ind_comb _ _ _ _ (bd_mono σ h1.le) (bd_mono σ h2.le) (bd_mono σ h3.le)
      rintro ⟨e0, e1, e2, e3⟩
      obtain ⟨j, hj⟩ := σ.2
      have hj' : ∀ i, sv σ i ≠ j := hj
      fin_cases j
      · exact hj' a e0
      · exact hj' b e1
      · exact hj' d e2
      · exact hj' e e3⟩
  naturality := fun _ _ => rfl

theorem invK_g0 : invK g0 = 1 := by
  show ind 1 2 3 + ind 0 2 3 + ind 0 1 3 + ind 0 1 2 = 1
  decide

def topS : (nerve (posetCat 3)).obj 3 := nsMk id (fun _ _ h => h)

theorem invK_ext (f : SSetHom (nerve (posetCat 3)) KZ2) :
    invK (f.comp (nerveBoundary 3).incl) = 0 := by
  have key : ∀ (p q r : Fin 4) (h1 : p ≤ q) (h2 : q ≤ r) (F : (nerveBoundary 3).toSSet.obj 2),
      (∀ i, F.1.obj i = vec3 p q r i) →
      ((f.comp (nerveBoundary 3).incl).toFun F).1 0 1 2 = (f.toFun topS).1 p q r := by
    intro p q r h1 h2 F hF
    show (f.toFun F.1).1 0 1 2 = _
    have e : F.1 = (nerve (posetCat 3)).map (triM p q r h1 h2) topS :=
      ns_ext (posetCat_sub 3) _ _ (fun i => by rw [hF]; fin_cases i <;> rfl)
    rw [e, f.naturality]
    rfl
  unfold invK
  rw [key 1 2 3 (by decide) (by decide) F123 (fun i => rfl),
    key 0 2 3 (by decide) (by decide) F023 (fun i => rfl),
    key 0 1 3 (by decide) (by decide) F013 (fun i => rfl),
    key 0 1 2 (by decide) (by decide) F012 (fun i => rfl)]
  exact (f.toFun topS).2.2 0 1 2 3 (by decide) (by decide) (by decide)

theorem not_joyal_bd : ¬ IsJoyalEquiv (nerveBoundary 3).incl := by
  intro hJ
  obtain ⟨f, hf⟩ := (hJ KZ2 KZ2_quasicat).1 g0
  have := inv_rel hf
  rw [invK_ext, invK_g0] at this
  exact absurd this (by decide)

def ov {n m : Nat} (σ : (nerve (posetCat n)).obj m) (i : Fin (m+1)) : ℕ := Fin.val (σ.obj i)

theorem ov_lt {n m : Nat} (σ : (nerve (posetCat n)).obj m) (i : Fin (m+1)) : ov σ i < n + 1 :=
  Fin.isLt (σ.obj i)

theorem ov_mono {n m : Nat} (σ : (nerve (posetCat n)).obj m) {i j : Fin (m+1)} (h : i ≤ j) :
    ov σ i ≤ ov σ j := (σ.hom h).down

def img {n m : Nat} (σ : (nerve (posetCat n)).obj m) : Finset ℕ :=
  Finset.univ.image (ov σ)

theorem mem_img {n m : Nat} (σ : (nerve (posetCat n)).obj m) (x : ℕ) :
    x ∈ img σ ↔ ∃ i, ov σ i = x := by
  simp [img]

theorem img_map {n m k : Nat} (α : MonoMap k m) (σ : (nerve (posetCat n)).obj m) :
    img ((nerve (posetCat n)).map α σ) ⊆ img σ := by
  intro x hx
  rw [mem_img] at hx ⊢
  obtain ⟨i, hi⟩ := hx
  exact ⟨α.toFun i, hi⟩

def subOf (n : Nat) (P : Finset ℕ → Prop) (hP : ∀ V V', V ⊆ V' → P V' → P V) :
    SubSSet (nerve (posetCat n)) where
  mem := fun σ => P (img σ)
  closed := fun {_ _} α {σ} h => hP _ _ (img_map α σ) h

theorem step_sub {n : Nat} (P P' : Finset ℕ → Prop) (hP : ∀ V V', V ⊆ V' → P V' → P V)
    (hP' : ∀ V V', V ⊆ V' → P' V' → P' V) (U : Finset ℕ) (a : ℕ)
    (hU : U ⊆ Finset.range (n+1)) (ha : a ∈ U) (ha1 : a + 1 ∈ U) (hmin : ∀ x ∈ U, a ≤ x)
    (hc : 3 ≤ U.card)
    (h1 : ∀ V, V ⊆ U → V ≠ U → V ≠ U.erase (a+1) → P V) (h2 : ¬ P (U.erase (a+1)))
    (hPP : ∀ V, P' V ↔ P V ∨ V ⊆ U) :
    IsSingleInnerHornStep (subOf n P hP) (subOf n P' hP') := by
  obtain ⟨d, hd⟩ : ∃ d, U.card = d + 1 := ⟨U.card - 1, by omega⟩
  have hd2 : 2 ≤ d := by omega
  set e := U.orderEmbOfFin hd with he
  have emem : ∀ i, e i ∈ U := fun i => U.orderEmbOfFin_mem hd i
  have elt : ∀ i, e i < n + 1 := fun i => by
    have := hU (emem i); simpa using this
  have erange : ∀ x ∈ U, ∃ i, e i = x := by
    intro x hx
    have : x ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hx
    exact this
  have e0 : e ⟨0, by omega⟩ = a := by
    rw [he, Finset.orderEmbOfFin_zero hd (by omega)]
    apply le_antisymm
    · exact Finset.min'_le _ _ ha
    · exact hmin _ (Finset.min'_mem _ _)
  have e1 : e ⟨1, by omega⟩ = a + 1 := by
    obtain ⟨j, hj⟩ := erange (a+1) ha1
    have hj0 : j ≠ ⟨0, by omega⟩ := by
      intro h; rw [h, e0] at hj; omega
    have hj1 : (⟨1, by omega⟩ : Fin (d+1)) ≤ j := by
      rw [Fin.le_def]; have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); simp; omega
    have l1 := e.monotone hj1
    have l2 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (by rw [Fin.lt_def]; simp)
    rw [e0] at l2; rw [hj] at l1; omega
  let σ : (nerve (posetCat n)).obj d :=
    { obj := fun i => (⟨e i, elt i⟩ : Fin (n+1))
      hom := fun {i j} h => ⟨Fin.mk_le_mk.mpr (e.monotone h)⟩
      hom_id := fun _ => rfl
      hom_comp := fun _ _ => rfl }
  have ovσ : ∀ {m : Nat} (α : MonoMap m d) (i : Fin (m+1)),
      ov ((nerve (posetCat n)).map α σ) i = e (α.toFun i) := fun _ _ => rfl
  refine ⟨d, ⟨1, by omega⟩, by simp, by simp; omega, σ, ?_, ?_, ?_⟩
  · intro m α
    show P (img _) ↔ _
    constructor
    · intro hp
      by_contra hh
      apply h2
      apply hP _ _ _ hp
      intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨j, hj⟩ := erange x hx.2
      have hjk : j ≠ ⟨1, by omega⟩ := by
        intro h; rw [h, e1] at hj; exact hx.1 hj.symm
      have : ∃ i, α.toFun i = j := by
        by_contra hc
        push Not at hc
        exact hh ⟨j, hjk, hc⟩
      obtain ⟨i, hi⟩ := this
      rw [mem_img]
      exact ⟨i, by rw [ovσ, hi, hj]⟩
    · rintro ⟨j, hjk, hj⟩
      have notin : e j ∉ img ((nerve (posetCat n)).map α σ) := by
        rw [mem_img]
        rintro ⟨i, hi⟩
        rw [ovσ] at hi
        exact hj i (e.injective hi)
      apply h1
      · intro x hx
        rw [mem_img] at hx
        obtain ⟨i, rfl⟩ := hx
        rw [ovσ]; exact emem _
      · intro h; rw [h] at notin; exact notin (emem j)
      · intro h
        rw [h] at notin
        apply notin
        rw [Finset.mem_erase]
        refine ⟨?_, emem j⟩
        intro h'
        rw [← e1] at h'
        exact hjk (e.injective h')
  · intro m α β _ _ h
    apply monoMap_ext
    intro i
    have := congrArg (fun s => ov s i) h
    simp only [ovσ] at this
    exact e.injective this
  · intro m x
    show P' (img x) ↔ P (img x) ∨ _
    rw [hPP]
    apply or_congr Iff.rfl
    constructor
    · intro hx
      have hm : ∀ i, ov x i ∈ U := fun i => hx ((mem_img _ _).2 ⟨i, rfl⟩)
      refine ⟨⟨fun i => (U.orderIsoOfFin hd).symm ⟨ov x i, hm i⟩, ?_⟩, ?_⟩
      · intro i j hij
        apply (U.orderIsoOfFin hd).symm.monotone
        exact ov_mono x hij
      · apply ns_ext (posetCat_sub n)
        intro i
        apply Fin.ext
        show ov x i = e ((U.orderIsoOfFin hd).symm ⟨ov x i, hm i⟩)
        rw [he, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    · rintro ⟨α, rfl⟩
      intro y hy
      rw [mem_img] at hy
      obtain ⟨i, rfl⟩ := hy
      rw [ovσ]; exact emem _

def spineP (V : Finset ℕ) : Prop := ∃ c, ∀ x ∈ V, x = c ∨ x = c + 1

def validU (n : Nat) (U : Finset ℕ) : Prop :=
  U ⊆ Finset.range (n+1) ∧ 3 ≤ U.card ∧ ∃ a, a ∈ U ∧ a + 1 ∈ U ∧ ∀ x ∈ U, a ≤ x

noncomputable def lo (U : Finset ℕ) : ℕ := if h : U.Nonempty then U.min' h else 0

theorem lo_eq {U : Finset ℕ} {a : ℕ} (ha : a ∈ U) (hm : ∀ x ∈ U, a ≤ x) : lo U = a := by
  unfold lo
  rw [dif_pos ⟨a, ha⟩]
  exact le_antisymm (Finset.min'_le _ _ ha) (hm _ (Finset.min'_mem _ _))

noncomputable def key (n : Nat) (U : Finset ℕ) : ℕ := U.card * (n+2) + (n + 1 - lo U)

theorem card3 {V : Finset ℕ} {b x : ℕ} (hb : b ∈ V) (hb1 : b + 1 ∈ V) (hx : x ∈ V) (hbx : b + 1 < x) :
    3 ≤ V.card := by
  have hs : ({b, b+1, x} : Finset ℕ) ⊆ V := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] at this
  exact this

theorem card2 {V : Finset ℕ} {b x : ℕ} (hb : b ∈ V) (hx : x ∈ V) (hbx : b < x) :
    2 ≤ V.card := by
  have hs : ({b, x} : Finset ℕ) ⊆ V := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have := Finset.card_le_card hs
  rw [Finset.card_pair (by omega)] at this
  exact this

theorem trich (n : Nat) (V : Finset ℕ) (hV : V ⊆ Finset.range (n+1)) :
    spineP V ∨ (validU n V) ∨
    (∃ b, b ∈ V ∧ b + 1 ∉ V ∧ (∀ x ∈ V, b ≤ x) ∧ validU n (insert (b+1) V)) := by
  rcases V.eq_empty_or_nonempty with h | hne
  · left; exact ⟨0, by simp [h]⟩
  set b := V.min' hne
  have hb : b ∈ V := Finset.min'_mem _ _
  have hbm : ∀ x ∈ V, b ≤ x := fun x hx => Finset.min'_le _ _ hx
  by_cases hs : ∀ x ∈ V, x ≤ b + 1
  · left; exact ⟨b, fun x hx => by have := hs x hx; have := hbm x hx; omega⟩
  push Not at hs
  obtain ⟨x, hx, hxb⟩ := hs
  have hxn : x < n + 1 := by have := hV hx; simpa using this
  by_cases hb1 : b + 1 ∈ V
  · right; left
    exact ⟨hV, card3 hb hb1 hx hxb, b, hb, hb1, hbm⟩
  · right; right
    refine ⟨b, hb, hb1, hbm, ?_, ?_, b, ?_, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · simp; omega
      · exact hV hy
    · exact card3 (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hx) hxb
    · exact Finset.mem_insert_of_mem hb
    · exact Finset.mem_insert_self _ _
    · intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · omega
      · exact hbm y hy

theorem key_lt_of_card {n : Nat} {U V : Finset ℕ} (h : V.card < U.card) : key n V < key n U := by
  unfold key
  have : V.card * (n+2) + (n+2) ≤ U.card * (n+2) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

theorem key_lt_of_lo {n : Nat} {U V : Finset ℕ} (h : V.card = U.card) (hl : lo U < lo V)
    (hn : lo V ≤ n) : key n V < key n U := by
  unfold key
  rw [h]
  omega

theorem claimA {n : Nat} (U : Finset ℕ) (a : ℕ) (hU : validU n U) (ha : a ∈ U) (ha1 : a + 1 ∈ U)
    (hmin : ∀ x ∈ U, a ≤ x) (V : Finset ℕ) (hVU : V ⊆ U) (hne : V ≠ U) (hnT : V ≠ U.erase (a+1)) :
    spineP V ∨ ∃ U'', validU n U'' ∧ key n U'' < key n U ∧ V ⊆ U'' := by
  have hlt : V.card < U.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hVU, hne⟩)
  rcases trich n V (hVU.trans hU.1) with h | h | ⟨b, hb, hb1, hbm, hval⟩
  · exact Or.inl h
  · exact Or.inr ⟨V, h, key_lt_of_card hlt, le_refl _⟩
  · right
    refine ⟨insert (b+1) V, hval, ?_, Finset.subset_insert _ _⟩
    have hci : (insert (b+1) V).card = V.card + 1 := Finset.card_insert_of_notMem hb1
    rcases Nat.lt_or_ge (V.card + 1) U.card with hc | hc
    · exact key_lt_of_card (by omega)
    · have hab : a ≤ b := hmin b (hVU hb)
      have hab' : a ≠ b := by
        intro hab'
        subst hab'
        apply hnT
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rw [Finset.mem_erase]
          exact ⟨fun h => hb1 (h ▸ hy), hVU hy⟩
        · rw [Finset.card_erase_of_mem ha1]; omega
      have hl1 : lo U = a := lo_eq ha hmin
      have hl2 : lo (insert (b+1) V) = b := lo_eq (Finset.mem_insert_of_mem hb) (by
        intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · omega
        · exact hbm y hy)
      have hbn : b < n + 1 := by have := hU.1 (hVU hb); simpa using this
      exact key_lt_of_lo (by omega) (by omega) (by omega)

theorem claimB {n : Nat} (U : Finset ℕ) (a : ℕ) (hU : validU n U) (ha : a ∈ U) (ha1 : a + 1 ∈ U)
    (hmin : ∀ x ∈ U, a ≤ x) (U' : Finset ℕ) (hU' : validU n U') (hT : U.erase (a+1) ⊆ U')
    (hne : U' ≠ U) : key n U < key n U' := by
  obtain ⟨_, _, a', ha', ha1', hmin'⟩ := hU'
  have hcT : (U.erase (a+1)).card = U.card - 1 := Finset.card_erase_of_mem ha1
  have hc1 := Finset.card_le_card hT
  have haT : a ∈ U.erase (a+1) := Finset.mem_erase.2 ⟨by omega, ha⟩
  have haa : a' ≤ a := hmin' a (hT haT)
  have han : a < n + 1 := by have := hU.1 ha; simpa using this
  rcases Nat.lt_or_ge U.card U'.card with hc | hc
  · exact key_lt_of_card hc
  · have hc3 := hU.2.1
    rcases Nat.lt_or_ge U'.card U.card with hc' | hc'
    · exfalso
      have he : U.erase (a+1) = U' := Finset.eq_of_subset_of_card_le hT (by omega)
      rw [← he] at ha' ha1'
      have := hmin a' (Finset.mem_of_mem_erase ha')
      have : a' = a := by omega
      subst this
      exact (Finset.mem_erase.1 ha1').1 rfl
    · have hcc : U'.card = U.card := by omega
      rcases Nat.lt_or_ge a' a with hlt | hge
      · exact key_lt_of_lo hcc.symm (by rw [lo_eq ha hmin, lo_eq ha' hmin']; exact hlt)
          (by rw [lo_eq ha hmin]; omega)
      · exfalso
        have : a' = a := by omega
        subst this
        apply hne
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          by_cases hy1 : y = a' + 1
          · rw [hy1]; exact ha1'
          · exact hT (Finset.mem_erase.2 ⟨hy1, hy⟩)
        · omega

theorem claimT {n : Nat} (U : Finset ℕ) (a : ℕ) (hU : validU n U) (ha : a ∈ U)
    (hmin : ∀ x ∈ U, a ≤ x) : ¬ spineP (U.erase (a+1)) := by
  rintro ⟨c, hc⟩
  have : ∃ x ∈ U, a + 1 < x := by
    by_contra h
    push Not at h
    have hs : U ⊆ {a, a+1} := by
      intro y hy
      have := h y hy; have := hmin y hy
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := Finset.card_le_card hs
    have := Finset.card_le_two (a := a) (b := a+1)
    have := hU.2.1
    omega
  obtain ⟨x, hx, hxa⟩ := this
  have h1 := hc a (Finset.mem_erase.2 ⟨by omega, ha⟩)
  have h2 := hc x (Finset.mem_erase.2 ⟨by omega, hx⟩)
  omega

def PW (W : Finset (Finset ℕ)) (V : Finset ℕ) : Prop := spineP V ∨ ∃ U ∈ W, V ⊆ U

theorem PW_dc (W : Finset (Finset ℕ)) : ∀ V V', V ⊆ V' → PW W V' → PW W V := by
  rintro V V' h (⟨c, hc⟩ | ⟨U, hU, hV⟩)
  · exact Or.inl ⟨c, fun x hx => hc x (h hx)⟩
  · exact Or.inr ⟨U, hU, h.trans hV⟩

def IsInit (n : Nat) (W : Finset (Finset ℕ)) : Prop :=
  (∀ U ∈ W, validU n U) ∧ ∀ U ∈ W, ∀ U', validU n U' → key n U' < key n U → U' ∈ W

theorem filt_init (n : Nat) : ∀ k : Nat, ∀ W : Finset (Finset ℕ), W.card = k → IsInit n W →
    InnerHornFiltration (subOf n (PW ∅) (PW_dc ∅)) (subOf n (PW W) (PW_dc W)) := by
  intro k
  induction k with
  | zero =>
    intro W hW _
    rw [Finset.card_eq_zero] at hW
    subst hW
    exact InnerHornFiltration.refl _
  | succ k ih =>
    intro W hW hI
    have hne : W.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨U, hUW, hmax⟩ := W.exists_max_image (key n) hne
    have hI' : IsInit n (W.erase U) := by
      refine ⟨fun U1 h => hI.1 U1 (Finset.mem_of_mem_erase h), ?_⟩
      intro U1 h1 U2 h2 hk
      have := hI.2 U1 (Finset.mem_of_mem_erase h1) U2 h2 hk
      refine Finset.mem_erase.2 ⟨?_, this⟩
      rintro rfl
      have := hmax U1 (Finset.mem_of_mem_erase h1)
      omega
    have hc' : (W.erase U).card = k := by
      rw [Finset.card_erase_of_mem hUW]; omega
    refine InnerHornFiltration.step (ih _ hc' hI') ?_
    have hvU := hI.1 U hUW
    obtain ⟨hUr, hU3, a, ha, ha1, hmin⟩ := hvU
    apply step_sub (PW (W.erase U)) (PW W) _ _ U a hUr ha ha1 hmin hU3
    · intro V hVU hne hnT
      rcases claimA U a (hI.1 U hUW) ha ha1 hmin V hVU hne hnT with h | ⟨U'', hv, hk, hs⟩
      · exact Or.inl h
      · refine Or.inr ⟨U'', Finset.mem_erase.2 ⟨?_, hI.2 U hUW U'' hv hk⟩, hs⟩
        rintro rfl; omega
    · rintro (h | ⟨U', hU', hs⟩)
      · exact claimT U a (hI.1 U hUW) ha hmin h
      · have h1 := claimB U a (hI.1 U hUW) ha ha1 hmin U' (hI.1 U' (Finset.mem_of_mem_erase hU'))
          hs (Finset.ne_of_mem_erase hU')
        have h2 := hmax U' (Finset.mem_of_mem_erase hU')
        omega
    · intro V
      unfold PW
      constructor
      · rintro (h | ⟨U', hU', hs⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hh : U' = U
          · subst hh; exact Or.inr hs
          · exact Or.inl (Or.inr ⟨U', Finset.mem_erase.2 ⟨hh, hU'⟩, hs⟩)
      · rintro ((h | ⟨U', hU', hs⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨U', Finset.mem_of_mem_erase hU', hs⟩
        · exact Or.inr ⟨U, hUW, h⟩

open Classical in
noncomputable def Wall (n : Nat) : Finset (Finset ℕ) :=
  (Finset.range (n+1)).powerset.filter (validU n)

open Classical in
theorem Wall_init (n : Nat) : IsInit n (Wall n) := by
  refine ⟨fun U h => (Finset.mem_filter.1 h).2, ?_⟩
  intro U _ U' hv _
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hv.1, hv⟩

theorem subSSet_ext {Y : SSet} (S T : SubSSet Y) (h : ∀ {m : Nat} (x : Y.obj m), S.mem x ↔ T.mem x) :
    S = T := by
  obtain ⟨m1, c1⟩ := S
  obtain ⟨m2, c2⟩ := T
  have : @m1 = @m2 := by
    funext m x
    exact propext (h x)
  subst this
  rfl

theorem spine_eq (n : Nat) : segalSpine n = subOf n (PW ∅) (PW_dc ∅) := by
  apply subSSet_ext
  intro m σ
  show ov σ ⟨m, by omega⟩ ≤ ov σ ⟨0, by omega⟩ + 1 ↔ PW ∅ (img σ)
  unfold PW
  simp only [Finset.notMem_empty, false_and, exists_false, or_false]
  constructor
  · intro h
    refine ⟨ov σ ⟨0, by omega⟩, fun x hx => ?_⟩
    rw [mem_img] at hx
    obtain ⟨i, rfl⟩ := hx
    have h1 := ov_mono σ (show (⟨0, by omega⟩ : Fin (m+1)) ≤ i from Fin.mk_le_mk.2 (Nat.zero_le _) |>.trans (le_refl _))
    have h2 := ov_mono σ (show i ≤ (⟨m, by omega⟩ : Fin (m+1)) from Fin.mk_le_mk.2 (by omega) |>.trans (le_refl _))
    omega
  · rintro ⟨c, hc⟩
    have h1 := hc _ ((mem_img σ _).2 ⟨⟨0, by omega⟩, rfl⟩)
    have h2 := hc _ ((mem_img σ _).2 ⟨⟨m, by omega⟩, rfl⟩)
    omega

open Classical in
theorem top_eq (n : Nat) : subOf n (PW (Wall n)) (PW_dc _) = SubSSet.top (nerve (posetCat n)) := by
  apply subSSet_ext
  intro m σ
  show PW (Wall n) (img σ) ↔ True
  simp only [iff_true]
  have hV : img σ ⊆ Finset.range (n+1) := by
    intro x hx
    rw [mem_img] at hx
    obtain ⟨i, rfl⟩ := hx
    simpa using ov_lt σ i
  rcases trich n (img σ) hV with h | h | ⟨b, _, _, _, hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨img σ, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hV, h⟩, le_refl _⟩
  · exact Or.inr ⟨insert (b+1) (img σ), Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hv.1, hv⟩,
      Finset.subset_insert _ _⟩

theorem spine_filt (n : Nat) :
    InnerHornFiltration (segalSpine n) (SubSSet.top (nerve (posetCat n))) := by
  rw [spine_eq, ← top_eq]
  exact filt_init n _ (Wall n) rfl (Wall_init n)


/-! ## Parallel inner-horn attachment and omega-unions -/

open Classical in
theorem relLift_par {Y : SSet} (M T : SubSSet Y) {ι : Type} (N : ι → Nat)
    (k : ∀ i, Fin (N i + 1)) (hk0 : ∀ i, 0 < (k i).val) (hkn : ∀ i, (k i).val < N i)
    (σ : ∀ i, Y.obj (N i))
    (h1 : ∀ i {m : Nat} (α : MonoMap m (N i)), M.mem (Y.map α (σ i)) ↔ (horn (N i) (k i)).mem α)
    (h2 : ∀ i j {m : Nat} (α : MonoMap m (N i)) (β : MonoMap m (N j)),
      ¬ (horn (N i) (k i)).mem α → ¬ (horn (N j) (k j)).mem β →
      Y.map α (σ i) = Y.map β (σ j) → ∃ e : i = j, (e ▸ α) = β)
    (h3 : ∀ {m : Nat} (x : Y.obj m), T.mem x ↔ M.mem x ∨ ∃ i, ∃ α : MonoMap m (N i), x = Y.map α (σ i)) :
    RelLift M T := by
  refine ⟨fun x hx => (h3 x).2 (Or.inl hx), ?_⟩
  intro E B p hp f g hfg
  have hex : ∀ i, ∃ h0 : SSetHom (stdSimplex (N i)) E,
      (∀ {m : Nat} (α : MonoMap m (N i)) (hα : (horn (N i) (k i)).mem α),
        h0.toFun α = f.toFun ⟨Y.map α (σ i), (h1 i α).2 hα⟩) ∧
      (∀ {m : Nat} (α : MonoMap m (N i)), p.toFun (h0.toFun α) = g.toFun (Y.map α (σ i))) := by
    intro i
    let fh : SSetHom (horn (N i) (k i)).toSSet E :=
      { toFun := fun {m} α => f.toFun ⟨Y.map α.1 (σ i), (h1 i α.1).2 α.2⟩
        naturality := by
          intro a b β α
          have := f.naturality β ⟨Y.map α.1 (σ i), (h1 i α.1).2 α.2⟩
          rw [← this]
          congr 1
          exact Subtype.ext (Y.map_comp β α.1 (σ i)) }
    let gh : SSetHom (stdSimplex (N i)) B :=
      { toFun := fun {m} α => g.toFun (Y.map α (σ i))
        naturality := by
          intro a b β α
          rw [← g.naturality]
          exact congrArg g.toFun (Y.map_comp (n := N i) β α (σ i)) }
    have hcomm : p.comp fh = gh.comp (horn (N i) (k i)).incl := by
      apply SSetHom.ext'
      intro m α
      have := congrArg (fun F => SSetHom.toFun F (n := m)) hfg
      exact congrFun this ⟨Y.map α.1 (σ i), (h1 i α.1).2 α.2⟩
    obtain ⟨h0, h0a, h0b⟩ := hp (N i) (k i) (hk0 i) (hkn i) fh gh hcomm
    refine ⟨h0, fun {m} α hα => ?_, fun {m} α => ?_⟩
    · have := congrArg (fun F => SSetHom.toFun F (n := m)) h0a
      exact congrFun this ⟨α, hα⟩
    · have := congrArg (fun F => SSetHom.toFun F (n := m)) h0b
      exact congrFun this α
  choose h0 h0a h0b using hex
  have hσ : ∀ {m : Nat} (x : Y.obj m), T.mem x → ¬ M.mem x →
      ∃ q : (Σ i, MonoMap m (N i)), x = Y.map q.2 (σ q.1) := by
    intro m x hT hM
    obtain ⟨i, α, hα⟩ := ((h3 x).1 hT).resolve_left hM
    exact ⟨⟨i, α⟩, hα⟩
  let H : ∀ {m : Nat}, T.toSSet.obj m → E.obj m := fun {m} x =>
    if hM : M.mem x.1 then f.toFun ⟨x.1, hM⟩ else
      (h0 (Classical.choose (hσ x.1 x.2 hM)).1).toFun (Classical.choose (hσ x.1 x.2 hM)).2
  have hH1 : ∀ {m : Nat} (x : T.toSSet.obj m) (hM : M.mem x.1), H x = f.toFun ⟨x.1, hM⟩ :=
    fun x hM => dif_pos hM
  have key : ∀ {m : Nat} (i : ι) (α : MonoMap m (N i)) (q : Σ i, MonoMap m (N i)),
      ¬ (horn (N i) (k i)).mem α → ¬ (horn (N q.1) (k q.1)).mem q.2 →
      Y.map q.2 (σ q.1) = Y.map α (σ i) → (h0 q.1).toFun q.2 = (h0 i).toFun α := by
    intro m i α q hα hq he
    rcases q with ⟨j, β⟩
    obtain ⟨e, he2⟩ := h2 j i β α hq hα he
    subst e
    subst he2
    rfl
  have hH2 : ∀ {m : Nat} (x : T.toSSet.obj m) (i : ι) (α : MonoMap m (N i)), x.1 = Y.map α (σ i) →
      ¬ (horn (N i) (k i)).mem α → H x = (h0 i).toFun α := by
    intro m x i α hx hα
    have hM : ¬ M.mem x.1 := by
      rw [hx, h1]; exact hα
    have hc := Classical.choose_spec (hσ x.1 x.2 hM)
    have hc' : ¬ (horn _ (k (Classical.choose (hσ x.1 x.2 hM)).1)).mem
        (Classical.choose (hσ x.1 x.2 hM)).2 := by
      intro hh
      apply hM
      have := (h1 _ (Classical.choose (hσ x.1 x.2 hM)).2).2 hh
      rw [hc]; exact this
    show (if hM : M.mem x.1 then f.toFun ⟨x.1, hM⟩ else
      (h0 (Classical.choose (hσ x.1 x.2 hM)).1).toFun (Classical.choose (hσ x.1 x.2 hM)).2) = _
    rw [dif_neg hM]
    exact key i α _ hα hc' (hc.symm.trans hx)
  have hH3 : ∀ {m : Nat} (i : ι) (α : MonoMap m (N i)) (hT : T.mem (Y.map α (σ i))),
      H ⟨Y.map α (σ i), hT⟩ = (h0 i).toFun α := by
    intro m i α hT
    by_cases hα : (horn (N i) (k i)).mem α
    · refine (hH1 ⟨Y.map α (σ i), hT⟩ ((h1 i α).2 hα)).trans ?_
      exact (h0a i α hα).symm
    · exact hH2 _ i α rfl hα
  refine ⟨{ toFun := H, naturality := ?_ }, ?_, ?_⟩
  · intro a b β x
    by_cases hM : M.mem x.1
    · refine (hH1 (T.toSSet.map β x) (M.closed β hM)).trans ?_
      rw [hH1 x hM]
      exact f.naturality β ⟨x.1, hM⟩
    · obtain ⟨⟨i, α⟩, hα⟩ := hσ x.1 x.2 hM
      have hαh : ¬ (horn (N i) (k i)).mem α := by
        intro hh; apply hM; have := (h1 i α).2 hh; rw [hα]; exact this
      rw [hH2 x i α hα hαh]
      have e : (T.toSSet.map β x) = ⟨Y.map (α.comp β) (σ i), by
          rw [Y.map_comp, ← hα]; exact T.closed β x.2⟩ := by
        apply Subtype.ext
        show Y.map β x.1 = Y.map (α.comp β) (σ i)
        rw [Y.map_comp, ← hα]
      rw [e, hH3]
      exact (h0 i).naturality β α
  · intro m x hS hT
    exact hH1 ⟨x, hT⟩ hS
  · apply SSetHom.ext'
    intro m x
    show p.toFun (H x) = g.toFun x.1
    by_cases hM : M.mem x.1
    · rw [hH1 x hM]
      have := congrArg (fun F => SSetHom.toFun F (n := m)) hfg
      exact congrFun this ⟨x.1, hM⟩
    · obtain ⟨⟨i, α⟩, hα⟩ := hσ x.1 x.2 hM
      have hαh : ¬ (horn (N i) (k i)).mem α := by
        intro hh; apply hM; have := (h1 i α).2 hh; rw [hα]; exact this
      rw [hH2 x i α hα hαh, hα]
      exact h0b i α

/-- stages of an omega-chain of lifts -/
def LiftStage {Y E B : SSet} (S : Nat → SubSSet Y) (p : SSetHom E B) (g : SSetHom Y B) (r : Nat) :
    Type :=
  { h : SSetHom (S r).toSSet E // p.comp h = g.comp (S r).incl }

open Classical in
noncomputable def liftSeq {Y E B : SSet} (S : Nat → SubSSet Y) (hS : ∀ r, RelLift (S r) (S (r+1)))
    (p : SSetHom E B) (hp : IsInnerFibration p) (g : SSetHom Y B) (f0 : LiftStage S p g 0) :
    ∀ r, LiftStage S p g r
  | 0 => f0
  | r + 1 =>
    let prev := liftSeq S hS p hp g f0 r
    ⟨Classical.choose ((hS r).2 E B p hp prev.1 g prev.2),
      (Classical.choose_spec ((hS r).2 E B p hp prev.1 g prev.2)).2⟩

theorem liftSeq_succ {Y E B : SSet} (S : Nat → SubSSet Y) (hS : ∀ r, RelLift (S r) (S (r+1)))
    (p : SSetHom E B) (hp : IsInnerFibration p) (g : SSetHom Y B) (f0 : LiftStage S p g 0)
    (r : Nat) {m : Nat} (x : Y.obj m) (h1 : (S r).mem x) (h2 : (S (r+1)).mem x) :
    (liftSeq S hS p hp g f0 (r+1)).1.toFun ⟨x, h2⟩ = (liftSeq S hS p hp g f0 r).1.toFun ⟨x, h1⟩ := by
  show (Classical.choose ((hS r).2 E B p hp (liftSeq S hS p hp g f0 r).1 g
      (liftSeq S hS p hp g f0 r).2)).toFun ⟨x, h2⟩ = _
  exact (Classical.choose_spec ((hS r).2 E B p hp (liftSeq S hS p hp g f0 r).1 g
      (liftSeq S hS p hp g f0 r).2)).1 x h1 h2

theorem liftSeq_le {Y E B : SSet} (S : Nat → SubSSet Y) (hS : ∀ r, RelLift (S r) (S (r+1)))
    (p : SSetHom E B) (hp : IsInnerFibration p) (g : SSetHom Y B) (f0 : LiftStage S p g 0)
    {m : Nat} (x : Y.obj m) (r : Nat) (h1 : (S r).mem x) :
    ∀ d (h2 : (S (r + d)).mem x),
      (liftSeq S hS p hp g f0 (r+d)).1.toFun ⟨x, h2⟩ = (liftSeq S hS p hp g f0 r).1.toFun ⟨x, h1⟩ := by
  intro d
  induction d with
  | zero => intro h2; rfl
  | succ d ih =>
    intro h2
    have h3 : (S (r + d)).mem x := by
      clear ih h2
      induction d with
      | zero => exact h1
      | succ d ih2 => exact (hS (r + d)).1 x ih2
    rw [← ih h3]
    exact liftSeq_succ S hS p hp g f0 (r + d) x h3 h2

open Classical in
theorem relLift_omega {Y : SSet} (S : Nat → SubSSet Y) (T : SubSSet Y)
    (hS : ∀ r, RelLift (S r) (S (r+1)))
    (hT : ∀ {m : Nat} (x : Y.obj m), T.mem x ↔ ∃ r, (S r).mem x) : RelLift (S 0) T := by
  refine ⟨fun x hx => (hT x).2 ⟨0, hx⟩, ?_⟩
  intro E B p hp f g hfg
  let sq := liftSeq S hS p hp g ⟨f, hfg⟩
  have mono : ∀ {m : Nat} (x : Y.obj m) r d, (S r).mem x → (S (r + d)).mem x := by
    intro m x r d h
    induction d with
    | zero => exact h
    | succ d ih => exact (hS (r + d)).1 x ih
  have compat : ∀ {m : Nat} (x : Y.obj m) r s (hr : (S r).mem x) (hs : (S s).mem x),
      (sq r).1.toFun ⟨x, hr⟩ = (sq s).1.toFun ⟨x, hs⟩ := by
    intro m x r s hr hs
    rcases Nat.le_total r s with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (liftSeq_le S hS p hp g ⟨f, hfg⟩ x r hr d hs).symm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (liftSeq_le S hS p hp g ⟨f, hfg⟩ x s hs d hr)
  let H : ∀ {m : Nat}, T.toSSet.obj m → E.obj m := fun x =>
    (sq (Nat.find ((hT x.1).1 x.2))).1.toFun ⟨x.1, Nat.find_spec ((hT x.1).1 x.2)⟩
  have hH : ∀ {m : Nat} (x : T.toSSet.obj m) r (hr : (S r).mem x.1), H x = (sq r).1.toFun ⟨x.1, hr⟩ :=
    fun x r hr => compat _ _ _ _ _
  refine ⟨{ toFun := H, naturality := ?_ }, ?_, ?_⟩
  · intro a b α x
    obtain ⟨r, hr⟩ := (hT x.1).1 x.2
    rw [hH x r hr, hH (T.toSSet.map α x) r ((S r).closed α hr)]
    exact (sq r).1.naturality α ⟨x.1, hr⟩
  · intro m x hS0 hTx
    exact hH ⟨x, hTx⟩ 0 hS0
  · apply SSetHom.ext'
    intro m x
    obtain ⟨r, hr⟩ := (hT x.1).1 x.2
    show p.toFun (H x) = g.toFun x.1
    rw [hH x r hr]
    have := congrArg (fun F => SSetHom.toFun F (n := m)) (sq r).2
    exact congrFun this ⟨x.1, hr⟩

/-! ## The function complex `Q^J` -/

abbrev YJ (n : Nat) : SSet := prodSSet (stdSimplex n) walkingIso

def lmap {m n : Nat} (α : MonoMap m n) : SSetHom (YJ m) (YJ n) where
  toFun := fun y => (α.comp y.1, y.2)
  naturality := fun _ _ => rfl

def QJ (Q : SSet) : SSet where
  obj := fun n => SSetHom (YJ n) Q
  map := fun α F => F.comp (lmap α)
  map_id := fun F => SSetHom.ext' _ _ (fun _ _ => rfl)
  map_comp := fun _ _ _ => SSetHom.ext' _ _ (fun _ _ => rfl)

def pQ (Q : SSet) : SSetHom (QJ Q) (prodSSet Q Q) where
  toFun := fun {n} F => (F.toFun (MonoMap.id n, constWalkingIso false n),
    F.toFun (MonoMap.id n, constWalkingIso true n))
  naturality := fun {m n} α F => Prod.ext (F.naturality α (MonoMap.id n, constWalkingIso false n))
    (F.naturality α (MonoMap.id n, constWalkingIso true n))

/-- The sub-simplicial set `Λⁿ_k × J ∪ Δⁿ × ∂J` of `Δⁿ × J`. -/
def AJ (n : Nat) (k : Fin (n+1)) : SubSSet (YJ n) where
  mem := fun y => (horn n k).mem y.1 ∨ ∀ t, y.2.obj t = y.2.obj 0
  closed := fun {_ _} α {y} h => by
    rcases h with h | h
    · exact Or.inl ((horn n k).closed α h)
    · refine Or.inr (fun t => ?_)
      show y.2.obj (α.toFun t) = y.2.obj (α.toFun 0)
      rw [h, h (α.toFun 0)]


/-! ## Sequence combinatorics for `Δⁿ × J` -/

def ccnt (s : ℕ → ℕ × Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => ccnt s t + if s t = s (t + 1) then 0 else 1

theorem ccnt_succ (s : ℕ → ℕ × Bool) (t : ℕ) :
    ccnt s (t+1) = ccnt s t + if s t = s (t + 1) then 0 else 1 := rfl

theorem ccnt_zero (s : ℕ → ℕ × Bool) : ccnt s 0 = 0 := rfl

theorem ccnt_succ_le (s : ℕ → ℕ × Bool) (t : ℕ) : ccnt s (t+1) ≤ ccnt s t + 1 := by
  rw [ccnt_succ]; split_ifs <;> omega

theorem ccnt_le_succ (s : ℕ → ℕ × Bool) (t : ℕ) : ccnt s t ≤ ccnt s (t+1) := by
  rw [ccnt_succ]; omega

theorem ccnt_ne (s : ℕ → ℕ × Bool) (t : ℕ) (h : s t ≠ s (t+1)) : ccnt s (t+1) = ccnt s t + 1 := by
  rw [ccnt_succ, if_neg h]

theorem ccnt_eqs (s : ℕ → ℕ × Bool) (t : ℕ) (h : s t = s (t+1)) : ccnt s (t+1) = ccnt s t := by
  rw [ccnt_succ, if_pos h]; rfl

theorem ccnt_mono (s : ℕ → ℕ × Bool) {t t' : ℕ} (h : t ≤ t') : ccnt s t ≤ ccnt s t' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ccnt_le_succ s _)

theorem ccnt_le (s : ℕ → ℕ × Bool) (t : ℕ) : ccnt s t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => have := ccnt_succ_le s t; omega

theorem ccnt_eq_val (s : ℕ → ℕ × Bool) {t t' : ℕ} (h : t ≤ t') (he : ccnt s t = ccnt s t') :
    s t = s t' := by
  induction h with
  | refl => rfl
  | @step u hu ih =>
    have h1 := ccnt_mono s hu
    by_cases hs : s u = s (u+1)
    · rw [ccnt_eqs s u hs] at he; exact (ih he).trans hs
    · rw [ccnt_ne s u hs] at he; omega

theorem ccnt_eq_val' (s : ℕ → ℕ × Bool) {t t' : ℕ} (he : ccnt s t = ccnt s t') : s t = s t' := by
  rcases Nat.le_total t t' with h | h
  · exact ccnt_eq_val s h he
  · exact (ccnt_eq_val s h he.symm).symm

theorem ccnt_const (s : ℕ → ℕ × Bool) {m : ℕ} (hc : ∀ t, m ≤ t → s t = s m) {t : ℕ} (h : m ≤ t) :
    ccnt s t = ccnt s m := by
  induction h with
  | refl => rfl
  | @step u hu ih =>
    rw [ccnt_eqs s u ((hc u hu).trans (hc (u+1) (Nat.le_succ_of_le hu)).symm), ih]

theorem ccnt_comp (s : ℕ → ℕ × Bool) (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) {u t : ℕ}
    (h : u ≤ t) : ccnt (fun x => s (a x)) t + ccnt s (a u) ≤ ccnt (fun x => s (a x)) u + ccnt s (a t) := by
  induction h with
  | refl => exact le_rfl
  | @step v hv ih =>
    show ccnt (fun x => s (a x)) (v+1) + _ ≤ _ + ccnt s (a (v+1))
    have hm := ccnt_mono s (ha v (v+1) (by omega))
    by_cases hs : s (a v) = s (a (v+1))
    · rw [ccnt_eqs (fun x => s (a x)) v hs]; omega
    · rw [ccnt_ne (fun x => s (a x)) v hs]
      have : ccnt s (a v) ≠ ccnt s (a (v+1)) := fun he => hs (ccnt_eq_val s (ha v (v+1) (by omega)) he)
      omega

theorem ccnt_ivt (s : ℕ → ℕ × Bool) (t : ℕ) : ∀ i ≤ ccnt s t, ∃ u ≤ t, ccnt s u = i := by
  induction t with
  | zero => intro i hi; exact ⟨0, le_rfl, by rw [ccnt_zero] at hi ⊢; omega⟩
  | succ t ih =>
    intro i hi
    by_cases h : i ≤ ccnt s t
    · obtain ⟨u, hu, e⟩ := ih i h
      exact ⟨u, by omega, e⟩
    · have := ccnt_succ_le s t
      exact ⟨t+1, le_rfl, by omega⟩

/-- Standing hypotheses on the vertex sequence of a simplex of `Δⁿ × J` not in `Λⁿ_k × J`. -/
def SeqOK (n k m : ℕ) (s : ℕ → ℕ × Bool) : Prop :=
  (∀ t t', t ≤ t' → (s t).1 ≤ (s t').1) ∧ (∀ t, m ≤ t → s t = s m) ∧ (∀ t, (s t).1 ≤ n) ∧
    (∀ j ≤ n, j ≠ k → ∃ t, (s t).1 = j)

open Classical in
noncomputable def fk (k : ℕ) (s : ℕ → ℕ × Bool) : ℕ :=
  if h : ∃ t, k ≤ (s t).1 then Nat.find h else 0

def IIk (k : ℕ) (s : ℕ → ℕ × Bool) : Prop :=
  (s (fk k s)).1 = k ∧ (s (fk k s)).2 = (s (fk k s - 1)).2

noncomputable def Pk (k : ℕ) (s : ℕ → ℕ × Bool) : ℕ := ccnt s (fk k s)

open Classical in
noncomputable def dS (k : ℕ) (s : ℕ → ℕ × Bool) (m : ℕ) : ℕ := ccnt s m + if IIk k s then 0 else 1

noncomputable def rho (k : ℕ) (s : ℕ → ℕ × Bool) (m : ℕ) : ℕ :=
  dS k s m * (dS k s m + 2) + Pk k s

theorem enc_le {d d' P P' : ℕ} (h : d' ≤ d) (hP : d' = d → P' ≤ P) (hP' : P' ≤ d') :
    d' * (d' + 2) + P' ≤ d * (d + 2) + P := by
  rcases Nat.lt_or_ge d' d with h1 | h1
  · have : (d' + 1) * (d' + 3) ≤ d * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · have : d' = d := by omega
    subst this
    have := hP rfl
    omega

theorem enc_lt {d d' P P' : ℕ} (h : d' < d) (hP' : P' ≤ d') :
    d' * (d' + 2) + P' < d * (d + 2) + P := by
  have : (d' + 1) * (d' + 3) ≤ d * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

section seqk
variable {n k m : ℕ} {s : ℕ → ℕ × Bool}

theorem sok_b0 (hk0 : 0 < k) (hs : SeqOK n k m s) : (s 0).1 = 0 := by
  obtain ⟨t, ht⟩ := hs.2.2.2 0 (Nat.zero_le _) (by omega)
  have := hs.1 0 t (Nat.zero_le _)
  omega

theorem sok_ex (hkn : k < n) (hs : SeqOK n k m s) : ∃ t, k ≤ (s t).1 := by
  obtain ⟨t, ht⟩ := hs.2.2.2 n le_rfl (by omega)
  exact ⟨t, by omega⟩

theorem fk_ge (hkn : k < n) (hs : SeqOK n k m s) : k ≤ (s (fk k s)).1 := by
  have h := sok_ex hkn hs
  unfold fk; rw [dif_pos h]; exact Nat.find_spec h

theorem fk_lt (hkn : k < n) (hs : SeqOK n k m s) {t : ℕ} (ht : t < fk k s) : (s t).1 < k := by
  have h := sok_ex hkn hs
  unfold fk at ht; rw [dif_pos h] at ht
  have := Nat.find_min h ht
  omega

theorem fk_min (hkn : k < n) (hs : SeqOK n k m s) {t : ℕ} (ht : k ≤ (s t).1) : fk k s ≤ t := by
  by_contra hc
  have := fk_lt hkn hs (t := t) (by omega)
  omega

theorem lt_fk_iff (hkn : k < n) (hs : SeqOK n k m s) (t : ℕ) : t < fk k s ↔ (s t).1 < k := by
  constructor
  · exact fk_lt hkn hs
  · intro h; by_contra hc
    have := hs.1 _ _ (show fk k s ≤ t by omega)
    have := fk_ge hkn hs
    omega

theorem fk_pos (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k m s) : 1 ≤ fk k s := by
  have := (lt_fk_iff hkn hs 0).2 (by rw [sok_b0 hk0 hs]; exact hk0)
  omega

theorem fk_le (hkn : k < n) (hs : SeqOK n k m s) : fk k s ≤ m := by
  obtain ⟨t, ht⟩ := sok_ex hkn hs
  rcases Nat.le_total t m with h | h
  · have := hs.1 t m h
    exact fk_min hkn hs (by omega)
  · rw [hs.2.1 t h] at ht
    exact fk_min hkn hs ht

theorem fk_pred (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k m s) : (s (fk k s - 1)).1 = k - 1 := by
  obtain ⟨t, ht⟩ := hs.2.2.2 (k-1) (by omega) (by omega)
  have h1 : t < fk k s := (lt_fk_iff hkn hs t).2 (by omega)
  have h2 := hs.1 t (fk k s - 1) (by omega)
  have h3 := fk_lt hkn hs (t := fk k s - 1) (by have := fk_pos hk0 hkn hs; omega)
  omega

theorem fk_ccnt (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k m s) :
    ccnt s (fk k s) = ccnt s (fk k s - 1) + 1 := by
  have h1 := fk_pos hk0 hkn hs
  have h2 := fk_pred hk0 hkn hs
  have h3 := fk_ge hkn hs
  have e : fk k s = (fk k s - 1) + 1 := by omega
  rw [e, ccnt_ne s _ ?_]
  · rfl
  · intro h; rw [← e] at h; rw [h] at h2; omega

theorem Pk_le (hkn : k < n) (hs : SeqOK n k m s) : Pk k s ≤ ccnt s m :=
  ccnt_mono s (fk_le hkn hs)

theorem sok_comp (hs : SeqOK n k m s) (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v)
    {m' : ℕ} (hac : ∀ t, m' ≤ t → a t = a m')
    (hcov : ∀ j ≤ n, j ≠ k → ∃ t, (s (a t)).1 = j) : SeqOK n k m' (fun t => s (a t)) :=
  ⟨fun t t' h => hs.1 _ _ (ha _ _ h), fun t h => by simp only [hac t h], fun t => hs.2.2.1 _, hcov⟩

theorem rho_comp (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k m s) (a : ℕ → ℕ)
    (ha : ∀ u v, u ≤ v → a u ≤ a v) (ham : ∀ t, a t ≤ m) {m' : ℕ} (hac : ∀ t, m' ≤ t → a t = a m')
    (hcov : ∀ j ≤ n, j ≠ k → ∃ t, (s (a t)).1 = j) :
    rho k (fun t => s (a t)) m' ≤ rho k s m := by
  have hs' := sok_comp hs a ha hac hcov
  have f1 := fk_pos hk0 hkn hs
  have f1' := fk_pos hk0 hkn hs'
  have fl' := fk_le hkn hs'
  have h1 : (s (a (fk k (fun t => s (a t)) - 1))).1 < k := fk_lt hkn hs' (by omega)
  have h3 : k ≤ (s (fk k s)).1 := fk_ge hkn hs
  have hlt : a (fk k (fun t => s (a t)) - 1) < fk k s := by
    by_contra hc
    have h2 := hs.1 (fk k s) (a (fk k (fun t => s (a t)) - 1)) (by omega)
    omega
  have hge : fk k s ≤ a (fk k (fun t => s (a t))) := fk_min hkn hs (fk_ge hkn hs')
  have c1 := ccnt_comp s a ha (show fk k (fun t => s (a t)) - 1 ≤ fk k (fun t => s (a t)) by omega)
  have c2 := ccnt_comp s a ha fl'
  have c3 := ccnt_comp s a ha (show 0 ≤ fk k (fun t => s (a t)) - 1 by omega)
  have c4 := ccnt_mono s (show a (fk k (fun t => s (a t)) - 1) ≤ fk k s - 1 by omega)
  have c5 := fk_ccnt hk0 hkn hs
  have c6 := ccnt_mono s hge
  have c7 := ccnt_mono s (ham m')
  have c8 := fk_ccnt hk0 hkn hs'
  have c9 := ccnt_mono (fun t => s (a t)) fl'
  have c10 := Pk_le hkn hs
  have hPd : Pk k (fun t => s (a t)) ≤ ccnt (fun t => s (a t)) m' := Pk_le hkn hs'
  rw [ccnt_zero] at c3
  unfold Pk at hPd c10
  have hII : ccnt (fun t => s (a t)) m' = ccnt s m → IIk k s → IIk k (fun t => s (a t)) := by
    intro hRR hI
    have e1 : ccnt s (a (fk k (fun t => s (a t)) - 1)) = ccnt s (fk k s - 1) := by omega
    have e2 : ccnt s (fk k s) = ccnt s (a (fk k (fun t => s (a t)))) := by omega
    have v1 := ccnt_eq_val s (show a (fk k (fun t => s (a t)) - 1) ≤ fk k s - 1 by omega) e1
    have v2 := ccnt_eq_val s hge e2
    obtain ⟨i1, i2⟩ := hI
    refine ⟨?_, ?_⟩
    · show (s (a (fk k (fun t => s (a t))))).1 = k
      rw [← v2]; exact i1
    · show (s (a (fk k (fun t => s (a t))))).2 = (s (a (fk k (fun t => s (a t)) - 1))).2
      rw [← v2, v1]; exact i2
  unfold rho dS Pk
  generalize fk k (fun t => s (a t)) = F' at *
  generalize fk k s = F at *
  by_cases h1 : IIk k s <;> by_cases h2 : IIk k (fun t => s (a t)) <;> simp only [h1, h2, if_true, if_false] <;>
    apply enc_le <;> try omega
  all_goals (have hne : ccnt (fun t => s (a t)) m' ≠ ccnt s m := fun e => h2 (hII e h1)
             omega)

end seqk

section seqk2
variable {n k N : ℕ} {s : ℕ → ℕ × Bool}

def NonDeg (N : ℕ) (s : ℕ → ℕ × Bool) : Prop := ∀ t < N, s t ≠ s (t+1)

theorem ccnt_nondeg (hs : SeqOK n k N s) (hnd : NonDeg N s) (t : ℕ) : ccnt s t = min t N := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : t < N
    · rw [ccnt_ne s t (hnd t h), ih]; omega
    · rw [ccnt_eqs s t ((hs.2.1 t (by omega)).trans (hs.2.1 (t+1) (by omega)).symm), ih]; omega

theorem enc_inj {d d' P P' : ℕ} (hP : P ≤ d) (hP' : P' ≤ d')
    (h : d' * (d' + 2) + P' = d * (d + 2) + P) : d' = d ∧ P' = P := by
  rcases lt_trichotomy d' d with h1 | h1 | h1
  · have := enc_lt (P := P) h1 hP'; omega
  · subst h1; omega
  · have := enc_lt (P := P') h1 hP; omega

theorem gap1 (s : ℕ → ℕ × Bool) (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (j : ℕ)
    (hj : ∀ t, a t ≠ j) (t : ℕ) :
    ccnt (fun x => s (a x)) t + (if a 0 < j ∧ j < a t then 1 else 0) ≤ a t - a 0 := by
  induction t with
  | zero => rw [ccnt_zero]; split_ifs <;> omega
  | succ t ih =>
    have hm := ha t (t+1) (by omega)
    have h0 := ha 0 t (by omega)
    have hj1 := hj t
    have hj2 := hj (t+1)
    have hc : ccnt (fun x => s (a x)) (t+1) ≤ ccnt (fun x => s (a x)) t + (if a t = a (t+1) then 0 else 1) := by
      by_cases he : a t = a (t+1)
      · rw [ccnt_eqs (fun x => s (a x)) t (by simp only [he])]; simp
      · have := ccnt_succ_le (fun x => s (a x)) t; simp only [he, if_false]; omega
    split_ifs at ih hc ⊢ <;> omega

theorem gap2 (s : ℕ → ℕ × Bool) (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (j1 j2 : ℕ)
    (hne : j1 ≠ j2) (hj1 : ∀ t, a t ≠ j1) (hj2 : ∀ t, a t ≠ j2) (t : ℕ) :
    ccnt (fun x => s (a x)) t + (if a 0 < j1 ∧ j1 < a t then 1 else 0)
      + (if a 0 < j2 ∧ j2 < a t then 1 else 0) ≤ a t - a 0 := by
  induction t with
  | zero => rw [ccnt_zero]; split_ifs <;> omega
  | succ t ih =>
    have hm := ha t (t+1) (by omega)
    have h0 := ha 0 t (by omega)
    have e1 := hj1 t
    have e2 := hj1 (t+1)
    have e3 := hj2 t
    have e4 := hj2 (t+1)
    have hc : ccnt (fun x => s (a x)) (t+1) ≤ ccnt (fun x => s (a x)) t + (if a t = a (t+1) then 0 else 1) := by
      by_cases he : a t = a (t+1)
      · rw [ccnt_eqs (fun x => s (a x)) t (by simp only [he])]; simp
      · have := ccnt_succ_le (fun x => s (a x)) t; simp only [he, if_false]; omega
    split_ifs at ih hc ⊢ <;> omega

theorem nd_p_lt (hkn : k < n) (hs : SeqOK n k N s) (hII : IIk k s) : fk k s < N := by
  have hl := fk_le hkn hs
  obtain ⟨t, ht⟩ := hs.2.2.2 n le_rfl (by omega)
  have hN : (s N).1 = n := by
    rcases Nat.le_total t N with h | h
    · have := hs.1 t N h; have := hs.2.2.1 N; omega
    · rw [hs.2.1 t h] at ht; exact ht
  have := hII.1
  rcases Nat.lt_or_ge (fk k s) N with h | h
  · exact h
  · have hf : fk k s = N := by omega
    have h2 : (s (fk k s)).1 = (s N).1 := by rw [hf]
    omega

theorem nd_lt_iff (hkn : k < n) (hs : SeqOK n k N s) (i : ℕ) : (s i).1 < k ↔ i < fk k s :=
  (lt_fk_iff hkn hs i).symm

theorem nd_pm1_ne (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k N s) :
    s (fk k s - 1) ≠ s (fk k s + 1) := by
  intro h
  have h1 := fk_pred hk0 hkn hs
  have h2 := hs.1 (fk k s) (fk k s + 1) (by omega)
  have h3 := fk_ge hkn hs
  rw [h] at h1; omega

/-- Hypotheses on a reparametrization `a` that is not in the `p`-horn. -/
theorem nh_step (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N) (p : ℕ)
    (hcov : ∀ j ≤ N, j ≠ p → ∃ t, a t = j) (t : ℕ) :
    a (t+1) = a t ∨ a (t+1) = a t + 1 ∨ (a t + 1 = p ∧ a (t+1) = a t + 2) := by
  have hm := ha t (t+1) (by omega)
  have mid : ∀ v, a t < v → v < a (t+1) → v = p := by
    intro v h1 h2
    by_contra hc
    obtain ⟨u, hu⟩ := hcov v (by have := haN (t+1); omega) hc
    rcases Nat.lt_or_ge t u with h | h
    · have := ha (t+1) u (by omega); omega
    · have := ha u t h; omega
  by_cases h1 : a (t+1) ≤ a t + 1
  · omega
  · have e1 := mid (a t + 1) (by omega) (by omega)
    by_cases h2 : a (t+1) = a t + 2
    · omega
    · have e2 := mid (a t + 2) (by omega) (by omega)
      omega

theorem nh_ch (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k N s) (hnd : NonDeg N s)
    (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N)
    (hcov : ∀ j ≤ N, j ≠ fk k s → ∃ t, a t = j) (t : ℕ) :
    s (a t) = s (a (t+1)) ↔ a t = a (t+1) := by
  constructor
  · intro h
    rcases nh_step a ha haN (fk k s) hcov t with e | e | ⟨e1, e2⟩
    · exact e.symm
    · rw [e] at h; exact absurd h (hnd _ (by have := haN (t+1); omega))
    · have := nd_pm1_ne hk0 hkn hs
      rw [show a t = fk k s - 1 by omega, show a (t+1) = fk k s + 1 by omega] at h
      exact absurd h this
  · intro h; rw [h]

theorem nh_a0 (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k N s) (a : ℕ → ℕ)
    (ha : ∀ u v, u ≤ v → a u ≤ a v) (hcov : ∀ j ≤ N, j ≠ fk k s → ∃ t, a t = j) : a 0 = 0 := by
  have := fk_pos hk0 hkn hs
  obtain ⟨u, hu⟩ := hcov 0 (Nat.zero_le _) (by omega)
  have := ha 0 u (Nat.zero_le _)
  omega

theorem nh_formula (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k N s) (hnd : NonDeg N s)
    (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N)
    (hcov : ∀ j ≤ N, j ≠ fk k s → ∃ t, a t = j) (t : ℕ) :
    ((∃ u, a u = fk k s) → a t = ccnt (fun x => s (a x)) t) ∧
    ((∀ u, a u ≠ fk k s) → a t = ccnt (fun x => s (a x)) t + if fk k s < a t then 1 else 0) := by
  have p1 := fk_pos hk0 hkn hs
  induction t with
  | zero =>
    have := nh_a0 hk0 hkn hs a ha hcov
    rw [ccnt_zero, this]
    exact ⟨fun _ => rfl, fun _ => by simp⟩
  | succ t ih =>
    have hch := nh_ch hk0 hkn hs hnd a ha haN hcov t
    have hc : ccnt (fun x => s (a x)) (t+1) = ccnt (fun x => s (a x)) t + if a t = a (t+1) then 0 else 1 := by
      rw [ccnt_succ]; simp only [hch]
    rcases nh_step a ha haN (fk k s) hcov t with e | e | ⟨e1, e2⟩
    · rw [hc, if_pos e.symm, e]; simpa using ih
    · rw [if_neg (show ¬ a t = a (t+1) by omega)] at hc
      rw [hc, e]
      refine ⟨fun hu => by have := ih.1 hu; omega, fun hu => ?_⟩
      have i2 := ih.2 hu
      have i3 := hu t
      split_ifs at i2 ⊢ <;> omega
    · rw [if_neg (show ¬ a t = a (t+1) by omega)] at hc
      rw [hc, e2]
      refine ⟨fun hu => ?_, fun hu => ?_⟩
      · exfalso
        obtain ⟨u, hu⟩ := hu
        rcases Nat.lt_or_ge t u with h | h
        · have := ha (t+1) u (by omega); omega
        · have := ha u t h; omega
      · have := ih.2 hu
        split_ifs at this ⊢ <;> omega

end seqk2

section seqk3
variable {n k N : ℕ} {s : ℕ → ℕ × Bool}

theorem nh_cov (hkn : k < n) (hs : SeqOK n k N s) (hII : IIk k s)
    (a : ℕ → ℕ) (hcov : ∀ j ≤ N, j ≠ fk k s → ∃ t, a t = j) :
    ∀ j ≤ n, j ≠ k → ∃ t, (s (a t)).1 = j := by
  intro j hj hjk
  obtain ⟨i, hi⟩ := hs.2.2.2 j hj hjk
  have key : ∀ i', i' ≤ N → (s i').1 = j → ∃ t, (s (a t)).1 = j := by
    intro i' hi' e
    have : i' ≠ fk k s := by
      intro h; rw [h, hII.1] at e; exact hjk e.symm
    obtain ⟨t, ht⟩ := hcov i' hi' this
    exact ⟨t, by rw [ht]; exact e⟩
  rcases Nat.le_total i N with h | h
  · exact key i h hi
  · rw [hs.2.1 i h] at hi; exact key N le_rfl hi

theorem nh_aN (hkn : k < n) (hs : SeqOK n k N s) (hII : IIk k s)
    (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N) {m' : ℕ}
    (hac : ∀ t, m' ≤ t → a t = a m') (hcov : ∀ j ≤ N, j ≠ fk k s → ∃ t, a t = j) : a m' = N := by
  have := nd_p_lt hkn hs hII
  obtain ⟨u, hu⟩ := hcov N le_rfl (by omega)
  rcases Nat.le_total u m' with h | h
  · have := ha u m' h; have := haN m'; omega
  · rw [hac u h] at hu; exact hu

theorem nh_data (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k N s) (hnd : NonDeg N s) (hII : IIk k s)
    (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N) {m' : ℕ}
    (hac : ∀ t, m' ≤ t → a t = a m') (hcov : ∀ j ≤ N, j ≠ fk k s → ∃ t, a t = j) :
    Pk k (fun x => s (a x)) = fk k s ∧ dS k (fun x => s (a x)) m' = N ∧
    ((∃ u, a u = fk k s) ↔ ccnt (fun x => s (a x)) m' = N) := by
  have hs' := sok_comp hs a ha hac (nh_cov hkn hs hII a hcov)
  have p1 := fk_pos hk0 hkn hs
  have pN := nd_p_lt hkn hs hII
  have aN := nh_aN hkn hs hII a ha haN hac hcov
  have f1 := fk_pos hk0 hkn hs'
  have iff1 : ∀ t, t < fk k (fun x => s (a x)) ↔ a t < fk k s := by
    intro t
    rw [lt_fk_iff hkn hs' t]
    exact nd_lt_iff hkn hs (a t)
  have e1 : a (fk k (fun x => s (a x)) - 1) = fk k s - 1 := by
    have h1 := (iff1 (fk k (fun x => s (a x)) - 1)).1 (by omega)
    obtain ⟨u, hu⟩ := hcov (fk k s - 1) (by omega) (by omega)
    have h2 : u < fk k (fun x => s (a x)) := (iff1 u).2 (by omega)
    have := ha u (fk k (fun x => s (a x)) - 1) (by omega)
    omega
  have e2 : fk k s ≤ a (fk k (fun x => s (a x))) := by
    by_contra hc
    have := (iff1 (fk k (fun x => s (a x)))).2 (by omega)
    omega
  have F := fun t => nh_formula hk0 hkn hs hnd a ha haN hcov t
  by_cases hsk : ∃ u, a u = fk k s
  · obtain ⟨u, hu⟩ := hsk
    have e3 : a (fk k (fun x => s (a x))) = fk k s := by
      have : fk k (fun x => s (a x)) ≤ u := by
        by_contra hc; have := (iff1 u).1 (by omega); omega
      have := ha _ _ this; omega
    have hR : ccnt (fun x => s (a x)) m' = N := by rw [← (F m').1 ⟨u, hu⟩, aN]
    have hP : Pk k (fun x => s (a x)) = fk k s := by
      unfold Pk; rw [← (F _).1 ⟨u, hu⟩, e3]
    have hI : IIk k (fun x => s (a x)) := by
      refine ⟨?_, ?_⟩
      · show (s (a (fk k (fun x => s (a x))))).1 = k
        rw [e3]; exact hII.1
      · show (s (a (fk k (fun x => s (a x))))).2 = (s (a (fk k (fun x => s (a x)) - 1))).2
        rw [e3, e1]; exact hII.2
    refine ⟨hP, ?_, ⟨fun _ => hR, fun _ => ⟨u, hu⟩⟩⟩
    unfold dS; rw [if_pos hI, hR]; rfl
  · have hsk' : ∀ u, a u ≠ fk k s := fun u hu => hsk ⟨u, hu⟩
    have e3 : a (fk k (fun x => s (a x))) = fk k s + 1 := by
      have st := nh_step a ha haN (fk k s) hcov (fk k (fun x => s (a x)) - 1)
      rw [show fk k (fun x => s (a x)) - 1 + 1 = fk k (fun x => s (a x)) by omega] at st
      have := hsk' (fk k (fun x => s (a x)))
      omega
    have hR : ccnt (fun x => s (a x)) m' = N - 1 := by
      have := (F m').2 hsk'
      rw [aN, if_pos pN] at this; omega
    have hP : Pk k (fun x => s (a x)) = fk k s := by
      unfold Pk
      have := (F (fk k (fun x => s (a x)))).2 hsk'
      rw [e3, if_pos (by omega)] at this; omega
    have hI : ¬ IIk k (fun x => s (a x)) := by
      rintro ⟨i1, i2⟩
      change (s (a (fk k (fun x => s (a x))))).1 = k at i1
      change (s (a (fk k (fun x => s (a x))))).2 = (s (a (fk k (fun x => s (a x)) - 1))).2 at i2
      rw [e3] at i1 i2; rw [e1] at i2
      apply hnd (fk k s) pN
      exact Prod.ext (hII.1.trans i1.symm) (hII.2.trans i2.symm)
    refine ⟨hP, ?_, ⟨fun h => absurd h hsk, fun h => by omega⟩⟩
    unfold dS; rw [if_neg hI, hR]; omega

theorem nd_rho (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k N s) (hnd : NonDeg N s) (hII : IIk k s) :
    rho k s N = N * (N + 2) + fk k s := by
  have pN := nd_p_lt hkn hs hII
  unfold rho dS Pk
  rw [if_pos hII, ccnt_nondeg hs hnd, ccnt_nondeg hs hnd]
  simp only [Nat.min_self, add_zero]
  rw [Nat.min_eq_left pN.le]

theorem nh_rho (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k N s) (hnd : NonDeg N s) (hII : IIk k s)
    (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N) {m' : ℕ}
    (hac : ∀ t, m' ≤ t → a t = a m') (hcov : ∀ j ≤ N, j ≠ fk k s → ∃ t, a t = j) :
    rho k (fun x => s (a x)) m' = rho k s N := by
  obtain ⟨h1, h2, -⟩ := nh_data hk0 hkn hs hnd hII a ha haN hac hcov
  rw [nd_rho hk0 hkn hs hnd hII]
  unfold rho; rw [h1, h2]

theorem nh_inj (hk0 : 0 < k) (hkn : k < n) {N1 N2 : ℕ} {s1 s2 : ℕ → ℕ × Bool}
    (hs1 : SeqOK n k N1 s1) (hnd1 : NonDeg N1 s1) (hII1 : IIk k s1)
    (hs2 : SeqOK n k N2 s2) (hnd2 : NonDeg N2 s2) (hII2 : IIk k s2)
    (hr : rho k s1 N1 = rho k s2 N2) {m' : ℕ}
    (a1 : ℕ → ℕ) (ha1 : ∀ u v, u ≤ v → a1 u ≤ a1 v) (haN1 : ∀ t, a1 t ≤ N1)
    (hac1 : ∀ t, m' ≤ t → a1 t = a1 m') (hcov1 : ∀ j ≤ N1, j ≠ fk k s1 → ∃ t, a1 t = j)
    (a2 : ℕ → ℕ) (ha2 : ∀ u v, u ≤ v → a2 u ≤ a2 v) (haN2 : ∀ t, a2 t ≤ N2)
    (hac2 : ∀ t, m' ≤ t → a2 t = a2 m') (hcov2 : ∀ j ≤ N2, j ≠ fk k s2 → ∃ t, a2 t = j)
    (he : ∀ t, s1 (a1 t) = s2 (a2 t)) :
    N1 = N2 ∧ (∀ t, a1 t = a2 t) ∧ (∀ i, s1 i = s2 i) := by
  rw [nd_rho hk0 hkn hs1 hnd1 hII1, nd_rho hk0 hkn hs2 hnd2 hII2] at hr
  have p1 := nd_p_lt hkn hs1 hII1
  have p2 := nd_p_lt hkn hs2 hII2
  obtain ⟨hN, hp⟩ := enc_inj p2.le p1.le hr
  subst hN
  have hfe : (fun x => s1 (a1 x)) = (fun x => s2 (a2 x)) := funext he
  have D1 := nh_data hk0 hkn hs1 hnd1 hII1 a1 ha1 haN1 hac1 hcov1
  have D2 := nh_data hk0 hkn hs2 hnd2 hII2 a2 ha2 haN2 hac2 hcov2
  rw [hfe] at D1
  have F1 := fun t => nh_formula hk0 hkn hs1 hnd1 a1 ha1 haN1 hcov1 t
  have F2 := fun t => nh_formula hk0 hkn hs2 hnd2 a2 ha2 haN2 hcov2 t
  rw [hfe] at F1
  have ha : ∀ t, a1 t = a2 t := by
    intro t
    by_cases hsk : ∃ u, a1 u = fk k s1
    · have hsk2 : ∃ u, a2 u = fk k s2 := D2.2.2.2 (D1.2.2.1 hsk)
      rw [(F1 t).1 hsk, (F2 t).1 hsk2]
    · have hsk1 : ∀ u, a1 u ≠ fk k s1 := fun u hu => hsk ⟨u, hu⟩
      have hsk2 : ∀ u, a2 u ≠ fk k s2 := fun u hu => hsk (D1.2.2.2 (D2.2.2.1 ⟨u, hu⟩))
      have x1 := (F1 t).2 hsk1
      have x2 := (F2 t).2 hsk2
      have y1 := hsk1 t
      have y2 := hsk2 t
      split_ifs at x1 x2 <;> omega
  refine ⟨rfl, ha, ?_⟩
  have hmid : ∀ i, i ≤ N1 → i ≠ fk k s1 → s1 i = s2 i := by
    intro i hi hip
    obtain ⟨t, ht⟩ := hcov1 i hi hip
    rw [← ht, he t, ← ha t]
  have hle : ∀ i, i ≤ N1 → s1 i = s2 i := by
    intro i hi
    by_cases hip : i = fk k s1
    · have q1 := fk_pos hk0 hkn hs1
      have e := hmid (fk k s1 - 1) (by omega) (by omega)
      have hp' : fk k s1 = fk k s2 := by omega
      rw [hip]
      refine Prod.ext (hII1.1.trans ?_) (hII1.2.trans ?_)
      · rw [hp']; exact hII2.1.symm
      · rw [e, hp']; exact hII2.2.symm
    · exact hmid i hi hip
  intro i
  rcases Nat.le_total i N1 with h | h
  · exact hle i h
  · rw [hs1.2.1 i h, hs2.2.1 i h]; exact hle N1 le_rfl

theorem nh_horn (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k N s) (hnd : NonDeg N s) (hII : IIk k s)
    (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N) {m' : ℕ}
    (hac : ∀ t, m' ≤ t → a t = a m') (j : ℕ) (hjN : j ≤ N) (hjp : j ≠ fk k s) (hj : ∀ t, a t ≠ j)
    (hcov : ∀ j ≤ n, j ≠ k → ∃ t, (s (a t)).1 = j) :
    rho k (fun x => s (a x)) m' < rho k s N := by
  rw [nd_rho hk0 hkn hs hnd hII]
  have hs' := sok_comp hs a ha hac hcov
  have p1 := fk_pos hk0 hkn hs
  have pN := nd_p_lt hkn hs hII
  have f1 := fk_pos hk0 hkn hs'
  have fl := fk_le hkn hs'
  have iff1 : ∀ t, t < fk k (fun x => s (a x)) ↔ a t < fk k s := by
    intro t
    rw [lt_fk_iff hkn hs' t]
    exact nd_lt_iff hkn hs (a t)
  have g1 := gap1 s a ha j hj m'
  have hR : ccnt (fun x => s (a x)) m' ≤ N - 1 := by
    have := haN m'; have := hj 0; have := hj m'; have := ha 0 m' (Nat.zero_le _)
    split_ifs at g1 <;> omega
  have hPd := Pk_le hkn hs'
  unfold rho dS at *
  by_cases hI : IIk k (fun x => s (a x))
  · rw [if_pos hI]
    apply enc_lt (by omega) (by omega)
  · rw [if_neg hI]
    by_cases hRN : ccnt (fun x => s (a x)) m' + 1 < N
    · exact enc_lt hRN (by omega)
    · have hR' : ccnt (fun x => s (a x)) m' + 1 = N := by omega
      rw [hR']
      suffices Pk k (fun x => s (a x)) < fk k s by omega
      unfold Pk
      have c8 := fk_ccnt hk0 hkn hs'
      have g2 := gap1 s a ha j hj (fk k (fun x => s (a x)) - 1)
      have l1 := (iff1 (fk k (fun x => s (a x)) - 1)).1 (by omega)
      have l2 : fk k s ≤ a (fk k (fun x => s (a x))) := by
        by_contra hc; have := (iff1 (fk k (fun x => s (a x)))).2 (by omega); omega
      have m1 := ha 0 (fk k (fun x => s (a x)) - 1) (Nat.zero_le _)
      by_contra hc
      have z1 : a (fk k (fun x => s (a x)) - 1) = fk k s - 1 := by split_ifs at g2 <;> omega
      have z0 : a 0 = 0 := by split_ifs at g2 <;> omega
      have zj : fk k s < j := by
        have := hj (fk k (fun x => s (a x)) - 1)
        have := hj 0
        split_ifs at g2 <;> omega
      have z2 : a (fk k (fun x => s (a x))) ≠ fk k s := by
        intro hc2
        apply hI
        refine ⟨?_, ?_⟩
        · show (s (a (fk k (fun x => s (a x))))).1 = k
          rw [hc2]; exact hII.1
        · show (s (a (fk k (fun x => s (a x))))).2 = (s (a (fk k (fun x => s (a x)) - 1))).2
          rw [hc2, z1]; exact hII.2
      have hp : ∀ t, a t ≠ fk k s := by
        intro t ht
        rcases Nat.lt_or_ge t (fk k (fun x => s (a x))) with h | h
        · have := ha t (fk k (fun x => s (a x)) - 1) (by omega); omega
        · have := ha _ t h; omega
      have g3 := gap2 s a ha (fk k s) j (by omega) hp hj m'
      have := haN m'
      have := hj m'
      have := ha (fk k (fun x => s (a x))) m' fl
      split_ifs at g3 <;> omega

end seqk3

section seqk4
variable {n k m : ℕ} {s : ℕ → ℕ × Bool}

theorem fk_eq_of (hkn : k < n) {N : ℕ} {v : ℕ → ℕ × Bool} (hv : SeqOK n k N v) (p : ℕ)
    (h : ∀ i, (v i).1 < k ↔ i < p) : fk k v = p := by
  have h1 : ∀ i, i < fk k v ↔ i < p := fun i => (lt_fk_iff hkn hv i).trans (h i)
  rcases lt_trichotomy (fk k v) p with e | e | e
  · have := (h1 (fk k v)).2 e; omega
  · exact e
  · have := (h1 p).1 e; omega

open Classical in
theorem seq_core (hk0 : 0 < k) (hkn : k < n) (hs : SeqOK n k m s) :
    ∃ (N : ℕ) (v : ℕ → ℕ × Bool) (a : ℕ → ℕ), SeqOK n k N v ∧ NonDeg N v ∧ IIk k v ∧
      (∀ u w, u ≤ w → a u ≤ a w) ∧ (∀ t, a t ≤ N) ∧ (∀ t, m ≤ t → a t = a m) ∧
      (∀ j ≤ N, j ≠ fk k v → ∃ t, a t = j) ∧ (∀ t, s t = v (a t)) := by
  set R := ccnt s m with hRdef
  have cR : ∀ t, ccnt s t ≤ R := by
    intro t
    rcases Nat.le_total t m with h | h
    · exact ccnt_mono s h
    · rw [ccnt_const s hs.2.1 h]
  have ex : ∀ i, ∃ u, ccnt s u = min i R := by
    intro i
    obtain ⟨u, -, hu⟩ := ccnt_ivt s m (min i R) (by omega)
    exact ⟨u, hu⟩
  let pos : ℕ → ℕ := fun i => Nat.find (ex i)
  have pos_spec : ∀ i, ccnt s (pos i) = min i R := fun i => Nat.find_spec (ex i)
  let c : ℕ → ℕ × Bool := fun i => s (pos i)
  have c_cnt : ∀ t, c (ccnt s t) = s t := by
    intro t
    show s (pos (ccnt s t)) = s t
    apply ccnt_eq_val' s
    rw [pos_spec]; have := cR t; omega
  have c_mono : ∀ i j, i ≤ j → (c i).1 ≤ (c j).1 := by
    intro i j hij
    apply hs.1
    by_contra hc
    have := ccnt_mono s (show pos j ≤ pos i by omega)
    rw [pos_spec, pos_spec] at this
    have e : min i R = min j R := by omega
    have e2 : pos i = pos j := by
      show Nat.find (ex i) = Nat.find (ex j)
      simp only [e]
    omega
  have c_nd : ∀ i < R, c i ≠ c (i+1) := by
    intro i hi
    have hex : ∃ u, ccnt s u = i + 1 := ⟨pos (i+1), by rw [pos_spec]; omega⟩
    let u := Nat.find hex
    have hu : ccnt s u = i + 1 := Nat.find_spec hex
    have u1 : 1 ≤ u := by
      by_contra h0
      have : u = 0 := by omega
      rw [this, ccnt_zero] at hu; omega
    have hmin : ccnt s (u - 1) ≠ i + 1 := Nat.find_min hex (show u - 1 < u by omega)
    have l1 := ccnt_succ_le s (u - 1)
    have l2 := ccnt_mono s (show u - 1 ≤ u by omega)
    rw [show u - 1 + 1 = u by omega] at l1
    have hu1 : ccnt s (u - 1) = i := by omega
    have e1 : c i = s (u - 1) := by rw [← hu1]; exact c_cnt _
    have e2 : c (i + 1) = s u := by rw [← hu]; exact c_cnt _
    rw [e1, e2]
    intro h
    have := ccnt_eqs s (u - 1) (by rw [show u - 1 + 1 = u by omega]; exact h)
    rw [show u - 1 + 1 = u by omega] at this
    omega
  have c_clamp : ∀ i, R ≤ i → c i = c R := by
    intro i hi
    show s (pos i) = s (pos R)
    apply ccnt_eq_val'
    rw [pos_spec, pos_spec]; omega
  have c_bd : ∀ i, (c i).1 ≤ n := fun i => hs.2.2.1 _
  have hP := fk_ccnt hk0 hkn hs
  have hPR : Pk k s ≤ R := Pk_le hkn hs
  have ePk : Pk k s = ccnt s (fk k s) := rfl
  have hcl : ∀ i, (c i).1 < k ↔ i < Pk k s := by
    intro i
    constructor
    · intro h
      have := (lt_fk_iff hkn hs (pos i)).2 h
      have h2 := ccnt_mono s (show pos i ≤ fk k s - 1 by omega)
      rw [pos_spec] at h2
      omega
    · intro h
      by_contra hc
      have h1 : fk k s ≤ pos i := by
        by_contra h3; exact hc ((lt_fk_iff hkn hs (pos i)).1 (by omega))
      have h2 := ccnt_mono s h1
      rw [pos_spec] at h2
      omega
  have cP : c (Pk k s) = s (fk k s) := c_cnt _
  have cP1 : c (Pk k s - 1) = s (fk k s - 1) := by
    have : Pk k s - 1 = ccnt s (fk k s - 1) := by unfold Pk; omega
    rw [this]; exact c_cnt _
  have P1 : 1 ≤ Pk k s := by unfold Pk; omega
  have a_cov : ∀ j ≤ R, ∃ t, ccnt s t = j := by
    intro j hj
    obtain ⟨u, -, hu⟩ := ccnt_ivt s m j hj
    exact ⟨u, hu⟩
  by_cases hII : IIk k s
  · -- the core itself
    have hv : SeqOK n k R c := by
      refine ⟨c_mono, fun t h => c_clamp t h, c_bd, fun j hj hjk => ?_⟩
      obtain ⟨t, ht⟩ := hs.2.2.2 j hj hjk
      exact ⟨ccnt s t, by rw [c_cnt]; exact ht⟩
    have hfk : fk k c = Pk k s := fk_eq_of hkn hv _ hcl
    refine ⟨R, c, ccnt s, hv, c_nd, ?_, fun u w h => ccnt_mono s h, cR,
      fun t h => ccnt_const s hs.2.1 h, fun j hj _ => a_cov j hj, fun t => (c_cnt t).symm⟩
    refine ⟨?_, ?_⟩
    · rw [hfk, cP]; exact hII.1
    · rw [hfk, cP, cP1]; exact hII.2
  · -- insert the vertex `(k, c)` at position `P`
    set p := Pk k s with hpdef
    let v : ℕ → ℕ × Bool := fun i =>
      if min i (R+1) < p then c (min i (R+1)) else if min i (R+1) = p then (k, (c (p-1)).2)
      else c (min i (R+1) - 1)
    have v_lt : ∀ i, i < p → v i = c i := by
      intro i hi
      show (if min i (R+1) < p then c (min i (R+1)) else _) = c i
      rw [if_pos (by omega), Nat.min_eq_left (by omega)]
    have v_eq : v p = (k, (c (p-1)).2) := by
      show (if min p (R+1) < p then c (min p (R+1)) else if min p (R+1) = p then (k, (c (p-1)).2)
        else c (min p (R+1) - 1)) = _
      rw [Nat.min_eq_left (by omega), if_neg (by omega), if_pos rfl]
    have v_gt : ∀ i, p < i → i ≤ R + 1 → v i = c (i - 1) := by
      intro i hi hiR
      show (if min i (R+1) < p then c (min i (R+1)) else if min i (R+1) = p then (k, (c (p-1)).2)
        else c (min i (R+1) - 1)) = _
      rw [Nat.min_eq_left hiR, if_neg (by omega), if_neg (by omega)]
    have v_clamp : ∀ i, R + 1 ≤ i → v i = v (R+1) := by
      intro i hi
      show (if min i (R+1) < p then c (min i (R+1)) else if min i (R+1) = p then (k, (c (p-1)).2)
        else c (min i (R+1) - 1)) = (if min (R+1) (R+1) < p then c (min (R+1) (R+1)) else
        if min (R+1) (R+1) = p then (k, (c (p-1)).2) else c (min (R+1) (R+1) - 1))
      rw [Nat.min_eq_right hi, Nat.min_self]
    have vb : ∀ i, i ≤ R + 1 → ((v i).1 < k ↔ i < p) ∧ (p ≤ i → k ≤ (v i).1) := by
      intro i hi
      rcases lt_trichotomy i p with h | h | h
      · rw [v_lt i h]; have := (hcl i).2 h; omega
      · subst h; rw [v_eq]; omega
      · rw [v_gt i h hi]
        have : ¬ (c (i-1)).1 < k := fun h2 => by have := (hcl _).1 h2; omega
        omega
    have v_mono : ∀ i j, i ≤ j → (v i).1 ≤ (v j).1 := by
      have aux : ∀ i j, i ≤ j → j ≤ R + 1 → (v i).1 ≤ (v j).1 := by
        intro i j hij hj
        rcases lt_trichotomy i p with h1 | h1 | h1 <;> rcases lt_trichotomy j p with h2 | h2 | h2
        · rw [v_lt i h1, v_lt j h2]; exact c_mono i j hij
        · have := (vb i (by omega)).1.2 h1; have := (vb j hj).2 (by omega); omega
        · have := (vb i (by omega)).1.2 h1; have := (vb j hj).2 (by omega); omega
        · omega
        · subst h1; subst h2; exact le_rfl
        · rw [h1, v_eq]; exact (vb j hj).2 (by omega)
        · omega
        · omega
        · rw [v_gt i h1 (by omega), v_gt j h2 hj]; exact c_mono _ _ (by omega)
      intro i j hij
      rcases Nat.le_total j (R+1) with h | h
      · exact aux i j hij h
      · rw [v_clamp j h]
        rcases Nat.le_total i (R+1) with h' | h'
        · exact aux i (R+1) h' le_rfl
        · rw [v_clamp i h']
    have v_bd : ∀ i, (v i).1 ≤ n := by
      intro i
      rcases Nat.le_total i (R+1) with h | h
      · rcases lt_trichotomy i p with h1 | h1 | h1
        · rw [v_lt i h1]; exact c_bd _
        · subst h1; rw [v_eq]; omega
        · rw [v_gt i h1 h]; exact c_bd _
      · rw [v_clamp i h]
        rw [v_gt (R+1) (by omega) le_rfl]; exact c_bd _
    let a : ℕ → ℕ := fun t => ccnt s t + if p ≤ ccnt s t then 1 else 0
    have sa : ∀ t, s t = v (a t) := by
      intro t
      have := cR t
      by_cases h : p ≤ ccnt s t
      · show s t = v (ccnt s t + if p ≤ ccnt s t then 1 else 0)
        rw [if_pos h, v_gt _ (by omega) (by omega), Nat.add_sub_cancel, c_cnt]
      · show s t = v (ccnt s t + if p ≤ ccnt s t then 1 else 0)
        rw [if_neg h, add_zero, v_lt _ (by omega), c_cnt]
    have hv : SeqOK n k (R+1) v := by
      refine ⟨v_mono, v_clamp, v_bd, fun j hj hjk => ?_⟩
      obtain ⟨t, ht⟩ := hs.2.2.2 j hj hjk
      exact ⟨a t, by rw [← sa]; exact ht⟩
    have hfk : fk k v = p := fk_eq_of hkn hv p (fun i => by
      rcases Nat.le_total i (R+1) with h | h
      · exact (vb i h).1
      · rw [v_clamp i h]; have := (vb (R+1) le_rfl).1; constructor
        · intro h2; have := this.1 h2; omega
        · intro h2; omega)
    refine ⟨R + 1, v, a, hv, ?_, ?_, ?_, ?_, ?_, ?_, sa⟩
    · intro i hi
      rcases lt_trichotomy (i+1) p with h | h | h
      · rw [v_lt i (by omega), v_lt (i+1) h]; exact c_nd i (by omega)
      · rw [v_lt i (by omega), show i + 1 = p from h, v_eq]
        intro he
        have := (hcl i).2 (by omega)
        rw [he] at this; simp at this
      · rcases Nat.lt_or_ge p i with h2 | h2
        · rw [v_gt i h2 (by omega), v_gt (i+1) (by omega) (by omega), Nat.add_sub_cancel]
          have := c_nd (i - 1) (by omega)
          rwa [show i - 1 + 1 = i by omega] at this
        · have hip : i = p := by omega
          subst hip
          rw [v_eq, v_gt (p+1) (by omega) (by omega), Nat.add_sub_cancel, cP]
          intro he
          apply hII
          refine ⟨?_, ?_⟩
          · rw [← he]
          · rw [← he, ← cP1]
    · refine ⟨?_, ?_⟩
      · rw [hfk, v_eq]
      · rw [hfk, v_eq, v_lt (p-1) (by omega)]
    · intro u w h
      show ccnt s u + (if p ≤ ccnt s u then 1 else 0) ≤ ccnt s w + (if p ≤ ccnt s w then 1 else 0)
      have := ccnt_mono s h
      split_ifs <;> omega
    · intro t
      show ccnt s t + (if p ≤ ccnt s t then 1 else 0) ≤ R + 1
      have := cR t
      split_ifs <;> omega
    · intro t h
      show ccnt s t + (if p ≤ ccnt s t then 1 else 0) = ccnt s m + (if p ≤ ccnt s m then 1 else 0)
      rw [ccnt_const s hs.2.1 h]
    · intro j hj hjp
      rw [hfk] at hjp
      rcases Nat.lt_or_ge j p with h | h
      · obtain ⟨t, ht⟩ := a_cov j (by omega)
        refine ⟨t, ?_⟩
        show ccnt s t + (if p ≤ ccnt s t then 1 else 0) = j
        rw [ht, if_neg (by omega)]; rfl
      · obtain ⟨t, ht⟩ := a_cov (j - 1) (by omega)
        refine ⟨t, ?_⟩
        show ccnt s t + (if p ≤ ccnt s t then 1 else 0) = j
        rw [ht, if_pos (by omega)]; omega

end seqk4

/-! ## Gluing: the filtration of `Δⁿ × J` relative to `Λⁿ_k × J ∪ Δⁿ × ∂J` -/

def cl (m t : ℕ) : Fin (m+1) := ⟨min t m, by omega⟩

theorem cl_val {m : ℕ} (x : Fin (m+1)) : cl m x.val = x :=
  Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ x.isLt))

theorem cl_le {m t t' : ℕ} (h : t ≤ t') : cl m t ≤ cl m t' := by
  show min t m ≤ min t' m; omega

def sqy {n m : ℕ} (y : (YJ n).obj m) (t : ℕ) : ℕ × Bool :=
  ((y.1.toFun (cl m t)).val, y.2.obj (cl m t))

def aof {m' m : ℕ} (α : MonoMap m' m) (t : ℕ) : ℕ := (α.toFun (cl m' t)).val

theorem aof_mono {m' m : ℕ} (α : MonoMap m' m) : ∀ u v, u ≤ v → aof α u ≤ aof α v :=
  fun _ _ h => α.monotone (cl_le h)

theorem aof_le {m' m : ℕ} (α : MonoMap m' m) (t : ℕ) : aof α t ≤ m :=
  Nat.le_of_lt_succ (α.toFun _).isLt

theorem aof_const {m' m : ℕ} (α : MonoMap m' m) : ∀ t, m' ≤ t → aof α t = aof α m' := by
  intro t h
  unfold aof
  rw [show cl m' t = cl m' m' from Fin.ext (by show min t m' = min m' m'; omega)]

theorem aof_val {m' m : ℕ} (α : MonoMap m' m) (i : Fin (m'+1)) : aof α i.val = (α.toFun i).val := by
  unfold aof; rw [cl_val]

theorem sqy_map {n m' m : ℕ} (α : MonoMap m' m) (y : (YJ n).obj m) :
    sqy ((YJ n).map α y) = fun t => sqy y (aof α t) := by
  funext t
  show (((y.1.toFun (α.toFun (cl m' t))).val, y.2.obj (α.toFun (cl m' t))) : ℕ × Bool) =
    ((y.1.toFun (cl m (α.toFun (cl m' t)).val)).val, y.2.obj (cl m (α.toFun (cl m' t)).val))
  rw [cl_val]; rfl

theorem sqy_val {n m : ℕ} (y : (YJ n).obj m) (i : Fin (m+1)) :
    sqy y i.val = ((y.1.toFun i).val, y.2.obj i) := by
  unfold sqy; rw [cl_val]; rfl

theorem sqy_ext {n m : ℕ} (y y' : (YJ n).obj m) (h : ∀ t, sqy y t = sqy y' t) : y = y' := by
  refine Prod.ext (monoMap_ext _ _ (fun i => Fin.ext ?_)) (ns_ext isoCat_sub _ _ (fun i => ?_))
  · have := congrArg Prod.fst (h i.val)
    rw [sqy_val, sqy_val] at this
    exact this
  · have := congrArg Prod.snd (h i.val)
    rw [sqy_val, sqy_val] at this
    exact this

theorem cl_zero (m : ℕ) : cl m 0 = 0 := Fin.ext (Nat.zero_min m)

theorem sqy_ok {n : ℕ} (k : Fin (n+1)) {m : ℕ} (y : (YJ n).obj m) (hy : ¬ (horn n k).mem y.1) :
    SeqOK n k.val m (sqy y) := by
  refine ⟨fun t t' h => y.1.monotone (cl_le h), fun t h => ?_, fun t => Nat.le_of_lt_succ (y.1.toFun _).isLt,
    fun j hj hjk => ?_⟩
  · unfold sqy
    rw [show cl m t = cl m m from Fin.ext (by show min t m = min m m; omega)]
  · by_contra hc
    apply hy
    refine ⟨⟨j, by omega⟩, fun h => hjk (congrArg Fin.val h), fun i hi => hc ⟨i.val, ?_⟩⟩
    rw [sqy_val, hi]

theorem not_AJ {n : ℕ} (k : Fin (n+1)) {m : ℕ} (y : (YJ n).obj m) :
    ¬ (AJ n k).mem y ↔ ¬ (horn n k).mem y.1 ∧ ∃ t, (sqy y t).2 ≠ (sqy y 0).2 := by
  constructor
  · intro h
    refine ⟨fun h2 => h (Or.inl h2), ?_⟩
    by_contra hc
    apply h
    refine Or.inr (fun t => ?_)
    by_contra h3
    apply hc
    refine ⟨t.val, ?_⟩
    rw [sqy_val]
    show y.2.obj t ≠ y.2.obj (cl m 0)
    rw [cl_zero]; exact h3
  · rintro ⟨h1, t, ht⟩ (h | h)
    · exact h1 h
    · apply ht
      show y.2.obj (cl m t) = y.2.obj (cl m 0)
      rw [h, h (cl m 0)]

noncomputable def rhoY {n : ℕ} (k : Fin (n+1)) {m : ℕ} (y : (YJ n).obj m) : ℕ := rho k.val (sqy y) m

theorem rhoY_map {n : ℕ} (k : Fin (n+1)) (hk0 : 0 < k.val) (hkn : k.val < n) {m' m : ℕ}
    (α : MonoMap m' m) (y : (YJ n).obj m) (hy : ¬ (AJ n k).mem ((YJ n).map α y)) :
    rhoY k ((YJ n).map α y) ≤ rhoY k y := by
  have h1 := ((not_AJ k _).1 hy).1
  have h2 : ¬ (horn n k).mem y.1 := fun h => h1 ((horn n k).closed α h)
  have hs := sqy_ok k y h2
  have hs' := sqy_ok k _ h1
  rw [sqy_map] at hs'
  unfold rhoY
  rw [sqy_map]
  exact rho_comp hk0 hkn hs (aof α) (aof_mono α) (aof_le α) (aof_const α) hs'.2.2.2

def Stg (n : ℕ) (k : Fin (n+1)) (hk0 : 0 < k.val) (hkn : k.val < n) (r : ℕ) : SubSSet (YJ n) where
  mem := fun y => (AJ n k).mem y ∨ rhoY k y < r
  closed := fun {m' m} α {y} h => by
    by_cases hA : (AJ n k).mem ((YJ n).map α y)
    · exact Or.inl hA
    · refine Or.inr ?_
      rcases h with h | h
      · exact absurd ((AJ n k).closed α h) hA
      · exact lt_of_le_of_lt (rhoY_map k hk0 hkn α y hA) h

def GoodY {n : ℕ} (k : Fin (n+1)) {N : ℕ} (σ : (YJ n).obj N) : Prop :=
  ¬ (AJ n k).mem σ ∧ NonDeg N (sqy σ) ∧ IIk k.val (sqy σ)

def Idx (n : ℕ) (k : Fin (n+1)) (r : ℕ) : Type :=
  { q : Σ N, (YJ n).obj N // GoodY k q.2 ∧ rhoY k q.2 = r }

theorem good_ok {n : ℕ} (k : Fin (n+1)) {N : ℕ} {σ : (YJ n).obj N} (h : GoodY k σ) :
    SeqOK n k.val N (sqy σ) :=
  sqy_ok k σ ((not_AJ k σ).1 h.1).1

theorem nonhorn_cov {N m' : ℕ} (p : Fin (N+1)) (α : MonoMap m' N) (hα : ¬ (horn N p).mem α) :
    ∀ j ≤ N, j ≠ p.val → ∃ t, aof α t = j := by
  intro j hj hjp
  by_contra hc
  apply hα
  refine ⟨⟨j, by omega⟩, fun h => hjp (by rw [← h]), fun i hi => hc ⟨i.val, ?_⟩⟩
  rw [aof_val, hi]

theorem horn_miss {N m' : ℕ} (p : Fin (N+1)) (α : MonoMap m' N) (hα : (horn N p).mem α) :
    ∃ j ≤ N, j ≠ p.val ∧ ∀ t, aof α t ≠ j := by
  obtain ⟨j, hjp, hj⟩ := hα
  refine ⟨j.val, Nat.le_of_lt_succ j.isLt, fun h => hjp (Fin.ext h), fun t ht => hj (cl m' t) ?_⟩
  exact Fin.ext ht

/-- simplices from sequences -/
def mkY {n : ℕ} (N : ℕ) (v : ℕ → ℕ × Bool) (hm : ∀ i j, i ≤ j → (v i).1 ≤ (v j).1)
    (hb : ∀ i, (v i).1 ≤ n) : (YJ n).obj N :=
  (⟨fun i => ⟨(v i.val).1, Nat.lt_succ_of_le (hb _)⟩, fun h => hm _ _ h⟩, wMk (fun i => (v i.val).2))

theorem sqy_mkY {n : ℕ} (N : ℕ) (v : ℕ → ℕ × Bool) (hm : ∀ i j, i ≤ j → (v i).1 ≤ (v j).1)
    (hb : ∀ i, (v i).1 ≤ n) (hc : ∀ t, N ≤ t → v t = v N) : sqy (mkY N v hm hb) = v := by
  funext t
  show ((v (min t N)).1, (v (min t N)).2) = v t
  rcases Nat.le_total t N with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, hc t h]

def mkA {m N : ℕ} (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N) : MonoMap m N where
  toFun := fun t => ⟨a t.val, Nat.lt_succ_of_le (haN _)⟩
  monotone := fun h => ha _ _ h

theorem aof_mkA {m N : ℕ} (a : ℕ → ℕ) (ha : ∀ u v, u ≤ v → a u ≤ a v) (haN : ∀ t, a t ≤ N)
    (t : ℕ) : aof (mkA (m := m) a ha haN) t = a (min t m) := rfl

theorem stg_step (n : ℕ) (k : Fin (n+1)) (hk0 : 0 < k.val) (hkn : k.val < n) (r : ℕ) :
    RelLift (Stg n k hk0 hkn r) (Stg n k hk0 hkn (r+1)) := by
  refine relLift_par (Stg n k hk0 hkn r) (Stg n k hk0 hkn (r+1)) (ι := Idx n k r)
    (fun i => i.1.1)
    (fun i => ⟨fk k.val (sqy i.1.2), by have := nd_p_lt hkn (good_ok k i.2.1) i.2.1.2.2; omega⟩)
    (fun i => fk_pos hk0 hkn (good_ok k i.2.1))
    (fun i => nd_p_lt hkn (good_ok k i.2.1) i.2.1.2.2)
    (fun i => i.1.2) ?_ ?_ ?_
  · -- h1
    rintro ⟨⟨N, σ⟩, hg, hr⟩ m' α
    change GoodY k σ at hg
    change rhoY k σ = r at hr
    change (Stg n k hk0 hkn r).mem ((YJ n).map α σ) ↔ (horn N ⟨fk k.val (sqy σ), _⟩).mem α
    have hs := good_ok k hg
    have hnd := hg.2.1
    have hII := hg.2.2
    constructor
    · intro hmem
      by_contra hα
      have hcov := nonhorn_cov (N := N) _ α hα
      have aN := aof_le α
      rcases hmem with hA | hlt
      · -- the image is not in `AJ`
        have c1 := nh_cov hkn hs hII (aof α) hcov
        have hnot : ¬ (AJ n k).mem ((YJ n).map α σ) := by
          rw [not_AJ, sqy_map]
          refine ⟨?_, ?_⟩
          · have := sqy_ok k σ ((not_AJ k σ).1 hg.1).1
            intro hh
            obtain ⟨j, hjk, hj⟩ := hh
            obtain ⟨t, ht⟩ := c1 j.val (Nat.le_of_lt_succ j.isLt) (fun h => hjk (Fin.ext h))
            apply hj (cl m' t)
            apply Fin.ext
            have e := congrArg Prod.fst (congrFun (sqy_map α σ) t)
            rw [← ht]
            exact e
          · obtain ⟨t, ht⟩ := ((not_AJ k σ).1 hg.1).2
            have a0 := nh_a0 hk0 hkn hs (aof α) (aof_mono α) hcov
            have pN := nd_p_lt hkn hs hII
            have p1 := fk_pos hk0 hkn hs
            -- find a vertex `i ≠ p`, `i ≤ N` with a different label
            have : ∃ i, i ≤ N ∧ i ≠ fk k.val (sqy σ) ∧ (sqy σ i).2 ≠ (sqy σ 0).2 := by
              have ht' : ∃ i, i ≤ N ∧ (sqy σ i).2 ≠ (sqy σ 0).2 := by
                rcases Nat.le_total t N with h | h
                · exact ⟨t, h, ht⟩
                · exact ⟨N, le_rfl, by rw [← hs.2.1 t h]; exact ht⟩
              obtain ⟨i, hi, hi2⟩ := ht'
              by_cases hip : i = fk k.val (sqy σ)
              · refine ⟨fk k.val (sqy σ) - 1, by omega, by omega, ?_⟩
                rw [← hII.2, ← hip]; exact hi2
              · exact ⟨i, hi, hip, hi2⟩
            obtain ⟨i, hi, hip, hi2⟩ := this
            obtain ⟨t', ht'⟩ := hcov i hi hip
            refine ⟨t', ?_⟩
            show (sqy σ (aof α t')).2 ≠ (sqy σ (aof α 0)).2
            rw [ht', a0]; exact hi2
        exact hnot hA
      · have := nh_rho hk0 hkn hs hnd hII (aof α) (aof_mono α) aN (aof_const α) hcov
        unfold rhoY at hlt hr
        rw [sqy_map] at hlt
        omega
    · intro hα
      by_cases hA : (AJ n k).mem ((YJ n).map α σ)
      · exact Or.inl hA
      · refine Or.inr ?_
        obtain ⟨j, hjN, hjp, hj⟩ := horn_miss (N := N) _ α hα
        have hs' := sqy_ok k _ ((not_AJ k _).1 hA).1
        rw [sqy_map] at hs'
        have := nh_horn hk0 hkn hs hnd hII (aof α) (aof_mono α) (aof_le α) (aof_const α) j hjN hjp hj
          hs'.2.2.2
        unfold rhoY at hr ⊢
        rw [sqy_map]
        omega
  · -- h2
    rintro ⟨⟨N1, σ1⟩, hg1, hr1⟩ ⟨⟨N2, σ2⟩, hg2, hr2⟩ m' α β hα hβ he
    change GoodY k σ1 at hg1
    change rhoY k σ1 = r at hr1
    change GoodY k σ2 at hg2
    change rhoY k σ2 = r at hr2
    change (YJ n).map α σ1 = (YJ n).map β σ2 at he
    have hs1 := good_ok k hg1
    have hs2 := good_ok k hg2
    have e : ∀ t, sqy σ1 (aof α t) = sqy σ2 (aof β t) := by
      intro t
      have := congrFun (congrArg sqy he) t
      rw [sqy_map, sqy_map] at this
      exact this
    unfold rhoY at hr1 hr2
    obtain ⟨hN, ha, hsq⟩ := nh_inj hk0 hkn hs1 hg1.2.1 hg1.2.2 hs2 hg2.2.1 hg2.2.2 (hr1.trans hr2.symm)
      (aof α) (aof_mono α) (aof_le α) (aof_const α) (nonhorn_cov _ α hα)
      (aof β) (aof_mono β) (aof_le β) (aof_const β) (nonhorn_cov _ β hβ) e
    subst hN
    have hσ : σ1 = σ2 := sqy_ext _ _ hsq
    subst hσ
    refine ⟨rfl, ?_⟩
    apply monoMap_ext
    intro i
    apply Fin.ext
    rw [← aof_val, ← aof_val]
    exact ha i.val
  · -- h3
    intro m x
    constructor
    · rintro (hA | hlt)
      · exact Or.inl (Or.inl hA)
      · by_cases hlt' : rhoY k x < r
        · exact Or.inl (Or.inr hlt')
        · by_cases hA : (AJ n k).mem x
          · exact Or.inl (Or.inl hA)
          · refine Or.inr ?_
            have hrx : rhoY k x = r := by omega
            obtain ⟨hh, hw⟩ := (not_AJ k x).1 hA
            have hs := sqy_ok k x hh
            obtain ⟨N, v, a, hv, hnd, hII, ha, haN, hac, hcov, hsa⟩ := seq_core hk0 hkn hs
            let σ := mkY N v hv.1 hv.2.2.1
            have hsσ : sqy σ = v := sqy_mkY N v hv.1 hv.2.2.1 hv.2.1
            let α : MonoMap m N := mkA a ha haN
            have hx : x = (YJ n).map α σ := by
              apply sqy_ext
              intro t
              rw [sqy_map, hsσ]
              show sqy x t = v (aof α t)
              rw [aof_mkA, ← hsa]
              unfold sqy
              rw [show cl m t = cl m (min t m) from Fin.ext (by show min t m = min (min t m) m; omega)]
            have hgood : GoodY k σ := by
              refine ⟨?_, ?_, ?_⟩
              · rw [not_AJ, hsσ]
                refine ⟨?_, ?_⟩
                · rintro ⟨j, hjk, hj⟩
                  obtain ⟨t, ht⟩ := hv.2.2.2 j.val (Nat.le_of_lt_succ j.isLt) (fun h => hjk (Fin.ext h))
                  apply hj (cl N t)
                  apply Fin.ext
                  have := congrArg Prod.fst (congrFun hsσ t)
                  rw [← ht, ← this]
                  rfl
                · obtain ⟨t, ht⟩ := hw
                  refine ⟨a t, ?_⟩
                  have a0 : a 0 = 0 := by
                    obtain ⟨u, hu⟩ := hcov 0 (Nat.zero_le _) (by have := fk_pos hk0 hkn hv; omega)
                    have := ha 0 u (Nat.zero_le _); omega
                  have e0 : v 0 = sqy x 0 := by rw [hsa 0, a0]
                  rw [e0, ← hsa t]
                  exact ht
              · rw [hsσ]; exact hnd
              · rw [hsσ]; exact hII
            have hrσ : rhoY k σ = r := by
              rw [← hrx]
              unfold rhoY
              rw [hsσ]
              have := nh_rho hk0 hkn hv hnd hII a ha haN hac hcov
              rw [← this]
              congr 1
              funext t
              exact (hsa t).symm
            exact ⟨⟨⟨N, σ⟩, hgood, hrσ⟩, α, hx⟩
    · rintro (h | ⟨⟨⟨N, σ⟩, hg, hr⟩, α, hx⟩)
      all_goals try change rhoY k σ = r at hr
      all_goals try change x = (YJ n).map α σ at hx
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · by_cases hA : (AJ n k).mem x
        · exact Or.inl hA
        · refine Or.inr ?_
          subst hx
          have := rhoY_map k hk0 hkn α σ hA
          omega

theorem core_rel (n : Nat) (k : Fin (n+1)) (hk0 : 0 < k.val) (hkn : k.val < n) :
    RelLift (AJ n k) (SubSSet.top (YJ n)) := by
  have e : Stg n k hk0 hkn 0 = AJ n k := by
    apply subSSet_ext
    intro m x
    show (AJ n k).mem x ∨ rhoY k x < 0 ↔ (AJ n k).mem x
    constructor
    · rintro (h | h)
      · exact h
      · omega
    · exact Or.inl
  rw [← e]
  exact relLift_omega (Stg n k hk0 hkn) _ (stg_step n k hk0 hkn)
    (fun x => ⟨fun _ => ⟨rhoY k x + 1, Or.inr (by omega)⟩, fun _ => trivial⟩)
def selQ {Q : SSet} {m : Nat} (c : Bool) (q : (prodSSet Q Q).obj m) : Q.obj m :=
  if c then q.2 else q.1

theorem selQ_map {Q : SSet} {m n : Nat} (c : Bool) (α : MonoMap m n) (q : (prodSSet Q Q).obj n) :
    selQ c ((prodSSet Q Q).map α q) = Q.map α (selQ c q) := by
  cases c <;> rfl

theorem const_eq {m : Nat} (w : walkingIso.obj m) (h : ∀ t, w.obj t = w.obj 0) :
    w = constWalkingIso (w.obj 0) m :=
  ns_ext isoCat_sub _ _ h

theorem selQ_pQ {Q : SSet} {m : Nat} (F : (QJ Q).obj m) (c : Bool) :
    selQ c ((pQ Q).toFun F) = F.toFun (MonoMap.id m, constWalkingIso c m) := by
  cases c <;> rfl

open Classical in
noncomputable def fAJ {Q : SSet} {n : Nat} (k : Fin (n+1)) (f : SSetHom (horn n k).toSSet (QJ Q))
    (g : SSetHom (stdSimplex n) (prodSSet Q Q)) {m : Nat} (y : (AJ n k).toSSet.obj m) : Q.obj m :=
  if hβ : (horn n k).mem y.1.1 then (f.toFun ⟨y.1.1, hβ⟩).toFun (MonoMap.id m, y.1.2)
  else selQ (y.1.2.obj 0) (g.toFun y.1.1)

theorem fAJ_const {Q : SSet} {n : Nat} (k : Fin (n+1)) (f : SSetHom (horn n k).toSSet (QJ Q))
    (g : SSetHom (stdSimplex n) (prodSSet Q Q)) (hfg : (pQ Q).comp f = g.comp (horn n k).incl)
    {m : Nat} (y : (AJ n k).toSSet.obj m) (hc : ∀ t, y.1.2.obj t = y.1.2.obj 0) :
    fAJ k f g y = selQ (y.1.2.obj 0) (g.toFun y.1.1) := by
  unfold fAJ
  split_ifs with hβ
  · have e := congrFun (congrArg (fun F => SSetHom.toFun F (n := m)) hfg) ⟨y.1.1, hβ⟩
    have e2 : selQ (y.1.2.obj 0) ((pQ Q).toFun (f.toFun ⟨y.1.1, hβ⟩)) =
        selQ (y.1.2.obj 0) (g.toFun y.1.1) := congrArg (selQ _) e
    refine Eq.trans ?_ ((selQ_pQ _ _).symm.trans e2)
    exact congrArg (fun w => (f.toFun ⟨y.1.1, hβ⟩).toFun (MonoMap.id m, w)) (const_eq y.1.2 hc)
  · rfl

theorem fAJ_horn {Q : SSet} {n : Nat} (k : Fin (n+1)) (f : SSetHom (horn n k).toSSet (QJ Q))
    (g : SSetHom (stdSimplex n) (prodSSet Q Q))
    {m : Nat} (y : (AJ n k).toSSet.obj m) (hβ : (horn n k).mem y.1.1) :
    fAJ k f g y = (f.toFun ⟨y.1.1, hβ⟩).toFun (MonoMap.id m, y.1.2) := by
  unfold fAJ
  rw [dif_pos hβ]

noncomputable def fAJhom {Q : SSet} {n : Nat} (k : Fin (n+1)) (f : SSetHom (horn n k).toSSet (QJ Q))
    (g : SSetHom (stdSimplex n) (prodSSet Q Q)) (hfg : (pQ Q).comp f = g.comp (horn n k).incl) :
    SSetHom (AJ n k).toSSet Q where
  toFun := fun y => fAJ k f g y
  naturality := by
    intro a b α y
    by_cases hβ : (horn n k).mem y.1.1
    · have hβ' : (horn n k).mem ((AJ n k).toSSet.map α y).1.1 := (horn n k).closed α hβ
      rw [fAJ_horn k f g _ hβ', fAJ_horn k f g _ hβ]
      have e := f.naturality α ⟨y.1.1, hβ⟩
      have e2 : ((horn n k).toSSet.map α ⟨y.1.1, hβ⟩) = ⟨((AJ n k).toSSet.map α y).1.1, hβ'⟩ := rfl
      rw [← e2, e]
      exact ((f.toFun ⟨y.1.1, hβ⟩).naturality α (MonoMap.id b, y.1.2))
    · have hc : ∀ t, y.1.2.obj t = y.1.2.obj 0 := y.2.resolve_left hβ
      have hc' : ∀ t, ((AJ n k).toSSet.map α y).1.2.obj t = ((AJ n k).toSSet.map α y).1.2.obj 0 :=
        fun t => (hc _).trans (hc _).symm
      rw [fAJ_const k f g hfg _ hc', fAJ_const k f g hfg _ hc]
      have e0 : ((AJ n k).toSSet.map α y).1.2.obj 0 = y.1.2.obj 0 := hc _
      rw [e0]
      exact (congrArg (selQ _) (g.naturality α y.1.1)).trans (selQ_map _ _ _)

theorem pQ_inner (Q : SSet) (hQ : IsQuasicat Q) : IsInnerFibration (pQ Q) := by
  intro n k hk0 hkn f g hfg
  obtain ⟨G, G1, G2⟩ := (core_rel n k hk0 hkn).2 Q (stdSimplex 0) (terminalHom Q) hQ
    (fAJhom k f g hfg) (terminalHom _) (SSetHom.ext' _ _ (fun _ _ => rfl))
  let h : SSetHom (stdSimplex n) (QJ Q) :=
    { toFun := fun {m} β =>
        { toFun := fun {l} y => G.toFun ⟨(β.comp y.1, y.2), trivial⟩
          naturality := fun α y => G.naturality α ⟨(β.comp y.1, y.2), trivial⟩ }
      naturality := fun α β => SSetHom.ext' _ _ (fun _ _ => rfl) }
  refine ⟨h, ?_, ?_⟩
  · apply SSetHom.ext'
    intro m β
    apply SSetHom.ext'
    intro l y
    show G.toFun ⟨(β.1.comp y.1, y.2), trivial⟩ = (f.toFun β).toFun y
    have hmem : (horn n k).mem (β.1.comp y.1) := (horn n k).closed y.1 β.2
    rw [G1 (β.1.comp y.1, y.2) (Or.inl hmem) trivial]
    show fAJ k f g ⟨(β.1.comp y.1, y.2), Or.inl hmem⟩ = _
    refine (fAJ_horn k f g ⟨(β.1.comp y.1, y.2), Or.inl hmem⟩ hmem).trans ?_
    have e := f.naturality y.1 β
    exact congrArg (fun F : (QJ Q).obj l => F.toFun (MonoMap.id l, y.2)) e
  · apply SSetHom.ext'
    intro m β
    have hA : ∀ c : Bool, (AJ n k).mem ((β.comp (MonoMap.id m), constWalkingIso c m) : (YJ n).obj m) :=
      fun c => Or.inr (fun _ => rfl)
    have e : ∀ c : Bool, (h.toFun β).toFun (MonoMap.id m, constWalkingIso c m) = selQ c (g.toFun β) := by
      intro c
      show G.toFun ⟨(β.comp (MonoMap.id m), constWalkingIso c m), trivial⟩ = _
      rw [G1 _ (hA c) trivial]
      exact (fAJ_const k f g hfg ⟨(β.comp (MonoMap.id m), constWalkingIso c m), hA c⟩
        (fun _ => rfl)).trans rfl
    show ((h.toFun β).toFun (MonoMap.id m, constWalkingIso false m),
      (h.toFun β).toFun (MonoMap.id m, constWalkingIso true m)) = g.toFun β
    rw [e false, e true]
    rfl

/-! ## Lifting homotopies along inner anodyne maps -/

theorem homot_lift {X Y : SSet} (i : SSetHom X Y) (hi : IsInnerAnodyne i) (Q : SSet) (hQ : IsQuasicat Q)
    (h h' : SSetHom Y Q) (hh : JoyalHomotopic (h.comp i) (h'.comp i)) : JoyalHomotopic h h' := by
  obtain ⟨H, H0, H1⟩ := hh
  let top : SSetHom X (QJ Q) :=
    { toFun := fun {m} x =>
        { toFun := fun {l} y => H.toFun (X.map y.1 x, y.2)
          naturality := by
            intro a b α y
            exact (congrArg (fun z => H.toFun (z, walkingIso.map α y.2)) (X.map_comp α y.1 x)).trans
              (H.naturality α (X.map y.1 x, y.2)) }
      naturality := by
        intro a b α x
        apply SSetHom.ext'
        intro l y
        exact congrArg (fun z => H.toFun (z, y.2)) (X.map_comp y.1 α x).symm }
  let bot : SSetHom Y (prodSSet Q Q) :=
    { toFun := fun y => (h.toFun y, h'.toFun y)
      naturality := fun α y => Prod.ext (h.naturality α y) (h'.naturality α y) }
  have hc : (pQ Q).comp top = bot.comp i := by
    apply SSetHom.ext'
    intro m x
    show (H.toFun (X.map (MonoMap.id m) x, constWalkingIso false m),
      H.toFun (X.map (MonoMap.id m) x, constWalkingIso true m)) = (h.toFun (i.toFun x), h'.toFun (i.toFun x))
    rw [X.map_id, H0, H1]
    rfl
  obtain ⟨L, _, L2⟩ := hi _ _ (pQ Q) (pQ_inner Q hQ) top bot hc
  have hL : ∀ {m : Nat} (y : Y.obj m), (pQ Q).toFun (L.toFun y) = (h.toFun y, h'.toFun y) := by
    intro m y
    exact congrFun (congrArg (fun F => SSetHom.toFun F (n := m)) L2) y
  refine ⟨{ toFun := fun {m} y => (L.toFun y.1).toFun (MonoMap.id m, y.2)
            naturality := ?_ }, ?_, ?_⟩
  · intro a b α y
    show (L.toFun (Y.map α y.1)).toFun (MonoMap.id a, walkingIso.map α y.2) = _
    rw [L.naturality α y.1]
    exact (L.toFun y.1).naturality α (MonoMap.id b, y.2)
  · intro m y
    exact congrArg Prod.fst (hL y)
  · intro m y
    exact congrArg Prod.snd (hL y)

theorem homot_refl {X Q : SSet} (g : SSetHom X Q) : JoyalHomotopic g g :=
  ⟨{ toFun := fun y => g.toFun y.1, naturality := fun α y => g.naturality α y.1 },
    fun _ => rfl, fun _ => rfl⟩

theorem part1_inj_gen {X Y : SSet} (i : SSetHom X Y) (hi : IsInnerAnodyne i) (Q : SSet) (hQ : IsQuasicat Q)
    (g g' : SSetHom X Q) (h : JoyalEquivRel g g') :
    ∀ f₁ f₂ : SSetHom Y Q, f₁.comp i = g → f₂.comp i = g' → JoyalEquivRel f₁ f₂ := by
  induction h with
  | refl =>
    intro f₁ f₂ h1 h2
    refine JoyalEquivRel.step (JoyalEquivRel.refl f₁) (homot_lift i hi Q hQ f₁ f₂ ?_)
    rw [h1, h2]
    exact homot_refl _
  | step hfg hgh ih =>
    intro f₁ f₂ h1 h2
    obtain ⟨e, he⟩ := inner_anodyne_extend i hi Q hQ _
    refine JoyalEquivRel.step (ih f₁ e h1 he) (homot_lift i hi Q hQ e f₂ ?_)
    rw [he, h2]
    exact hgh

theorem part1_inj' {X Y : SSet} (i : SSetHom X Y) (hi : IsInnerAnodyne i) (Q : SSet) (hQ : IsQuasicat Q)
    (f₁ f₂ : SSetHom Y Q) (h : JoyalEquivRel (f₁.comp i) (f₂.comp i)) : JoyalEquivRel f₁ f₂ :=
  part1_inj_gen i hi Q hQ _ _ h f₁ f₂ rfl rfl

theorem part1_inj {X Y : SSet} (i : SSetHom X Y) (hi : IsInnerAnodyne i) (Q : SSet) (hQ : IsQuasicat Q)
    (f₁ f₂ : SSetHom Y Q) (h : JoyalEquivRel (f₁.comp i) (f₂.comp i)) : JoyalEquivRel f₁ f₂ :=
  part1_inj_gen i hi Q hQ _ _ h f₁ f₂ rfl rfl

theorem part1 (X Y : SSet) (i : SSetHom X Y) (hi : IsInnerAnodyne i) : IsJoyalEquiv i := by
  intro Q hQ
  refine ⟨fun g => ?_, fun f₁ f₂ h => part1_inj i hi Q hQ f₁ f₂ h⟩
  obtain ⟨f, hf⟩ := inner_anodyne_extend i hi Q hQ g
  exact ⟨f, hf ▸ JoyalEquivRel.refl _⟩

end OMA.S_mo_195276

theorem OMA.solution : type_of% @OMA.S_mo_195276.main := by
  open OMA.S_mo_195276 in
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro C X hX
    exact ⟨incl_mono X, innerAnodyne_of_filtration X hX, part1 _ _ _ (innerAnodyne_of_filtration X hX)⟩
  · intro n _
    exact ⟨spine_filt n, innerAnodyne_of_filtration _ (spine_filt n),
      part1 _ _ _ (innerAnodyne_of_filtration _ (spine_filt n))⟩
  · exact ⟨⟨incl_mono _, fun hm σ => boundary_surj_low hm σ⟩, not_joyal_bd⟩

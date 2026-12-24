import OMAStatements.S_mo_126941
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_126941 Relation

def lm : Term → Bool
  | .lam _ => true
  | _ => false

lemma bn a b : IsBetaNormal (.app a b) = (!lm a && IsBetaNormal a && IsBetaNormal b) := by
  cases a <;> simp [IsBetaNormal, lm]

lemma P1 t : IsBetaNormal t = true ↔ ¬ ∃ t', BetaStep t t' := by
  refine ⟨fun h ⟨_, k⟩ => by induction k <;> grind [IsBetaNormal, bn, lm], fun h => ?_⟩
  induction t with
  | var => rfl
  | lam t k => exact k fun ⟨_, k⟩ => h ⟨_, .lam k⟩
  | app a b i j =>
    have i := i fun ⟨_, k⟩ => h ⟨_, .appL k⟩
    have j := j fun ⟨_, k⟩ => h ⟨_, .appR k⟩
    cases a with
    | lam => exact (h ⟨_, .beta ..⟩).elim
    | _ => simp [IsBetaNormal, i, j]

lemma ss c t : termSize (shift 1 c t) = termSize t := by
  induction t generalizing c <;> grind [shift, termSize]

lemma P2 a b (h : EtaStep a b) : termSize b < termSize a := by
  induction h <;> grind [termSize, ss]

lemma bs c t : IsBetaNormal (shift 1 c t) = IsBetaNormal t ∧ lm (shift 1 c t) = lm t := by
  induction t generalizing c <;> grind [shift, IsBetaNormal, bn, lm]

lemma P3 a b (k : IsBetaNormal a = true) (h : EtaStep a b) : IsBetaNormal b = true := by
  induction h <;> grind [IsBetaNormal, bn, lm, bs, cases EtaStep]

def dn (c : ℕ) : Term → Term
  | .var k => if k < c then .var k else .var (k - 1)
  | .app a b => .app (dn c a) (dn c b)
  | .lam t => .lam (dn (c + 1) t)

lemma ds c t : dn c (shift 1 c t) = t ∧ freeIn c (shift 1 c t) = false := by
  induction t generalizing c <;> grind [dn, shift, freeIn]

lemma sd c t (h : freeIn c t = false) : shift 1 c (dn c t) = t := by
  induction t generalizing c <;> grind [dn, shift, freeIn]

lemma fs k c t (h : k < c) : freeIn k (shift 1 c t) = freeIn k t := by
  induction t generalizing k c <;> grind [shift, freeIn]

lemma cm k c t (h : k ≤ c) (j : freeIn k t = false) : dn k (shift 1 (c + 1) t) = shift 1 c (dn k t) := by
  induction t generalizing k c <;> grind [dn, shift, freeIn]

lemma sz c t : termSize (dn c t) = termSize t := by
  induction t generalizing c <;> grind [dn, termSize]

def el : Term → Term
  | .app u v => if v = .var 0 ∧ freeIn 0 u = false then dn 0 u else .lam (.app u v)
  | t => .lam t

def nm : Term → Term
  | .var k => .var k
  | .app a b => .app (nm a) (nm b)
  | .lam t => el (nm t)

lemma es c t : el (shift 1 (c + 1) t) = shift 1 c (el t) := by
  rcases t with _ | ⟨_, _ | _ | _⟩ | _ <;> grind [shift, el, fs, cm]

lemma ns c t : nm (shift 1 c t) = shift 1 c (nm t) := by
  induction t generalizing c <;> grind [nm, shift, es]

lemma ed t : el t = .lam t ∨ termSize (el t) < termSize t := by
  unfold el
  split <;> grind [termSize, sz]

lemma nz t : termSize (nm t) ≤ termSize t := by
  induction t <;> grind [nm, termSize, ed]

lemma ei t : IsEtaNormal (.lam t) = true ↔ IsEtaNormal t = true ∧ el t = .lam t := by
  rcases t with _ | ⟨u, (_ | _) | _ | _⟩ | _ <;> simp [IsEtaNormal, el]
  have := sz 0 u
  grind [termSize]

lemma nn t : IsEtaNormal t = true ↔ nm t = t := by
  induction t <;> grind [nm, ei, ed, nz, termSize, IsEtaNormal]

lemma st {α} {R : α → α → Prop} {a b} : Star R a b ↔ ReflTransGen R a b :=
  ⟨fun h => by induction h with
    | refl => rfl
    | step h _ k => exact .head h k,
  fun h => by induction h using ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head h _ k => exact .step h k⟩

lemma sn t : ReflTransGen EtaStep t (nm t) := by
  induction t with
  | var => rfl
  | app a b h k => exact (h.lift (Term.app · b) fun _ _ => EtaStep.appL).trans (k.lift (Term.app _) fun _ _ => EtaStep.appR)
  | lam t h =>
    refine (h.lift Term.lam fun _ _ => EtaStep.lam).trans ?_
    change ReflTransGen _ _ (el (nm t))
    rcases nm t with _ | ⟨u, v⟩ | _ <;> simp only [el]
    · rfl
    · split
      · have := EtaStep.eta (dn 0 u)
        exact .single (by grind [sd])
      · rfl
    · rfl

lemma ni {a b} (h : EtaStep a b) : nm a = nm b := by
  induction h <;> grind [nm, el, ns, ds, shift]

lemma nj {a b} (h : ReflTransGen EtaStep a b) : nm a = nm b := by
  induction h with
  | refl => rfl
  | tail _ h k => exact k.trans (ni h)

def q (N : INet) : Multiset (ℕ × ℕ) × Multiset ℕ := (N.active, N.inert)

def r (R : INRule) (M N : Multiset (ℕ × ℕ) × Multiset ℕ) := ∃ p A, M.1 = p ::ₘ A ∧
  N = (↑(R.apply p.1 p.2).1 + A, M.2 + ↑(R.apply p.1 p.2).2)

lemma E {M N} : q M = q N ↔ NetEq M N := by simp [q, NetEq]

lemma S {R M X} : r R (q M) X ↔ ∃ N, NetStep R M N ∧ q N = X := by
  constructor
  · rintro ⟨p, A, h, rfl⟩
    obtain ⟨s, t, e⟩ := List.append_of_mem (Multiset.mem_coe.1 (show p ∈ (q M).1 by simp [h]))
    refine ⟨⟨s ++ (R.apply p.1 p.2).1 ++ t, M.inert ++ (R.apply p.1 p.2).2⟩, ⟨s.length, p, by simp [e], by simp [e], rfl⟩, ?_⟩
    simp [q, e, ← Multiset.coe_add, ← Multiset.cons_coe] at *
    rw [← h]
    abel
  · rintro ⟨N, ⟨i, p, h, h1, h2⟩, rfl⟩
    refine ⟨p, M.active.take i + M.active.drop (i + 1), ?_, ?_⟩
    · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h
      have := M.active.take_append_drop i
      rw [List.drop_eq_getElem_cons ‹_›] at this
      exact (congrArg Multiset.ofList this).symm.trans (by rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons])
    · simp [q, h1, h2, ← Multiset.coe_add]
      abel

lemma D {R a b c} (h : r R a b) (k : r R a c) : b = c ∨ ∃ d, r R b d ∧ r R c d := by
  obtain ⟨p, A, h, rfl⟩ := h
  obtain ⟨p', A', k, rfl⟩ := k
  rcases Multiset.cons_eq_cons.1 (h.symm.trans k) with ⟨rfl, rfl⟩ | ⟨-, C, rfl, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨_, ⟨p', _, Multiset.add_cons .., rfl⟩, p, _, Multiset.add_cons .., ?_⟩
    ext1 <;> dsimp <;> abel

lemma P5 (R : INRule) (N N₁ N₂ : INet) (h : NetStep R N N₁) (k : NetStep R N N₂) :
    ∃ N₃ N₃' : INet, (NetEq N₁ N₃ ∨ NetStep R N₁ N₃) ∧ (NetEq N₂ N₃' ∨ NetStep R N₂ N₃') ∧ NetEq N₃ N₃' := by
  rcases D (S.2 ⟨_, h, rfl⟩) (S.2 ⟨_, k, rfl⟩) with h | ⟨d, h, k⟩
  · exact ⟨_, _, .inl (E.1 rfl), .inl (E.1 rfl), E.1 h⟩
  · obtain ⟨X, a, rfl⟩ := S.1 h
    obtain ⟨Y, b, e⟩ := S.1 k
    exact ⟨X, Y, .inr a, .inr b, E.1 e.symm⟩

lemma Z {R N d} (e : IsNetNormal N) (h : ReflTransGen (r R) (q N) d) : q N = d := by
  rcases h.cases_head with h | ⟨_, ⟨p, A, h, _⟩, _⟩
  · exact h
  · simp [q, show N.active = [] from e] at h

lemma P6 (R : INRule) (N N₁ N₂ : INet) (h : Star (NetStep R) N N₁) (k : Star (NetStep R) N N₂) (a : IsNetNormal N₁) (b : IsNetNormal N₂) : NetEq N₁ N₂ := by
  have ⟨d, h, k⟩ := church_rosser (r := r R) (fun _ _ _ h k => (D h k).elim (by rintro rfl; exact ⟨_, .refl, .refl⟩)
    fun ⟨d, h, k⟩ => ⟨d, .single h, .single k⟩) ((st.1 h).lift q fun _ _ h => S.2 ⟨_, h, rfl⟩) ((st.1 k).lift q fun _ _ h => S.2 ⟨_, h, rfl⟩)
  exact E.1 ((Z a h).trans (Z b k).symm)

theorem OMA.solution : type_of% @OMA.S_mo_126941.main :=
  ⟨P1, P2, P3, ⟨nm, fun t => ⟨st.2 (sn t), (nn _).2 (nj (sn t)).symm⟩, fun _ u h k => ((nj (st.1 h)).trans ((nn u).1 k)).symm⟩,
    P5, P6, rfl, rfl, rfl, rfl, nofun⟩

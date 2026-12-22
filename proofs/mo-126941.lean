import OMAStatements.S_mo_126941
import Mathlib

-- Credit: @pankajarm

namespace X222W2B

open OMA.S_mo_126941

def isLam : Term → Bool
  | .lam _ => true
  | _ => false

theorem bn_app (a b : Term) :
    IsBetaNormal (.app a b) = (!isLam a && IsBetaNormal a && IsBetaNormal b) := by
  cases a <;> simp [IsBetaNormal, isLam]

theorem step_app_iff (a b : Term) (ha : isLam a = false) :
    (∃ t', BetaStep (.app a b) t') ↔ (∃ x, BetaStep a x) ∨ (∃ y, BetaStep b y) := by
  constructor
  · rintro ⟨t', h⟩
    cases h with
    | beta => simp [isLam] at ha
    | appL h => exact Or.inl ⟨_, h⟩
    | appR h => exact Or.inr ⟨_, h⟩
  · rintro (⟨x, h⟩ | ⟨y, h⟩)
    exacts [⟨_, .appL h⟩, ⟨_, .appR h⟩]

theorem part1 (t : Term) : IsBetaNormal t = true ↔ ¬ ∃ t' : Term, BetaStep t t' := by
  induction t with
  | var k =>
    simp only [IsBetaNormal, true_iff]
    rintro ⟨t', h⟩
    cases h
  | app a b iha ihb =>
    cases hl : isLam a
    · rw [bn_app, step_app_iff a b hl, hl]
      simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, iha, ihb, not_or]
    · cases a with
      | lam a' =>
        simp only [IsBetaNormal, Bool.false_eq_true, false_iff, not_not]
        exact ⟨_, .beta _ _⟩
      | _ => simp [isLam] at hl
  | lam t ih =>
    simp only [IsBetaNormal, ih]
    constructor
    · rintro h ⟨t', hs⟩
      cases hs with
      | lam h' => exact h ⟨_, h'⟩
    · rintro h ⟨t', hs⟩
      exact h ⟨_, .lam hs⟩

theorem size_shift (d c : Nat) (t : Term) : termSize (shift d c t) = termSize t := by
  induction t generalizing c with
  | var k => simp only [shift]; split <;> rfl
  | app a b iha ihb => simp [shift, termSize, iha, ihb]
  | lam t ih => simp [shift, termSize, ih]

theorem part2 (t₁ t₂ : Term) (h : EtaStep t₁ t₂) : termSize t₂ < termSize t₁ := by
  induction h with
  | eta t => simp [termSize, size_shift]; omega
  | appL _ ih => simp [termSize]; omega
  | appR _ ih => simp [termSize]; omega
  | lam _ ih => simp [termSize]; omega

theorem shift_isLam (d c : Nat) (t : Term) : isLam (shift d c t) = isLam t := by
  cases t with
  | var k => simp only [shift]; split <;> rfl
  | app a b => rfl
  | lam t => rfl

theorem bn_shift (d c : Nat) (t : Term) : IsBetaNormal (shift d c t) = IsBetaNormal t := by
  induction t generalizing c with
  | var k => simp only [shift]; split <;> rfl
  | app a b iha ihb => rw [shift, bn_app, bn_app, shift_isLam, iha, ihb]
  | lam t ih => simp [shift, IsBetaNormal, ih]

theorem eta_isLam {t t' : Term} (h : EtaStep t t') (hl : isLam t' = true) : isLam t = true := by
  cases h with
  | eta => rfl
  | appL _ => simp [isLam] at hl
  | appR _ => simp [isLam] at hl
  | lam _ => rfl

theorem part3 (t₁ t₂ : Term) (hb : IsBetaNormal t₁ = true) (h : EtaStep t₁ t₂) :
    IsBetaNormal t₂ = true := by
  induction h with
  | eta t =>
    simp only [IsBetaNormal, bn_app, bn_shift, Bool.and_eq_true] at hb
    exact hb.1.2
  | @appL a a' b hs ih =>
    rw [bn_app] at hb ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb ⊢
    refine ⟨⟨?_, ih hb.1.2⟩, hb.2⟩
    cases h' : isLam a'
    · rfl
    · have := eta_isLam hs h'
      rw [hb.1.1] at this
      exact absurd this (by simp)
  | @appR a b b' hs ih =>
    rw [bn_app] at hb ⊢
    simp only [Bool.and_eq_true] at hb ⊢
    exact ⟨hb.1, ih hb.2⟩
  | lam hs ih =>
    simp only [IsBetaNormal] at hb ⊢
    exact ih hb


def down (c : Nat) : Term → Term
  | .var k => if k < c then .var k else .var (k - 1)
  | .app a b => .app (down c a) (down c b)
  | .lam t => .lam (down (c + 1) t)

theorem down_shift (c : Nat) (t : Term) : down c (shift 1 c t) = t := by
  induction t generalizing c with
  | var k =>
    by_cases h : k < c
    · simp [shift, down, h]
    · simp [shift, down, h]; omega
  | app a b iha ihb => simp [shift, down, iha, ihb]
  | lam t ih => simp [shift, down, ih]

theorem shift_down (c : Nat) (u : Term) (h : freeIn c u = false) : shift 1 c (down c u) = u := by
  induction u generalizing c with
  | var k =>
    simp only [freeIn, decide_eq_false_iff_not] at h
    by_cases h1 : k < c
    · simp [shift, down, h1]
    · have : ¬ (k - 1 < c) := by omega
      simp [shift, down, h1, this]; omega
  | app a b iha ihb =>
    simp only [freeIn, Bool.or_eq_false_iff] at h
    simp [shift, down, iha c h.1, ihb c h.2]
  | lam t ih =>
    simp only [freeIn] at h
    simp [shift, down, ih (c + 1) h]

theorem freeIn_shift_lt (k d c : Nat) (u : Term) (h : k < c) : freeIn k (shift d c u) = freeIn k u := by
  induction u generalizing k c with
  | var j =>
    by_cases h1 : j < c
    · simp [shift, h1]
    · have h2 : j + d ≠ k := by omega
      have h3 : j ≠ k := by omega
      simp [shift, h1, freeIn, h2, h3]
  | app a b iha ihb => simp [shift, freeIn, iha k c h, ihb k c h]
  | lam t ih => simp [shift, freeIn, ih (k + 1) (c + 1) (by omega)]

theorem freeIn_shift_self (c : Nat) (u : Term) : freeIn c (shift 1 c u) = false := by
  induction u generalizing c with
  | var j =>
    by_cases h1 : j < c
    · have : j ≠ c := by omega
      simp [shift, h1, freeIn, this]
    · have : j + 1 ≠ c := by omega
      simp [shift, h1, freeIn, this]
  | app a b iha ihb => simp [shift, freeIn, iha, ihb]
  | lam t ih => simp [shift, freeIn, ih]

theorem down_shift_comm (d : Nat) (u : Term) (c c' : Nat) (hc : c' ≤ c) (h : freeIn c' u = false) :
    down c' (shift d (c + 1) u) = shift d c (down c' u) := by
  induction u generalizing c c' with
  | var k =>
    simp only [freeIn, decide_eq_false_iff_not] at h
    rcases Nat.lt_or_gt_of_ne h with h1 | h1
    · have h2 : k < c + 1 := by omega
      have h3 : k < c := by omega
      simp [shift, down, h1, h2, h3]
    · by_cases h2 : k < c + 1
      · have h3 : ¬ k < c' := by omega
        have h4 : k - 1 < c := by omega
        simp [shift, down, h2, h3, h4]
      · have h3 : ¬ k + d < c' := by omega
        have h4 : ¬ k < c' := by omega
        have h5 : ¬ k - 1 < c := by omega
        simp [shift, down, h2, h3, h4, h5]; omega
  | app a b iha ihb =>
    simp only [freeIn, Bool.or_eq_false_iff] at h
    simp [shift, down, iha c c' hc h.1, ihb c c' hc h.2]
  | lam t ih =>
    simp only [freeIn] at h
    simp [shift, down, ih (c + 1) (c' + 1) (by omega) h]

def headCheck : Term → Bool
  | .app u (.var 0) => freeIn 0 u
  | .app _ (.var (_ + 1)) => true
  | .app _ (.app _ _) => true
  | .app _ (.lam _) => true
  | .var _ => true
  | .lam _ => true

theorem en_lam (t : Term) : IsEtaNormal (.lam t) = (IsEtaNormal t && headCheck t) := by
  rcases t with k | ⟨u, (_ | k) | ⟨a, b⟩ | a⟩ | a <;>
    simp [IsEtaNormal, headCheck, Bool.and_comm]

theorem headCheck_shift (d c : Nat) (t : Term) : headCheck (shift d (c + 1) t) = headCheck t := by
  rcases t with k | ⟨u, (_ | k) | ⟨a, b⟩ | a⟩ | a
  · simp only [shift]; split <;> rfl
  · simp [shift, headCheck, freeIn_shift_lt 0 d (c + 1) u (by omega)]
  · simp only [shift]
    split
    · rfl
    · rw [show k + 1 + d = (k + d) + 1 by omega]; rfl
  · rfl
  · rfl
  · rfl

theorem en_shift (d c : Nat) (t : Term) : IsEtaNormal (shift d c t) = IsEtaNormal t := by
  induction t generalizing c with
  | var k => simp only [shift]; split <;> rfl
  | app a b iha ihb => simp [shift, IsEtaNormal, iha, ihb]
  | lam t ih => rw [shift, en_lam, en_lam, ih, headCheck_shift]

def etaLam : Term → Term
  | .app u (.var 0) => if freeIn 0 u then .lam (.app u (.var 0)) else down 0 u
  | .app u (.var (k + 1)) => .lam (.app u (.var (k + 1)))
  | .app u (.app a b) => .lam (.app u (.app a b))
  | .app u (.lam a) => .lam (.app u (.lam a))
  | .var k => .lam (.var k)
  | .lam a => .lam (.lam a)

def etaNorm : Term → Term
  | .var k => .var k
  | .app a b => .app (etaNorm a) (etaNorm b)
  | .lam t => etaLam (etaNorm t)

theorem star_trans {a b c : Term} (h1 : Star EtaStep a b) (h2 : Star EtaStep b c) :
    Star EtaStep a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem star_map (f : Term → Term) (hf : ∀ x y, EtaStep x y → EtaStep (f x) (f y))
    {a b : Term} (h : Star EtaStep a b) : Star EtaStep (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (hf _ _ h) ih

theorem etaLam_star (t : Term) : Star EtaStep (.lam t) (etaLam t) := by
  rcases t with k | ⟨u, (_ | k) | ⟨a, b⟩ | a⟩ | a
  · exact .refl _
  · simp only [etaLam]
    split
    · exact .refl _
    · rename_i h
      have := EtaStep.eta (down 0 u)
      rw [shift_down 0 u (by simpa using h)] at this
      exact .step this (.refl _)
  all_goals exact .refl _

theorem star_etaNorm (t : Term) : Star EtaStep t (etaNorm t) := by
  induction t with
  | var k => exact .refl _
  | app a b iha ihb =>
    exact star_trans (star_map (fun x => .app x b) (fun _ _ h => .appL h) iha)
      (star_map (fun y => .app (etaNorm a) y) (fun _ _ h => .appR h) ihb)
  | lam t ih =>
    exact star_trans (star_map Term.lam (fun _ _ h => .lam h) ih) (etaLam_star _)

theorem en_etaLam (t : Term) (h : IsEtaNormal t = true) : IsEtaNormal (etaLam t) = true := by
  rcases t with k | ⟨u, (_ | k) | ⟨a, b⟩ | a⟩ | a
  · rfl
  · simp only [etaLam]
    split
    · rename_i hf
      simp only [IsEtaNormal, Bool.and_true] at h
      simp [IsEtaNormal, hf, h]
    · rename_i hf
      simp only [IsEtaNormal, Bool.and_true] at h
      rw [← shift_down 0 u (by simpa using hf), en_shift] at h
      exact h
  all_goals simp only [etaLam]; rw [en_lam, h]; rfl

theorem en_etaNorm (t : Term) : IsEtaNormal (etaNorm t) = true := by
  induction t with
  | var k => rfl
  | app a b iha ihb => simp [etaNorm, IsEtaNormal, iha, ihb]
  | lam t ih => exact en_etaLam _ ih

theorem etaLam_shift (d c : Nat) (x : Term) : etaLam (shift d (c + 1) x) = shift d c (etaLam x) := by
  rcases x with k | ⟨u, (_ | k) | ⟨a, b⟩ | a⟩ | a
  · rw [show etaLam (.var k) = .lam (.var k) from rfl]
    by_cases h : k < c + 1
    · simp [shift, h, etaLam]
    · simp [shift, h, etaLam]
  · rw [show shift d (c + 1) (.app u (.var 0)) = .app (shift d (c + 1) u) (.var 0) by simp [shift]]
    simp only [etaLam, freeIn_shift_lt 0 d (c + 1) u (by omega)]
    cases hf : freeIn 0 u
    · simp [down_shift_comm d u c 0 (by omega) hf]
    · simp [shift]
  · rw [show etaLam (.app u (.var (k + 1))) = .lam (.app u (.var (k + 1))) from rfl]
    by_cases h : k + 1 < c + 1
    · simp [shift, h, etaLam]
    · rw [show shift d (c + 1) (.app u (.var (k + 1))) = .app (shift d (c + 1) u) (.var ((k + d) + 1)) by
        simp [shift, h]; omega]
      simp [shift, h, etaLam]; omega
  · rfl
  · rfl
  · rfl

theorem etaNorm_shift (d c : Nat) (t : Term) : etaNorm (shift d c t) = shift d c (etaNorm t) := by
  induction t generalizing c with
  | var k => by_cases h : k < c <;> simp [shift, h, etaNorm]
  | app a b iha ihb => simp [shift, etaNorm, iha, ihb]
  | lam t ih => simp only [shift, etaNorm, ih, etaLam_shift]

theorem etaNorm_step {t u : Term} (h : EtaStep t u) : etaNorm t = etaNorm u := by
  induction h with
  | eta t =>
    simp only [etaNorm, etaNorm_shift, etaLam, freeIn_shift_self, down_shift]
    rfl
  | appL _ ih => simp [etaNorm, ih]
  | appR _ ih => simp [etaNorm, ih]
  | lam _ ih => simp [etaNorm, ih]

theorem etaNorm_normal (t : Term) (h : IsEtaNormal t = true) : etaNorm t = t := by
  induction t with
  | var k => rfl
  | app a b iha ihb =>
    simp only [IsEtaNormal, Bool.and_eq_true] at h
    simp [etaNorm, iha h.1, ihb h.2]
  | lam t ih =>
    rw [en_lam] at h
    simp only [Bool.and_eq_true] at h
    simp only [etaNorm, ih h.1]
    have h2 := h.2
    rcases t with k | ⟨u, (_ | k) | ⟨a, b⟩ | a⟩ | a
    · rfl
    · simp only [headCheck] at h2
      simp [etaLam, h2]
    all_goals rfl

theorem part4 : ∃ etaNorm : Term → Term,
      (∀ t : Term, Star EtaStep t (etaNorm t) ∧ IsEtaNormal (etaNorm t) = true) ∧
      (∀ t u : Term, Star EtaStep t u → IsEtaNormal u = true → u = etaNorm t) := by
  refine ⟨etaNorm, fun t => ⟨star_etaNorm t, en_etaNorm t⟩, ?_⟩
  intro t u h hu
  induction h with
  | refl a => exact (etaNorm_normal a hu).symm
  | step h _ ih => rw [ih hu, etaNorm_step h]


theorem step_unfold (R : INRule) (N₁ N₂ : INet) : NetStep R N₁ N₂ ↔
    ∃ (i : Nat) (p : Nat × Nat), N₁.active[i]? = some p ∧
      N₂.active = N₁.active.take i ++ (R.apply p.1 p.2).1 ++ N₁.active.drop (i + 1) ∧
      N₂.inert = N₁.inert ++ (R.apply p.1 p.2).2 := Iff.rfl

theorem mset_split (A : List (Nat × Nat)) (i : Nat) (p : Nat × Nat) (hp : A[i]? = some p) :
    (A : Multiset (Nat × Nat)) = p ::ₘ ↑(A.take i ++ A.drop (i + 1)) := by
  obtain ⟨hi, hpe⟩ := List.getElem?_eq_some_iff.1 hp
  have h : A.drop i = p :: A.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi, hpe]
  conv_lhs => rw [← List.take_append_drop i A, h]
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.2 List.perm_middle

theorem erase_eq (A : List (Nat × Nat)) (i : Nat) (p : Nat × Nat) (hp : A[i]? = some p) :
    (↑(A.take i ++ A.drop (i + 1)) : Multiset (Nat × Nat)) = (↑A : Multiset (Nat × Nat)).erase p := by
  rw [mset_split A i p hp, Multiset.erase_cons_head]

theorem mset_res (A X : List (Nat × Nat)) (i : Nat) :
    (↑(A.take i ++ X ++ A.drop (i + 1)) : Multiset (Nat × Nat)) =
      ↑X + ↑(A.take i ++ A.drop (i + 1)) := by
  simp only [← Multiset.coe_add]
  abel

theorem mem_E (A : List (Nat × Nat)) (i j : Nat) (q : Nat × Nat) (hq : A[j]? = some q) (hij : i ≠ j) :
    q ∈ A.take i ++ A.drop (i + 1) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · apply List.mem_append_right
    have : (A.drop (i + 1))[j - (i + 1)]? = some q := by
      rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, hq]
    exact List.mem_of_getElem? this
  · apply List.mem_append_left
    have : (A.take i)[j]? = some q := by
      rw [List.getElem?_take_of_lt h, hq]
    exact List.mem_of_getElem? this

theorem step_char {R : INRule} {M M' : INet} (h : NetStep R M M') :
    ∃ p ∈ M.active, (↑M'.active : Multiset (Nat × Nat)) =
        ↑(R.apply p.1 p.2).1 + (↑M.active : Multiset (Nat × Nat)).erase p ∧
      M'.inert = M.inert ++ (R.apply p.1 p.2).2 := by
  obtain ⟨i, p, hp, ha, hi⟩ := (step_unfold R M M').1 h
  refine ⟨p, List.mem_of_getElem? hp, ?_, hi⟩
  rw [ha, mset_res, erase_eq _ _ _ hp]

theorem step_of_mem (R : INRule) (M : INet) (p : Nat × Nat) (hp : p ∈ M.active) :
    ∃ M', NetStep R M M' ∧ (↑M'.active : Multiset (Nat × Nat)) =
        ↑(R.apply p.1 p.2).1 + (↑M.active : Multiset (Nat × Nat)).erase p ∧
      M'.inert = M.inert ++ (R.apply p.1 p.2).2 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  refine ⟨⟨M.active.take i ++ (R.apply p.1 p.2).1 ++ M.active.drop (i + 1),
    M.inert ++ (R.apply p.1 p.2).2⟩, ⟨i, p, hi, rfl, rfl⟩, ?_, rfl⟩
  simp only
  rw [mset_res, erase_eq _ _ _ hi]

theorem neteq_iff (N₁ N₂ : INet) : NetEq N₁ N₂ ↔
    (↑N₁.active : Multiset (Nat × Nat)) = ↑N₂.active ∧ N₁.inert.Perm N₂.inert := by
  unfold NetEq
  rw [Multiset.coe_eq_coe]

theorem neteq_refl (N : INet) : NetEq N N := ⟨List.Perm.refl _, List.Perm.refl _⟩

theorem neteq_symm {N₁ N₂ : INet} (h : NetEq N₁ N₂) : NetEq N₂ N₁ := ⟨h.1.symm, h.2.symm⟩

theorem neteq_trans {N₁ N₂ N₃ : INet} (h : NetEq N₁ N₂) (h' : NetEq N₂ N₃) : NetEq N₁ N₃ :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem diamond (R : INRule) {M B C : INet} (hB : NetStep R M B) (hC : NetStep R M C) :
    NetEq B C ∨ ∃ D D', NetStep R B D ∧ NetStep R C D' ∧ NetEq D D' := by
  obtain ⟨i, p, hp, hBa, hBi⟩ := (step_unfold R M B).1 hB
  obtain ⟨j, q, hq, hCa, hCi⟩ := (step_unfold R M C).1 hC
  by_cases hij : i = j
  · subst hij
    rw [hp] at hq
    cases hq
    left
    refine ⟨?_, ?_⟩
    · rw [hBa, hCa]
    · rw [hBi, hCi]
  · right
    have hqB : q ∈ B.active := by
      rw [hBa]
      have := mem_E M.active i j q hq hij
      simp only [List.mem_append] at this ⊢
      tauto
    have hpC : p ∈ C.active := by
      rw [hCa]
      have := mem_E M.active j i p hp (Ne.symm hij)
      simp only [List.mem_append] at this ⊢
      tauto
    obtain ⟨D, hD, hDa, hDi⟩ := step_of_mem R B q hqB
    obtain ⟨D', hD', hD'a, hD'i⟩ := step_of_mem R C p hpC
    refine ⟨D, D', hD, hD', ?_⟩
    rw [neteq_iff]
    have hqE : q ∈ (↑M.active : Multiset (Nat × Nat)).erase p := by
      rw [← erase_eq _ _ _ hp]; exact Multiset.mem_coe.2 (mem_E M.active i j q hq hij)
    have hpE : p ∈ (↑M.active : Multiset (Nat × Nat)).erase q := by
      rw [← erase_eq _ _ _ hq]; exact Multiset.mem_coe.2 (mem_E M.active j i p hp (Ne.symm hij))
    constructor
    · rw [hDa, hD'a, hBa, hCa, mset_res, mset_res, erase_eq _ _ _ hp, erase_eq _ _ _ hq,
        Multiset.erase_add_right_pos _ hqE, Multiset.erase_add_right_pos _ hpE,
        Multiset.erase_comm]
      abel
    · rw [hDi, hD'i, hBi, hCi, List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm

theorem part5 (R : INRule) (N N₁ N₂ : INet) (h1 : NetStep R N N₁) (h2 : NetStep R N N₂) :
    ∃ N₃ N₃' : INet, (NetEq N₁ N₃ ∨ NetStep R N₁ N₃) ∧ (NetEq N₂ N₃' ∨ NetStep R N₂ N₃') ∧
      NetEq N₃ N₃' := by
  rcases diamond R h1 h2 with h | ⟨D, D', hD, hD', hE⟩
  · exact ⟨N₁, N₂, Or.inl (neteq_refl _), Or.inl (neteq_refl _), h⟩
  · exact ⟨D, D', Or.inr hD, Or.inr hD', hE⟩

theorem transport_step (R : INRule) {M M' B : INet} (hE : NetEq M M') (h : NetStep R M B) :
    ∃ B', NetStep R M' B' ∧ NetEq B B' := by
  obtain ⟨p, hp, ha, hi⟩ := step_char h
  have hp' : p ∈ M'.active := hE.1.subset hp
  obtain ⟨B', hB', ha', hi'⟩ := step_of_mem R M' p hp'
  refine ⟨B', hB', (neteq_iff _ _).2 ⟨?_, ?_⟩⟩
  · rw [ha, ha', ((neteq_iff _ _).1 hE).1]
  · rw [hi, hi']; exact hE.2.append_right _

inductive PathN {α : Type} (r : α → α → Prop) : α → α → Nat → Prop
  | refl (a : α) : PathN r a a 0
  | step {a b c : α} {n : Nat} : r a b → PathN r b c n → PathN r a c (n + 1)

theorem transport_path (R : INRule) {n : Nat} {M N : INet} (h : PathN (NetStep R) M N n) :
    ∀ M', NetEq M M' → ∃ N', PathN (NetStep R) M' N' n ∧ NetEq N N' := by
  induction h with
  | refl a => intro M' hE; exact ⟨M', .refl _, hE⟩
  | step hs _ ih =>
    intro M' hE
    obtain ⟨B', hB', hEB⟩ := transport_step R hE hs
    obtain ⟨N', hN', hEN⟩ := ih B' hEB
    exact ⟨N', .step hB' hN', hEN⟩

theorem normal_no_step (R : INRule) {M B : INet} (hM : IsNetNormal M) (h : NetStep R M B) : False := by
  obtain ⟨i, p, hp, _, _⟩ := (step_unfold R M B).1 h
  unfold IsNetNormal at hM
  rw [hM] at hp
  simp at hp

theorem descent (R : INRule) (n : Nat) : ∀ M N₁, PathN (NetStep R) M N₁ n → IsNetNormal N₁ →
    ∀ C, NetStep R M C → ∃ N₁', PathN (NetStep R) C N₁' (n - 1) ∧ NetEq N₁ N₁' := by
  induction n with
  | zero =>
    intro M N₁ hP hN C hC
    cases hP
    exact (normal_no_step R hN hC).elim
  | succ n ih =>
    intro M N₁ hP hN C hC
    cases hP with
    | @step _ B _ _ hB hBN =>
      rcases diamond R hB hC with hE | ⟨D, D', hD, hD', hE⟩
      · obtain ⟨N', hN', hEN⟩ := transport_path R hBN C hE
        exact ⟨N', hN', hEN⟩
      · obtain ⟨N'', hN'', hEN''⟩ := ih B N₁ hBN hN D hD
        obtain ⟨N', hN', hEN'⟩ := transport_path R hN'' D' hE
        cases n with
        | zero =>
          cases hBN
          exact (normal_no_step R hN hD).elim
        | succ n =>
          exact ⟨N', .step hD' hN', neteq_trans hEN'' hEN'⟩

theorem star_pathN (R : INRule) {M N : INet} (h : Star (NetStep R) M N) :
    ∃ n, PathN (NetStep R) M N n := by
  induction h with
  | refl a => exact ⟨0, .refl _⟩
  | step hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hs hn⟩

theorem part6 (R : INRule) (N N₁ N₂ : INet) (h1 : Star (NetStep R) N N₁)
    (h2 : Star (NetStep R) N N₂) (hn1 : IsNetNormal N₁) (hn2 : IsNetNormal N₂) : NetEq N₁ N₂ := by
  obtain ⟨n, hP⟩ := star_pathN R h1
  clear h1
  induction h2 generalizing n N₁ with
  | refl a =>
    cases hP with
    | refl => exact neteq_refl _
    | step hs _ => exact (normal_no_step R hn2 hs).elim
  | step hs _ ih =>
    obtain ⟨N₁', hP', hE⟩ := descent R n _ N₁ hP hn1 _ hs
    have hn1' : IsNetNormal N₁' := by
      unfold IsNetNormal at hn1 ⊢
      exact List.Perm.eq_nil (hn1 ▸ hE.1.symm)
    exact neteq_trans hE (by apply ih (n := n - 1) (N₁ := N₁') <;> assumption)

theorem part7 :
    (IsBetaNormal (.lam (.app (shift 1 0 (.var 0)) (.var 0))) = true ∧
      IsBetaNormal (.var 0) = true ∧
      IsNetNormal (betaNet (.lam (.app (shift 1 0 (.var 0)) (.var 0)))) ∧
      IsNetNormal (betaNet (.var 0)) ∧
      betaNet (.lam (.app (shift 1 0 (.var 0)) (.var 0))) ≠ betaNet (.var 0)) := by
  refine ⟨by decide, by decide, ?_, ?_, by decide⟩
  · unfold IsNetNormal; decide
  · unfold IsNetNormal; decide

end X222W2B

open OMA.S_mo_126941 in
theorem OMA.solution : type_of% @OMA.S_mo_126941.main :=
  ⟨X222W2B.part1, X222W2B.part2, X222W2B.part3, X222W2B.part4, X222W2B.part5, X222W2B.part6,
    X222W2B.part7⟩
